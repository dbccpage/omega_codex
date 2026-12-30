import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.PrimeToEllSpan
section

open Matrix Polynomial

namespace AutomorphyLifting.TameSmoothPoint
variable {R : Type} [CommRing R] {n : ℕ}

theorem nakayama_exists_pow_add_mul_eq_zero_of_mul_mem_sq (𝔞 : Ideal R) (hfg : 𝔞.FG) (d : R) (h : ∀ a ∈ 𝔞, d * a ∈ 𝔞 * 𝔞) :
    ∃ c ∈ 𝔞, ∃ m : ℕ, ∀ a ∈ 𝔞, (d ^ m + c) * a = 0 := by
  have : Module.Finite R 𝔞 := Module.Finite.iff_fg.2 hfg
  let f : 𝔞 →ₗ[R] 𝔞 := d • LinearMap.id
  have hf : LinearMap.range f ≤ 𝔞 • (⊤ : Submodule R 𝔞) := by
    rintro _ ⟨a, rfl⟩
    have h1 : ((f a : 𝔞) : R) ∈ (𝔞 • (⊤ : Submodule R 𝔞)).map 𝔞.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact h a a.2
    obtain ⟨b, hb, e⟩ := h1
    exact (Subtype.ext e : b = f a) ▸ hb
  obtain ⟨p, hm, -, hc, h0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R f 𝔞 hf
  have e1 : f = algebraMap R (Module.End R 𝔞) d := by
    ext a; simp [f, Module.algebraMap_end_apply]
  rw [e1, Polynomial.aeval_algebraMap_apply] at h0
  refine ⟨∑ k ∈ Finset.range p.natDegree, p.coeff k * d ^ k, ?_, p.natDegree, fun a ha => ?_⟩
  · refine Ideal.sum_mem _ fun k hk => Ideal.mul_mem_right _ _ (Ideal.pow_le_self ?_ (hc k))
    have := Finset.mem_range.1 hk
    omega
  · have e2 : d ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, p.coeff k * d ^ k = p.eval d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
    have := congrArg (fun g : Module.End R 𝔞 => ((g ⟨a, ha⟩ : 𝔞) : R)) h0
    simpa [e2, Module.algebraMap_end_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

def QCommutatorMatrix (Φ : Matrix (Fin n) (Fin n) R) (q : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  fun p r => Φ p.1 r.1 * (if p.2 = r.2 then 1 else 0) - q * (if p.1 = r.1 then 1 else 0) * Φ r.2 p.2

lemma Lm_vec (Φ X : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    QCommutatorMatrix Φ q *ᵥ (fun p => X p.1 p.2) = fun p => (Φ * X - (q : R) • (X * Φ)) p.1 p.2 := by
  ext ⟨i, j⟩
  show ∑ p, QCommutatorMatrix Φ q (i, j) p * X p.1 p.2 = _
  rw [Fintype.sum_prod_type]
  simp only [QCommutatorMatrix, sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · rw [Finset.sum_eq_single i (fun a _ h => by simp [Ne.symm h]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [if_true]
    ring

lemma Lm_map {S : Type} [CommRing S] (f : R →+* S) (Φ : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    (QCommutatorMatrix Φ q).map f = QCommutatorMatrix (Φ.map f) q := by
  ext p r
  by_cases a : p.1 = r.1 <;> by_cases b : p.2 = r.2 <;> simp [QCommutatorMatrix, a, b]

lemma pow_exp (N : Matrix (Fin n) (Fin n) R) (q : ℕ) :
    ∃ C, (1 + N) ^ q = 1 + (q : R) • N + N * N * C := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(q : R) • 1 + C + C * N, ?_⟩
    rw [pow_succ, hC]
    simp only [Nat.cast_succ, add_smul, one_smul, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    abel

lemma ent_mul {𝔞 : Ideal R} {N : Matrix (Fin n) (Fin n) R} (h : ∀ i j, N i j ∈ 𝔞)
    (D : Matrix (Fin n) (Fin n) R) (i j) : (N * N * D) i j ∈ 𝔞 * 𝔞 := by
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (h _ _) (h _ _)

lemma w_mem {𝔞 : Ideal R} {Φ N : Matrix (Fin n) (Fin n) R} {q : ℕ} (h : ∀ i j, N i j ∈ 𝔞)
    (rel : Φ * (1 + N) = (1 + N) ^ q * Φ) (i j) : (Φ * N - (q : R) • (N * Φ)) i j ∈ 𝔞 * 𝔞 := by
  obtain ⟨C, hC⟩ := pow_exp N q
  rw [hC] at rel
  have e : Φ * N - (q : R) • (N * Φ) = N * N * (C * Φ) := by
    have e1 : Φ * N = (q : R) • (N * Φ) + N * N * (C * Φ) := add_left_cancel (a := Φ) (by
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_assoc] at rel ⊢
      rw [rel]; abel)
    rw [e1]; abel
  rw [e]
  exact ent_mul h _ i j

theorem del_mem {𝔞 : Ideal R} {Φ N : Matrix (Fin n) (Fin n) R} {q : ℕ}
    (hs : 𝔞 = Ideal.span (Set.range fun p : Fin n × Fin n => N p.1 p.2))
    (rel : Φ * (1 + N) = (1 + N) ^ q * Φ) (a) (ha : a ∈ 𝔞) : (QCommutatorMatrix Φ q).det * a ∈ 𝔞 * 𝔞 := by
  have hN : ∀ i j, N i j ∈ 𝔞 := fun i j => hs ▸ Ideal.subset_span ⟨(i, j), rfl⟩
  have key : ∀ p : Fin n × Fin n, (QCommutatorMatrix Φ q).det * N p.1 p.2 ∈ 𝔞 * 𝔞 := fun p => by
    have e := congrFun (congrArg (· *ᵥ (fun p : Fin n × Fin n => N p.1 p.2)) (Matrix.adjugate_mul (QCommutatorMatrix Φ q))) p
    simp only [← Matrix.mulVec_mulVec, Lm_vec] at e
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at e
    rw [← e, mulVec, dotProduct]
    exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (w_mem hN rel _ _)
  rw [hs] at ha
  refine Submodule.span_induction (p := fun a _ => (QCommutatorMatrix Φ q).det * a ∈ 𝔞 * 𝔞) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, rfl⟩; exact key p
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro c x _ hx
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

section fld
variable {K : Type} [Field K] [IsAlgClosed K]

lemma inj {Y Z X : Matrix (Fin n) (Fin n) K} (hZ : Z * Y = 1) {q : ℕ}
    (hr : ∀ α β, Z.charpoly.IsRoot α → Z.charpoly.IsRoot β → α ≠ q * β)
    (h : Y * X - (q : K) • (X * Y) = 0) : X = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact Subsingleton.elim _ _
  have hY : Y * Z = 1 := mul_eq_one_comm.1 hZ
  have h1 : Y * X = (q : K) • (X * Y) := sub_eq_zero.1 h
  have h2 : X * Z = ((q : K) • Z) * X := by
    calc X * Z = Z * (Y * X) * Z := by rw [← mul_assoc, hZ, one_mul]
      _ = ((q : K) • Z) * X * (Y * Z) := by
        rw [h1]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [hY, mul_one]
  have h3 : ∀ f : K[X], aeval ((q : K) • Z) f * X = X * aeval Z f := fun f => by
    induction f using Polynomial.induction_on' with
    | add p r hp hr => simp [add_mul, mul_add, hp, hr]
    | monomial k c =>
      have : SemiconjBy X Z ((q : K) • Z) := h2
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
      rw [(this.pow_right k).eq]
  have h4 := h3 Z.charpoly
  rw [Matrix.aeval_self_charpoly, mul_zero] at h4
  set r : K[X] := Z.charpoly.comp (C (q : K) * Polynomial.X) with hr'
  have h5 : aeval ((q : K) • Z) Z.charpoly = aeval Z r := by
    rw [hr', Polynomial.aeval_comp]
    simp [Algebra.smul_def]
  have hne : (spectrum K Z).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K Z
  have h6 : (0 : K) ∉ spectrum K (aeval Z r) := fun h0 => by
    rw [spectrum.map_polynomial_aeval_of_nonempty Z r hne] at h0
    obtain ⟨β, hβ, e⟩ := h0
    have hb : Z.charpoly.IsRoot β := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hβ
    refine hr _ β ?_ hb rfl
    simpa [hr', Polynomial.IsRoot, Polynomial.eval_comp] using e
  rw [h5] at h4
  obtain ⟨u, hu⟩ := spectrum.zero_notMem_iff K |>.1 h6
  rw [← hu] at h4
  exact (Units.mul_right_eq_zero u).1 h4

theorem core [IsNoetherianRing R] {Φ S : Matrix (Fin n) (Fin n) R} {q : ℕ} (rel : Φ * S = S ^ q * Φ)
    (y : R →+* K) {Z : Matrix (Fin n) (Fin n) K} (hZ : Z * Φ.map y = 1)
    (hr : ∀ α β, Z.charpoly.IsRoot α → Z.charpoly.IsRoot β → α ≠ q * β)
    {𝔞 p : Ideal R} (hs : 𝔞 = Ideal.span (Set.range fun p : Fin n × Fin n => (S - 1) p.1 p.2))
    (h𝔞 : 𝔞 ≤ RingHom.ker y) (hp : p.IsPrime) (hpy : p ≤ RingHom.ker y) : 𝔞 ≤ p := by
  have hS : S = 1 + (S - 1) := by abel
  have rel' : Φ * (1 + (S - 1)) = (1 + (S - 1)) ^ q * Φ := by rwa [← hS]
  obtain ⟨c, hc, m, h⟩ := nakayama_exists_pow_add_mul_eq_zero_of_mul_mem_sq 𝔞 (IsNoetherian.noetherian 𝔞) _ (del_mem hs rel')
  have hd : y (QCommutatorMatrix Φ q).det ≠ 0 := fun h0 => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Lm_map] at h0
    obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e' := Lm_vec (Φ.map y) (Matrix.of fun i j => v (i, j)) q
    have e2 : (Φ.map y) * (Matrix.of fun i j => v (i, j)) - (q : K) • ((Matrix.of fun i j => v (i, j)) * Φ.map y) = 0 := by
      ext i j
      have := congrFun e' (i, j)
      simp only [Matrix.of_apply] at this
      rw [show (fun p : Fin n × Fin n => v (p.1, p.2)) = v from rfl, e] at this
      simpa using this.symm
    have := inj hZ hr e2
    exact hv (funext fun p => by simpa using congrFun (congrFun this p.1) p.2)
  intro a ha
  refine (hp.mem_or_mem (show (((QCommutatorMatrix Φ q).det ^ m + c) * a) ∈ p by rw [h a ha]; exact zero_mem _)).resolve_left fun h1 => ?_
  have h2 := hpy h1
  rw [RingHom.mem_ker, map_add, map_pow, h𝔞 hc, add_zero] at h2
  exact pow_ne_zero m hd h2
end fld
end AutomorphyLifting.TameSmoothPoint
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
namespace T
def SuppV : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (h d : ℕ) φ ψ (J I : ∀ v, Ideal (Rv v).R) (e : ι → ℕ) (y : Pt R), FiniteDimensional ℚ_[l] E →
  IsCop Rv g R f x → Mod R h d φ ψ → g + ∑ v, e v ≤ h → loI f J ≤ RingHom.ker ψ → y ∈ V R (RingHom.ker ψ) →
  (∀ v (P : Ideal (Rv v).R), P.IsPrime → J v ≤ P → (l : (Rv v).R) ∉ P → y.comp (f v) ∈ V _ P →
    I v ≤ P ∨ quotientKrullDim _ (P ⊔ lam _) < e v) → (∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) →
  (∀ v, y.comp (f v) ∈ V _ (I v)) ∧ ∀ y' : Pt R, (∀ v, IsGeometricallyIrreducibleSet _ (Comp _ (I v) (y.comp (f v))) ∧
    y'.comp (f v) ∈ Comp _ (I v) (y.comp (f v))) → y' ∈ V R (RingHom.ker ψ)
def SmoothUnramifiedPoint : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R), TameTaylorWilesSystems.Away l k P → FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ → Unram k P ρb →
  ∃ I : Ideal R.R, quotientKrullDim R (I ⊔ lam R) ≤ (n ^ 2 : ℕ) ∧ IsGeometricallyIrreducibleSet R (V R I) ∧
    ∀ (y : Pt R) (σ : Rep n (Ol l)), IsPt (loc k P) ρ (y : R.R →+* Ql l) σ → Unram k P σ → y ∈ V R I ∧
      ∀ φ, IsFrob k P φ → (∀ α β, (gen σ φ⁻¹).val.charpoly.IsRoot α → (gen σ φ⁻¹).val.charpoly.IsRoot β →
        α ≠ (TameTaylorWilesSystems.residueFieldCard₃ k P : Ql l) * β) → ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → y ∈ V R 𝔭 → I ≤ 𝔭
def AdequateTensorInduced : Prop := ∀ (m c l : ℕ) [Fact l.Prime] (H₀ N : Subgroup G) (r : Rep m (kl l)) (u : Rep c (kl l)),
  0 < m → 0 < c → IsHom H₀ r → IsHom H₀ u → (r '' H₀).Finite → Irr H₀ r → Adequate (r '' H₀) → N ≤ H₀ →
  (∀ g ∈ N, r g = 1) → Irr N u →
  (∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ H₀, u g ∈ U) →
  Adequate (tn r u '' H₀) ∧ Irr H₀ (tn r u)
def BfF : Prop := ∀ (l N : ℕ) (K : Fld), l.Prime → (∀ K', IsDefiniteUnitaryBaseField l N K → FieldTower₃ K K' → IsDefiniteUnitaryBaseField l N K') ∧
  (∀ N' ≤ N, IsDefiniteUnitaryBaseField l N K → IsDefiniteUnitaryBaseField l N' K) ∧ ∀ X : Fld, Fd K → FiniteDimensional ℚ X → GalOver (kp K) X →
    ∃ K', FieldTower₃ K K' ∧ LinearlyDisjointFromGalois (kp K) (kp K') X ∧ LinearlyDisjointFromGalois K K' X ∧ IsDefiniteUnitaryBaseField l N K' ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K'
def Tow : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K N : Fld) (R : Rep n (Ol l)) (B B' : Finset ℕ), Fd K →
  IsRep (Gal K) R → FiniteDimensional ℚ N → Disjoint B B' → ∃ K', FieldTower₃ K K' ∧ Fd K' ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K' P ∧ loc K' P ≤ Gal N) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → Spl K' P ∧ loc K P ≤ Gal K') ∧
    (Big K (red R) → Big K' (red R)) ∧ (Irr (Gal K) (red R) → Irr (Gal K') (red R))
def PotentiallyIwahoriLevel : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)), 0 < n → Fd K → π.Unitary →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary →
    IsWeakBaseChangeOf π π' → ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal N → HasIwahoriFixedVector π' P
def HarrisInducedUnramifiedExists : Prop := ∀ (l m e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (w : Bool → Fin (m ^ 1 * 1) → ℤ)
  (v : Bool → Ideal Zb → Fin (m ^ 1 * 1) → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin (m ^ 1 * 1) → G → (Ol l)ˣ), m.Prime → m ≠ 2 → l ≠ m → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) T →
  (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) → (∀ b, (Finset.univ.val.map fun j => 2 * e - w b j) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin (m ^ 1 * 1) → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep (m ^ 1 * 1) (Ol l)) (χ : Bool → Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K M X ∧ HarrisFields _ L M M L σ ∧ Step m L M ∧
    (b₀ = false → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, Fil L M M L σ ι e (w b) ∅ (θ b) (W b) (χ b) ∧
      Irr (Gal L ⊓ Gal X) (red (W b)) ∧
      (∃ U : Subgroup (GL (Fin (m ^ 1 * 1)) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red (W b) g ∈ U) ∧
      ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin (m ^ 1 * 1) → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin (m ^ 1 * 1))), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def HarrisInducedPairExists : Prop := ∀ (l m e' : ℕ) [Fact l.Prime] (uB : Bool → ℕ) (K : Fld) (ι : Ql l ≃+* ℂ)
  (rB : Bool → Rep m (Ol l)), m.Prime → m ≠ 2 → l ≠ m → Fd K → (∀ b, IsRep (Gal K) (rB b)) →
  (∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
    PadicHodge.D.dR m l K P (rB b) (hodgeTateArithProgression l m (uB b))) → (∀ b, Big K (red (rB b))) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin (m ^ 1 * 1) → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep (m ^ 1 * 1) (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
    FieldTower₃ K L ∧ HarrisFields _ L M M L σ ∧ Step m L M ∧ (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    (∀ b, Fil L M M L σ ι e' (mh1.centredTensorWeight m 1 (uB b) e') ∅ (θ b) (W b) (χ b) ∧ Irr (Gal M) (red (rB b)) ∧
      ∀ b', Big L (red (tn (rB b) (W b')))) ∧
    GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
    ∀ Q ∈ T₁, simB PadicHodge.D (m * (m ^ 1 * 1)) l L Q (tn (rB false) (W true)) (tn (rB true) (W false))
def CyclicStepInduction : Prop := ∀ (l n c d e : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι e' w θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFields c L M M L σ → Step d L M →
  Fil L M M L σ ι e' w ∅ θ W χ → 0 < n → IsUnitaryConjSelfDual A → IsAttachedIntegerExponent A ι e ρ → (e + e' : ℤ) = hf (n * c) →
  (∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) →
  (∀ P : Ideal Zb, P.IsMaximal → Sph A P) → Irr (Gal M) (gen ρ) → Irr (Gal L) (gen (tn ρ W)) →
  ∃ B : Cusp L (Fin (n * c)), W0 B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph B P
def UninduceCyclicStep : Prop := ∀ (l n c d e : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι e' w θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (ρ : Rep n (Ol l)), HarrisFields c L M M L σ → Step d L M →
  Fil L M M L σ ι e' w ∅ θ W χ → Odd n → (e + e' : ℤ) = hf (n * c) → W0 B → IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) →
  IsRep (Gal L) ρ → UnrAe L ρ → Irr (Gal M) (gen ρ) →
  ∃ Ψ : Cusp M (Fin n), IsUnitaryConjSelfDual Ψ ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧ ∀ φ : Qb →+* ℂ,
    multisetSumset (Ψ.inf (rsC M φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1
def CrystallineWeightsPrimeRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (r : Rep n (Ol l)),
  n.Prime → n ≠ 2 → l ≠ n → IsDefiniteUnitaryBaseField l (n * n) K → IsUnitaryConjSelfDual π → HasArithmeticProgressionWeights π n → (∀ P : Ideal Zb, P.IsMaximal → Sph π P) →
  IsAttachedIntegerExponent π ι (hf n) r → Big K (red r) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n n)
def HarrisStepPrimeRank : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (r R : Rep n (Ol l)),
  n.Prime → n ≠ 2 → l ≠ n → IsDefiniteUnitaryBaseField l (n * n) K → IsUnitaryConjSelfDual π → HasArithmeticProgressionWeights π n → (∀ P : Ideal Zb, P.IsMaximal → Sph π P) →
  IsAttachedIntegerExponent π ι (hf n) r → Tgt K R r ∅ → Big K (red R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R (eta l n)) →
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ Irr (Gal M) (red R) ∧ W0 A ∧ IsAttachedIntegerExponent A ι (hf n) R
end T
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation
def LiftG : Prop := ∀ (l n u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)), Odd n → 1 < n → Odd u → ¬ l ∣ n * u → Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedIntegerExponent π ι (hf n) r → IsPolarisedLift K R r →
  HasFiniteInertiaImageAwayFromEll K R → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R (hodgeTateArithProgression l n u)) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ HasArithmeticProgressionWeights π₁ u ∧ IsAttachedIntegerExponent π₁ ι (hf n) R
def centredProductWeight (m u s e' : ℕ) (j : Fin (m * u)) : ℤ :=
  (e' : ℤ) + s * (((finProdFinEquiv.symm j).1 : ℕ) - hf m) + (((finProdFinEquiv.symm j).2 : ℕ) - hf u)
namespace T
def AbelianExtensionOddDegreeExists : Prop := ∀ (l c : ℕ) [Fact l.Prime] (K X : Fld), Odd c → Fd K → FiniteDimensional ℚ X →
  GalOver (kp K) X → ∃ (D : Set (Ideal Zb)) (M : Fld) (σ : Fin c → G), IsSplitPlaceSetAwayFromEll l K D ∧ D.Nonempty ∧
    (∀ P ∈ D, (c : Zb) ∉ P ∧ Dec P ≤ Gal (K ⊔ X) ∧ ∀ j, ∃ g ∈ Ine P, (σ j)⁻¹ * g ∈ Gal M) ∧
    LinearlyDisjointFromGalois K M X ∧ HarrisFields c K M M K σ ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal M) ∧
    ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal K ≤ Gal M
def HarrisInducedUnramifiedOddRank : Prop := ∀ (l c e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (w : Bool → Fin c → ℤ)
  (v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ), Odd c → ¬ l ∣ c → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) T →
  (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) → (∀ b, (Finset.univ.val.map fun j => 2 * e - w b j) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = Finset.univ.val.map (w b)) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin c → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep c (Ol l)) (χ : Bool → Cusp M (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K M X ∧ HarrisFields _ L M M L σ ∧
    (b₀ = false → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, Fil L M M L σ ι e (w b) ∅ (θ b) (W b) (χ b) ∧
      Irr (Gal L ⊓ Gal X) (red (W b)) ∧
      (∃ U : Subgroup (GL (Fin c) (kl l)), Finite U ∧ ¬ l ∣ Nat.card U ∧ ∀ g ∈ Gal L, red (W b) g ∈ U) ∧
      ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin c → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin c)), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def HarrisInducedPairOddRank : Prop := ∀ (l m u e' : ℕ) [Fact l.Prime] (uB : Bool → ℕ) (K : Fld) (ι : Ql l ≃+* ℂ)
  (rB : Bool → Rep m (Ol l)), Odd m → Odd u → ¬ l ∣ m * u → Fd K → (∀ b, IsRep (Gal K) (rB b)) →
  (∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
    PadicHodge.D.dR m l K P (rB b) (hodgeTateArithProgression l m (uB b))) → (∀ b, Big K (red (rB b))) →
  ∃ (L M : Fld) (_ : NumberField M) (σ : Fin (m * u) → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep (m * u) (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
    FieldTower₃ K L ∧ HarrisFields _ L M M L σ ∧ (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    (∀ b, Fil L M M L σ ι e' (centredProductWeight m u (uB b) e') ∅ (θ b) (W b) (χ b) ∧ Irr (Gal M) (red (rB b)) ∧
      ∀ b', Big L (red (tn (rB b) (W b')))) ∧
    GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
    ∀ Q ∈ T₁, simB PadicHodge.D (m * (m * u)) l L Q (tn (rB false) (W true)) (tn (rB true) (W false))
def OddAbelianInduction : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι e' w θ
  (W : Rep c (Ol l)) χ (A : Cusp L (Fin n)) (ρ : Rep n (Ol l)), HarrisFields c L M M L σ →
  Fil L M M L σ ι e' w ∅ θ W χ → 0 < n → IsUnitaryConjSelfDual A → IsAttachedIntegerExponent A ι e ρ → (e + e' : ℤ) = hf (n * c) →
  (∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) →
  (∀ P : Ideal Zb, P.IsMaximal → Sph A P) → Irr (Gal M) (gen ρ) → Irr (Gal L) (gen (tn ρ W)) →
  ∃ B : Cusp L (Fin (n * c)), W0 B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph B P
def UninducingOddDegree : Prop := ∀ (l n c e : ℕ) [Fact l.Prime] (L M : Fld) [NumberField L] [NumberField M] σ ι e' w θ
  (W : Rep c (Ol l)) χ (B : Cusp L (Fin (n * c))) (ρ : Rep n (Ol l)), HarrisFields c L M M L σ →
  Fil L M M L σ ι e' w ∅ θ W χ → Odd n → (e + e' : ℤ) = hf (n * c) → W0 B → IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) →
  IsRep (Gal L) ρ → UnrAe L ρ → Irr (Gal M) (gen ρ) →
  ∃ Ψ : Cusp M (Fin n), IsUnitaryConjSelfDual Ψ ∧ IsAttachedIntegerExponent Ψ ι e ρ ∧ ∀ φ : Qb →+* ℂ,
    multisetSumset (Ψ.inf (rsC M φ)) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1
def CrystallineExpectedWeightsOddRank : Prop := ∀ (l n s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (r : Rep n (Ol l)),
  Odd n → 1 < n → Odd s → ¬ l ∣ s → IsDefiniteUnitaryBaseField l (n * s) K → IsUnitaryConjSelfDual π → HasArithmeticProgressionWeights π s → (∀ P : Ideal Zb, P.IsMaximal → Sph π P) →
  IsAttachedIntegerExponent π ι (hf n) r → Big K (red r) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n s)
def HsG : Prop := ∀ (l n u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (r R : Rep n (Ol l)),
  Odd n → 1 < n → Odd u → ¬ l ∣ n * u → IsDefiniteUnitaryBaseField l (n * (n * u)) K → IsUnitaryConjSelfDual π → HasArithmeticProgressionWeights π (n * u) →
  (∀ P : Ideal Zb, P.IsMaximal → Sph π P) → IsAttachedIntegerExponent π ι (hf n) r → Tgt K R r ∅ → Big K (red R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R (hodgeTateArithProgression l n u)) →
  ∃ (M : Fld) (_ : NumberField M) (A : Cusp M (Fin n)), FieldTower₃ K M ∧ Irr (Gal M) (red R) ∧ IsUnitaryConjSelfDual A ∧ HasArithmeticProgressionWeights A u ∧
    IsAttachedIntegerExponent A ι (hf n) R
end T
end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation PolarisedDeformation.mh1

lemma GaloisWeightFunction.map_pf1 {R : Type} [AddCommMonoid R] {m k : ℕ} (a : Fin m → R) (b : Fin k → R) :
    (Finset.univ.val.map fun j : Fin (m * k) =>
        a (finProdFinEquiv.symm j).1 + b (finProdFinEquiv.symm j).2) =
      multisetSumset (Finset.univ.val.map a) (Finset.univ.val.map b) := by
  rw [← Multiset.map_univ_val_equiv (finProdFinEquiv (m := m) (n := k)), Multiset.map_map]
  simp only [Function.comp, Equiv.symm_apply_apply, multisetSumset, Multiset.bind_map]
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp]

lemma GaloisWeightFunction.map_sub_centredProductWeight_eq {m u s e' : ℕ} (om : Odd m) (ou : Odd u) :
    (Finset.univ.val.map fun j => 2 * (e' : ℤ) - centredProductWeight m u s e' j) = Finset.univ.val.map (centredProductWeight m u s e') := by
  let ρ : Equiv.Perm (Fin (m * u)) := (finProdFinEquiv.symm).trans
    ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans finProdFinEquiv)
  conv_rhs => rw [← Multiset.map_univ_val_equiv ρ, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h1 := hf2 om
  have h2 := hf2 ou
  have a1 := (finProdFinEquiv.symm j).1.2
  have a2 := (finProdFinEquiv.symm j).2.2
  simp only [Function.comp, centredProductWeight, ρ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Prod.map, Fin.revPerm_apply, Fin.val_rev]
  generalize hf m = x at *
  generalize hf u = y at *
  push_cast [Nat.cast_sub (show (finProdFinEquiv.symm j).1.val + 1 ≤ m by omega),
    Nat.cast_sub (show (finProdFinEquiv.symm j).2.val + 1 ≤ u by omega)]
  have e1 : (m : ℤ) = 2 * x + 1 := by linarith
  have e2 : (u : ℤ) = 2 * y + 1 := by linarith
  rw [e1, e2]
  ring

lemma map_sub_centredProductWeight_eq_sumM_apM {m u s e' : ℕ} (om : Odd m) (ou : Odd u) :
    (Finset.univ.val.map fun j => (((e' : ℤ) - centredProductWeight m u s e' j : ℤ) : ℂ)) = multisetSumset (apM m s) (apM u 1) := by
  rw [← map_neg_eq_arithProgression om, ← map_neg_eq_arithProgression ou, ← GaloisWeightFunction.map_pf1]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [centredProductWeight]
  push_cast
  ring

lemma GaloisWeightFunction.map_add_eq_map_centredProductWeight {l : ℕ} [Fact l.Prime] {m u s e' : ℕ} {a : Fin m → ℤ} {τ : Qb →+* Ql l}
    (h : Finset.univ.val.map a = hodgeTateArithProgression l m s τ) :
    (Finset.univ.val.map fun j : Fin (m * u) => a (finProdFinEquiv.symm j).1 +
        (((e' : ℤ) - hf m) + (((finProdFinEquiv.symm j).2 : ℕ) - hf u))) =
      Finset.univ.val.map (centredProductWeight m u s e') := by
  have h' : Finset.univ.val.map a = Finset.univ.val.map fun i : Fin m => (hf m - s * hf m) + s * (i : ℕ) := by
    rw [h, hodgeTateArithProgression, ← fin_map]
  have e : (Finset.univ.val.map (centredProductWeight m u s e')) = Finset.univ.val.map fun j : Fin (m * u) =>
      (fun i : Fin m => (hf m - s * hf m) + s * (i : ℕ)) (finProdFinEquiv.symm j).1 +
        (fun i : Fin u => ((e' : ℤ) - hf m) + ((i : ℕ) - hf u)) (finProdFinEquiv.symm j).2 := by
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [centredProductWeight]
    ring
  rw [e]
  refine (GaloisWeightFunction.map_pf1 a fun i : Fin u => ((e' : ℤ) - hf m) + ((i : ℕ) - hf u)).trans ?_
  rw [h']
  exact (GaloisWeightFunction.map_pf1 _ _).symm

end AutomorphyLifting
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca1

namespace AutomorphyLifting.TameSmoothPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
variable {ι : Type} [Fintype ι] {Rv : ι → CompleteNoetherianLocalAlgebra E} {g : ℕ} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x : Fin g → R.R} {h d : ℕ} {e : ι → ℕ}

theorem key (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) (hh : g + ∑ v, e v ≤ h) {φ ψ}
    (M : Mod R h d φ ψ) {J I : ∀ v, Ideal (Rv v).R} (hJ : loI f J ≤ RingHom.ker ψ) {y : Pt R}
    (hB : ∀ v (P : Ideal (Rv v).R), P.IsPrime → J v ≤ P → (l : (Rv v).R) ∉ P → y.comp (f v) ∈ V _ P →
      I v ≤ P ∨ quotientKrullDim _ (P ⊔ lam _) < e v) (hI : ∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v)
    {p : Ideal R.R} (hp : p ∈ (RingHom.ker ψ).minimalPrimes) (hy : y ∈ V R p) :
    loI f I ≤ p ∧ quotientKrullDim R p = (h + 1 : ℕ) := by
  obtain ⟨h1, h2⟩ := (C.supp l E R h d φ ψ fd M).2.1 p hp
  have h0 : ∀ v, (l : (Rv v).R) ∉ p.comap (f v) := fun v => by simpa using h2
  have h3 := fun v => hB v _ (hp.isPrime.comap (f v)) (loI_le_iff_le_comap.1 (hJ.trans hp.le) v) (h0 v)
    (fun r hr => hy hr)
  have h4 := count fd c hh hp.isPrime (le_kd_sup_lam_of_succ_le fd hp.isPrime h1.ge) fun v => (h3 v).elim
    (fun a => (quotientKrullDim_antitone (sup_le_sup_right a _)).trans (hI v)) le_of_lt
  exact ⟨loI_le_iff_le_comap.2 fun v => (h3 v).resolve_right (h4 v).not_gt, h1⟩

theorem suppV0 (hI : C.CopIrr) : AutomorphyLifting.T.SuppV := by
  intro l _ E ι _ Rv g R f x h d φ ψ J I e y fd c M hh hJ hy hB he
  have := RingHom.ker_isPrime y
  obtain ⟨p, hp, h1⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker y) hy
  obtain ⟨h2, h3⟩ := key fd c hh M hJ hB he hp h1
  refine ⟨mem_V.1 (h2.trans h1), fun y' hy' => ?_⟩
  obtain ⟨W, h4, h5, h6, h7⟩ := gd fd hp.isPrime h1
  have h8 := van_prime (hI l E ι Rv g R f x _ fd c fun v => (hy' v).1).1
  have h9 := eq_of_le_of_quotientKrullDim h8 (le_trans (fun r hr => mem_van.2 fun z hz => mem_van.1 hr z fun v =>
    ⟨_, by rintro _ ⟨w, hw, rfl⟩; exact mem_V.1 (h2.trans (h4 hw)) v, girr_image_comp (f v) h5,
      ⟨y, h6, rfl⟩, z, hz, rfl⟩) h7) (quotientKrullDim_le_succ_of_loI_le fd c hh he (le_van fun z hz => mem_V.2 fun v =>
        let ⟨_, a, _, _, b⟩ := hz v; a b)) h3.ge
  exact fun r hr => mem_van.1 (h9.ge (hp.le hr)) y' fun v => (hy' v).2

end AutomorphyLifting.TameSmoothPoint
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries TameTaylorWilesSystems TameTaylorWilesSystems.TameRingComponents

namespace AutomorphyLifting.TameSmoothPoint
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {k : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {φ τ : G}

def EntriesSubOneIdeal (ρ : Rep n R.R) (τ : G) : Ideal R.R :=
  Ideal.span (Set.range fun p : Fin n × Fin n => ((ρ τ).val - 1) p.1 p.2)

lemma ent_mem (i j) : ((ρ τ).val - 1) i j ∈ EntriesSubOneIdeal ρ τ := Ideal.subset_span ⟨(i, j), rfl⟩

lemma one_ent {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B]
    (v : A →ₐ[O] B) (i j : Fin n) :
    v ((1 : Matrix (Fin n) (Fin n) A) i j) = (1 : Matrix (Fin n) (Fin n) B) i j := by
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

lemma eq_one_on_inertia_of_generator_eq_one {A : CompleteNoetherianLocalAlgebra E} {α : Rep n A.R} (h : IsLift E (loc k P) ρb (maximalIdeal A.R) α)
    (u : Unram k P ρb) (hτ : GeneratesProLInertia l k P τ) (e : α τ = 1) : ∀ g ∈ Ine P ⊓ Gal k, α g = 1 := by
  obtain ⟨a, b, c⟩ := lift_iff.1 h
  refine eq_on_inertia_of_eq_at_tau (α' := fun _ => 1) hτ (fun x hx y hy => a x (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hx) y (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hy))
    (fun x _ y _ => by simp) (rep_continuous_mono b fun _ => LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal) (fun N => ⟨Set.univ, Filter.univ_mem, fun g _ _ i j => by simp⟩)
    (fun g hg => by rw [c g (LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg), u g hg]) (fun _ _ => by simp) e

lemma hom_inv (h : IsHom (loc k P) ρ) (hφ : φ ∈ loc k P) : ρ φ⁻¹ * ρ φ = 1 := by
  have h1 := h 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h1
  have h2 : ρ 1 = 1 := by simpa using h1
  rw [← h _ (inv_mem hφ) _ hφ, inv_mul_cancel, h2]

section
variable (K : Away l k P) (fd : FiniteDimensional ℚ_[l] E) (U : IsUniv E (loc k P) ρb R ρ)
  (u : Unram k P ρb) (hφ : IsFrob k P φ) (hτ : GeneratesProLInertia l k P τ)
  {Φ₀ : Matrix (Fin n) (Fin n) (OE E)} (hΦ : Φ₀.map (rs E) = (ρb φ).val)
include K fd U u hφ hτ hΦ

lemma Ia_le_maximalIdeal (hTG : T.TameGal) : EntriesSubOneIdeal ρ τ ≤ maximalIdeal R.R := by
  have T := (hTG l n E k P K fd).2 φ τ hφ hτ ρb Φ₀ (over_of U.1) u hΦ
  obtain ⟨-, -, c, -⟩ := (T R).1 ρ U.1
  exact Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact c _ _)

theorem iso (hTG : T.TameGal) :
    Nonempty ((R.R ⧸ EntriesSubOneIdeal ρ τ) ≃ₐ[OE E] MvPowerSeries (Fin (n ^ 2)) (OE E)) := by
  have T := (hTG l n E k P K fd).2 φ τ hφ hτ ρb Φ₀ (over_of U.1) u hΦ
  have hf := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  have ht := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hτ.1
  let c : Fin n × Fin n ≃ Fin (n ^ 2) := finProdFinEquiv.trans (finCongr (by ring))
  let Ps := mvPowerSeriesCompleteLocal fd (Fin (n ^ 2))
  let Xp : Fin (n ^ 2) → Ps.R := fun i => (MvPowerSeries.X i : MvPowerSeries (Fin (n ^ 2)) (OE E))
  let Φu : Matrix (Fin n) (Fin n) Ps.R := fun i j => algebraMap (OE E) Ps.R (Φ₀ i j) + Xp (c (i, j))
  obtain ⟨ρP, h1, h2, h3⟩ := (T Ps).2 Φu 1 (by simp)
    (fun i j => by
      have e : Φu i j - algebraMap _ _ (Φ₀ i j) = Xp (c (i, j)) := by simp [Φu]
      rw [e]; exact X_max fd _) (by simp)
  have h3' : ρP τ = 1 := Units.ext h3
  obtain ⟨v, hv, -⟩ := U.2 Ps ρP h1
  have hv' : ∀ g ∈ loc k P, ∀ i j, v ((ρ g).val i j) = (ρP g).val i j := fun g hg i j => by
    rw [← hv g hg]; rfl
  have hI : ∀ a ∈ EntriesSubOneIdeal ρ τ, v a = 0 := fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (v : R.R →+* Ps.R))).2 ?_ ha
    rintro _ ⟨p, rfl⟩
    simp [RingHom.mem_ker, hv' τ ht, h3, Matrix.sub_apply, one_ent]
  have hle := Ia_le_maximalIdeal K fd U u hφ hτ hΦ hTG
  let Q := quotientCompleteLocal R (EntriesSubOneIdeal ρ τ) hle
  let mk : R.R →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) (EntriesSubOneIdeal ρ τ)
  let vb : Q.R →ₐ[OE E] Ps.R := Ideal.Quotient.liftₐ (EntriesSubOneIdeal ρ τ) v hI
  have hvb : ∀ r, vb (mk r) = v r := fun r => rfl
  obtain ⟨-, hb, hc, -⟩ := (T R).1 ρ U.1
  obtain ⟨w, hw⟩ := exists_mvPowerSeries_algHom_X_eq (Fin (n ^ 2)) Q
    (fun i => mk ((ρ φ).val (c.symm i).1 (c.symm i).2 - algebraMap _ _ (Φ₀ (c.symm i).1 (c.symm i).2)))
    fun i => map_max (R := R) (A := Q) mk (hb _ _)
  have e1 : vb.comp w = AlgHom.id _ _ := mvPowerSeries_algHom_ext_completeLocal fd Ps fun i => by
    have : (vb.comp w) (MvPowerSeries.X i) = vb (w (MvPowerSeries.X i)) := rfl
    rw [this, hw, hvb, map_sub, hv' φ hf, h2, AlgHom.commutes]
    simp [Φu]
    rfl
  have e2' : w.comp (vb.comp mk) = mk := by
    have L : IsLift E (loc k P) ρb (maximalIdeal Q.R) (push (mk : R.R →+* Q.R) ρ) :=
      lift_push U.1 mk fun r hr => map_max (R := R) (A := Q) mk hr
    have L' : IsLift E (loc k P) ρb (maximalIdeal Q.R) (push ((w.comp (vb.comp mk) : R.R →ₐ[OE E] Q.R) : R.R →+* Q.R) ρ) :=
      lift_push U.1 (w.comp (vb.comp mk)) fun r hr => map_max (R := R) (A := Q) (w.comp (vb.comp mk)) hr
    refine (U.2 Q _ L).unique (fun g hg => ?_) fun _ _ => rfl
    refine ((T Q).1 _ L').2.2.2 _ L (Units.ext ?_) (Units.ext ?_) g hg
    · ext i j
      show w (vb (mk ((ρ φ).val i j))) = mk ((ρ φ).val i j)
      have hwX : w (Xp (c (i, j))) = mk ((ρ φ).val i j - algebraMap _ _ (Φ₀ i j)) := by
        have := hw (c (i, j))
        simp only [Equiv.symm_apply_apply] at this
        exact this
      calc w (vb (mk ((ρ φ).val i j))) = w ((ρP φ).val i j) := by rw [hvb, hv' φ hf]
        _ = w (Φu i j) := by rw [h2]
        _ = w (algebraMap _ _ (Φ₀ i j)) + w (Xp (c (i, j))) := map_add w _ _
        _ = mk ((ρ φ).val i j) := by
          rw [hwX, map_sub, AlgHom.commutes, AlgHom.commutes]
          exact add_sub_cancel _ _
    · ext i j
      show w (vb (mk ((ρ τ).val i j))) = mk ((ρ τ).val i j)
      rw [hvb, hv' τ ht, h3]
      have h5 : mk ((ρ τ).val i j) = mk ((1 : Matrix (Fin n) (Fin n) R.R) i j) :=
        Ideal.Quotient.eq.2 (ent_mem (ρ := ρ) (τ := τ) i j)
      rw [h5]
      exact (one_ent w i j).trans (one_ent mk i j).symm
  have e2 : w.comp vb = AlgHom.id _ _ := Ideal.Quotient.algHom_ext _ (by
    ext r
    exact DFunLike.congr_fun e2' r)
  exact ⟨AlgEquiv.ofAlgHom vb w e1 e2⟩
end

theorem smooth_point_of_tame_galois (hTG : T.TameGal) : AutomorphyLifting.T.SmoothUnramifiedPoint := by
  intro l n _ E k P ρb R ρ K fd U u
  obtain ⟨τ, hτ⟩ := (hTG l n E k P K fd).1
  have o := over_of U.1
  have ex : ∀ φ, IsFrob k P φ → ∃ Φ₀ : Matrix (Fin n) (Fin n) (OE E), Φ₀.map (rs E) = (ρb φ).val :=
    fun φ hφ => by
      choose m hm using o.2.2 φ (LocalLiftingRing.frob_loc K.1 K.2.1 hφ)
      exact ⟨Matrix.of m, by ext i j; exact hm i j⟩
  have := K.2.1
  have := K.1
  have := nf k
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k P
  obtain ⟨Φ₀, hΦ₀⟩ := ex φ₀ hφ₀
  obtain ⟨e⟩ := iso K fd U u hφ₀ hτ hΦ₀ hTG
  obtain ⟨-, -, -, h1, -, h2, -⟩ := PolarisedDeformation.th3.ps_facts fd PolarisedDeformation.C.copIrr e
  have ht := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hτ.1
  refine ⟨EntriesSubOneIdeal ρ τ, h1.le, h2, fun y σ hy hσ => ?_⟩
  have hv : ∀ g ∈ loc k P, ∀ i j, y ((ρ g).val i j) = (gen σ g).val i j := fun g hg i j => by
    rw [← hy g hg]; rfl
  have hyI : y ∈ PolarisedDeformation.V R (EntriesSubOneIdeal ρ τ) := Ideal.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    have h3 : gen σ τ = 1 := by simp [gen, hσ τ hτ.1]
    simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, hv τ ht, h3]
    by_cases hij : p.1 = p.2 <;> simp [hij, Matrix.one_apply])
  refine ⟨hyI, fun φ hφ hr 𝔭 hp hy𝔭 => ?_⟩
  have hf := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  obtain ⟨Φ₁, hΦ₁⟩ := ex φ hφ
  have T := (hTG l n E k P K fd).2 φ τ hφ hτ ρb Φ₁ o u hΦ₁
  refine core (K := Ql l) ((T R).1 ρ U.1).1 (y : R.R →+* Ql l) (Z := (gen σ φ⁻¹).val) ?_ hr rfl hyI hp hy𝔭
  have e1 : (ρ φ⁻¹).val * (ρ φ).val = 1 := congrArg Units.val (hom_inv U.1.1 hf)
  have e2 : (gen σ φ⁻¹).val = (ρ φ⁻¹).val.map (y : R.R →+* Ql l) := by
    ext i j; exact (hv _ (inv_mem hf) i j).symm
  rw [e2, ← Matrix.map_mul, e1]
  simp
end AutomorphyLifting.TameSmoothPoint
end
section

theorem AutomorphyLifting.T.suppV_of_copIrr (hI : PolarisedDeformation.C.CopIrr) : AutomorphyLifting.T.SuppV := AutomorphyLifting.TameSmoothPoint.suppV0 hI
theorem AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois (hTG : TameTaylorWilesSystems.T.TameGal) : AutomorphyLifting.T.SmoothUnramifiedPoint := AutomorphyLifting.TameSmoothPoint.smooth_point_of_tame_galois hTG

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace AutomorphyLifting.T
theorem adT : AdequateTensorInduced := by
  intro m c l _ H₀ N r u hm hc hr hu hf _ had hN h1 hI ⟨Uc, fU, oU, hUc⟩
  have as : TameTaylorWilesSystems.IsAdequateSpanning (PolarisedDeformation.tn r u '' H₀) := AdequateSpanPrimeToEll.main hm hc H₀ N r u hr hu hf had hN h1 hI Uc fU oU hUc
  obtain ⟨-, -, -, adequate₂, -⟩ := id as
  exact ⟨adequate₂, TameTaylorWilesSystems.Ad.irr_of_as (r := PolarisedDeformation.tn r u) as⟩
end AutomorphyLifting.T
end
