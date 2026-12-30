import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.TracesInFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D.p

theorem pw {k : Type} [Monoid k] {x : k} {p a f : ℕ} (h : x ^ p ^ a = x) (d : a ∣ f) : x ^ p ^ f = x := by
  obtain ⟨c, rfl⟩ := d
  induction c with
  | zero => simp
  | succ c ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]

theorem exists_rational_over_finite_field {p : ℕ} [Fact p.Prime] {H : Subgroup G} {ρ : Rep 2 (kl p)} (h : IsOpenKernelHom H ρ) :
    ∃ a, 0 < a ∧ ∀ f, a ∣ f → ∀ g ∈ H, HasFrobeniusFixedEntries (p ^ f) (ρ g) := by
  obtain ⟨hm, N, fN, k⟩ := h
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  have := Fintype.ofFinite (G ⧸ Gal N)
  have ex : ∀ q : G ⧸ Gal N, ∃ s, ∀ g ∈ H, (g : G ⧸ Gal N) = q → ρ g = s := fun q => by
    by_cases e : ∃ g ∈ H, (g : G ⧸ Gal N) = q
    · obtain ⟨g, hg, rfl⟩ := e
      refine ⟨ρ g, fun g' hg' e => ?_⟩
      have m := mul_mem (inv_mem hg') hg
      have := hm g' hg' _ m
      rw [mul_inv_cancel_left, k _ ⟨m, QuotientGroup.eq.1 e⟩, mul_one] at this
      exact this.symm
    · exact ⟨1, fun g hg c => (e ⟨g, hg, c⟩).elim⟩
  choose s hs using ex
  choose a a0 ha using DworkFamily.Q.ResidualTraceField.pow_unit (p := p)
  refine ⟨∏ x : (G ⧸ Gal N) × Fin 2 × Fin 2, a ((s x.1).val x.2.1 x.2.2), Finset.prod_pos fun _ _ => a0 _,
    fun f d g hg i j => ?_⟩
  rw [hs _ g hg rfl]
  exact pw (ha _) ((Finset.dvd_prod_of_mem (fun x : (G ⧸ Gal N) × Fin 2 × Fin 2 => a ((s x.1).val x.2.1 x.2.2))
    (Finset.mem_univ ((g : G ⧸ Gal N), i, j))).trans d)

theorem gal_adj {S : Set Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ S) ↔ ∀ y ∈ S, g y = y :=
  ((IntermediateField.mem_fixingSubgroup_iff _ _).trans (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := S) g))

variable {N : ℕ}
theorem gal_K0 {g : G} : g ∈ Gal (K0 N 2 (N - 1)) ↔ ∀ z : Qb, z ^ N = 1 → g (z + z ^ (N - 1)) = z + z ^ (N - 1) := by
  rw [K0, gal_adj]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]
  exact ⟨fun h z hz => h _ ⟨z, hz, rfl⟩, by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩

theorem K0_le : K0 N 2 (N - 1) ≤ cyc N := PotentialModularityFields₂.le_of_gal fun g hg => gal_K0.2 fun z hz => by
  rw [map_add, map_pow, mem_Gal_cyc.1 hg z hz]

theorem normal_K0 : IsGaloisOverRat₂ (K0 N 2 (N - 1)) := fun g h hh => gal_K0.2 fun z hz => by
  have := gal_K0.1 hh (g⁻¹ z) (by rw [← map_pow, hz, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, map_add, map_pow, this]
  simp

theorem cc_root (h0 : 0 < N) {c : G} (hc : IsComplexConjugation₄ c) {z : Qb} (hz : z ^ N = 1) : c z = z ^ (N - 1) := by
  obtain ⟨φ, hφ⟩ := hc
  have n : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) h0.ne'
  have e : z ^ (N - 1) = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel h0, hz])
  apply φ.injective
  rw [hφ, e, map_inv₀, Complex.inv_eq_conj n]; rfl

theorem cc_K0 (h0 : 0 < N) {c : G} (hc : IsComplexConjugation₄ c) : c ∈ Gal (K0 N 2 (N - 1)) := gal_K0.2 fun z hz => by
  have a := cc_root h0 hc hz
  have b : c (c z) = z := by rw [← AlgEquiv.mul_apply, SmoothingRotationAverages.cc_sq hc]; rfl
  rw [← a, map_add, b, add_comm]

theorem cc_out (h0 : 3 ≤ N) {c : G} (hc : IsComplexConjugation₄ c) : c ∉ Gal (cyc N) := fun h => by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have a := (cc_root (by omega) hc hζ.pow_eq_one).symm.trans (mem_Gal_cyc.1 h ζ hζ.pow_eq_one)
  have := hζ.pow_inj (i := N - 1) (j := 1) (by omega) (by omega) (by rw [a, pow_one])
  omega

theorem cyc_ab (h0 : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have k : ∀ g : G, ∃ i, ∀ z : Qb, z ^ N = 1 → g z = z ^ i := fun g => by
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨i, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨i, hi⟩ := k a
  obtain ⟨j, hj⟩ := k b
  refine mem_Gal_cyc.2 fun z hz => ?_
  have y : (a⁻¹ (b⁻¹ z)) ^ N = 1 := by rw [← map_pow, ← map_pow, hz, map_one, map_one]
  have e : a (b (a⁻¹ (b⁻¹ z))) = b (a (a⁻¹ (b⁻¹ z))) := by
    rw [hj _ y, hi _ y, map_pow, map_pow, hj _ y, hi _ y, ← pow_mul, ← pow_mul, mul_comm]
  simp only [AlgEquiv.mul_apply]
  rw [e]; simp

theorem tr_F1 (h0 : 0 < N) {F : Fld} (tF : TR F) : TR (F ⊔ K0 N 2 (N - 1)) := by
  have := fd_cyc h0
  exact PolarisedDeformation.hf.tr_of (fd_sup tF.1 (PolarisedDeformation.hf.fd_le K0_le)) fun c hc => mem_Gal_sup.2 ⟨PolarisedDeformation.hf.tr_conj tF hc, cc_K0 h0 hc⟩

theorem weightZeroOneTwistedFibre_zero_comm {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : RankTwoDworkFamily N l j J) (h0 : 3 ≤ N) {k : Fld} (tk : TR k)
    (hk : K0 N 2 (N - 1) ≤ k) : ∀ a ∈ Gal (k ⊔ cyc N), ∀ b ∈ Gal (k ⊔ cyc N), WeightZeroOneTwistedFibre F 0 a * WeightZeroOneTwistedFibre F 0 b = WeightZeroOneTwistedFibre F 0 b * WeightZeroOneTwistedFibre F 0 a := by
  have : Fact (1 < N) := ⟨by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨θ, b, e, -, -, -, -, h⟩ := F.fer k 1 tk.1 hk (one_mem _) one_ne_zero
  obtain ⟨W, hW, X, hX⟩ := h ![1, c] fun i => by
    fin_cases i
    · exact ⟨one_mem _, fun z _ => by simp [ZMod.val_one]⟩
    · refine ⟨PolarisedDeformation.hf.tr_conj tk hc, fun z hz => ?_⟩
      have : (((N - 1 : ℕ) : ZMod N) ^ 1).val = N - 1 := by rw [pow_one, ZMod.val_cast_of_lt (by omega)]
      exact (cc_root (by omega) hc hz).trans (congrArg (z ^ ·) this.symm)
  have o := cc_out h0 hc
  have d : ∀ g ∈ Gal (k ⊔ cyc N), (W g).val 0 1 = 0 ∧ (W g).val 1 0 = 0 := fun g hg => by
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    rw [hW g g1, hW g g1, if_neg, if_neg]
    · exact ⟨rfl, rfl⟩
    · intro m
      have := mul_mem (mem_Gal_sup.1 m).2 (inv_mem g2)
      exact o (by simpa using inv_mem this)
    · intro m
      have := mul_mem (inv_mem g2) (mem_Gal_sup.1 m).2
      exact o (by simpa using this)
  intro a ha b hb
  have w : W a * W b = W b * W a := Units.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d a ha, d b hb, mul_comm])
  have r : F.R 1 0 a * F.R 1 0 b = F.R 1 0 b * F.R 1 0 a := by
    rw [hX a (mem_Gal_sup.1 ha).1, hX b (mem_Gal_sup.1 hb).1]
    calc _ = X * (W a * W b) * X⁻¹ := by group
      _ = _ := by rw [w]; group
  have v : ∀ g, (WeightZeroOneTwistedFibre F 0 g).val = ((eu l g ^ ((N - 3) / 2) : (Ol l)ˣ) : Ol l) • (F.R 1 0 g).val := fun g => by
    simp only [WeightZeroOneTwistedFibre, TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul]
    rw [Matrix.smul_eq_diagonal_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, v, v, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    ← Units.val_mul, r, Units.val_mul, smul_comm]

theorem sol2 {A : Type} [Group A] (H M : Subgroup A) [H.Normal] (h1 : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ M)
    (h2 : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ H) : Group.IsSolvable (A ⧸ H) := by
  have e : derivedSeries A 1 ≤ M := Subgroup.commutator_le.2 fun a _ b _ => h1 a b
  have e2 : derivedSeries A 2 ≤ H := Subgroup.commutator_le.2 fun a ha b hb => h2 a (e ha) b (e hb)
  refine ⟨2, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective H), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact e2

theorem exSol {A : Type} [Group A] {F M : Fld} {r : G → A} (fM : FiniteDimensional ℚ M) (gM : GalOver F M)
    (ab : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a * b * a⁻¹ * b⁻¹ ∈ Gal M) (fz : IsOpenKernelHom (Gal M) r)
    (cm : ∀ a ∈ Gal M, ∀ b ∈ Gal M, r a * r b = r b * r a) :
    ∃ T, SolStep F T ∧ M ≤ T ∧ ∀ g ∈ Gal T, r g = 1 := by
  obtain ⟨hm, Z, fZ, k⟩ := fz
  let H : Subgroup G :=
    { carrier := {g | ∀ x ∈ Gal F, x * g * x⁻¹ ∈ Gal M ∧ r (x * g * x⁻¹) = 1}
      one_mem' := fun x _ => by simpa [one_mem] using SmoothingRotationAverages.hom_one hm
      mul_mem' := fun {a b} ha hb x hx => by
        have e : x * (a * b) * x⁻¹ = x * a * x⁻¹ * (x * b * x⁻¹) := by group
        rw [e, hm _ (ha x hx).1 _ (hb x hx).1, (ha x hx).2, (hb x hx).2]
        exact ⟨mul_mem (ha x hx).1 (hb x hx).1, mul_one _⟩
      inv_mem' := fun {a} ha x hx => by
        have e : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
        rw [e, SmoothingRotationAverages.hom_inv hm (ha x hx).1, (ha x hx).2]
        exact ⟨inv_mem (ha x hx).1, inv_one⟩ }
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup fM fZ)
  obtain ⟨T, fT, e⟩ := fld_of_sub H fV fun g hg x _ =>
    ⟨Gal_anti (le_sup_left.trans le) (nV x g hg), k _ (mem_Gal_sup.1 (Gal_anti le (nV x g hg)))⟩
  have s : ∀ g ∈ Gal T, g ∈ Gal M ∧ r g = 1 := fun g hg => by
    rw [e] at hg; simpa using hg 1 (one_mem _)
  have MT : M ≤ T := PotentialModularityFields₂.le_of_gal fun g hg => (s g hg).1
  have nm : ((Gal T).subgroupOf (Gal F)).Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf, e] at ha ⊢
    intro x hx
    simpa [mul_assoc] using ha (x * g) (mul_mem hx g.2)⟩
  refine ⟨T, ⟨gM.1.trans MT, fT, nm, sol2 _ ((Gal M).subgroupOf (Gal F)) (fun a b => ab a a.2 b b.2)
    fun a ha b hb => ?_⟩, MT, fun g hg => (s g hg).2⟩
  rw [Subgroup.mem_subgroupOf, e]
  intro x hx
  have a1 := gM.2 x hx a ha
  have b1 := gM.2 x hx b hb
  have q : x * ((a * b * a⁻¹ * b⁻¹ : Gal F) : G) * x⁻¹ =
      x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ * (x * b * x⁻¹)⁻¹ := by push_cast; group
  have m := mul_mem a1 b1
  rw [q, hm _ (mul_mem m (inv_mem a1)) _ (inv_mem b1), hm _ m _ (inv_mem a1), hm _ a1 _ b1, cm _ a1 _ b1,
    SmoothingRotationAverages.hom_inv hm a1, SmoothingRotationAverages.hom_inv hm b1]
  exact ⟨mul_mem (mul_mem m (inv_mem a1)) (inv_mem b1), by group⟩
end TotallyRealModularity.D.p
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.SolubleFieldChebotarev (max_smul cc_conj dec_smul inertia_smul_le_of_galois)
namespace TotallyRealModularity.D.p
variable {A : Type} [Group A]

theorem dvd_of {P : Ideal Zb} (hP : P.IsMaximal) {p n : ℕ} (hp : p.Prime) (a : (p : Zb) ∈ P) (b : (n : Zb) ∈ P) : p ∣ n := by
  exact_mod_cast (int_mem hp hP a n).1 (by simpa using b)

theorem natCast_notMem_of_off_range {P : Ideal Zb} (hP : P.IsMaximal) {n : ℕ} (h0 : 0 < n) (o : Off (Finset.range (n + 1)) P) : (n : Zb) ∉ P :=
  fun b => by
    obtain ⟨p, hp, a⟩ := exists_prime_under P
    exact o p (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd h0 (dvd_of hP hp a b)))) hp a

theorem exL (hc : ChebotarevDegreeOne₂) {Y : Fld} (fY : FiniteDimensional ℚ Y) (nY : IsGaloisOverRat₂ Y) {N : ℕ} (h0 : 0 < N) (hN : cyc N ≤ Y) (n : ℕ) :
    ∃ l : ℕ, l.Prime ∧ n < l ∧ SplC l Y ∧ l ≡ 1 [MOD N] := by
  obtain ⟨P, m, o, d, -⟩ := hc Y Y le_rfl fY 1 (one_mem _) (Finset.range (n + 1) ∪ Finset.range (N + 1))
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o
  obtain ⟨l, hl, a⟩ := exists_prime_under P
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have q := PolarisedDeformation.mk2.qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) m (natCast_notMem_of_off_range m h0 o2) fun g hg => Gal_anti hN (d hg.1)
  rw [PolarisedDeformation.mk2.qq_eq_of_dec_le_gal m hl a (fun g _ => Gal_bot g)] at q
  refine ⟨l, hl, ?_, dec_all nY hl m a d, q⟩
  by_contra c
  exact o1 l (Finset.mem_range.2 (by omega)) hl a

def ActsAsOneOrComplexConj (T : Fld) (r : G → A) (g : G) : Prop := ∃ c, (c = 1 ∨ IsComplexConjugation₄ c) ∧ c⁻¹ * g ∈ Gal T ∧ r g = r c
structure IsAuxiliaryPlaceForSolubleField (F E T Y : Fld) (B : Finset ℕ) (r : G → A) (P : Ideal Zb) : Prop where
  max : P.IsMaximal
  off : Off B P
  dec : Dec P ≤ Gal E
  ine : Ine P ≤ Gal Y
  fr : ∃ φ, IsFrob F P φ ∧ ActsAsOneOrComplexConj T r φ

variable {F E T Y : Fld} {B : Finset ℕ} {r : G → A} {P : Ideal Zb}
theorem IsAuxiliaryPlaceForSolubleField.smul (tF : TR F) (hr : IsHom (Gal F) r)
    (gE : GalOver F E) (gT : GalOver F T) (gY : GalOver F Y) (h : IsAuxiliaryPlaceForSolubleField F E T Y B r P) {x : G} (hx : x ∈ Gal F) :
    IsAuxiliaryPlaceForSolubleField F E T Y B r (x • P) := by
  obtain ⟨φ, f, c, hc, a, b⟩ := h.fr
  have cF : c ∈ Gal F := hc.elim (fun e => e ▸ one_mem _) (PolarisedDeformation.hf.tr_conj tF)
  refine ⟨max_smul h.max x, (off_smul x).2 h.off, dec_smul gE hx h.dec, inertia_smul_le_of_galois gY hx h.ine, _,
    EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hx f, x * c * x⁻¹, hc.imp (fun e => by simp [e]) (cc_conj · x), ?_, ?_⟩
  · simpa [mul_assoc] using gT.2 x hx _ a
  · rw [hr _ (mul_mem hx f.1) _ (inv_mem hx), hr _ hx _ f.1, hr _ (mul_mem hx cF) _ (inv_mem hx), hr _ hx _ cF, b]

theorem exT (hc : ChebotarevDegreeOne₂) (B : Finset ℕ) (hr : IsHom (Gal F) r) (hE : F ≤ E)
    (hY : E ≤ Y) (hT : T ≤ Y) (fY : FiniteDimensional ℚ Y) (kY : ∀ g ∈ Gal Y, r g = 1) :
    ∃ S : Finset (Ideal Zb), (∀ P ∈ S, IsAuxiliaryPlaceForSolubleField F E T Y B r P) ∧
      ∀ g ∈ Gal E, ActsAsOneOrComplexConj T r g → ∃ P ∈ S, ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
  have : Finite (G ⧸ Gal Y) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Y)
  have := PolarisedDeformation.hf.fd_le hY
  have := PolarisedDeformation.hf.fd_le hE
  have : NumberField E := { to_finiteDimensional := inferInstance }
  have ex : ∀ g ∈ Gal E, ActsAsOneOrComplexConj T r g → ∃ P, IsAuxiliaryPlaceForSolubleField F E T Y B r P ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
    rintro g hg ⟨c, h1, h2, h3⟩
    obtain ⟨P, m, o, d, i, φ, f, e⟩ := hc E Y hY fY g hg B
    have q := EllipticTateModule.TeichmullerQuadraticTwisting.qe (P := P) hE (inf_le_left.trans d)
    have f' : IsFrob F P φ := ⟨Gal_anti hE f.1, fun x => by
      have := f.2 x
      rwa [show Nat.card (𝓞 E ⧸ P.under (𝓞 E)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from q] at this⟩
    refine ⟨P, ⟨m, o, d, i, φ, f', c, h1, ?_, ?_⟩, φ, frob_Dec f, e⟩
    · simpa [mul_assoc] using mul_mem h2 (inv_mem (Gal_anti hT e))
    · have := hr φ f'.1 _ (Gal_anti (hE.trans hY) e)
      rw [mul_inv_cancel_left, kY _ e, mul_one] at this
      rw [← this, h3]
  let I := {q : G ⧸ Gal Y // ∃ g ∈ Gal E, ActsAsOneOrComplexConj T r g ∧ (g : G ⧸ Gal Y) = q}
  have ex' : ∀ q : I, ∃ P, IsAuxiliaryPlaceForSolubleField F E T Y B r P ∧ ∃ φ ∈ Dec P, (φ : G ⧸ Gal Y) = q.1 := fun ⟨_, g, a, b, e⟩ => by
    obtain ⟨P, h, φ, d, m⟩ := ex g a b
    exact ⟨P, h, φ, d, (QuotientGroup.eq.2 m).trans e⟩
  choose f hf hf' using ex'
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.image f, fun P hP => ?_, fun g a b => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hP
    exact hf q
  · obtain ⟨φ, d, e⟩ := hf' ⟨g, g, a, b, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), φ, d, QuotientGroup.eq.1 e⟩

theorem exS (hc : ChebotarevDegreeOne₂) (B : Finset ℕ) (hr : IsHom (Gal F) r) (hE : F ≤ E)
    (hY : E ≤ Y) (hT : T ≤ Y) (fY : FiniteDimensional ℚ Y) (kY : ∀ g ∈ Gal Y, r g = 1) :
    ∃ B₁ : Finset ℕ, ∀ g ∈ Gal E, ActsAsOneOrComplexConj T r g → ∃ P, (IsAuxiliaryPlaceForSolubleField F E T Y B r P ∧ ¬ Off B₁ P) ∧ ∃ φ ∈ Dec P, φ⁻¹ * g ∈ Gal Y := by
  obtain ⟨S, a, b⟩ := exT hc B hr hE hY hT fY kY
  have ex : ∀ P : S, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P.1 := fun P => by
    have := (a P.1 P.2).max
    exact exists_prime_under P.1
  choose p hp hP using ex
  refine ⟨Finset.univ.image p, fun g hg k => ?_⟩
  obtain ⟨P, m, e⟩ := b g hg k
  exact ⟨P, ⟨a P m, fun o => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨P, m⟩)) (hp _) (hP ⟨P, m⟩)⟩, e⟩

theorem pow_two_cases {x : A} (h : x * x = 1) (j : ℕ) : x ^ j = if Even j then 1 else x := by
  induction j with
  | zero => simp
  | succ j ih => by_cases e : Even j <;> simp [pow_succ, ih, e, Nat.even_add_one, h]

theorem IsAuxiliaryPlaceForSolubleField.loc {A' : Type} [Group A'] {r' : G → A'} (h : IsAuxiliaryPlaceForSolubleField F E T Y B r P) (tE : TR E) (hE : F ≤ E) (hT : E ≤ T)
    (hY : T ≤ Y) (fY : FiniteDimensional ℚ Y) (hr : IsHom (Gal F) r) (hr' : IsHom (Gal E) r')
    (kY : ∀ g ∈ Gal Y, r g = 1) (kT : ∀ g ∈ Gal T, r' g = 1) :
    ∃ c, (c = 1 ∨ IsComplexConjugation₄ c) ∧ ∀ σ ∈ AutomorphyLiftingStatement.loc E P, (r σ = 1 ∧ r' σ = 1) ∨ (r σ = r c ∧ r' σ = r' c) := by
  obtain ⟨φ, f, c, hc, a, b⟩ := h.fr
  have := tE.1
  have := PolarisedDeformation.hf.fd_le hE
  have := nf F
  have := h.max
  have cE : c ∈ Gal E := hc.elim (fun e => e ▸ one_mem _) (PolarisedDeformation.hf.tr_conj tE)
  have c2 : c * c = 1 := hc.elim (fun e => by simp [e]) SmoothingRotationAverages.cc_sq
  have φE := h.dec (frob_Dec f)
  have b' : r' φ = r' c := by
    have := hr' c cE _ (Gal_anti hT a)
    rwa [mul_inv_cancel_left, kT _ a, mul_one] at this
  refine ⟨c, hc, fun σ hσ => ?_⟩
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc Y (hE.trans (hT.trans hY)) f (Gal_anti hE hσ.2) hσ.1
  have m := mul_mem (h.ine hi.1) hn
  have mE := Gal_anti (hT.trans hY) m
  rw [mul_assoc, hr _ (pow_mem f.1 j) _ (Gal_anti hE mE), hr' _ (pow_mem φE j) _ mE, kY _ m, kT _ (Gal_anti hY m),
    mul_one, mul_one, EllipticTateModule.InertPlaceTraceZero.hom_pow hr f.1, EllipticTateModule.InertPlaceTraceZero.hom_pow hr' φE, b, b',
    pow_two_cases (by rw [← hr c (Gal_anti hE cE) c (Gal_anti hE cE), c2, SmoothingRotationAverages.hom_one hr]),
    pow_two_cases (by rw [← hr' c cE c cE, c2, SmoothingRotationAverages.hom_one hr'])]
  by_cases e : Even j <;> simp [e]

theorem ord_one {N l : ℕ} (h : 3 ≤ N) (e : l ≡ 1 [MOD N]) : Ord N l 1 := by
  have a : (l : ZMod N) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 e
  have : Fact (2 < N) := ⟨h⟩
  exact ⟨by simp [a], one_pos, fun i => by rw [a, one_pow]; exact ZMod.neg_one_ne_one.symm⟩

theorem hom_red {l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep 2 (Ol l)} (h : IsRep H R) : IsOpenKernelHom H (red R) := by
  obtain ⟨Z, fZ, k⟩ := GaloisComparison.loc_ker h
  exact ⟨fun a ha b hb => by simp only [red, h.1 a ha b hb, map_mul], Z, fZ, fun g hg => k g hg.1 hg.2⟩

theorem fz_mono {H H' : Subgroup G} (h : IsOpenKernelHom H r) (le : H' ≤ H) : IsOpenKernelHom H' r :=
  ⟨h.1.mono le, let ⟨Z, fZ, k⟩ := h.2; ⟨Z, fZ, fun g hg => k g ⟨le hg.1, hg.2⟩⟩⟩
end TotallyRealModularity.D.p
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData ek)
open TotallyRealModularity.D.p
namespace TotallyRealModularity.D
theorem topOf : PotentialAutomorphyReduction := by
  intro fam che mon dv cur wt seed swp ⟨C, lft⟩ kp sk ch p _ F X ιp ρb k₀ Y hp tF fX gX rs dt
  have pp : p.Prime := Fact.out
  have p2 : p ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨a₀, a0, ha⟩ := exists_rational_over_finite_field rs.fz
  obtain ⟨N, f, pr, pN, af, ord⟩ := che p a₀ pp p2 a0
  have N7 := pr.2
  have N0 : 0 < N := by omega
  obtain ⟨c₀, φ₀, hφ₀⟩ : ∃ c, IsComplexConjugation₄ c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hc₀ : IsComplexConjugation₄ c₀ := ⟨φ₀, hφ₀⟩
  obtain ⟨Jp, hJp⟩ := fam p (DworkFamily.jOf ιp φ₀)
  obtain ⟨Fp⟩ := hJp N 2 (N - 1) pr.1 pN
  obtain ⟨Yp, mp⟩ := mon N p f _ Jp Fp pr pN hp ord
  obtain ⟨E, hE⟩ : ∃ E, E = F ⊔ K0 N 2 (N - 1) := ⟨_, rfl⟩
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have tE : TR E := hE ▸ tr_F1 N0 tF
  have gE : GalOver F E := hE ▸ Pg.go_sup gFF fun g _ => normal_K0 g
  have KE : K0 N 2 (N - 1) ≤ E := hE ▸ le_sup_right
  have z1 : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow N0.ne']; exact zero_ne_one
  have z0 := hom_red (dv N p _ _ Jp Fp Yp E 0 pr p2 mp tE KE (zero_mem _) z1 pN).1
  obtain ⟨T, sT, MT, kT⟩ := exSol (F := F) (M := E ⊔ cyc N) (r := red (WeightZeroOneTwistedFibre Fp 0)) (fd_sup tE.1 (fd_cyc N0))
    (Pg.go_sup gE fun g _ => PolarisedDeformation.hf.normal_cyclotomicField N g)
    (fun a ha b hb => by
      have := cyc_ab N0 a b
      exact mem_Gal_sup.2 ⟨hE ▸ mem_Gal_sup.2 ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
        Gal_anti K0_le this⟩, this⟩)
    (fz_mono z0 (Gal_anti le_sup_left)) fun a ha b hb => by
      simp only [red, ← map_mul, weightZeroOneTwistedFibre_zero_comm Fp (by omega) tE KE a ha b hb]
  have ET : E ≤ T := le_sup_left.trans MT
  have CT : cyc N ≤ T := le_sup_right.trans MT
  have gT := WeilDeligneTheory.SolStep.galOver sT
  obtain ⟨hr, Nr, fNr, kr⟩ := id rs.fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup fX (fd_sup sT.2.1 fNr))
  have XV : X ≤ V := le_sup_left.trans le
  have TV : T ≤ V := (le_sup_left.trans le_sup_right).trans le
  have EV := ET.trans TV
  have kV : ∀ g ∈ Gal V, ρb g = 1 := fun g hg =>
    kr g ⟨Gal_anti (gE.1.trans EV) hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨l, lp, hl, sl, l1⟩ := exL ch fV nV N0 (CT.trans TV) ((p ^ f) ^ 2 + (4 * N + 7) + C + 24)
  have := Fact.mk lp
  have lN : ¬ l ∣ N := fun d => by have := Nat.le_of_dvd N0 d; omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨Jl, hJl⟩ := fam l (DworkFamily.jOf ιl φ₀)
  obtain ⟨Fl⟩ := hJl N 2 (N - 1) pr.1 lN
  obtain ⟨Yl, ml⟩ := mon N l 1 _ Jl Fl pr lN (by omega) (ord_one (by omega) l1)
  rw [pow_one] at ml
  obtain ⟨B₁, cS⟩ := exS ch (insert l (Finset.range (N + 1))) hr gE.1 EV TV fV kV
  obtain ⟨S, hS⟩ : ∃ S : Set (Ideal Zb), ∀ P, P ∈ S ↔
    IsAuxiliaryPlaceForSolubleField F E T V (insert l (Finset.range (N + 1))) ρb P ∧ ¬ Off B₁ P := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  simp only [← hS] at cS
  have sS : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S := fun P h g hg => (hS _).2
    ⟨((hS P).1 h).1.smul tF hr gE gT (nV.over (gE.1.trans EV)) hg, by rw [EllipticTateModule.TeichmullerQuadraticTwisting.off_smul]; exact ((hS P).1 h).2⟩
  let D : Ideal Zb → Prop := fun P => P ∈ S ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)
  have sD : ∀ P, D P → ∀ g ∈ Gal F, D (g • P) := fun P h g hg => h.imp (sS P · g hg)
    fun h => ⟨SolubleFieldChebotarev.max_smul h.1 g, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h.2⟩
  have dD : ∀ P, D P → Dec P ≤ Gal E := fun P h => h.elim (fun h => ((hS P).1 h).1.dec)
    fun h => (sl P h.1 h.2).trans (Gal_anti EV)
  obtain ⟨S₁, a1, -, b1⟩ := AutomorphyLiftingStatement.reps tE.1 D (insert l B₁) fun P h => h.elim
    (fun h => ⟨((hS P).1 h).1.max, fun o => ((hS P).1 h).2 (ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o).2⟩)
    fun h => ⟨h.1, fun o => (ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o).1 h.2⟩
  obtain ⟨F', a, gF', tF', aF, aN, ip, il, hP'⟩ := cur N p (p ^ f) l _ _ Jp Jl Fp Fl Yp Yl E ρb 1 S₁ pr p2 pN lN
    ⟨f, ord.2.1, rfl⟩ (by omega) mp ml tE KE (fz_mono rs.fz (Gal_anti gE.1))
    (fun g hg => ⟨by simpa using ha f af g (Gal_anti gE.1 hg), dt g (Gal_anti gE.1 hg)⟩)
    fun P h => (a1 P h).elim
      (fun h => ⟨((hS P).1 h).1.max, ((hS P).1 h).1.loc tE gE.1 ET TV fV hr z0.1 kV kT⟩)
      fun h => ⟨h.1, 1, .inl rfl, fun σ hσ => .inl ⟨kV σ (sl P h.1 h.2 hσ.1), kT σ (Gal_anti TV (sl P h.1 h.2 hσ.1))⟩⟩
  have hD : ∀ P, D P → Dec P ≤ Gal F' ∧ ∀ O, IsValuationRingOf O P → O.valuation a < 1 := fun P h => by
    obtain ⟨P', m, g, hg, rfl⟩ := b1 P h
    exact ⟨fun y hy => (hP' P' m g hg).1 ⟨hy, dD _ h hy⟩, (hP' P' m g hg).2⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) (gE.1.trans gF'.1) tF'
  have dK : ∀ P, D P → Dec P ≤ Gal K' := fun P h => dK' P fun x hx => (hD _ (sD P h x hx)).1
  have spl : SplC l K' := fun P m h => dK P (.inr ⟨m, h⟩)
  have nK' : NumberField K' := { to_finiteDimensional := tK'.1 }
  have KK : K0 N 2 (N - 1) ≤ K' := KE.trans (gF'.1.trans lK')
  obtain ⟨r0, -, d0, -⟩ := dv N l l _ Jl Fl Yl K' 0 pr l2 ml tK' KK (zero_mem _) z1 lN
  obtain ⟨ra, ua, da, na⟩ := dv N l l _ Jl Fl Yl K' a pr l2 ml tK' KK (lK' aF) aN lN
  obtain ⟨s1, s2⟩ := seed N l _ Jl Fl ιl pr l1 (by omega)
  obtain ⟨π₀, w₀, sp₀, fr₀⟩ := s1 K' tK' KK spl d0
  have il' := il.mono (Gal_anti lK')
  have cE : ∀ {c}, IsComplexConjugation₄ c → c ∈ Gal E := fun hc => PolarisedDeformation.hf.tr_conj tE hc
  have lk : ∀ {c}, IsComplexConjugation₄ c → ActsAsOneOrComplexConj T ρb c := fun {c} hc => ⟨c, .inr hc, by simp, rfl⟩
  obtain ⟨K, E₀, nK, π, gK, lK, tK, iq, dL, w, at'⟩ := lft l F K' ιl π₀ (WeightZeroOneTwistedFibre Fl 0) (WeightZeroOneTwistedFibre Fl a) S B₁ (by omega) gK' tK'
    (Pg.unramIn_of_SplC spl) w₀
    (fun P m h => ⟨sp₀ P m fun b => lN (dvd_of m lp h b), wt N l _ Jl Fl K' P a pr l1 (by omega) tK'.1 KK m h
      (spl P m h) (lK' aF) (hD P (.inr ⟨m, h⟩)).2 (il'.mono inf_le_right)⟩) r0 ra fr₀ ua da il'
    (fun P h => by
      obtain ⟨x, o⟩ := (hS P).1 h
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp x.off
      have o3 := natCast_notMem_of_off_range x.max N0 o2
      exact ⟨x.max, o1, o, dK P (.inl h), sp₀ P x.max o3, na P x.max o1 o3 (hD P (.inl h)).2, sS P h⟩)
    fun L fL le uL dL => s2 L fL (KK.trans le) uL (by
      obtain ⟨P, h, φ, d, m⟩ := cS c₀ (cE hc₀) (lk hc₀)
      exact ⟨φ, dL P h d, fun e => cc_out (N := N) (by omega) hc₀
        (by simpa using mul_mem e (Gal_anti (CT.trans TV) m))⟩)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := Pg.go_sup gK fun g _ h hh => Pg.conj_mem_galois_imaginaryQuadratic iq g hh
  have cl : ∀ g ∈ Gal E, ActsAsOneOrComplexConj T ρb g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal V := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dL P hP d, m⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨-, k2, k3, k4⟩ := kp p F ρb k₀ Y (by omega) fF rs.fz rs.lg
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := k3 _ gL (by
    obtain ⟨φ, h, m⟩ := cl c₀ (cE hc₀) (lk hc₀)
    have := hr φ (Gal_anti gL.1 h) _ (Gal_anti (gE.1.trans EV) m)
    rw [mul_inv_cancel_left, kV _ m, mul_one] at this
    exact ⟨φ, h, fun z => this ▸ PrimeFieldRepresentation.not_scalar p2 hr hc₀ cF (dt c₀ cF) z⟩)
  have irr : Irr (Gal (K ⊔ E₀ ⊔ cyc N)) ρb := Pg.irr_mono
    (kp p _ ρb k₀ Y (by omega) (fd_sup fL sT.2.1) (fz_mono rs.fz (Gal_anti (gL.1.trans le_sup_left)))
      (k4 _ _ gL gT lgL (k2 T sT))).1.1 (Gal_anti (sup_le_sup_left CT _))
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk p F T (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => (cl g (Gal_anti ET hg) ⟨1, .inl rfl, by simpa using hg, by rw [e, SmoothingRotationAverages.hom_one hr]⟩).imp
      fun _ h => ⟨h.1, Gal_anti XV h.2⟩)
    fun c hc => (cl c (cE hc) (lk hc)).imp fun _ h => ⟨h.1, Gal_anti XV h.2⟩
  have FK : F' ≤ K := lK'.trans lK
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, swp N p l _ _ Jp Jl Fp Fl ιp ιl K E₀ _ π a ρb pr p2 pN lN
    (fun x => by simp [DworkFamily.jOf]) rfl tK iq (KK.trans lK) (FK aF) aN w at' (ip.mono (Gal_anti FK)) irr,
    B, b1, b2, Pg.le_real b2 tK iq b3, b4, b5⟩
end TotallyRealModularity.D
end
end
