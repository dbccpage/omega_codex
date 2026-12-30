import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.InertPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.GaloisSystemConsequences
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {S : Sys} (h : S.Ok) (l : ℕ) [Fact l.Prime]
include h
lemma hm (a b : G) : S.ρ l (a * b) = S.ρ l a * S.ρ l b := h.hom l a trivial b trivial
lemma h1 : S.ρ l 1 = 1 := by simpa using hm h l 1 1
lemma hv (g : G) : (S.ρ l g).val * (S.ρ l g⁻¹).val = 1 := by
  rw [← Units.val_mul, ← hm h, mul_inv_cancel, h1 h]; rfl
lemma hp (g : G) (n : ℕ) : S.ρ l (g ^ n) = S.ρ l g ^ n := by
  induction n with
  | zero => simpa using h1 h l
  | succ n ih => rw [pow_succ, hm h, ih, pow_succ]
lemma cts : Continuous fun g => (S.ρ l g).val := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have t1 : Filter.Tendsto (fun g => (S.ρ l g).val) (𝓝 1) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε e => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e (inv_lt_one_of_one_lt₀ hl)
    obtain ⟨N, fN, hN⟩ := h.cont l n
    filter_upwards [(isOpen_Gal N).mem_nhds (one_mem _)] with g hg
    have d := hN g hg i j
    have : ‖((S.ρ l g).val - 1) i j‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := by
      exact_mod_cast (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 (by simpa using d))
    rw [dist_eq_norm]
    refine lt_of_le_of_lt this ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  refine continuous_iff_continuousAt.2 fun g => ?_
  have t2 : Filter.Tendsto (fun x => (S.ρ l g).val * (S.ρ l x).val) (𝓝 1) (𝓝 ((S.ρ l g).val * 1)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto 1).comp t1
  have t3 : Filter.Tendsto (fun y : G => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    have : Filter.Tendsto (fun y : G => g⁻¹ * y) (𝓝 g) (𝓝 (g⁻¹ * g)) :=
      (continuous_const.mul continuous_id : Continuous fun y : G => g⁻¹ * y).tendsto g
    rwa [inv_mul_cancel] at this
  have := t2.comp t3
  simp only [mul_one] at this
  refine this.congr fun y => ?_
  simp [← Units.val_mul, ← hm h]
omit h in
lemma dn {Z : Set G} (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hZ : IsClosed Z)
    (e : ∀ P : Ideal Zb, P.IsMaximal → (∀ p ∈ B, (p : Zb) ∉ P) → ∀ φ, IsFrob ⊥ P φ → φ ∈ Z) (g : G) : g ∈ Z := by
  have := ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem L.cheb (k := ⊥) B hB (Z := {x : Gal ⊥ | (x : G)⁻¹ ∈ Z})
    (hZ.preimage (continuous_inv.comp continuous_subtype_val)) (fun P p1 p2 φ f => by simpa using e P p1 p2 φ f)
    ⟨g⁻¹, AutomorphicTensorProduct.mem_Gal_bot _⟩
  simpa using this
omit h in
lemma dl {Z : Set G} (hZ : IsClosed Z)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off S.B P → (l : Zb) ∉ P → ∀ φ, IsFrob ⊥ P φ → φ ∈ Z) (g : G) : g ∈ Z := by
  refine dn (insert l (S.B.filter Nat.Prime)) (fun p hp => ?_) hZ (fun P p1 p2 φ f => ?_) g
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Fact.out
    · exact (Finset.mem_filter.1 hp).2
  · exact e P p1 (fun p q r => p2 p (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨q, r⟩)) ) (p2 l (Finset.mem_insert_self _ _)) φ f
omit h in
lemma zi : Function.Injective (zq l) :=
  (algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective
lemma fr {P : Ideal Zb} (hP : P.IsMaximal) (o : Off S.B P) (lP : (l : Zb) ∉ P) {φ : G} (f : IsFrob ⊥ P φ) :
    (S.ρ l φ).val.det = (ez l φ : ℤ_[l]) ^ 2 ∧
      (S.ρ l φ).val.charpoly.coeff 1 = (ez l φ : ℤ_[l]) * (S.ρ l φ).val.charpoly.coeff 3 := by
  obtain ⟨m, n, p, z⟩ := h.pol P hP o
  have c := (h.frob l P hP o lP).2 φ f
  have e := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (k := ⊥) inferInstance hP lP f
  have q0 : 0 < normOfPlaceUnder ⊥ P := by
    rcases Nat.eq_zero_or_pos (normOfPlaceUnder ⊥ P) with h0 | h0
    · rw [h0] at e
      exact absurd (e ▸ (ez l φ).isUnit) (by simp)
    · exact h0
  have s := ps q0 m n p z
  constructor
  · have d := Matrix.det_eq_sign_charpoly_coeff (S.ρ l φ).val
    rw [d, c, coeff_map, z, e]
    simp
    ring
  · rw [c, coeff_map, coeff_map, s, e]
    simp
lemma dt (g : G) : (S.ρ l g).val.det = (ez l g : ℤ_[l]) ^ 2 :=
  dl (S := S) l (Z := {g | (S.ρ l g).val.det = (ez l g : ℤ_[l]) ^ 2})
    (isClosed_eq (cts h l).matrix_det (InertiaCyclotomicReciprocity.continuous_ez.pow 2)) (fun P p1 p2 p3 φ f => (fr h l p1 p2 p3 f).1) g
lemma ze (g : G) : zq l (ez l g : ℤ_[l]) ≠ 0 := fun e => by
  have := (ez l g).ne_zero
  exact this ((zi l) (by simpa using e))
lemma sd (g : G) : ((ez l g : ℤ_[l]) • (S.ρ l g⁻¹).val).charpoly = (S.ρ l g).val.charpoly := by
  have cl : IsClosed {g | ∀ y : ℤ_[l], (Matrix.scalar (Fin 4) y - (ez l g : ℤ_[l]) • (S.ρ l g⁻¹).val).det =
      (Matrix.scalar (Fin 4) y - (S.ρ l g).val).det} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun y => isClosed_eq ?_ ?_
    · have c1 : Continuous fun g : G => (S.ρ l g⁻¹).val := (cts h l).comp continuous_inv
      have : Continuous fun g : G => Matrix.scalar (Fin 4) y - (ez l g : ℤ_[l]) • (S.ρ l g⁻¹).val :=
        continuous_matrix fun i j => continuous_const.sub (InertiaCyclotomicReciprocity.continuous_ez.mul (c1.matrix_elem i j))
      exact this.matrix_det
    · have : Continuous fun g : G => Matrix.scalar (Fin 4) y - (S.ρ l g).val :=
        continuous_matrix fun i j => continuous_const.sub ((cts h l).matrix_elem i j)
      exact this.matrix_det
  have hcl := dl (S := S) l cl (fun P p1 p2 p3 φ f y => by
    obtain ⟨a, b⟩ := fr h l p1 p2 p3 f
    rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly, rv (i := zq l) (zi l) (hv h l φ) (ze h l φ) a b]) g
  haveI : Infinite ℤ_[l] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[l]) Nat.cast_injective
  exact Polynomial.funext fun y => by rw [Matrix.eval_charpoly, Matrix.eval_charpoly]; exact hcl y
lemma du (g : G) : (S.ρ l g).val.trace = ez l g * (S.ρ l g⁻¹).val.trace := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, ← sd h l g, ← Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_smul, smul_eq_mul]
lemma cc {c : G} (hc : IsComplexConjugation₄ c) : (S.ρ l c).val.trace = 0 := by
  have c2 : c⁻¹ = c := by
    obtain ⟨φ, hφ⟩ := hc
    refine inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun z => φ.injective ?_)
    show φ (c (c z)) = φ z
    rw [hφ, hφ, star_star]
  have := du h l c
  rw [c2, ComplexConjugationCMFields.ez_eq_neg_one_of_Cc hc] at this
  have e : (2 : ℤ_[l]) * (S.ρ l c).val.trace = 0 := by
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination this
  simpa using e
lemma sy (g : G) : (up (S.ρ l) g).val.charpoly.roots.map (fun z => eps l g / z) = (up (S.ρ l) g).val.charpoly.roots := by
  set A := (up (S.ρ l) g).val with hA
  have hM : A.charpoly = pol A.charpoly.roots := by
    have := (IsAlgClosed.splits A.charpoly).eq_prod_roots
    rwa [A.charpoly_monic.leadingCoeff, C_1, one_mul] at this
  have hB : A * (S.ρ l g⁻¹).val.map (zq l) = 1 := by
    rw [hA, show (up (S.ρ l) g).val = (S.ρ l g).val.map (zq l) from rfl, ← Matrix.map_mul, hv h]
    simp
  have c1 := charpoly_smul₂ (charpoly_inv₂ hM hB) (eps l g)
  have c2 : (eps l g • (S.ρ l g⁻¹).val.map (zq l)).charpoly = A.charpoly := by
    have e : eps l g • (S.ρ l g⁻¹).val.map (zq l) = ((ez l g : ℤ_[l]) • (S.ρ l g⁻¹).val).map (zq l) := by
      ext x y
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      rfl
    rw [e, Matrix.charpoly_map, sd h l g, hA, show (up (S.ρ l) g).val = (S.ρ l g).val.map (zq l) from rfl,
      Matrix.charpoly_map]
  have t := pol_inj (c1.symm.trans (c2.trans hM))
  rw [Multiset.map_map] at t
  refine Eq.trans ?_ t
  exact Multiset.map_congr rfl fun z _ => by simp [div_eq_inv_mul]
lemma fk (k : Fld) (P : Ideal Zb) (φ : G) (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) (o : Off S.B P)
    (f : IsFrob k P φ) : ∃ (n : ℕ) (φ₀ : G), 0 < n ∧ IsFrob ⊥ P φ₀ ∧ normOfPlaceUnder k P = normOfPlaceUnder ⊥ P ^ n ∧
      ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P → S.ρ l φ = S.ρ l φ₀ ^ n := by
  haveI : NumberField k := { to_finiteDimensional := fd }
  haveI := hP.isPrime
  obtain ⟨φ₀, f₀⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  obtain ⟨n, e⟩ : ∃ n, normOfPlaceUnder k P = normOfPlaceUnder ⊥ P ^ n := ⟨_, UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qP_eq_qP_pow_fd (K := ⊥) (L := k) bot_le P hP⟩
  have q1 : 1 < normOfPlaceUnder k P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k P hP)).2.2.1
  refine ⟨n, φ₀, Nat.pos_of_ne_zero fun n0 => ?_, f₀, e, fun l _ lP => ?_⟩
  · rw [n0, pow_zero] at e
    omega
  have key : ∀ y, Ideal.Quotient.mk P (φ₀ ^ n • y) = Ideal.Quotient.mk P y ^ normOfPlaceUnder k P := fun y => by
    have := frob_pow f₀ n y
    rw [e]
    exact this
  have hi : (φ₀ ^ n)⁻¹ * φ ∈ Ine P := by
    show ∀ x, ((φ₀ ^ n)⁻¹ * φ) • x - x ∈ P
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have a : φ₀ ^ n • (((φ₀ ^ n)⁻¹ * φ) • x - x) = φ • x - φ₀ ^ n • x := by simp [smul_sub, smul_smul]
    have b := key (((φ₀ ^ n)⁻¹ * φ) • x - x)
    rw [a, map_sub, key x, Ideal.Quotient.eq.2 (f.2 x), map_pow] at b
    have b' : Ideal.Quotient.mk P (((φ₀ ^ n)⁻¹ * φ) • x - x) ^ normOfPlaceUnder k P = 0 := by rw [← b]; exact sub_self _
    exact (pow_eq_zero_iff (by omega)).1 b'
  have u := (h.frob l P hP o lP).1 _ ⟨hi, AutomorphicTensorProduct.mem_Gal_bot _⟩
  have : φ = φ₀ ^ n * ((φ₀ ^ n)⁻¹ * φ) := by simp
  rw [this, hm h, u, mul_one, hp h]
end AbelianSurfaceModularity.GaloisSystemConsequences
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.GaloisSystemConsequences
lemma ch {R : Type} [CommRing R] [Nontrivial R] (M : SquareMatrix₄ 4 R) : M ^ 4 + M.charpoly.coeff 3 • M ^ 3 + M.charpoly.coeff 2 • M ^ 2 +
    M.charpoly.coeff 1 • M + M.charpoly.coeff 0 • 1 = 0 := by
  have := Matrix.aeval_self_charpoly M
  have d : M.charpoly.natDegree = 4 := by simp [Matrix.charpoly_natDegree_eq_dim]
  rw [f4 M.charpoly_monic d] at this
  simpa [q4, Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using this
lemma ex (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ IsFrob ⊥ P φ := by
  obtain ⟨P, p1, p2, -, φ, p3, -⟩ := L.cheb ⊥ ⊥ inferInstance ⟨le_rfl, fun _ _ _ _ => AutomorphicTensorProduct.mem_Gal_bot _⟩ 1 (one_mem _) B hB
  exact ⟨P, φ, p1, p2, p3⟩
lemma un {P : Ideal Zb} (hP : P.IsMaximal) {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (a : (p : Zb) ∈ P) (b : (r : Zb) ∈ P) : p = r := by
  by_contra ne
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hr).2 ne)
  have := congrArg (Int.castRingHom Zb) e
  simp only [map_add, map_mul, map_one, map_intCast, map_natCast, eq_intCast, Int.cast_natCast] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))
lemma nd {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P) {φ : G} (f : IsFrob ⊥ P φ) :
    l.Coprime (normOfPlaceUnder ⊥ P) ∧ ((normOfPlaceUnder ⊥ P : ℕ) : ℤ_[l]) ≠ 0 := by
  have e := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (k := ⊥) inferInstance hP lP f
  have u : IsUnit ((normOfPlaceUnder ⊥ P : ℕ) : ℤ_[l]) := e ▸ (ez l φ).isUnit
  exact ⟨PadicInt.norm_natCast_eq_one_iff.1 (PadicInt.isUnit_iff.1 u), u.ne_zero⟩
variable {S : Sys} (h : S.Ok)
include h
lemma pm (x : S.E) {P : Ideal Zb} (hP : P.IsMaximal) (o : Off S.B P) {φ : G} (f : IsFrob ⊥ P φ) :
    ∃ m : ℤ, ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P → ((normOfPlaceUnder ⊥ P : ℕ) : ℤ_[l]) ^ 2 * (S.τ l x).trace = m := by
  obtain ⟨t0, r0⟩ := h.rat x P φ 0 hP o f
  obtain ⟨t1, r1⟩ := h.rat x P φ 1 hP o f
  obtain ⟨t2, r2⟩ := h.rat x P φ 2 hP o f
  obtain ⟨t3, r3⟩ := h.rat x P φ 3 hP o f
  refine ⟨-(t3 + (S.Q P).coeff 3 * t2 + (S.Q P).coeff 2 * t1 + (S.Q P).coeff 1 * t0), fun l _ lP => ?_⟩
  have c := (h.frob l P hP o lP).2 φ f
  have z := (h.pol P hP o).2.2.2
  have e := congrArg (fun M => (S.τ l x * M).trace) (ch (S.ρ l φ).val)
  simp only [mul_add, mul_zero, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, mul_one] at e
  simp only [c, coeff_map, z] at e
  have e0 := r0 l lP
  have e1 := r1 l lP
  have e2 := r2 l lP
  have e3 := r3 l lP
  simp only [zero_add, Nat.reduceAdd, pow_one] at e0 e1 e2 e3
  rw [e0, e1, e2, e3] at e
  push_cast at e ⊢
  simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at e
  linear_combination e
lemma ti (x : S.E) : ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime], (S.τ l x).trace = t := by
  have hB := fun p (hp : p ∈ S.B.filter Nat.Prime) => (Finset.mem_filter.1 hp).2
  have of : ∀ P : Ideal Zb, (∀ p ∈ S.B.filter Nat.Prime, (p : Zb) ∉ P) → Off S.B P := fun P a p b c =>
    a p (Finset.mem_filter.2 ⟨b, c⟩)
  obtain ⟨P₁, φ₁, m₁, o₁, f₁⟩ := ex _ hB
  haveI := m₁
  obtain ⟨p₁, hp₁, a₁⟩ := exists_prime_under P₁
  obtain ⟨P₂, φ₂, m₂, o₂, f₂⟩ := ex (insert p₁ (S.B.filter Nat.Prime)) (fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hp₁
    · exact hB p hp)
  haveI := m₂
  obtain ⟨p₂, hp₂, a₂⟩ := exists_prime_under P₂
  have n₂ : (p₁ : Zb) ∉ P₂ := o₂ p₁ (Finset.mem_insert_self _ _)
  obtain ⟨M₁, e₁⟩ := pm h x m₁ (of _ o₁) f₁
  obtain ⟨M₂, e₂⟩ := pm h x m₂ (of _ fun p a => o₂ p (Finset.mem_insert_of_mem a)) f₂
  obtain ⟨r, hr, hr'⟩ := Nat.exists_infinite_primes (p₁ + p₂ + 1)
  have cop : (normOfPlaceUnder ⊥ P₁).Coprime (normOfPlaceUnder ⊥ P₂) := Nat.coprime_of_dvd fun k hk d₁ d₂ => by
    haveI : Fact k.Prime := ⟨hk⟩
    have k₁ : (k : Zb) ∈ P₁ := by
      by_contra c
      exact (Nat.Prime.coprime_iff_not_dvd hk).1 (nd m₁ c f₁).1 d₁
    have k₂ : (k : Zb) ∈ P₂ := by
      by_contra c
      exact (Nat.Prime.coprime_iff_not_dvd hk).1 (nd m₂ c f₂).1 d₂
    exact n₂ (un m₁ hk hp₁ k₁ a₁ ▸ k₂)
  haveI : Fact r.Prime := ⟨hr'⟩
  have r₁ : (r : Zb) ∉ P₁ := fun c => by have := un m₁ hr' hp₁ c a₁; omega
  have r₂ : (r : Zb) ∉ P₂ := fun c => by have := un m₂ hr' hp₂ c a₂; omega
  have E₁ := e₁ r r₁
  have E₂ := e₂ r r₂
  have cross : ((normOfPlaceUnder ⊥ P₂ : ℕ) : ℤ) ^ 2 * M₁ = ((normOfPlaceUnder ⊥ P₁ : ℕ) : ℤ) ^ 2 * M₂ :=
    (Int.cast_injective (α := ℤ_[r])) (by push_cast; rw [← E₁, ← E₂]; ring)
  have ic : IsCoprime (((normOfPlaceUnder ⊥ P₁ : ℕ) : ℤ) ^ 2) (((normOfPlaceUnder ⊥ P₂ : ℕ) : ℤ) ^ 2) := (Nat.isCoprime_iff_coprime.2 cop).pow
  obtain ⟨t, ht⟩ : ((normOfPlaceUnder ⊥ P₁ : ℕ) : ℤ) ^ 2 ∣ M₁ := ic.dvd_of_dvd_mul_left ⟨M₂, cross⟩
  have q₁ : ((normOfPlaceUnder ⊥ P₁ : ℕ) : ℤ) ≠ 0 := fun c => (nd m₁ r₁ f₁).2 (by exact_mod_cast congrArg (Int.cast (R := ℤ_[r])) c)
  have ht₂ : M₂ = ((normOfPlaceUnder ⊥ P₂ : ℕ) : ℤ) ^ 2 * t :=
    mul_left_cancel₀ (pow_ne_zero 2 q₁) (by rw [← cross, ht]; ring)
  refine ⟨t, fun l _ => ?_⟩
  by_cases lP : (l : Zb) ∈ P₁
  · have n : (l : Zb) ∉ P₂ := by rw [un m₁ Fact.out hp₁ lP a₁]; exact n₂
    refine mul_left_cancel₀ (pow_ne_zero 2 (nd m₂ n f₂).2) ?_
    rw [e₂ l n, ht₂]
    push_cast
    rfl
  · refine mul_left_cancel₀ (pow_ne_zero 2 (nd m₁ lP f₁).2) ?_
    rw [e₁ l lP, ht]
    push_cast
    rfl
omit h in
lemma d24 (N : ℤ) (a : ∀ (l : ℕ) [Fact l.Prime], ∃ c : ℤ_[l], 24 * c = N) : ∃ b : ℤ, N = 24 * b := by
  obtain ⟨c, hc⟩ := a 2
  obtain ⟨d, hd⟩ := a 3
  have a2 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ (N : ℤ_[2]) := ⟨3 * c, by rw [← hc]; push_cast; ring⟩
  have a3 : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ (N : ℤ_[3]) := ⟨8 * d, by rw [← hd]; push_cast; ring⟩
  have b2 := (PadicInt.pow_p_dvd_int_iff 3 N).1 a2
  have b3 := (PadicInt.pow_p_dvd_int_iff 1 N).1 a3
  norm_num at b2 b3
  exact ⟨N / 24, by omega⟩
omit h in
lemma q4m {R : Type} [CommRing R] (a b c d : ℤ) : (q4 a b c d).map (Int.castRingHom R) = q4 (a : R) b c d := by
  simp [q4]
omit h in
lemma cn {l : ℕ} [Fact l.Prime] {c : ℤ_[l]} {N b : ℤ} (hc : 24 * c = N) (hb : N = 24 * b) : c = b :=
  mul_left_cancel₀ (by norm_num : (24 : ℤ_[l]) ≠ 0) (by rw [hc, hb]; push_cast; rfl)
lemma cp (x : S.E) : ∃ f : ℤ[X], ∀ (l : ℕ) [Fact l.Prime], (S.τ l x).charpoly = f.map (Int.castRingHom _) := by
  obtain ⟨t1, a1⟩ := ti h (x ^ 1)
  obtain ⟨t2, a2⟩ := ti h (x ^ 2)
  obtain ⟨t3, a3⟩ := ti h (x ^ 3)
  obtain ⟨t4, a4⟩ := ti h (x ^ 4)
  have W : ∀ (l : ℕ) [Fact l.Prime], 24 * (S.τ l x).charpoly.coeff 3 = ((-24 * t1 : ℤ) : ℤ_[l]) ∧
      24 * (S.τ l x).charpoly.coeff 2 = ((12 * (t1 ^ 2 - t2) : ℤ) : ℤ_[l]) ∧
      24 * (S.τ l x).charpoly.coeff 1 = ((-4 * (t1 ^ 3 - 3 * t1 * t2 + 2 * t3) : ℤ) : ℤ_[l]) ∧
      24 * (S.τ l x).charpoly.coeff 0 = ((t1 ^ 4 - 6 * t1 ^ 2 * t2 + 3 * t2 ^ 2 + 8 * t1 * t3 - 6 * t4 : ℤ) : ℤ_[l]) := fun l _ => by
    obtain ⟨n3, n2, n1, n0⟩ := nw (i := zq l) (zi l) (S.τ l x)
    rw [← map_pow, a1] at n3 n2 n1 n0
    rw [← map_pow, a2] at n2 n1 n0
    rw [← map_pow, a3] at n1 n0
    rw [← map_pow, a4] at n0
    push_cast
    exact ⟨n3, n2, n1, n0⟩
  obtain ⟨b3, e3⟩ := d24 _ fun l _ => ⟨_, (W l).1⟩
  obtain ⟨b2, e2⟩ := d24 _ fun l _ => ⟨_, (W l).2.1⟩
  obtain ⟨b1, e1⟩ := d24 _ fun l _ => ⟨_, (W l).2.2.1⟩
  obtain ⟨b0, e0⟩ := d24 _ fun l _ => ⟨_, (W l).2.2.2⟩
  refine ⟨q4 b3 b2 b1 b0, fun l _ => ?_⟩
  have d : (S.τ l x).charpoly.natDegree = 4 := by simp [Matrix.charpoly_natDegree_eq_dim]
  rw [q4m, f4 (S.τ l x).charpoly_monic d, cn (W l).1 e3, cn (W l).2.1 e2, cn (W l).2.2.1 e1, cn (W l).2.2.2 e0]
end AbelianSurfaceModularity.GaloisSystemConsequences
end
end
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement Topology EllipticTateModule
open scoped Matrix NumberField Pointwise
noncomputable section
namespace AbelianSurfaceModularity.GaloisSystemConsequences
open AutomorphicRepresentationsGL.GaloisRepresentationBasics
theorem ok2 : T.SystemConsequencesHold := fun _ h =>
  { toOk := h, chp := cp h, frk := fun k P φ a b c d => fk h k P φ a b c d, cts := fun l _ => cts h l,
    dual := fun l _ g => du h l g, det := fun l _ g => dt h l g, sym := fun l _ g => sy h l g,
    cc := fun l _ _ hc => cc h l hc }
variable {S : Sys} (h : S.SystemConsequences) (l : ℕ) [Fact l.Prime]
omit [Fact l.Prime] in
lemma ofB {P : Ideal Zb} (o : Off (insert l (S.B.filter Nat.Prime)) P) (hl : l.Prime) : Off S.B P ∧ (l : Zb) ∉ P :=
  ⟨fun p a b => o p (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨a, b⟩)) b, o l (Finset.mem_insert_self _ _) hl⟩
omit [Fact l.Prime] in
lemma zc [Fact l.Prime] : Continuous (zq l) := (continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val
include h
lemma rp : IsContinuousFinitelyRamified ⊥ (up (S.ρ l)) where
  hom a _ b _ := by simp only [up, hm h.toOk, map_mul]
  cont := by
    have : Continuous fun g => (up (S.ρ l) g).val :=
      continuous_matrix fun i j => (zc l).comp ((h.cts l).matrix_elem i j)
    exact this.continuousOn
  fin := ⟨insert l (S.B.filter Nat.Prime), fun P hP o g hg => by
    obtain ⟨a, b⟩ := ofB l o Fact.out
    simp only [up, (h.frob l P hP a b).1 g hg, map_one]⟩
lemma wt : IsPureOfWeight₅ 1 ⊥ (up (S.ρ l)) := ⟨insert l (S.B.filter Nat.Prime), fun P hP o φ f z hz ι => by
  obtain ⟨a, b⟩ := ofB l o Fact.out
  have c := (h.frob l P hP a b).2 φ f
  have e : (up (S.ρ l) φ).val.charpoly = (S.Q P).map (algebraMap ℤ (Ql l)) := by
    rw [show (up (S.ρ l) φ).val = (S.ρ l φ).val.map (zq l) from rfl, Matrix.charpoly_map, c, Polynomial.map_map]
    congr 1
  rw [e] at hz
  have r := (mem_roots'.1 hz).2
  rw [IsRoot.def, eval_map_algebraMap] at r
  have : aeval (ι z) (S.Q P) = 0 := by
    have := aeval_algHom_apply (RingHom.toIntAlgHom ι.toRingHom) z (S.Q P)
    rw [r, map_zero] at this
    exact this
  rw [pow_one]
  exact (h.pol P hP a).2.2.1 _ this⟩
omit h in
lemma rm {Q : ℤ[X]} (m : Q.Monic) (n : ¬ (l : ℤ) ∣ Q.coeff 2) : (Q.map (Int.castRingHom (ZMod l))).rootMultiplicity 0 ≤ 2 := by
  by_contra c
  have c' : 3 ≤ (Q.map (Int.castRingHom (ZMod l))).rootMultiplicity 0 := by omega
  have t := (le_rootMultiplicity_iff (m.map _).ne_zero).1 c'
  simp only [C_0, sub_zero] at t
  have := X_pow_dvd_iff.1 t 2 (by norm_num)
  rw [coeff_map] at this
  exact n ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using this))
lemma in2 (hO : S.Ord l) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) {g : G} (hg : g ∈ Ine P) :
    2 ≤ (up (S.ρ l) g).val.charpoly.rootMultiplicity 1 := by
  have off : Off S.B P := fun p pB pp pP => hO.1 (un hP pp Fact.out pP lP ▸ pB)
  obtain ⟨r, π, Φ, sj, hr, m, -, hI, -⟩ := h.ord l P hP off lP
  have r2 : 2 ≤ r := by
    have := rm l (h.pol P hP off).1 (hO.2 P hP lP)
    omega
  choose v hv using fun j : Fin r => sj (Pi.single j 1)
  have e1 : π * Matrix.of (fun a j => v j a) = 1 := by
    ext i j
    have := congrFun (hv j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have e2 : (π.map (zq l)) * ((Matrix.of fun a j => v j a).map (zq l)) = 1 := by
    rw [← Matrix.map_mul, e1]
    simp
  have e3 : (π.map (zq l)) * (up (S.ρ l) g).val = π.map (zq l) := by
    rw [show (up (S.ρ l) g).val = (S.ρ l g).val.map (zq l) from rfl, ← Matrix.map_mul, hI g hg]
  exact r2.trans (eg e2 e3)
lemma ic (hO : S.Ord l) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) {g : G} (hg : g ∈ Ine P)
    (ne : ez l g ≠ 1) : (S.ρ l g).val.charpoly = (X - 1) ^ 2 * (X - C (ez l g : ℤ_[l])) ^ 2 := by
  classical
  set A := (up (S.ρ l) g).val with hA
  have hAv : A = (S.ρ l g).val.map (zq l) := rfl
  have hM : A.charpoly = pol A.charpoly.roots := by
    have := (IsAlgClosed.splits A.charpoly).eq_prod_roots
    rwa [A.charpoly_monic.leadingCoeff, C_1, one_mul] at this
  have card := pol_card hM
  have le : ({1, 1} : Multiset (Ql l)) ≤ A.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases a1 : a = 1
    · subst a1
      have := in2 h l hO hP lP hg
      rw [count_roots]
      simpa using this
    · simp [a1, Ne.symm a1]
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 le
  have c2 : t.card = 2 := by
    rw [ht] at card
    simpa using card
  obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.1 c2
  have sy' := sy h.toOk l g
  have me : eps l g ∈ A.charpoly.roots := by
    rw [← hA] at sy'
    rw [← sy']
    exact Multiset.mem_map.2 ⟨1, by rw [ht]; simp, by simp⟩
  have en : eps l g ≠ 1 := fun e => ne (Units.ext ((zi l) (by rw [Units.val_one, map_one]; exact e)))
  have e0 : eps l g ≠ 0 := ze h.toOk l g
  have dd : c * d = eps l g ^ 2 := by
    have dA : A.det = eps l g ^ 2 := by
      rw [hAv, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dt h.toOk l g, map_pow]
      rfl
    have := Matrix.det_eq_prod_roots_charpoly A
    rw [ht, dA] at this
    simpa using this.symm
  rw [ht] at me
  have ce : c = eps l g ∧ d = eps l g := by
    simp [en] at me
    rcases me with rfl | rfl
    · exact ⟨rfl, mul_left_cancel₀ e0 (by linear_combination dd)⟩
    · exact ⟨mul_right_cancel₀ e0 (by linear_combination dd), rfl⟩
  obtain ⟨rfl, rfl⟩ := ce
  apply Polynomial.map_injective (zq l) (zi l)
  have zz : zq l (ez l g : ℤ_[l]) = eps l g := rfl
  have fin : pol (({1, 1} : Multiset (Ql l)) + {eps l g, eps l g}) = (X - 1) ^ 2 * (X - C (eps l g)) ^ 2 := by
    simp [pol]
    ring
  rw [← Matrix.charpoly_map, ← hAv, hM, ht, fin]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, map_C, zz]
omit h in
lemma ep (a : G) (m : ℕ) : ez l (a ^ m) = ez l a ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact map_one (cyclotomicCharacter Qb l)
  | succ m ih => rw [pow_succ, ComplexConjugationCMFields.padicCyclotomic_mul₂, ih, pow_succ]
lemma ia (hO : S.Ord l) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) {g : G} (hg : g ∈ Ine P) :
    (S.ρ l g).val.charpoly = (X - 1) ^ 2 * (X - C (ez l g : ℤ_[l])) ^ 2 := by
  by_cases e1 : ez l g = 1
  swap
  · exact ic h l hO hP lP hg e1
  let W : Set G := {x | ∀ y : ℤ_[l], (Matrix.scalar (Fin 4) y - (S.ρ l x).val).det = (y - 1) ^ 2 * (y - (ez l x : ℤ_[l])) ^ 2}
  have cl : IsClosed W := by
    simp only [W, Set.setOf_forall]
    refine isClosed_iInter fun y => isClosed_eq ?_ ?_
    · have : Continuous fun g : G => Matrix.scalar (Fin 4) y - (S.ρ l g).val :=
        continuous_matrix fun i j => continuous_const.sub ((h.cts l).matrix_elem i j)
      exact this.matrix_det
    · exact continuous_const.mul ((continuous_const.sub InertiaCyclotomicReciprocity.continuous_ez).pow 2)
  haveI : Infinite ℤ_[l] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[l]) Nat.cast_injective
  refine Polynomial.funext fun y => ?_
  rw [Matrix.eval_charpoly]
  suffices g ∈ W by
    rw [this y]
    simp
  by_contra nm
  have o : (fun x => g * x) ⁻¹' Wᶜ ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id : Continuous fun x : G => g * x).continuousAt.preimage_mem_nhds
      (cl.isOpen_compl.mem_nhds (by simpa using nm))
  obtain ⟨N, fN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 o
  have uu : IsUnit (((1 + l : ℕ)) : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨s, hi, hu⟩ := EllipticTateModule.ine.2.1 l P hP lP uu.unit
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := Gal N) Subgroup.index_ne_zero_of_finite s
  have mi : g * s ^ m ∈ Ine P := mul_mem hg (pow_mem hi m)
  have ne : ez l (g * s ^ m) ≠ 1 := fun e => by
    rw [ComplexConjugationCMFields.padicCyclotomic_mul₂, e1, one_mul, ep, hu] at e
    have e' := congrArg Units.val e
    simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at e'
    have e2 : (((1 + l) ^ m : ℕ) : ℤ_[l]) = ((1 : ℕ) : ℤ_[l]) := by push_cast at e' ⊢; exact e'
    have e3 := Nat.cast_injective e2
    have : 1 < (1 + l) ^ m := Nat.one_lt_pow m0.ne' (by have := (Fact.out : l.Prime).pos; omega)
    omega
  refine hs hm fun y => ?_
  rw [← Matrix.eval_charpoly, ic h l hO hP lP mi ne]
  simp
omit h in
theorem ord : T.ORD := fun S l _ h => ⟨⟨rp h l, wt h l⟩, fun hO => ⟨fun P hP lP g hg z hz => by
  have e := ia h l hO hP lP hg.1
  have e' : (up (S.ρ l) g).val.charpoly = (X - 1) ^ 2 * (X - C (eps l g)) ^ 2 := by
    have zz : zq l (ez l g : ℤ_[l]) = eps l g := rfl
    rw [show (up (S.ρ l) g).val = (S.ρ l g).val.map (zq l) from rfl, Matrix.charpoly_map, e]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, map_C, zz]
  rw [e'] at hz
  have r := (mem_roots'.1 hz).2
  simp only [IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, mul_eq_zero, pow_eq_zero_iff, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, sub_eq_zero] at r
  exact r, fun P hP lP g hg => ia h l hO hP lP hg⟩⟩
end AbelianSurfaceModularity.GaloisSystemConsequences
end
end
section
namespace AbelianSurfaceModularity
theorem ok2 : T.SystemConsequencesHold := GaloisSystemConsequences.ok2
theorem ord : T.ORD := GaloisSystemConsequences.ord
end AbelianSurfaceModularity
end
