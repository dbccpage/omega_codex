import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem surjective_of_constantCoeff_surjective {B I : Type} [CommRing B] (L : ℕ → (I → B⟦X⟧) →+ I → B⟦X⟧) (h : ∀ j y, L j ((X : B⟦X⟧) • y) = (X : B⟦X⟧) • L (j + 1) y) (s : ∀ j (z : I → B), ∃ y : I → B, ∀ a, constantCoeff (L j (C ∘ y) a) = z a) (z) : ∃ y, L 0 y = z := by
  choose Y Z hZ using fun x : ℕ × (I → B⟦X⟧) => show ∃ (y : I → B) (z : _), x.2 - L x.1 (C ∘ y) = (X : B⟦X⟧) • z from (s x.1 (constantCoeff ∘ x.2)).imp fun y o => by
    choose z hz using fun a => X_dvd_iff.2 (show constantCoeff ((x.2 - L x.1 (C ∘ y)) a) = 0 by simp [o a])
    exact ⟨z, funext hz⟩
  let G : ℕ × _ → I → B⟦X⟧ := fun x t => mk fun j => Y ((fun x => (x.1 + 1, Z x))^[j] x) t
  have : ∀ x, x.2 - L x.1 (G x) = (X : B⟦X⟧) • (Z x - L (x.1 + 1) (G (x.1 + 1, Z x))) := fun x => by
    rw [show G x = C ∘ Y x + (X : B⟦X⟧) • G (x.1 + 1, Z x) from funext fun t => PowerSeries.ext fun j => by cases j <;> simp [G, coeff_succ_X_mul], map_add, ← sub_sub, hZ, h, smul_sub]
  have : ∀ j x b, coeff j ((x.2 - L x.1 (G x)) b) = 0 := fun j => j.rec (fun x b => by rw [this]; simp) fun j ih x b => by rw [this]; exact (coeff_succ_X_mul _ _).trans (ih (_, _) b)
  exact ⟨_, (sub_eq_zero.1 (funext fun b => PowerSeries.ext fun j => this j (0, z) b)).symm⟩
section
variable {k : Type} [Field k] [CharZero k]
theorem forall_mem_of_nilpotent_or_fitting {V F : Type} [AddCommGroup V] [Module k V] [AddCommGroup F] [Module k F] (ι : ℕ → V →ₗ[k] F) (T : Module.End k V) (G : Submodule k F) (h : ∀ (m : ℕ) x, (m + 1 : k) • ι m x + ι (m + 1) (T x) ∈ G) :
    (∀ d m x, (T ^ d) x = 0 → ι m x ∈ G) ∧ ((∀ x, ι 0 (T x) ∈ G) → (∀ x, ∃ u d, (T ^ d) (x - T u) = 0) → ∀ m x, ι m x ∈ G) := by
  have a : ∀ d m x, (T ^ d) x = 0 → ι m x ∈ G := fun d => d.rec (fun m x o => by simp [show x = 0 from o]) fun d ih m x o =>
    (G.smul_mem_iff m.cast_add_one_ne_zero).1 ((G.add_mem_iff_left (ih _ _ o)).1 (h m x))
  refine ⟨a, fun b c => have : ∀ m, (∀ x, ι m (T x) ∈ G) → ∀ x, ι m x ∈ G := fun m o x => (c x).elim fun u ⟨d, e⟩ => by simpa using add_mem (a d m _ e) (o u)
    fun m => m.rec (this 0 b) fun m ih => this _ fun x => (G.add_mem_iff_right (G.smul_mem _ (ih x))).1 (h m x)⟩
variable (α β : k) {r : ℕ}
def gT (A : Matrix (Fin r) (Fin r) k⟦X⟧) (c : k) : Module.End k (Fin r → k⟦X⟧) := (LinearMap.pi fun a => LinearMap.mulLeft k (C α * X) ∘ₗ (CompatibilityTheory.PowerSeries.derivative k).toLinearMap ∘ₗ .proj a) + A.mulVecLin.restrictScalars k - c • 1
def gL (A : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (c : k) : Module.End k (Fin r → PolynomialPowerSeries k⟦X⟧) := (LinearMap.pi fun a => DL α β ∘ₗ .proj a) + A.mulVecLin.restrictScalars k - c • 1
omit [CharZero k] in
theorem gT_apply₂ (A c y) (a : Fin r) : gT α A c y a = C α * X * CompatibilityTheory.PowerSeries.derivative (R := k) (y a) + (A *ᵥ y) a - c • y a := rfl
omit [CharZero k] in
theorem gL_a (A c y) (a : Fin r) : gL α β A c y a = D0 α β (y a) + (A *ᵥ y) a - c • y a := rfl
omit [CharZero k] in
theorem gL_m (A : Matrix (Fin r) _ _) (c y) {f : PolynomialPowerSeries k⟦X⟧} {γ : k} (e : D0 α β f = γ • f) : gL α β A c (f • y) = f • gL α β A (c - γ) y := funext fun a => by
  simp only [gL_a, mulVec_smul, Pi.smul_apply, smul_eq_mul, D0_mul, e]; simp only [Algebra.smul_def, map_sub]; ring
variable {α β}
theorem exists_gT_pow_sub_eq_zero (a0 : α ≠ 0) (A : Matrix (Fin r) (Fin r) k⟦X⟧) (c : k) (x) : ∃ u d, (gT α A c ^ d) (x - gT α A c u) = 0 := by
  have sh : ∀ c y, gT α A c ((X : k⟦X⟧) • y) = (X : k⟦X⟧) • gT α A (c - α) y := fun c y => funext fun a => by
    simp only [gT_apply₂, mulVec_smul, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_X, smul_eq_C_mul, map_sub]; ring
  obtain ⟨N, hN⟩ := (((A.map constantCoeff).finite_spectrum).preimage (f := fun j : ℕ => c - j * α) fun i _ j _ e => Nat.cast_injective (mul_right_cancel₀ a0 (sub_right_injective e))).bddAbove
  have on : ∀ z, ∃ y, gT α A c ((X : k⟦X⟧) ^ (N + 1) • y) = (X : k⟦X⟧) ^ (N + 1) • z := fun z => (surjective_of_constantCoeff_surjective (fun j => (gT α A (c - (N + 1 + j : ℕ) * α)).toAddMonoidHom) (fun j y => (sh _ y).trans (by push_cast; ring_nf; rfl)) (fun j z => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 (spectrum.notMem_iff.1 fun o => absurd (hN (a := N + 1 + j) o) (by omega)) (-z)
    refine ⟨y, fun a => neg_injective (Eq.trans ?_ (congrFun e a))⟩
    simp [gT_apply₂, algebraMap_eq_diagonal, mulVec, dotProduct, diagonal_apply, sub_mul]) z).imp fun y e => by
      rw [← e]
      exact (N + 1).rec (fun c => by simp) (fun n ih c => by rw [pow_succ', mul_smul, mul_smul, sh, ih]; push_cast; ring_nf) c
  let π : (Fin r → k⟦X⟧) →ₗ[k] Fin r × Fin (N + 1) → k := LinearMap.pi fun a => coeff a.2.1 ∘ₗ .proj a.1
  obtain ⟨d, e⟩ := IsArtinian.monotone_stabilizes ⟨fun d => OrderDual.toDual ((gT α A c ^ d).range.map π), fun _ _ l => Submodule.map_mono ((gT α A c).iterateRange.monotone l)⟩
  obtain ⟨_, ⟨u, rfl⟩, o⟩ := (congrArg OrderDual.ofDual (e _ d.le_succ)).le ⟨_, ⟨x, rfl⟩, rfl⟩
  choose z hz using fun a => X_pow_dvd_iff.2 fun i (l : i < N + 1) => show coeff i (((gT α A c ^ d) x - (gT α A c ^ (d + 1)) u) a) = 0 from (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun o (a, ⟨i, l⟩)).symm)
  obtain ⟨y, w⟩ : ∃ y, (gT α A c ^ (d + 1)) ((X : k⟦X⟧) ^ (N + 1) • y) = (X : k⟦X⟧) ^ (N + 1) • z := (d + 1).rec ⟨z, rfl⟩ fun n ⟨y, w⟩ => (on y).imp fun y' v => by rw [pow_succ (gT α A c), Module.End.mul_apply, v, w]
  exact ⟨u + X ^ (N + 1) • y, d, by rw [map_sub, ← Module.End.mul_apply, ← pow_succ, map_add, ← sub_sub, w, sub_eq_zero]; exact funext hz⟩
def gI (m : ℕ) : (Fin r → k⟦X⟧) →ₗ[k] Fin r → Polynomial k⟦X⟧ := ((Polynomial.monomial m).restrictScalars k).compLeft _
variable {A : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} (a0 : α ≠ 0) (h : ∀ a b i n, cf i (n + 1) 0 (A a b) = 0)
include h
omit [CharZero k] in
theorem constantCoeff_gL (c : k) (m x a) : constantCoeff (gL α β A c (C ∘ gI m x) a) = (gI m x a).derivative + gI m (gT α (A.map (constantCoeff ∘ ev)) c x) a := by
  have : ∀ b, constantCoeff (A a b) = .C (constantCoeff (ev (A a b))) := fun b => Polynomial.ext fun n => PowerSeries.ext fun i => by
    cases n
    · rw [Polynomial.coeff_C_zero]; rfl
    · simpa [cf] using h a b i _
  simp only [gL_a, gT_apply₂, gI, map_add, map_sub, mulVec, dotProduct, map_sum, map_mul, this, D0, WeightedDerivative, dw, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.restrictScalars_apply, constantCoeff_mk, constantCoeff_C,
    coeff_zero_C, Polynomial.C_mul_monomial, map_apply, show ∀ f : PolynomialPowerSeries k⟦X⟧, constantCoeff (c • f) = c • constantCoeff f from fun _ => rfl, Polynomial.smul_monomial]
  rw [Polynomial.sum_monomial_index _ _ (by simp), ← map_mul, Polynomial.C_mul_monomial]
  simp [add_assoc, add_sub_assoc]
include a0
theorem gL_surjective (c : k) (z) : ∃ y, gL α β A c y = z := by
  refine (surjective_of_constantCoeff_surjective (fun j => (gL α β A (c - j * β)).toAddMonoidHom) (fun j y => (gL_m α β A _ y (γ := β) (polynomialPowerSeries_coeff_ext fun i n j => ?_)).trans (by push_cast; ring_nf; rfl)) (fun j z => ?_) z).imp fun y e => by simpa using e
  · rw [show (X : PolynomialPowerSeries k⟦X⟧) = io X from (map_X _).symm]
    by_cases i = 0 <;> by_cases j = 1 <;> simp [cf_io_eq_ite, coeff_X, coeff_one, -map_X, *]
  generalize c - j * β = c
  let G : Submodule k (Fin r → Polynomial k⟦X⟧) := ⟨⟨⟨{z | ∃ y, ∀ a, constantCoeff (gL α β A c (C ∘ y) a) = z a}, fun ⟨y, u⟩ ⟨y', v⟩ => ⟨y + y', fun a => by
    rw [show C ∘ (y + y') = C ∘ y + C ∘ y' from funext fun _ => map_add _ _ _, map_add, Pi.add_apply, map_add, u, v]; rfl⟩⟩, 0, fun a => by simp [show C ∘ (0 : Fin r → Polynomial k⟦X⟧) = 0 from funext fun _ => map_zero _]⟩, fun t _ ⟨y, u⟩ => ⟨t • y, fun a => by
    rw [show C ∘ (t • y) = t • C ∘ y from funext fun _ => by simp [Algebra.smul_def, PowerSeries.algebraMap_apply], map_smul]; exact congrArg (t • ·) (u a)⟩⟩
  have := (forall_mem_of_nilpotent_or_fitting gI (gT α (A.map (constantCoeff ∘ ev)) c) G fun m x => ⟨_, fun a => (constantCoeff_gL h c (m + 1) x a).trans (by simp [gI, Polynomial.derivative_monomial_succ, Polynomial.smul_monomial, smul_eq_C_mul, mul_comm])⟩).2
    (fun x => ⟨_, fun a => (constantCoeff_gL h c 0 x a).trans (by simp [gI])⟩) (exists_gT_pow_sub_eq_zero a0 _ c)
  exact show z ∈ G from Set.mem_of_eq_of_mem (funext fun a => ((z a).as_sum_range' _ (Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (z a).natDegree) (Finset.mem_univ a)))).trans (Finset.sum_apply a _ fun m => gI m fun a => (z a).coeff m).symm) (G.sum_mem fun m _ => this m fun a => (z a).coeff m)
theorem exists_ker_gL_of_generalized_eigenvector (c : k) (x : Fin r → k) (d : ℕ) (o : (((A.map (cf 0 0 0)).mulVecLin - c • 1 : Module.End k _) ^ d) x = 0) : ∃ y, gL α β A c y = 0 ∧ ∀ a, cf 0 0 0 (y a) = x a := by
  let G := (LinearMap.ker ((kc 0 0 0).compLeft (Fin r))).map (gL α β A c)
  have m : ∀ z : Fin r → PolynomialPowerSeries k⟦X⟧, (∀ a n, cf 0 n 0 (z a) = 0) → z ∈ G := fun z o => by
    choose u hu using fun a => (Polynomial.C_dvd_iff_dvd_coeff X (constantCoeff (z a))).2 fun n => X_dvd_iff.2 (by simpa [cf] using o a n)
    obtain ⟨y, e⟩ := gL_surjective (β := β) a0 h (c - α) (C ∘ u)
    obtain ⟨y', e'⟩ := gL_surjective (β := β) a0 h (c - β) fun a => mk fun p => coeff (p + 1) (z a)
    refine ⟨(io (C X) : PolynomialPowerSeries k⟦X⟧) • y + (io X : PolynomialPowerSeries k⟦X⟧) • y', funext fun a => show cf 0 0 0 (io (C X) * y a + io X * y' a) = 0 by simp [cf], ?_⟩
    rw [map_add, gL_m (γ := α), gL_m (γ := β), e, e']
    · exact funext fun a => by simpa [hu, add_comm] using (eq_X_mul_shift_add_const (z a)).symm
    · exact polynomialPowerSeries_coeff_ext fun i n j => by by_cases i = 0 <;> by_cases j = 1 <;> simp [cf_io_eq_ite, coeff_X, coeff_one, -map_X, *]
    · exact polynomialPowerSeries_coeff_ext fun i n j => by by_cases i = 1 <;> by_cases j = 0 <;> simp [cf_io_eq_ite, coeff_X, coeff_C, -map_C, *]
  let ι : ℕ → (Fin r → k) →ₗ[k] Fin r → PolynomialPowerSeries k⟦X⟧ := fun m => (LinearMap.toSpanSingleton k _ (C (.monomial m 1))).compLeft _
  have e : ∀ m x a n, cf 0 n 0 (ι m x a) = if m = n then x a else 0 := fun m x a n => (polynomialPowerSeries_coeff_smul _).trans (by simp [cf, Polynomial.coeff_monomial, apply_ite constantCoeff])
  have f : ∀ m x a n, cf 0 n 0 (gL α β A c (ι m x) a) = (n + 1) * cf 0 (n + 1) 0 (ι m x a) + cf 0 n 0 (ι m (((A.map (cf 0 0 0)).mulVecLin - c • 1 : Module.End k _) x) a) := fun m x a n => by
    simp only [gL_a, mulVec, dotProduct, polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_add, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, cf_D0_eq_weight_mul_add, show ∀ b, cf 0 n 0 (A a b * ι m x b) = cf 0 0 0 (A a b) * cf 0 n 0 (ι m x b) from fun b => by
      cases n <;> simp [polynomialPowerSeries_coeff_mul, Finset.Nat.antidiagonal_succ, h], e]
    by_cases m = n <;> simp [mulVec, dotProduct, *]
  obtain ⟨y, u, v⟩ := add_mem (m (gL α β A c (ι 0 x) - ι 0 _) fun a n => by rw [Pi.sub_apply, polynomialPowerSeries_coeff_sub, f, add_sub_cancel_right]; simp [e]) ((forall_mem_of_nilpotent_or_fitting ι _ G fun n x => (G.sub_mem_iff_right ⟨ι (n + 1) x, funext fun a => e _ _ a 0, rfl⟩).1
    (m _ fun a i => by rw [Pi.sub_apply, polynomialPowerSeries_coeff_sub, f, Pi.add_apply, polynomialPowerSeries_coeff_add, add_sub_add_right_eq_sub]; by_cases n = i <;> simp [*])).1 d 0 _ (by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, o, map_zero]))
  exact ⟨ι 0 x - y, by simp [v], fun a => by simpa [e] using show cf 0 0 0 (y a) = 0 from congrFun u a⟩
end
theorem exists_conj_diagonal_add_nilpotent {k : Type} [Field k] [IsAlgClosed k] {r : ℕ} (M : Matrix (Fin r) (Fin r) k) : ∃ (μ : Fin r → k) (P Q N : Matrix (Fin r) (Fin r) k), Q * P = 1 ∧ IsNilpotent N ∧ M = P * (diagonal μ + N) * Q ∧ Commute (diagonal μ) N := by
  obtain ⟨n, n1, s, s1, n2, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLin' M)
  obtain ⟨b, b1, b2, b3⟩ := exists_linearIndependent k (⋃ c, (s.eigenspace c : Set (Fin r → k)))
  rw [← Submodule.iSup_eq_span, s2.iSup_eigenspace_eq_top] at b2
  let B := Module.Basis.mk b3 (by rw [Subtype.range_coe, b2])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun k _))
  choose μ hμ using fun a => Set.mem_iUnion.1 (b1 (show B' a ∈ b by simp [B', B]))
  have d : LinearMap.toMatrix B' B' s = diagonal μ := Matrix.ext fun a c => by rw [LinearMap.toMatrix_apply, Module.End.mem_eigenspace_iff.1 (hμ c)]; by_cases o : a = c <;> simp [o]
  refine ⟨μ, (Pi.basisFun k _).toMatrix B', B'.toMatrix (Pi.basisFun k _), LinearMap.toMatrixAlgEquiv B' n, Module.Basis.toMatrix_mul_toMatrix_flip _ _, n2.map _, ?_, d ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute n1 (Algebra.commute_of_mem_adjoin_self s1).symm).map (LinearMap.toMatrixAlgEquiv B')⟩
  rw [← d, show LinearMap.toMatrixAlgEquiv B' n = LinearMap.toMatrix B' B' n from rfl, ← map_add, add_comm, ← e, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  simp
theorem column_generalized_eigenvector {k : Type} [Field k] {r d : ℕ} {μ : Fin r → k} {P Q N : Matrix (Fin r) (Fin r) k} (q : Q * P = 1) (n : N ^ d = 0) (c : Commute (diagonal μ) N) (b) : (((P * (diagonal μ + N) * Q).mulVecLin - μ b • 1 : Module.End k _) ^ d) (Pᵀ b) = 0 := by
  have : ∀ d, (((P * (diagonal μ + N) * Q).mulVecLin - μ b • 1 : Module.End k _) ^ d) (Pᵀ b) = (P * N ^ d) *ᵥ Pi.single b 1 := fun d => d.rec (by simp; rfl) fun d ih => by
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, mul_assoc, ← mul_assoc Q, q, one_mul, mul_assoc, add_mul, (c.pow_right d).eq, mul_add, add_mulVec, ← pow_succ', ← mul_assoc, ← mulVec_mulVec,
      diagonal_mulVec_single, ← smul_eq_mul (μ b), Pi.single_smul, mulVec_smul]
    exact add_sub_cancel_left _ _
  rw [this, n, mul_zero, zero_mulVec]
theorem existsEigenbasis_holds : ExistsEigenbasis := by
  intro k _ _ _ α β r a0 A h
  obtain ⟨μ, P, Q, N, q, ⟨d, n⟩, e, c⟩ := exists_conj_diagonal_add_nilpotent (A.map (cf 0 0 0))
  have q' := mul_eq_one_comm.1 q
  choose g g1 g2 using fun b => exists_ker_gL_of_generalized_eigenvector (β := β) a0 h (μ b) _ d (e ▸ column_generalized_eigenvector q n c b)
  choose f f1 f2 using fun b => exists_ker_gL_of_generalized_eigenvector (β := β) (A := -Aᵀ) a0 (fun a b i n => by simp [h]) ((-μ) b) _ d ((show Qᵀ * (diagonal (-μ) + -Nᵀ) * Pᵀ = (-Aᵀ).map (cf 0 0 0) by
    rw [show (-Aᵀ).map (cf 0 0 0) = -(A.map (cf 0 0 0))ᵀ from Matrix.ext fun _ _ => polynomialPowerSeries_coeff_neg, e, show diagonal (-μ) = -diagonal μ from (diagonal_neg μ).symm, ← neg_add, mul_neg, neg_mul]; simp [mul_assoc]) ▸
      column_generalized_eigenvector (by rw [← transpose_mul, q, transpose_one]) (by rw [neg_pow, ← transpose_pow, n]; simp) (show diagonal (-μ) * _ = _ by
        rw [show diagonal (-μ) = -diagonal μ from (diagonal_neg μ).symm, neg_mul_neg, neg_mul_neg]; simpa using congrArg transpose c.eq.symm) b)
  refine ⟨μ, (of g)ᵀ, isUnit_of_mul_isUnit_right (x := of f) ?_, Matrix.ext fun a b => Eq.trans (by simp [Tm, gL_a, mul_apply, mulVec, dotProduct]; ring) (congrFun (g1 b) a), fun m => ?_⟩
  · have z : ∀ a b, D0 α β ((of f * (of g)ᵀ) a b) = (μ b - μ a) • (of f * (of g)ᵀ) a b := fun a b => by
      have u : ∀ t, D0 α β (g b t) = _ := fun t => eq_sub_of_add_eq (sub_eq_zero.1 (congrFun (g1 b) t))
      have v : ∀ t, D0 α β (f a t) = _ := fun t => eq_sub_of_add_eq (sub_eq_zero.1 (congrFun (f1 a) t))
      refine (map_sum (DL α β) _ _).trans ((Finset.sum_congr rfl fun t _ => D0_mul.trans (congrArg₂ (· + ·) (congrArg (· * g b t) (v t)) (congrArg (f a t * ·) (u t)))).trans (Finset.sum_add_distrib.trans ?_))
      show ((-μ a) • f a - (-Aᵀ) *ᵥ f a) ⬝ᵥ g b + f a ⬝ᵥ (μ b • g b - A *ᵥ g b) = _ • (f a ⬝ᵥ g b)
      simp only [neg_mulVec, mulVec_transpose, sub_dotProduct, dotProduct_sub, neg_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]
      module
    have w : (((of f * (of g)ᵀ).map ev).map constantCoeff).map constantCoeff = 1 := by
      have : ∀ x : PolynomialPowerSeries k⟦X⟧, constantCoeff (constantCoeff (ev x)) = cf 0 0 0 x := fun x => by rw [cf, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff]; rfl
      rw [← q]
      exact Matrix.ext fun a b => by simp [mul_apply, this, f2, g2]
    generalize of f * (of g)ᵀ = u at z w
    rw [← show io.mapMatrix (u.map ev) = u from Matrix.ext fun a b => io_ev_eq_self fun i n j o => by_contra fun n0 => ?_]
    · refine ((isUnit_iff_isUnit_det _).2 (isUnit_iff_constantCoeff.2 (isUnit_iff_constantCoeff.2 ?_))).map _
      rw [RingHom.map_det, RingHom.map_det]
      exact (congrArg det w).trans det_one ▸ isUnit_one
    have y : ∀ n : ℕ, (n + 1) * cf i (n + 1) j (u a b) = (μ b - μ a - (i * α + j * β)) * cf i n j (u a b) := fun n => by linear_combination (cf_D0_eq_weight_mul_add.symm.trans (congrArg (cf i n j) (z a b))).trans (polynomialPowerSeries_coeff_smul _)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    have t := left_ne_zero_of_mul ((y n).symm.trans_ne (mul_ne_zero n.cast_add_one_ne_zero o))
    obtain ⟨D, hD⟩ := exists_bound_cf_eq_zero (u a b) (j + 1)
    exact (show ∀ m, cf i (n + 1 + m) j (u a b) ≠ 0 from fun m => m.rec o fun m ih => right_ne_zero_of_mul ((y _).trans_ne (mul_ne_zero t ih))) D (hD _ le_add_self i j j.lt_succ_self)
  rw [e, show (P * (diagonal μ + N) * Q) ^ m = P * (diagonal μ + N) ^ m * Q from Units.conj_pow ⟨P, Q, q', q⟩ _ m, trace_mul_cycle, q, one_mul]
  have : ∃ W, Commute N W ∧ (diagonal μ + N) ^ m = diagonal μ ^ m + N * W := m.rec ⟨0, by simp⟩ fun m ⟨W, u, v⟩ => ⟨diagonal μ ^ m + W * (diagonal μ + N), (c.symm.pow_right m).add_right (u.mul_right (c.symm.add_right rfl)),
    by rw [pow_succ, v, pow_succ, mul_add N, ← (c.pow_left m).eq]; noncomm_ring⟩
  obtain ⟨W, u, v⟩ := this
  rw [v, trace_add, (isNilpotent_trace_of_isNilpotent (u.isNilpotent_mul_right ⟨d, n⟩)).eq_zero, diagonal_pow]
  simp
end ProPGrothendieck.SO.P
