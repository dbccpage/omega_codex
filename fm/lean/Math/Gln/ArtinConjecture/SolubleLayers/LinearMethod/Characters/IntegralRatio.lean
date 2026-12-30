import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
namespace ArtinSoluble.L.CharacterCase.Up
open Polynomial Iwasawa
variable {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)]

section
variable {Ω : Type} [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem exists_poly (f : MultilinearMap ℤ M Ω) (a b : ∀ i, M i) : ∃ P : Polynomial Ω, ∀ t : ℤ, P.eval (t : Ω) = f (t • a + b) := by
  classical
  refine ⟨∑ s : Finset ι, X ^ s.card * Polynomial.C (f (s.piecewise a b)), fun t => ?_⟩
  rw [f.map_add_univ, eval_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : s.piecewise (t • a) b = s.piecewise (fun i => t • s.piecewise a b i) (s.piecewise a b) := by
    ext i; by_cases h : i ∈ s <;> simp [h]
  rw [e, f.map_piecewise_smul (fun _ => t), eval_mul]; simp

theorem exists_ne_zero {σ : Type} (s : Finset σ) (f : σ → MultilinearMap ℤ M Ω) (h : ∀ j ∈ s, ∃ c, f j c ≠ 0) : ∃ c, ∀ j ∈ s, f j c ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb⟩ := ih h.2
    choose P hP using fun j => exists_poly (f j) (a - b) b
    have : ∏ j ∈ insert j s, P j ≠ 0 := Finset.prod_ne_zero_iff.2 ((Finset.forall_mem_insert ..).2
      ⟨fun e => ha (by simpa [e] using (hP j 1).symm), fun k m e => hb k m (by simpa [e] using (hP k 0).symm)⟩)
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (Set.infinite_range_of_injective (Int.cast_injective (α := Ω))).exists_notMem_finite (finite_setOf_isRoot this)
    exact ⟨t • (a - b) + b, fun k m e => ht ((isRoot_prod ..).2 ⟨k, m, (hP k t).trans e⟩)⟩

omit [CharZero Ω] in
theorem eval_hom (s : Multiset Ω) (x y : Ω) :
    ((s.map (X - Polynomial.C ·)).prod.homogenize s.card).eval ![x, y] = (s.map (x - · * y)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm, homogenize_mul _ _ (natDegree_X_sub_C_le a)
      (natDegree_multiset_prod_X_sub_C_eq_card s).le, map_mul, ih]
    simp

theorem exists_root [IsAlgClosed Ω] (f g : MultilinearMap ℤ M Ω) {μ : Polynomial Ω} (hμ : μ.Monic)
    (h : ∀ c, (μ.homogenize μ.natDegree).eval ![f c, g c] = 0) : ∃ r ∈ μ.roots, ∀ c, f c = r * g c := by
  classical
  by_contra! n
  obtain ⟨c, hc⟩ := exists_ne_zero μ.roots.toFinset (fun r => f - r • g) fun r m => (n r (by simpa only [Multiset.mem_toFinset] using m)).imp
    fun c => sub_ne_zero.2
  have e := eval_hom μ.roots (f c) (g c)
  rw [← (IsAlgClosed.splits μ).eq_prod_roots_of_monic hμ, ← (IsAlgClosed.splits μ).natDegree_eq_card_roots, h, eq_comm,
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at e
  obtain ⟨r, m, e⟩ := e
  exact hc r (Multiset.mem_toFinset.2 m) e
end

def IntAt {R : Type} [CommRing R] (θ ξ : R) : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : R →+* Ω), ∃ r, f.IsIntegralElem r ∧ f θ = r * f ξ

theorem IntAt.map {R S : Type} [CommRing R] [CommRing S] {θ ξ : R} (h : IntAt θ ξ) (e : R →+* S) : IntAt (e θ) (e ξ) := fun Ω _ _ _ f => by
  obtain ⟨r, ⟨P, m, z⟩, k⟩ := h Ω (f.comp e)
  exact ⟨r, ⟨P.map e, m.map e, by rwa [eval₂_map]⟩, k⟩

theorem IntAt.dvd_group {A Δ : Type} [CommRing A] [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [CommGroup Δ] [Fintype Δ]
    {θ ξ : MonoidAlgebra A Δ} (h : IntAt θ ξ) (hξ : ξ ∈ nonZeroDivisors _) : ∃ n : ℕ, n ≠ 0 ∧ ξ ∣ n • θ := by
  classical
  let Q := FractionRing A
  let Ω := AlgebraicClosure Q
  have : CharZero Q := charZero_of_injective_algebraMap (IsFractionRing.injective A Q)
  have : NeZero (Monoid.exponent Δ : Q) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite (Δ →* Ωˣ)
  let f (χ : Δ →* Ωˣ) := MonoidAlgebra.lift A Ω Δ ((Units.coeHom Ω).comp χ)
  let b := MonoidAlgebra.basis Δ A
  have := Module.Finite.of_basis b
  have orth (δ : Δ) : ∑ χ : Δ →* Ωˣ, f χ (b δ⁻¹) • (f χ).toLinearMap = Fintype.card (Δ →* Ωˣ) • (Algebra.linearMap A Ω ∘ₗ b.coord δ) := by
    have v χ g : f χ (b g) = χ g := by simp [f, b]
    refine b.ext fun g => ?_
    by_cases e : g = δ
    · simp [v, e]
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ Ω (mt inv_mul_eq_one.1 (Ne.symm e))
    simpa [v, e] using sum_hom_units_eq_zero ((Units.coeHom Ω).comp (MonoidHom.eval (δ⁻¹ * g))) fun k => hχ (Units.ext (DFunLike.congr_fun k χ))
  obtain ⟨N, hN, y, e⟩ := (Algebra.IsIntegral.isIntegral (R := A) ξ).isAlgebraic.exists_nonzero_dvd hξ
  choose r int hr using fun χ => h Ω (f χ).toRingHom
  have N0 : algebraMap A Q N ≠ 0 := by simpa using hN
  have dv δ : ∃ c, Fintype.card (Δ →* Ωˣ) • b.repr (θ * y) δ = c * N := by
    have i : IsIntegral A (∑ χ, f χ (b δ⁻¹) * r χ) := .sum _ fun χ _ => ((Algebra.IsIntegral.isIntegral _).map (f χ)).mul (by
      letI := (f χ).toRingHom.toAlgebra
      have := IsScalarTower.of_algHom (f χ)
      exact isIntegral_trans (A := MonoidAlgebra A Δ) _ (int χ))
    have v χ : f χ (θ * y) = r χ * algebraMap A Ω N := by
      rw [← (f χ).commutes, e, map_mul, map_mul, ← mul_assoc]; exact congrArg (· * _) (hr χ)
    have k : ∑ χ, f χ (b δ⁻¹) * r χ = algebraMap Q Ω (algebraMap A Q (Fintype.card (Δ →* Ωˣ) • b.repr (θ * y) δ) / algebraMap A Q N) := by
      rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 N0), ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, Finset.sum_mul, map_nsmul]
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, v, smul_eq_mul, mul_assoc, LinearMap.comp_apply,
        Algebra.linearMap_apply, Module.Basis.coord_apply] using LinearMap.congr_fun (orth δ) (θ * y)
    rw [k] at i
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_bot (algebraMap Q Ω).injective)
    exact ⟨c, IsFractionRing.injective A Q (by rw [map_mul (algebraMap A Q), hc, div_mul_cancel₀ _ N0])⟩
  choose c hc using dv
  have k : Fintype.card (Δ →* Ωˣ) • (θ * y) = N • b.equivFun.symm c := b.equivFun.injective (by
    rw [map_nsmul, map_smul, LinearEquiv.apply_symm_apply]; exact funext fun δ => (hc δ).trans (mul_comm ..))
  refine ⟨Fintype.card (Δ →* Ωˣ), Fintype.card_ne_zero, b.equivFun.symm c, smul_right_injective _ hN ?_⟩
  dsimp only
  rw [← mul_smul_comm N ξ, ← k, Algebra.smul_def N, e]; simp only [nsmul_eq_mul]; ring

variable {p : ℕ} [Fact p.Prime] {W G : Type} [CommRing W] [IsDomain W] [CharZero W] [IsDiscreteValuationRing W] [CA.IsCNL W]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p W] {θ ξ : Iwasawa W G}

include p

theorem eq_zero_of_points (h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : Iwasawa W G →+* Ω), f θ = 0) : θ = 0 :=
  have : CharZero (FractionRing W) := charZero_of_injective_algebraMap (IsFractionRing.injective W _)
  have : FaithfulSMul W (AlgebraicClosure (FractionRing W)) := .trans W (FractionRing W) _
  C.eq_zero_of_smooth (κ := AlgebraicClosure (FractionRing W)) fun f _ => h _ f.toRingHom

theorem IntAt.dvd (h : IntAt θ ξ) (hξ : Iwasawa.IsPrimitive ξ) : ξ ∣ θ := by
  obtain ⟨m, e, -⟩ := IsFiniteZpModule.exists_equiv G
  have := Fintype.ofFinite (CommGroup.torsion G)
  obtain ⟨E⟩ : Nonempty (Iwasawa W G ≃+* MonoidAlgebra (Iwasawa W (Multiplicative (Fin m → ℤ_[p]))) (CommGroup.torsion G)) :=
    ⟨((pushEquiv W (e.trans ⟨MulEquiv.prodComm, continuous_swap, continuous_swap⟩)).trans (prodEquiv W _ _)).toRingEquiv.trans
      (.ofBijective _ toGroupRing_bijective)⟩
  obtain ⟨n, hn, k⟩ := (h.map E.toRingHom).dvd_group (mem_nonZeroDivisors_of_injective (f := E.symm) E.symm.injective
    (by simpa using hξ.mem_nonZeroDivisors))
  obtain ⟨y, hy⟩ : ξ ∣ n • θ := (map_dvd_iff E).1 (by rwa [map_nsmul])
  obtain ⟨q, hq⟩ := hξ.exists_retraction
  have : n • (θ - ξ * q θ) = 0 := by rw [smul_sub, ← mul_smul_comm, ← map_nsmul, hy, hq, sub_self]
  exact ⟨q θ, sub_eq_zero.1 (eq_zero_of_points fun Ω _ _ _ f => by simpa [hn] using congrArg f this)⟩

theorem exists_unit (F Δ : MultilinearMap ℤ M (Iwasawa W G)) {μ : (Iwasawa W G)[X]} (hμ : μ.Monic) (u : IsUnit (μ.coeff 0))
    (h : ∀ c, (μ.homogenize μ.natDegree).eval ![F c, Δ c] = 0) {x} (hx : Iwasawa.IsPrimitive (Δ x)) : ∃ c, IsUnit c ∧ ∀ y, F y = c * Δ y := by
  have key (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : Iwasawa W G →+* Ω) : ∃ r, μ.eval₂ f r = 0 ∧ ∀ y, f (F y) = r * f (Δ y) := by
    let l := f.toAddMonoidHom.toIntLinearMap
    refine (exists_root (l.compMultilinearMap F) (l.compMultilinearMap Δ) (hμ.map f) fun c => ?_).imp fun r =>
      And.imp_left fun m => (eval_map ..).symm.trans (isRoot_of_mem_roots m)
    rw [hμ.natDegree_map, homogenize_map, MvPolynomial.eval_map, ← f.map_zero, ← h c, MvPolynomial.eval₂_comp]
    congr 1; ext i; fin_cases i <;> rfl
  obtain ⟨c, e⟩ := IntAt.dvd (θ := F x) (fun Ω _ _ _ f => (key Ω f).imp fun r k => ⟨⟨μ, hμ, k.1⟩, k.2 x⟩) hx
  have van θ (k : ∀ (Ω : Type) [Field Ω] (f : Iwasawa W G →+* Ω), μ.eval₂ f (f c) = 0 → (∀ y, f (F y) = f c * f (Δ y)) → f θ = 0) : θ = 0 := by
    refine (mul_left_mem_nonZeroDivisors_eq_zero_iff hx.mem_nonZeroDivisors).1 (eq_zero_of_points fun Ω _ _ _ f => ?_)
    rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
    intro n
    obtain ⟨r, a, b⟩ := key Ω f
    obtain rfl : r = f c := mul_right_cancel₀ n (by rw [← b, e, map_mul, mul_comm])
    exact k Ω f a b
  have rt : μ.IsRoot c := van _ fun Ω _ f a _ => by rwa [eval₂_at_apply] at a
  exact ⟨c, isUnit_of_dvd_unit rt.dvd_coeff_zero u, fun y => sub_eq_zero.1 (van _ fun Ω _ f _ b => by simp [b])⟩

end ArtinSoluble.L.CharacterCase.Up
