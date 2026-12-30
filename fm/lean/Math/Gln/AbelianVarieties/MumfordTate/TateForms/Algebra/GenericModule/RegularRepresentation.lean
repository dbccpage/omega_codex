import Mathlib

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem ringHom_injective_of_independent_frame {K V S β : Type} [Field K] [CommRing S] [Fintype β] [Nonempty β]
    (y : MvPolynomial V K →+* S) (fr : β → S)
    (ind : ∀ p : β → MvPolynomial V K, ∑ i, y (p i) * fr i = 0 → p = 0) : Function.Injective y := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨i0⟩ := ‹Nonempty β›
  have h1 : ∑ i, y ((Pi.single i0 p : β → MvPolynomial V K) i) * fr i = 0 := by
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp [hp]
  simpa using congrFun (ind _ h1) i0

theorem exists_regular_representation_fractionRing {K V S S₀ β : Type} [Field K] [CommRing S] [IsDomain S] [CommRing S₀] [IsDomain S₀]
    [Fintype β] [DecidableEq β] [Nonempty β] (y : MvPolynomial V K →+* S) (fr : β → S)
    (ind : ∀ p : β → MvPolynomial V K, ∑ i, y (p i) * fr i = 0 → p = 0)
    (sp : ∀ f, ∃ q ≠ 0, ∃ p : β → MvPolynomial V K, y q * f = ∑ i, y (p i) * fr i)
    (C : S₀ →+* S) (hC : Function.Injective C) :
    ∃ (ρ : S →+* Matrix β β (FractionRing (MvPolynomial V K)))
      (Φ : FractionRing S₀ →+* Matrix β β (FractionRing (MvPolynomial V K)))
      (c : β → FractionRing (MvPolynomial V K)),
      (∀ p, ρ (y p) = Matrix.diagonal fun _ => algebraMap _ _ p) ∧
      (∀ f, Φ (algebraMap S₀ _ f) = ρ (C f)) ∧
      ∀ x p, ρ (fr x * y p) *ᵥ c = Pi.single x (algebraMap _ _ p) := by
  classical
  have hy := ringHom_injective_of_independent_frame y fr ind
  let yL : MvPolynomial V K →+* FractionRing S := (algebraMap S (FractionRing S)).comp y
  have hyL : Function.Injective yL := (IsFractionRing.injective S (FractionRing S)).comp hy
  let ι : FractionRing (MvPolynomial V K) →+* FractionRing S := IsFractionRing.lift hyL
  letI : Algebra (FractionRing (MvPolynomial V K)) (FractionRing S) := ι.toAlgebra
  have hι : ∀ p, algebraMap (FractionRing (MvPolynomial V K)) (FractionRing S)
      (algebraMap _ _ p) = algebraMap S (FractionRing S) (y p) :=
    fun p => IsFractionRing.lift_algebraMap hyL p
  have hne : ∀ q : MvPolynomial V K, q ≠ 0 → algebraMap S (FractionRing S) (y q) ≠ 0 := by
    intro q hq h
    exact hq (hyL (by simpa [yL] using h))
  let v : β → FractionRing S := fun i => algebraMap S (FractionRing S) (fr i)
  set W := Submodule.span (FractionRing (MvPolynomial V K)) (Set.range v) with hW
  have hsp : ∀ f : S, algebraMap S (FractionRing S) f ∈ W := by
    intro f
    obtain ⟨q, hq, p, h⟩ := sp f
    have e1 : algebraMap S (FractionRing S) f = ∑ i, (algebraMap _ (FractionRing (MvPolynomial V K)) (p i)
        / algebraMap _ _ q) • v i := by
      have e2 : ∀ i, (algebraMap _ (FractionRing (MvPolynomial V K)) (p i) / algebraMap _ _ q) • v i
          = algebraMap S (FractionRing S) (y (p i) * fr i) / algebraMap S (FractionRing S) (y q) := by
        intro i
        rw [Algebra.smul_def, map_div₀, hι, hι, map_mul]
        ring
      simp_rw [e2, ← Finset.sum_div, ← map_sum, ← h, map_mul]
      field_simp [hne q hq]
    rw [e1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hWW : W * W ≤ W := by
    rw [hW, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    simpa [v] using hsp (fr i * fr j)
  haveI : FiniteDimensional (FractionRing (MvPolynomial V K)) W :=
    FiniteDimensional.span_of_finite _ (Set.finite_range v)
  have hinv : ∀ x ∈ W, x⁻¹ ∈ W := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    let m : W →ₗ[FractionRing (MvPolynomial V K)] W :=
      (LinearMap.mulLeft (FractionRing (MvPolynomial V K)) x).restrict
        (fun z hz => hWW (Submodule.mul_mem_mul hx hz))
    have hm : Function.Injective m := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa [m, hx0] using this
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hm ⟨1, by simpa using hsp 1⟩
    have hw' : x * (w : FractionRing S) = 1 := by
      simpa [m] using congrArg Subtype.val hw
    rw [inv_eq_of_mul_eq_one_right hw']
    exact w.2
  have htop : ⊤ ≤ W := by
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    rw [div_eq_mul_inv]
    exact hWW (Submodule.mul_mem_mul (hsp a) (hinv _ (hsp b)))
  have hli : LinearIndependent (FractionRing (MvPolynomial V K)) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial V K))
      Finset.univ g
    choose p hp using fun i => hb i (Finset.mem_univ i)
    have h0 : ∑ i, y (p i) * fr i = 0 := by
      apply IsFractionRing.injective S (FractionRing S)
      rw [map_zero, map_sum]
      have : ∀ i, algebraMap S (FractionRing S) (y (p i) * fr i)
          = algebraMap _ (FractionRing S) (algebraMap _ (FractionRing (MvPolynomial V K)) (b : MvPolynomial V K))
            * (g i • v i) := by
        intro i
        rw [map_mul, ← hι, hp i, Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
      simp_rw [this, ← Finset.mul_sum, hg, mul_zero]
    have hp0 := ind p h0
    intro i
    have h1 := hp i
    rw [hp0, Pi.zero_apply, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by
        rw [IsFractionRing.to_map_eq_zero_iff]
        exact nonZeroDivisors.coe_ne_zero b)
    · exact h1
  let bs := Module.Basis.mk hli htop
  have hbs : ∀ i, bs i = v i := fun i => Module.Basis.mk_apply hli htop i
  let ρL := (Algebra.leftMulMatrix bs).toRingHom
  have hgL : Function.Injective ((algebraMap S (FractionRing S)).comp C) :=
    (IsFractionRing.injective S (FractionRing S)).comp hC
  refine ⟨ρL.comp (algebraMap S (FractionRing S)), ρL.comp (IsFractionRing.lift hgL),
    fun i => bs.repr 1 i, ?_, ?_, ?_⟩
  · intro p
    simp only [RingHom.comp_apply, ρL, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hι,
      AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    rfl
  · intro f
    simp [ρL, IsFractionRing.lift_algebraMap]
  · intro x p
    ext i
    simp only [RingHom.comp_apply, ρL, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have := Algebra.leftMulMatrix_mulVec_repr bs (algebraMap S (FractionRing S) (fr x * y p)) 1
    rw [mul_one] at this
    have e3 : algebraMap S (FractionRing S) (fr x * y p)
        = (algebraMap (MvPolynomial V K) (FractionRing (MvPolynomial V K)) p) • bs x := by
      rw [hbs, Algebra.smul_def, hι, map_mul, mul_comm]
    have hr : bs.repr (algebraMap S (FractionRing S) (fr x * y p)) =
        (algebraMap (MvPolynomial V K) (FractionRing (MvPolynomial V K)) p) • Finsupp.single x 1 := by
      rw [e3, map_smul, bs.repr_self]
    rw [hr] at this
    have := congrFun this i
    convert this using 1
    by_cases hix : i = x
    · subst hix
      rw [Pi.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · simp [Pi.single_eq_of_ne hix, Finsupp.single_eq_of_ne' hix, Finsupp.single_apply, Ne.symm hix]

end MumfordTateTateForms.LU
