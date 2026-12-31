import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Fibration.AlgebraicClosureGenerators
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FibrationArgument
open LocalSystemEquidistribution FibrationGenerators
variable {ka B : Type} [Field ka] [CommRing B] [IsDomain B] [Algebra ka B]
theorem ess [Algebra.FiniteType ka B] : Algebra.EssFiniteType ka (FractionRing B) :=
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing B) (nonZeroDivisors B)
  Algebra.EssFiniteType.comp ka B _
theorem core' (K : Type) [Field K] [Algebra B K] [IsFractionRing B K] [Algebra ka K] [IsScalarTower ka B K] (T : Finset K) (hT : ∀ t ∈ T, ∃ b, algebraMap B K b = t)
    (h : ∀ y : K, IsAlgebraic (IntermediateField.adjoin ka (T : Set K)) y → y ∈ IntermediateField.adjoin ka (T : Set K)) :
    ∃ (A₀ : Subalgebra ka B) (e : FractionFieldClosure A₀ →+* FractionFieldClosure B), Algebra.FiniteType ka A₀ ∧ Algebra.trdeg ka A₀ = Algebra.trdeg ka (IntermediateField.adjoin ka (T : Set K)) ∧
      (∀ x : A₀, e (algebraMap _ _ x) = algebraMap B _ (algebraMap _ B x)) ∧ ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x) := by
  have h1 : algebraMap B K '' (algebraMap B K ⁻¹' T) = T := Set.image_preimage_eq_of_subset hT
  have h2 : (algebraMap B K ⁻¹' T).Finite := T.finite_toSet.preimage (IsFractionRing.injective B K).injOn
  obtain ⟨h3, e, h4⟩ := core (ka := ka) K (algebraMap B K ⁻¹' T) (by rwa [h1])
  rw [h1] at h3
  exact ⟨_, e, (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, h2, rfl⟩), h3, h4⟩
theorem const [Algebra.FiniteType ka B] [IsIntegrallyClosed B] : ∃ (A₀ : Subalgebra ka B) (e : FractionFieldClosure A₀ →+* FractionFieldClosure B), Algebra.FiniteType ka A₀ ∧ Algebra.trdeg ka A₀ = 0 ∧
      (∀ x : A₀, e (algebraMap _ _ x) = algebraMap B _ (algebraMap _ B x)) ∧ ∀ g : FractionFieldGaloisGroup A₀, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x) := by
  have := ess (ka := ka) (B := B)
  obtain ⟨T, h1, h2, h3⟩ := gens (ka := ka) (FractionRing B) ⊥ IntermediateField.fg_bot
  obtain ⟨A₀, e, a, b, c⟩ := core' (B := B) (FractionRing B) T (fun t ht =>
    IsIntegrallyClosed.isIntegral_iff.1 ((h3 t ht).restrictScalars ka).isIntegral.tower_top) h1
  exact ⟨A₀, e, a, by rw [b, h2, trdeg_eq_zero], c⟩
theorem trdeg_subalgebra_eq_one_of_trdeg_succ (A₀ : Subalgebra ka B) (d : ℕ) (h : Algebra.trdeg ka A₀ = d) (h' : Algebra.trdeg ka B = (d + 1 : ℕ)) : Algebra.trdeg A₀ B = 1 := by
  have := trdeg_add_eq ka A₀ (A := B)
  rw [h, h', Nat.cast_add, add_comm, add_comm (d : Cardinal)] at this
  simpa using (Cardinal.add_nat_inj d).1 this
end PadicSections.G.FunctionFieldLanglands.FibrationArgument
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open FibrationArgument FibrationGenerators IntermediateField.algebraAdjoinAdjoin
theorem fib_holds : Fib := by
  intro ka kb _ _ _ l _ A _ _ _ a d hb hn hd
  have := hn.2.1
  have := ess (ka := ka) (B := A)
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ka (FractionRing A)
  have h1 := hs.cardinalMk_eq_trdeg
  rw [← td ka A, hd, ← Cardinal.mk_fin, Cardinal.eq] at h1
  obtain ⟨ε⟩ := h1
  have hx := hs.1.comp (ε.symm ∘ Fin.succ) (ε.symm.injective.comp (Fin.succ_injective d))
  obtain ⟨T, h1, h2, -⟩ := gens (ka := ka) (FractionRing A) _ (IntermediateField.fg_adjoin_of_finite (Set.finite_range (Subtype.val ∘ ε.symm ∘ Fin.succ)))
  rw [← td ka (Algebra.adjoin ka (Set.range (Subtype.val ∘ ε.symm ∘ Fin.succ))) (IntermediateField.adjoin ka (Set.range (Subtype.val ∘ ε.symm ∘ Fin.succ))), ← hx.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h2
  obtain ⟨⟨c, hc⟩, h3⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) T
  have h0 : a * c ≠ 0 := mul_ne_zero hn.1 (nonZeroDivisors.ne_zero hc)
  have := dom h0
  have hu : IsUnit (algebraMap A (FractionRing A) (a * c)) := IsLocalization.map_units _ (⟨_, mem_nonZeroDivisors_of_ne_zero h0⟩ : nonZeroDivisors A)
  let _ : Algebra (Localization.Away (a * c)) (FractionRing A) := (IsLocalization.Away.lift (a * c) hu).toAlgebra
  have : IsScalarTower A (Localization.Away (a * c)) (FractionRing A) := .of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq _ hu x).symm
  have : IsScalarTower ka (Localization.Away (a * c)) (FractionRing A) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply ka A (Localization.Away (a * c)), ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (a * c)) (Localization.Away (a * c)) (FractionRing A)
  obtain ⟨A₀, e, p1, p2, p3, p4⟩ := core' (B := Localization.Away (a * c)) (FractionRing A) T (fun t ht => by
    obtain ⟨y, hy⟩ := h3 t ht
    refine ⟨algebraMap A _ (a * y) * IsLocalization.Away.invSelf (a * c), hu.mul_left_cancel ?_⟩
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (a * c)) (FractionRing A) (a * c), ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_mul, map_mul, hy, Algebra.smul_def, mul_assoc]) h1
  have p5 : Algebra.trdeg ka A₀ = d := by rw [p2, h2]; simp
  exact ⟨a * c, inferInstance, A₀, e, dvd_mul_right _ _, h0, p5, hb, p1, nice_loc (nice_dvd hn (dvd_mul_right _ _) h0), p3,
    trdeg_subalgebra_eq_one_of_trdeg_succ A₀ d p5 ((trdeg_localization_away₂ h0).trans hd), p4, fun _ _ _ _ => rfl⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
