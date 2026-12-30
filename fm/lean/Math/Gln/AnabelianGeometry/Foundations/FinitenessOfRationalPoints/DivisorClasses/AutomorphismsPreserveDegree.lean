import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace B
namespace PDeg

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

noncomputable def tau (σ : F ≃+* F) (h : KeepsK (K := K) σ) : K →+* K where
  toFun c := Classical.choose (h c)
  map_one' := by
    apply (algebraMap K F).injective
    rw [← Classical.choose_spec (h 1)]; simp
  map_mul' a b := by
    apply (algebraMap K F).injective
    rw [← Classical.choose_spec (h (a * b)), map_mul, map_mul, map_mul]
    exact congrArg₂ _ (Classical.choose_spec (h a)) (Classical.choose_spec (h b))
  map_zero' := by
    apply (algebraMap K F).injective
    rw [← Classical.choose_spec (h 0)]; simp
  map_add' a b := by
    apply (algebraMap K F).injective
    rw [← Classical.choose_spec (h (a + b)), map_add, map_add, map_add]
    exact congrArg₂ _ (Classical.choose_spec (h a)) (Classical.choose_spec (h b))

theorem tau_spec (σ : F ≃+* F) (h : KeepsK (K := K) σ) (c : K) :
    σ (algebraMap K F c) = algebraMap K F (tau σ h c) := Classical.choose_spec (h c)

theorem tau_bij (s : ConstantPreservingAut₃ K F) : Function.Bijective (tau s.σ s.keep) := by
  constructor
  · intro a b hab
    apply (algebraMap K F).injective; apply s.σ.injective
    rw [tau_spec s.σ s.keep, tau_spec s.σ s.keep]; exact congrArg _ hab
  · intro c
    obtain ⟨c', hc'⟩ := s.keep_symm c
    refine ⟨c', ?_⟩
    apply (algebraMap K F).injective
    rw [← tau_spec s.σ s.keep, ← hc']; simp

noncomputable def fwd (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    V.ring →ₛₗ[tau s.σ s.keep] (HPlace.push s V).ring where
  toFun a := ⟨s.σ (a : F), by
    have ha : (a : F) ∈ V.1 := a.2
    show s.σ (a : F) ∈ (HPlace.push s V).1
    simp only [HPlace.push, ValuationSubring.mem_comap]
    simpa using ha⟩
  map_add' a b := Subtype.ext (map_add s.σ (a : F) (b : F))
  map_smul' c a := Subtype.ext (by
    show s.σ (c • (a : F)) = tau s.σ s.keep c • s.σ (a : F)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, tau_spec])

noncomputable def bwd (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    (HPlace.push s V).ring →ₛₗ[tau s.σ.symm s.keep_symm] V.ring where
  toFun b := ⟨s.σ.symm (b : F), by
    have h : (b : F) ∈ (HPlace.push s V).1 := b.2
    simp only [HPlace.push, ValuationSubring.mem_comap] at h
    exact h⟩
  map_add' a b := Subtype.ext (map_add s.σ.symm (a : F) (b : F))
  map_smul' c a := Subtype.ext (by
    show s.σ.symm (c • (a : F)) = tau s.σ.symm s.keep_symm c • s.σ.symm (a : F)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, tau_spec])

theorem fwd_max (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    (V.max).comap V.ring.subtype ≤
      ((((HPlace.push s V).max).comap (HPlace.push s V).ring.subtype).comap (fwd s V)) := by
  intro a ha
  change V.1.valuation (a : F) < 1 at ha
  show (HPlace.push s V).1.valuation (s.σ (a : F)) < 1
  have h := (HPlace.push_lt_iff s V (s.σ (a : F)) 1).2 (by simpa using ha)
  simpa using h

theorem comap_push_max_le_comap_bwd (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    ((HPlace.push s V).max).comap (HPlace.push s V).ring.subtype ≤
      ((V.max).comap V.ring.subtype).comap (bwd s V) := by
  intro b hb
  change (HPlace.push s V).1.valuation (b : F) < 1 at hb
  show V.1.valuation (s.σ.symm (b : F)) < 1
  have h := (HPlace.push_lt_iff s V (b : F) 1).1 (by simpa using hb)
  simpa using h

noncomputable def resEquiv (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((HPlace.push s V).ring ⧸ ((HPlace.push s V).max).comap (HPlace.push s V).ring.subtype) where
  toFun := Submodule.mapQ _ _ (fwd s V) (fwd_max s V)
  invFun := Submodule.mapQ _ _ (bwd s V) (comap_push_max_le_comap_bwd s V)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
      congr 1; apply Subtype.ext; simp [fwd, bwd]
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
      congr 1; apply Subtype.ext; simp [fwd, bwd]
  map_add' x y := map_add _ x y

end PDeg

open PDeg in
theorem placeDegreeAutInvariant_holds : PlaceDegreeAutInvariant := by
  intro K F _ _ _ s V
  have hr := rank_eq_of_equiv_equiv (tau s.σ s.keep) (resEquiv s V) (tau_bij s)
    (fun r m => map_smulₛₗ (Submodule.mapQ _ _ (fwd s V) (fwd_max s V)) r m)
  unfold HPlace.deg Module.finrank
  exact congrArg Cardinal.toNat hr.symm

end B
end PadicSections
