import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.GlobalFunction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalGlobalReps
open ArtinGalois.Fam NumberField IsDedekindDomain

variable {B : Base} {D : Datum B} {c : Coef B}

def IsGlobalCosetReps (hf : FiniteAdelicGL₁₁ D → c.O) (Rs : Finset (FiniteAdelicGL₁₁ D)) : Prop :=
  (∀ x ∈ Rs, hf x ≠ 0) ∧ ∀ y, hf y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D

variable {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {e : GL (Fin D.N) (w.adicCompletion D.K) → c.O}
include hw

lemma injOn_componentAt_of_isGlobalCosetReps {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : IsGlobalCosetReps (hfun w e) Rs) : Set.InjOn (atW D w) Rs := by
  intro x1 h1 x2 h2 h12
  have ok1 := (globalFunction_ne_zero_imp (hR.1 x1 h1)).1
  have ok2 := (globalFunction_ne_zero_imp (hR.1 x2 h2)).1
  obtain ⟨x, _, hu⟩ := hR.2 x2 (hR.1 x2 h2)
  have a1 : x1⁻¹ * x2 ∈ LocalLevelProductSet D := (mem_tameLevelSet_iff_ok_and_atW_mem hw _).2 ⟨isInLevelAwayFromPlace_mul (condition_inv ok1) ok2, by
    rw [map_mul, map_inv, h12, inv_mul_cancel]; exact one_mem_congruenceSubgroup w⟩
  have a2 : x2⁻¹ * x2 ∈ LocalLevelProductSet D := by rw [inv_mul_cancel]; exact one_mem_tameLevelSet
  exact (hu x1 ⟨h1, a1⟩).trans (hu x2 ⟨h2, a2⟩).symm

lemma localReps_of_globalReps {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : IsGlobalCosetReps (hfun w e) Rs) : IsLocalCosetReps e (Rs.image (atW D w)) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x0, h0, rfl⟩ := Finset.mem_image.1 hx
    exact (globalFunction_ne_zero_imp (hR.1 x0 h0)).2
  · have hly : hfun w e (localToAdelicGL₂ w y) ≠ 0 := by
      rw [heckeFun_eq_local_value e (ok_liftG hw y), componentAt_localToAdelicGL_same]; exact hy
    obtain ⟨x, ⟨hx, hxu⟩, hu⟩ := hR.2 _ hly
    refine ⟨atW D w x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · have := ((mem_tameLevelSet_iff_ok_and_atW_mem hw _).1 hxu).2
      rwa [map_mul, map_inv, componentAt_localToAdelicGL_same] at this
    · rintro x' ⟨hx', hx'u⟩
      obtain ⟨x2, h2, rfl⟩ := Finset.mem_image.1 hx'
      have ok2 := (globalFunction_ne_zero_imp (hR.1 x2 h2)).1
      have : x2⁻¹ * localToAdelicGL₂ w y ∈ LocalLevelProductSet D := (mem_tameLevelSet_iff_ok_and_atW_mem hw _).2 ⟨isInLevelAwayFromPlace_mul (condition_inv ok2) (ok_liftG hw y), by
        rw [map_mul, map_inv, componentAt_localToAdelicGL_same]; exact hx'u⟩
      rw [hu x2 ⟨h2, this⟩]

lemma globalReps_of_localReps {R : Finset (GL (Fin D.N) (w.adicCompletion D.K))} (hR : IsLocalCosetReps e R) :
    IsGlobalCosetReps (hfun w e) (R.image (localToAdelicGL₂ w)) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x0, h0, rfl⟩ := Finset.mem_image.1 hx
    rw [heckeFun_eq_local_value e (ok_liftG hw x0), componentAt_localToAdelicGL_same]; exact hR.1 x0 h0
  · obtain ⟨oky, hey⟩ := globalFunction_ne_zero_imp hy
    obtain ⟨x0, ⟨h0, h0u⟩, hu⟩ := hR.2 _ hey
    refine ⟨localToAdelicGL₂ w x0, ⟨Finset.mem_image_of_mem _ h0, ?_⟩, ?_⟩
    · exact (mem_tameLevelSet_iff_ok_and_atW_mem hw _).2 ⟨isInLevelAwayFromPlace_mul (condition_inv (ok_liftG hw x0)) oky, by
        rw [map_mul, map_inv, componentAt_localToAdelicGL_same]; exact h0u⟩
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, h1, rfl⟩ := Finset.mem_image.1 hx
      have := ((mem_tameLevelSet_iff_ok_and_atW_mem hw _).1 hxu).2
      rw [map_mul, map_inv, componentAt_localToAdelicGL_same] at this
      rw [hu x1 ⟨h1, this⟩]

lemma sum_transfer {M : Type} [AddCommMonoid M] {Rs : Finset (FiniteAdelicGL₁₁ D)} (hR : IsGlobalCosetReps (hfun w e) Rs)
    (f : GL (Fin D.N) (w.adicCompletion D.K) → M) :
    ∑ x ∈ Rs, f (atW D w x) = ∑ x ∈ Rs.image (atW D w), f x :=
  (Finset.sum_image (injOn_componentAt_of_isGlobalCosetReps hw hR)).symm

end ArtinGaloisProofs.BernsteinLocalGlobalReps
