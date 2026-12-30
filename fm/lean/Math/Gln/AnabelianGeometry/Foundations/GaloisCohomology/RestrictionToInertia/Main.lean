import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.Decomposition
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.Assembly

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE KummerConstantField

theorem resOrbC_holds : FrobeniusPowerFixesPlacesAbove := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSP n hn b hb Om _ _ ep y ga hG
  have hp : p.Prime := Fact.out
  obtain ⟨hAC, hAlg, -, hy, -⟩ := hG.1
  obtain ⟨m, hm, hQm⟩ := card_pow p kk n hn
  have hQ : 2 ≤ Nat.card kk ^ n := by
    rw [hQm]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have : CharP (Cl K) p := charP_cl p kk
  have : IsAlgClosure K Om := ⟨hAC, hAlg⟩
  let e : Om ≃ₐ[K] Cl K := IsAlgClosure.equiv K Om (Cl K)
  have hy' : (e y) ^ (Nat.card kk ^ n - 1) = algebraMap K (Cl K) b := by
    rw [← map_pow, hy, AlgEquiv.commutes]
  obtain ⟨N₁, hN₁, hw'⟩ := resOrbB_cl p kk K hK S hSf hSP hm hQm hQ hb hy' (AlgEquiv.autCongr e ga)
  refine ⟨N₁, hN₁, fun w hw hS c hc => ?_⟩
  let w' : ValuationSubring (Cl K) := w.comap (e.symm : Cl K ≃ₐ[K] Om).toRingEquiv.toRingHom
  have hmem : ∀ x, x ∈ w' ↔ e.symm x ∈ w := fun x => ValuationSubring.mem_comap
  have hw'0 : w' ≠ ⊤ := by
    intro h
    apply hw
    rw [eq_top_iff]
    intro a _
    have : e a ∈ w' := by rw [h]; exact ValuationSubring.mem_top _
    rwa [hmem, AlgEquiv.symm_apply_apply] at this
  have hS' : w'.comap (algebraMap K (Cl K)) = w.comap (algebraMap K Om) := by
    ext a
    show algebraMap K (Cl K) a ∈ w' ↔ algebraMap K Om a ∈ w
    rw [hmem, AlgEquiv.commutes]
  have hc' : e c ∈ ConstantsAndKummerRootField p (e y) := by
    let I : IntermediateField K (Cl K) := (ConstantsAndKummerRootField p (e y)).toIntermediateField (K_mem p (e y))
    have hle : IntermediateField.adjoin K (e '' (kO Om p ∪ {y})) ≤ I := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, hx | hx, rfl⟩
      · obtain ⟨k, hk, hxk⟩ := hx
        have hk' : e x ∈ kSet (K := K) p := ⟨k, hk, by rw [← map_pow, hxk]⟩
        exact closureConstantField_le₂ p (e y) ((mem_closureConstantField_iff hp _).2 hk')
      · rw [Set.mem_singleton_iff.1 hx]
        exact y_mem p (e y)
    have h1 : e c ∈ IntermediateField.map (e : Om →ₐ[K] Cl K) (IntermediateField.adjoin K (kO Om p ∪ {y})) :=
      ⟨c, hc, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    exact hle h1
  have h := hw' w' hw'0 (by rw [hS']; exact hS) (e c) hc'
  rw [← map_pow, ← map_inv, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, hmem, hmem, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
  exact h

theorem res_holds : FrobeniusPowerResidueInclusion := res_of (resDec_of resOrbC_holds) resLocC_main

end LFunctionModPrime
end G
end PadicSections
