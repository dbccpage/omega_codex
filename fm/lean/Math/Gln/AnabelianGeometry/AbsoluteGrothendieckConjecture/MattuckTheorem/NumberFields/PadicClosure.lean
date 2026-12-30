import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.NumberFields.GaloisOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CountableModels.Statement

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Polynomial Filter Topology AbsoluteGrothendieck.CurvePicardCorrespondences

theorem mattuck_padicClosure_of_descentTheorem (hD : DescentTheorem) : AbsoluteGrothendieck.CurveSpreadingOut.MattuckTheoremPadic := by
  intro q _ K _ _ _ l hl hlq Γ X ρ hM
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[q] K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ_[q]
  let e : K ≃ₐ[ℚ_[q]] PadicAlgCl q := IsAlgClosure.equiv ℚ_[q] K (PadicAlgCl q)
  let j : K →+* ℂ_[q] := (algebraMap (PadicAlgCl q) ℂ_[q]).comp e.toRingEquiv.toRingHom
  have hj : ∀ c : K, j c = algebraMap (PadicAlgCl q) ℂ_[q] (e c) := fun _ => rfl
  letI : Algebra K ℂ_[q] := j.toAlgebra
  have := finiteIndex_of_isOpen_galois_subgroup Γ hM.1
  refine hD K ℂ_[q] X Γ (fun γ : Γ => (γ : K ≃ₐ[ℚ_[q]] K).toRingEquiv) ρ l hl (norm_prime_padicComplex_eq_one_of_ne hl hlq) hM.2.1
    (fun γ => ?_) (finite_orbit_of_model Γ X ρ hM) fun N 𝓤 c h1 hT => ?_
  · refine AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.ext_aut j (AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.dense j) _ fun c => ?_
    rw [hj, hj, norm_algebraMap_padicAlgCl_padicComplex, norm_algebraMap_padicAlgCl_padicComplex, ← norm_padicAlgCl_algEquiv ((e.symm.trans (γ : K ≃ₐ[ℚ_[q]] K)).trans e) (e c)]
    simp
  · refine exists_tendsto_padicComplex_of_natDegree_minpoly_le (Γ.index * N) 𝓤 (fun n => e (c n)) h1 fun n => ?_
    obtain ⟨T, hN, h⟩ := hT n
    rw [minpoly.algEquiv_eq]
    exact (natDegree_minpoly_le_index_mul_card Γ (c n) T fun g hg => h ⟨g, hg⟩).trans (Nat.mul_le_mul_left _ hN)

end AbsoluteGrothendieck.CurvePlaceCharts
