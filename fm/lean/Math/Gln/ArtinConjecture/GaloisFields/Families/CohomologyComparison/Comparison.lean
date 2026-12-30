import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.TrivialLocalElement
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.TrivialHeckeOperator
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCohomologyComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain

theorem not_in_union_levelZero_of_not_in {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  have h : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0 : Set (RamanujanSelberg.Pl D.F)) = ↑D.S0 := by simp [Datum.AuxiliaryPlaceSet₂]
  rw [h]
  exact hw

theorem _root_.ArtinGalois.Fam.h9CmpN3_holds : ArtinGalois.Fam.H9CmpN3 := by
  unfold ArtinGalois.Fam.H9CmpN3
  intro hQ hT B D c W0 C hOK hS χ f0 s hδ hor hEv hx A hA
  obtain ⟨x, hxZ, hxB, hxT⟩ := hx
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, he, hρ, hLev, g, hg0, hgB, hgT⟩ :=
    hQ B D c W0 C hOK hS χ f0 hδ hor hEv
  obtain ⟨E, hE, hEH⟩ := hT B D V Vp σ ρ e he hρ U D.β
  refine ⟨wt, V, i1, i2, σ, U, Uw, hwt, hLev, ?_⟩
  intro hbot
  have hmem : E (g x) ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ {w | D.LiesAbovePlaceSet₂ D.S0 w} A D.β := by
    simp only [ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂, Submodule.mem_iInf]
    intro w hw j ϖ hϖ t ht φ hφ
    by_cases hj : (j : ℕ) = 0
    · rw [hj] at ht
      have ht1 : t = 1 := loc_zero D w ϖ t ht
      subst ht1
      apply Submodule.mem_iSup_of_mem 1
      rw [LinearMap.mem_ker, hj, ev_zero, pow_one, LinearMap.sub_apply, hecke_one_acts_trivially D U σ φ hφ, one_smul,
        Module.End.one_apply, sub_self]
    · have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
      have hjN : (j : ℕ) ≤ D.N := Nat.lt_succ_iff.mp j.2
      have hwG := not_in_union_levelZero_of_not_in D w hw
      obtain ⟨k, hk⟩ := hxT ⟨w, hwG⟩ j hj0 hjN
      obtain ⟨φp, hφp, hEφ⟩ := hEH t φ hφ
      have hZ := hgT ⟨w, hwG⟩ j hj0 hjN ϖ hϖ t ht φp hφp
      obtain ⟨-, hgk⟩ := pow_mat _ _ g (EndHRc D U ρ φp D.β) hZ (s w j) k x hxZ
      have hP := pow_semi E (EndHRc D U ρ φp D.β) (ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U σ φ D.β) hEφ (s w j) k (g x)
      apply Submodule.mem_iSup_of_mem k
      rw [LinearMap.mem_ker, (hA w hw).2 j hj0 hjN]
      have hc : (B.iC (s w j) : ℂ) = (B.iC : Ql B.p →+* ℂ) (s w j) := rfl
      rw [hc, hP, ← hgk, hgB _ hk, map_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : g x = 0 := hE (by rw [hmem, map_zero])
  exact hxB (hg0 x hxZ h0)

end ArtinGaloisProofs.HeckeCohomologyComparison
