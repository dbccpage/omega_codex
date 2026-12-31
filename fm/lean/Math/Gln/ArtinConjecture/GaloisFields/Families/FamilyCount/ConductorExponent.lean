import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.EllipticComponents
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.HeckeCharacterUnique
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.RankOfTwist
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem sum_weights (Tw : Tower2 k) : ∑ τ : k →+* ℂ, ((Tw.l τ).map (fun m : ℤ => (m : ℂ))).sum = 0 := by
  let s : (k →+* ℂ) → ℂ := fun τ => ((Tw.l τ).map (fun m : ℤ => (m : ℂ))).sum
  have hs : ∀ τ, s ((starRingEnd ℂ).comp τ) = -s τ := by
    intro τ
    simp only [s, Tw.conj τ, Multiset.map_map, Function.comp_def, Int.cast_neg]
    rw [Multiset.sum_map_neg]
  let E : (k →+* ℂ) ≃ (k →+* ℂ) :=
    { toFun := fun τ => (starRingEnd ℂ).comp τ, invFun := fun τ => (starRingEnd ℂ).comp τ,
      left_inv := fun τ => by ext; simp, right_inv := fun τ => by ext; simp }
  have h1 : ∑ τ, s τ = ∑ τ, s (E τ) := (Equiv.sum_comp E s).symm
  have h2 : ∑ τ, s (E τ) = -∑ τ, s τ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun τ _ => hs τ
  show ∑ τ, s τ = 0
  have := h1.trans h2
  linear_combination this / 2

theorem member_normalizedAndRankLe (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) :
    IsNormalizedForm f := ⟨member_sph hm, by simp only [infinitesimalChar_of_member tr hm]; exact sum_weights Tw⟩

theorem member_aExp_out (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f)
    (v : RamanujanSelberg.Pl k) (hv : v ∉ Tw.S) : aExp f v = 0 :=
  ((tr.conductorInfCharCompat₂ k f (member_sph hm)).1 v).2 ⟨member_sph hm, f.φ, ArtinGaloisProofs.F8B_hk2.self_mem_formSpace (member_sph hm) f.cusp,
    f.cusp.ne, _, hm.2.2.1 ⟨v, hv⟩⟩

theorem member_aExp_f (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k}
    (hm : Tw.Member e t f) (v : RamanujanSelberg.Pl k) (hv : v ∈ Tw.Sf) : aExp f v ≤ Tw.e₀ := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := (hm.2.2.2.2 v hv).1
  exact (pr.tree.newform k f v Tw.e₀ (member_sph hm)).1
    ⟨ϖ, φ', hϖ, mem_space_of_sum_right_translates pr.sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs, hne, hfix⟩

theorem aW_eq_mul_of_ell (ep : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF}
    {n e : ℕ} (hn : n.Prime) (ho : Odd n) {σ : LocalCorrespondence.Irr x n} (hσ : ArtinGalois.EllipticPrimeRank.Ell e σ) {V : LocalCorrespondence.WD x n}
    (hi : LocalCorrespondence.WD.Iso (r x n σ) V) : weilDeligneArtinConductor ε V = n * e := by
  have := (ep a ε r hL x n e σ hn ho hσ.1 hσ).2.2.2.1
  rw [← this]
  exact (ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso hi).symm

theorem member_aExp_d (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat}
    {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (v : RamanujanSelberg.Pl k) (hv : v ∈ Tw.Sd) : aExp f v ≤ Tw.N * e := by
  apply Nat.sInf_le
  intro a ε r hL V hV
  obtain ⟨σ, hl, hi⟩ := hV
  have hell := (compEll pr k hk Tw e t f (member_n hm) hm v hv σ hl).1
  have hf := member_n hm
  have ho : Odd Tw.N := Tw.odd
  obtain ⟨n1, p1, φ1, c1⟩ := f
  simp only at hf σ hl hi hell V ⊢
  subst hf
  exact aW_eq_mul_of_ell pr.ellPar hL Tw.prime ho hell hi

end ArtinGaloisProofs.FamilyCount
