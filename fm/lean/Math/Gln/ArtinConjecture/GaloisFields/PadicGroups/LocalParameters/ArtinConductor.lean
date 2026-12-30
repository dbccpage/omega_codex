import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.SummandsUpperBound
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sumB
open LocalCorrespondence (WD lf)

variable {x : LocalCorrespondence.LF}

theorem level0 (D : LocalCorrespondence.Ms x) (hD : ArtinGaloisProofs.condWF.IsLevelZeroAdditiveCharacter D) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 :=
  ⟨(hD 0).2 le_rfl, fun d hd => (hD d).1 hd⟩

theorem cond_uniq {n : ℕ} {V : WD x n} {f g : ℕ} (hf : WeilDeligneDictionary.IsCond V f) (hg : WeilDeligneDictionary.IsCond V g) : f = g := by
  obtain ⟨⟨L, hL⟩, h1⟩ := hf
  have e := (h1 L hL).symm.trans (hg.2 L hL)
  exact_mod_cast e

theorem mono_cond (hC : WeilDeligneDictionary.Conductors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (D : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hD : ArtinGaloisProofs.condWF.IsLevelZeroAdditiveCharacter D) {n : ℕ} (V : WD x n) :
    ∃ f : ℕ, WeilDeligneDictionary.IsCond V f ∧ ArtinGaloisProofs.e_st.Mono x.q (fun s => V.eps ε Φ D.ψ s) f := by
  obtain ⟨f, c, hf, hc, he⟩ := (hC.2.2 a ε r hL).1 x D n V Φ 0 hΦ (level0 D hD)
  refine ⟨f, hf, c, hc, fun s => ?_⟩
  show V.eps ε Φ D.ψ s = _
  rw [he s]
  simp

theorem conductorExponent_eq_artinConductor₂ (hC : WeilDeligneDictionary.Conductors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (D : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hD : ArtinGaloisProofs.condWF.IsLevelZeroAdditiveCharacter D) {n : ℕ} (V : WD x n)
    (f : ℕ) (hf : WeilDeligneDictionary.IsCond V f) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = f := by
  obtain ⟨g, hg, hm⟩ := mono_cond hC hL D Φ hΦ hD V
  rw [cond_uniq hf hg]
  apply le_antisymm
  · exact ArtinGaloisProofs.condWF.aW_le_of_mono_eps V D Φ hΦ hD g hm
  · unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
    apply le_csInf
    · obtain ⟨b, -, h⟩ := hm
      exact ⟨g, D, Φ, b, hΦ, hD, fun s => by have e := h s; beta_reduce at e; rw [e, Int.cast_natCast]⟩
    · rintro c ⟨D', Φ', b, hΦ', hD', hb⟩
      have h1 := ArtinGaloisProofs.condWF.mono_of_eq hL.2.1 V D' Φ' b c hb
      obtain ⟨g', hg', h2⟩ := mono_cond hC hL D' Φ' hΦ' hD' V
      have e := ArtinGaloisProofs.e_st.mono_uniq (ArtinGaloisProofs.e_st.q_one_lt x) h1 h2
      have e2 : c = g' := by exact_mod_cast e
      rw [e2, cond_uniq hg hg']

theorem conductorExponent_isSum_eq_sum (hC : WeilDeligneDictionary.Conductors) : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
    ∀ (x : LocalCorrespondence.LF) (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)) (N : ℕ) (U : WD x N), WD.IsSum V 0 U →
      ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = ∑ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V i) := by
  intro a ε r hL x k d V N U hS
  by_cases hex : ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W), LocalCorrespondence.LF.deg Φ = -1 ∧ ArtinGaloisProofs.condWF.IsLevelZeroAdditiveCharacter D
  · obtain ⟨D, Φ, hΦ, hD⟩ := hex
    have hq := ArtinGaloisProofs.e_st.q_one_lt x
    choose f hf hm using fun i => mono_cond hC hL D Φ hΦ hD (V i)
    obtain ⟨g, hg, hmU⟩ := mono_cond hC hL D Φ hΦ hD U
    have hP := ArtinGaloisProofs.e_st.mono_prod hq Finset.univ (fun i s => (V i).eps ε Φ D.ψ s) (fun i => (f i : ℤ)) hm
    have hP' : ArtinGaloisProofs.e_st.Mono x.q (fun s => U.eps ε Φ D.ψ s) (∑ i, (f i : ℤ)) := by
      obtain ⟨b, hb, h⟩ := hP
      refine ⟨b, hb, fun s => ?_⟩
      have e := h s
      beta_reduce at e ⊢
      rw [← e, ArtinGaloisProofs.condWF.epsilon_eq_prod_of_isSum hL.2.1 D hΦ hS s]
      simp
    have e := ArtinGaloisProofs.e_st.mono_uniq hq hmU hP'
    rw [conductorExponent_eq_artinConductor₂ hC hL D Φ hΦ hD U g hg,
      Finset.sum_congr rfl fun i _ => conductorExponent_eq_artinConductor₂ hC hL D Φ hΦ hD (V i) (f i) (hf i)]
    exact_mod_cast e
  · simp [ArtinGaloisProofs.condWF.aW_eq_zero_of_not_exists_cond0 hex]

end ArtinGaloisProofs.sumB
