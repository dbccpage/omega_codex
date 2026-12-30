import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.UnramifiedProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.EpsilonConstituents
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condWF
open LocalCorrespondence (WD lf)
open ArtinGalois.Par

section loc
variable {x : LocalCorrespondence.LF}

theorem q0 (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := ArtinGaloisProofs.e_st.q_one_lt x
  exact_mod_cast (by omega : x.q ≠ 0)

theorem eps_ne {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : LocalCorrespondence.IsEps a ε) (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) (Φ : x.W)
    (s : ℂ) : V.eps ε Φ D.ψ s ≠ 0 := by
  unfold WD.eps
  refine mul_ne_zero ?_ ?_
  · rw [← LocalCorrespondence.LocalFieldBasicFacts.tr_tw]; exact hE.ne x D n _
  · obtain ⟨b, hb, h⟩ := ArtinGaloisProofs.e_st.ratio_mono V Φ
    have e := h s
    beta_reduce at e
    rw [e]
    refine mul_ne_zero hb ?_
    rw [Complex.cpow_def_of_ne_zero (q0 x)]
    exact Complex.exp_ne_zero _

def IsLevelZeroAdditiveCharacter (D : LocalCorrespondence.Ms x) : Prop := ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0

theorem aW_le_of_mono_eps {ε : LocalCorrespondence.EpsilonFactorFunction} {n : ℕ} (V : WD x n) (D : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hD : IsLevelZeroAdditiveCharacter D) (c : ℕ) (h : ArtinGaloisProofs.e_st.Mono x.q (fun s => V.eps ε Φ D.ψ s) c) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V ≤ c := by
  obtain ⟨b, -, hb⟩ := h
  apply Nat.sInf_le
  exact ⟨D, Φ, b, hΦ, hD, fun s => by have e := hb s; beta_reduce at e; rw [e, Int.cast_natCast]⟩

theorem mono_of_eq {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : LocalCorrespondence.IsEps a ε) {n : ℕ} (V : WD x n) (D : LocalCorrespondence.Ms x) (Φ : x.W)
    (b : ℂ) (c : ℕ) (h : ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))) :
    ArtinGaloisProofs.e_st.Mono x.q (fun s => V.eps ε Φ D.ψ s) c := by
  refine ⟨b, ?_, fun s => by show V.eps ε Φ D.ψ s = _; rw [h s, Int.cast_natCast]⟩
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  exact h0 ▸ eps_ne hE D V Φ 0

theorem aW_eq_zero_of_not_exists_cond0 {ε : LocalCorrespondence.EpsilonFactorFunction} (hex : ¬ ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W), LocalCorrespondence.LF.deg Φ = -1 ∧ IsLevelZeroAdditiveCharacter D) {n : ℕ}
    (V : WD x n) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = 0 := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  rw [Nat.sInf_eq_zero]
  right
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨D, Φ, b, hΦ, hD, -⟩
  exact hex ⟨D, Φ, hΦ, hD⟩

theorem mono_shift {q : ℕ} (hq : 1 < q) {f : ℂ → ℂ} {F : ℤ} (h : ArtinGaloisProofs.e_st.Mono q f F) (c : ℂ) :
    ArtinGaloisProofs.e_st.Mono q (fun s => f (s + c)) F := by
  obtain ⟨b, hb, h⟩ := h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨b * (q : ℂ) ^ (-((F : ℂ) * c)), mul_ne_zero hb ?_, fun s => ?_⟩
  · rw [Complex.cpow_def_of_ne_zero q0]; exact Complex.exp_ne_zero _
  · show f (s + c) = _
    rw [h, mul_assoc, ← Complex.cpow_add _ _ q0]
    congr 2
    ring

theorem isSum_twist_zero {k n : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {z : Fin k → ℂ} {V : WD x n}
    (h : WD.IsSum U z V) : WD.IsSum (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (U i) (z i)) 0 V := by
  obtain ⟨hn, j, hj, hρ⟩ := h
  refine ⟨hn, j, hj, fun i => ⟨(hρ i).1, fun w => ?_⟩⟩
  rw [(hρ i).2 w, Pi.zero_apply, ArtinGaloisProofs.e_s4.norm_character_zero, one_smul, ArtinGaloisProofs.e_s4.rho_norm_twist_apply, Matrix.mul_smul]

theorem epsilon_eq_prod_of_isSum {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hE : LocalCorrespondence.IsEps a ε) (D : LocalCorrespondence.Ms x) {Φ : x.W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {k n : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {z : Fin k → ℂ} {V : WD x n}
    (h : WD.IsSum U z V) (s : ℂ) : V.eps ε Φ D.ψ s = ∏ i, (U i).eps ε Φ D.ψ (s + z i) := by
  have h0 := isSum_twist_zero h
  rw [ArtinGaloisProofs.e_s4.eps_isSum hE D h0 ?_ s]
  · exact Finset.prod_congr rfl fun i _ => (ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ (U i) (z i) s).2
  · exact (ArtinGaloisProofs.e_ranks.tr_sum h0).2.trans
      (Finset.sum_congr rfl fun i _ => funext fun w => by simp [ArtinGaloisProofs.e_s4.norm_character_zero])

end loc

section glob
variable {F : Type} [Field F] [NumberField F]

theorem mono_form {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    {f : RamanujanSelberg.Form F} {φ : Fam F} (hf : OfForm r f φ) (v : RamanujanSelberg.Pl F) (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hD : IsLevelZeroAdditiveCharacter D) :
    ArtinGaloisProofs.e_st.Mono (lf v).q (fun s => (φ.fin v).eps ε Φ D.ψ s) (ArtinGalois.AutomorphicAnalyticInputs.aExp f v) := by
  obtain ⟨b, hb⟩ := hT.condEps a ε r hL F f φ v D Φ 0 hf hΦ hD
  apply mono_of_eq hL.2.1 _ D Φ b
  intro s
  rw [hb s, show ((RamanujanSelberg.q v : ℝ) : ℂ) = ((lf v).q : ℂ) from Complex.ofReal_natCast _]
  push_cast
  ring_nf

theorem aW_fin_le_aExp_of_ofForm {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    {f : RamanujanSelberg.Form F} {φ : Fam F} (hf : OfForm r f φ) (v : RamanujanSelberg.Pl F) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin v) ≤ ArtinGalois.AutomorphicAnalyticInputs.aExp f v := by
  by_cases hex : ∃ (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W), LocalCorrespondence.LF.deg Φ = -1 ∧ IsLevelZeroAdditiveCharacter D
  · obtain ⟨D, Φ, hΦ, hD⟩ := hex
    exact aW_le_of_mono_eps _ D Φ hΦ hD _ (mono_form hL hT hf v D Φ hΦ hD)
  · rw [aW_eq_zero_of_not_exists_cond0 hex]; exact Nat.zero_le _

theorem sum_le {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    (S : RamanujanSelberg.RealIsobaricSum F) (θ : Fin S.r → Fam F) (hθ : ∀ i, OfForm r (S.f i) (θ i)) (ψ : Fam F)
    (hs : ∀ v, WD.IsSum (fun i => (θ i).fin v) (fun i => (S.x i : ℂ)) (ψ.fin v)) (v : RamanujanSelberg.Pl F)
    {m : ℕ} (c : Fin m → Fin S.r) (hc : Function.Injective c) (φ : Fin m → Fam F)
    (hφ : ∀ i, OfForm r (S.f (c i)) (φ i)) :
    ∑ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin v) ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin v) := by
  by_cases hex : ∃ (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W), LocalCorrespondence.LF.deg Φ = -1 ∧ IsLevelZeroAdditiveCharacter D
  · obtain ⟨D, Φ, hΦ, hD⟩ := hex
    have hq := ArtinGaloisProofs.e_st.q_one_lt (lf v)
    have hM : ∀ (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W), LocalCorrespondence.LF.deg Φ = -1 → IsLevelZeroAdditiveCharacter D →
        ArtinGaloisProofs.e_st.Mono (lf v).q (fun s => (ψ.fin v).eps ε Φ D.ψ s)
          (∑ j, (ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v : ℤ)) := by
      intro D Φ hΦ hD
      obtain ⟨b, hb, h⟩ := ArtinGaloisProofs.e_st.mono_prod hq Finset.univ
        (fun j s => ((θ j).fin v).eps ε Φ D.ψ (s + S.x j)) (fun j => (ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v : ℤ))
        (fun j => mono_shift hq (mono_form hL hT (hθ j) v D Φ hΦ hD) _)
      refine ⟨b, hb, fun s => ?_⟩
      have e := h s
      beta_reduce at e ⊢
      rw [← e, epsilon_eq_prod_of_isSum hL.2.1 D hΦ (hs v) s]
    have hA : ∑ j, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin v) := by
      unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
      apply le_csInf
      · obtain ⟨b, -, h⟩ := hM D Φ hΦ hD
        refine ⟨∑ j, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v, D, Φ, b, hΦ, hD, fun s => ?_⟩
        have e := h s
        beta_reduce at e
        rw [e]
        push_cast
        rfl
      · rintro c ⟨D', Φ', b, hΦ', hD', hb⟩
        have h1 := mono_of_eq hL.2.1 _ D' Φ' b c hb
        have h2 := hM D' Φ' hΦ' hD'
        have e := ArtinGaloisProofs.e_st.mono_uniq hq h1 h2
        have e2 : ((∑ j, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v : ℕ) : ℤ) = (c : ℤ) := by push_cast; exact e.symm
        exact_mod_cast e2.le
    calc ∑ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin v) ≤ ∑ i, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f (c i)) v :=
          Finset.sum_le_sum fun i _ => aW_le_of_mono_eps _ D Φ hΦ hD _ (mono_form hL hT (hφ i) v D Φ hΦ hD)
      _ = ∑ j ∈ Finset.univ.map ⟨c, hc⟩, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ j, ArtinGalois.AutomorphicAnalyticInputs.aExp (S.f j) v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := hA
  · simp [aW_eq_zero_of_not_exists_cond0 hex]

end glob
end ArtinGaloisProofs.condWF
