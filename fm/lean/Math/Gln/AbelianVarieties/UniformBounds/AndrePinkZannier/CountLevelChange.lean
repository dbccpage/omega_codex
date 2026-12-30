import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.AtypicalForm.OptimalEquations

set_option autoImplicit false
noncomputable section
open SiegelZilberPink SiegelEffective SiegelEffective.U MvPolynomial

theorem AndrePinkZannierTheory.P.levelChangeOfCuts_holds (pas : AndrePinkZannierTheory.QuotientPassage) (int : SiegelEffective.U.LevelRatioIntegrality) (f : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.LevelChangeOfCuts := by
  intro g h N lN lN' s hs M δ ω R Γ V lM d ov hV hcut few bR m1 m2 m3
  classical
  choose ι hι using (int g M N lN.1.1 (dvd_trans (by norm_num) lM.1.2.1) d).1
  have e : ∀ τ, thetaNull₂ N τ ∘ ι = thetaNull₂ M τ := fun τ => _root_.funext fun c => (hι c τ).symm
  obtain ⟨hfin, hn, hd⟩ := few (by
    obtain ⟨𝒢, a, rfl⟩ := hcut
    refine ⟨rename ι '' 𝒢, Set.forall_mem_image.2 fun P m => ⟨(a P m).1.imp fun k o => ⟨o.1, o.2.rename_isHomogeneous⟩,
      fun _ => trivial⟩, Set.ext fun τ => and_congr_right fun _ => ?_⟩
    rw [Set.forall_mem_image]
    simp only [eval_rename, e])
  have hq := fun W' => (pas g h N lN lN' s hs Γ fun γ c => ov γ fun i j => (Int.natCast_dvd_natCast.2 d).trans (c i j)).2.2.2 V W' hV
  have hsub : {W | AndrePinkZannierTheory.OptimalAt Γ s V W} ⊆ orb Γ '' {W | AndrePinkZannierTheory.OpT N s V W} := fun W' hW' => (hq W' hW').1
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans hn).trans
    (((Nat.le_self_pow two_ne_zero _).trans m3).trans (le_tw 12 R)), fun W' hW' => SiegelEffective.X.cut_orb f lM.1 ov bR m1 m2 m3 hW'.1 fun j => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Set (Pt g)), ∀ W, W ∈ S ↔ AndrePinkZannierTheory.OpT N s V W ∧ dm N W = dim (forms Γ) W' :=
    ⟨hfin.toFinset.filter fun W => dm N W = dim (forms Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ S, DegSt Set.univ N (dim (forms Γ) W') ω W := fun W hW => ((hS W).1 hW).2 ▸ hd W ((hS W).1 hW).1
  choose! n P p0 p1 p2 p3 using fun W hW => hd' W hW (ι ∘ j)
  choose! k k1 k2 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ S, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod S P k k2⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (k1 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hS W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod, ← e]
    exact Finset.prod_eq_zero ((hS W).2 ⟨h1, h3⟩) (p3 W ((hS W).2 ⟨h1, h3⟩) τ h2)
