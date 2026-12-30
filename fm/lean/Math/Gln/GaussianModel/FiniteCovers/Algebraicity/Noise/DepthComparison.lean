import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TightLayers
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.LocalTerms
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre State Heights FinAb
variable {I : Index} {G : Type} {W : Ground G} {A B : FinAb I} [Group G] [Finite G] {v : I.P × G} {δ b g u : I.K}
  {Y P : (W.generic I).State A} {X N : (W.generic I).State B} {f : B.Hom A}

theorem Fibre.Flag.IsState.term_le {V V' : (W.generic I).Flag A} (h : V.IsState) (le : Flag.Mor (fun _ x => x) V V') (n : Y.Neutral) :
    V.term v δ Y.flag ≤ V'.term v δ Y.flag := by
  obtain ⟨b, e⟩ := Y.exists_graph_parts (.id A) ⊥
  have o (b) := (Flag.neutral_one (W := W) (Ω := A.toSpace) b).oplus (Flag.neutral_zero (Ω := A.toSpace))
  have m := (n.flag.oplus (neutral_bot (W := W) (A := A)).flag).move (Ω' := A.toSpace.prod A) fun i => gate (Hom.id A i)
  have p := Flag.le_term_add (v := v) (δ := δ) (Y := V.oplus V') m (o b)
  have q := Flag.le_term_add (v := v) (δ := δ) (Y := V.oplus V') (m.add (o b)) (o (-b))
  have r := Flag.term_move (v := v) (δ := δ) (Y := V.oplus V') (m := Y.flag.oplus (⊥ : (W.generic I).State A).flag)
    (Ω' := A.toSpace.prod A) fun i => gate (Hom.id A i)
  rw [show (V.oplus V').move (Ω' := A.toSpace.prod A) (fun i => gate (Hom.id A i)) = _ from le] at r
  have k (b) := (Flag.isState_one (φ := W.generic I) (A := A) 0).pair_add_one h b
  rw [e] at q
  rw [r] at p
  simp only [Flag.one_zero, zero_add, Flag.pair_comm _ V, Flag.pair_zero] at k
  simp only [Flag.term_oplus, Flag.pair_oplus, Flag.pair_zero, k b, k (-b), pull_id, State.map_id, inf_bot_eq, sup_bot_eq, flag_bot,
    Flag.term_zero] at p q
  linarith

namespace Laws
variable (L : Laws W) (good : v.1.Has L.Good)
include good

theorem exists_term_le (Y : (W.generic I).State A) (n : P.Neutral) :
    ∃ (ψ : Fibre I) (r : ∀ i, ((W.generic I).S i).Hom (ψ.S i)), Y.term v δ P ≤ (Y.red r).pair (P.red r) := by
  obtain ⟨z, s, n⟩ := n.flag
  have ex (i) : ∃ (S : System) (_ : S.Exact) (_ : Slices S) (r : W.toSystem.Hom S), L.Good (v.1.out i) →
      Av.J (L := W.L (A i)) (v.1.out i, v.2) (Y.flag.out i) ((Real.exp (δ.out i) : ℝ) • z i) ≤
        GaussianFoundations.Flag.pair (r.flag (Y.flag.out i)) (r.flag ((Real.exp (δ.out i) : ℝ) • z i)) + Real.exp (δ.out i) := by
    by_cases h : L.Good (v.1.out i)
    · simpa only [h, forall_const] using
        L.J_le_slices (v := (v.1.out i, v.2)) (Y.flag.out i) h (Av.neutral_dil (Real.exp_nonneg _) (n i)) (Real.exp_pos _)
    · exact ⟨_, W.exact, W.slices, .id W.exact, (absurd · h)⟩
  choose S e t r le using ex
  refine ⟨⟨S, e, t⟩, r, (Y.flag.is_out.term_out s v δ).le_of_near
    ((is_red (φ := W.generic I) (ψ := ⟨S, e, t⟩) r Y.flag.is_out).pair (is_red (φ := W.generic I) (ψ := ⟨S, e, t⟩) r s))
    (I.tame_const 1).div_U (Eventually.mono good fun i h => ?_)⟩
  rw [← add_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).2 ((le i h).trans_eq ?_)) (I.U_pos i).le
  rw [System.Hom.flag_dil, GaussianFoundations.Flag.pair_smul_right _ _ (Real.exp_nonneg _)]
  ring

theorem term_graph_le {m : (W.generic I).State (B.prod A)} (n : m.Neutral) (le : m ≤ map 1 ((Hom.id B).prod f)) (hP : P.IsSelfPairedStateNoise)
    (hX : X ≤ g • 1) (g0 : 0 ≤ g) (gb : g ≤ b) : (X.prod (b • P)).term v δ m ≤ (X.prod (g • P)).term v δ m := by
  let T := X.prod ((g • 1 : (W.generic I).State A).prod (b • P))
  let K : (W.generic I).State (A.prod A) := pull 1 ((Hom.id A).coprod (.id A)) ⊥
  have nK : K.Neutral := neutral_one.pull _ neutral_bot
  have top : ((g • 1 : (W.generic I).State A).prod (b • P)).term v δ K ≤ g * P.dim := by
    obtain ⟨ψ, r, h⟩ := L.exists_term_le (δ := δ) good ((g • 1 : (W.generic I).State A).prod (b • P)) nK
    have z : (⊥ : (W.generic I).State A).red r = ⊥ := (eq_of_dim_le bot_le (by simp)).symm
    refine h.trans ((pair_mono le_rfl (le_pull_iff.2 ⟨red_mono r pull_le, red_map_le r (le_pull_iff.1 le_rfl).2⟩)).trans_eq ?_)
    rw [z, red_one, ← subgroup_ker, red_prod, ← dim_inf, red_smul, red_smul, red_one, inf_comm, (hP.red r).smul_inf gb, dim_smul g0, dim_red]
  let j (h : (B.prod A).Hom A) : (B.prod A).Hom (B.prod (A.prod A)) := (Hom.fst B A).prod (Hom.prod (-h) (.snd B A))
  have e : m.map (j (f.comp (.fst B A))) = m.map (j (.snd B A)) := map_congr fun x h => by
    obtain ⟨x, -, rfl⟩ := mem_map.1 (le h)
    simp [j]
  have p := term_split (v := v) (δ := δ) (Y := X.prod (b • P)) (Y' := T) (f := j (f.comp (.fst B A))) (map_le_iff.2 fun x h => by
    rw [mem_prod] at h
    simpa [j, T, mem_prod, h] using map_le_smul_one hX f (app_mem_map f h.1)) n neutral_bot
  have q := term_split (v := v) (δ := δ) (Y := X.prod (g • P)) (Y' := T) (f := j (.snd B A)) (map_le_iff.2 fun x h => by
    rw [mem_prod] at h
    simpa [j, T, mem_prod, h] using ⟨State.smul_le_smul le_rfl hP.le_one h.2, State.smul_le_smul gb le_rfl h.2⟩) neutral_one
    (n.map (j (.snd B A)))
  have inj {h} {x y : (W.generic I).E (B.prod A)} (e : (j h).app x = (j h).app y) : x = y := by
    simp only [j, FinElements.prod_app, FinElements.pair_inj] at e
    exact FinElements.prod_ext e.1 e.2.2
  have one := le.trans (isSelfPairedNoise_one.map _).le_one
  rw [e, show m.pull _ ⊥ = ⊥ from le_bot_iff.1 fun x h => mem_bot.2 (inj ((mem_bot.1 (mem_pull.1 h).2).trans (Hom.app_zero _).symm))] at p
  rw [sup_eq_left.2 (map_mono one), show pull 1 _ (m.map _) = m from le_antisymm
    (fun x h => let ⟨y, k, e⟩ := mem_map.1 (mem_pull.1 h).2; inj e ▸ k) (le_pull_iff.2 ⟨one, le_rfl⟩)] at q
  have r := term_mono (v := v) (δ := δ) (Y := T) (neutral_one.map (j (.snd B A))) (neutral_one.prod nK) (map_le_iff.2 fun x h => by
    simp only [K, ← one_prod_one, mem_prod] at h ⊢
    simp [j, mem_prod, h, -State.one_prod_one])
  simp only [T, term_prod, term_one, term_bot, sup_bot_eq, dim_prod, dim_smul g0] at p q r
  linarith

theorem term_sub_le (l : Y.IsLayer u P) (hN : N.IsSelfPairedStateNoise) (n : N.Neutral) (g0 : 0 ≤ g) (f : B.Hom A) :
    g * (N.dim - (N.prod P).term v δ (N.map ((Hom.id B).prod f))) ≤
      ((((g + u) • N).prod Y).flag + (W.generic I).one _ (-u)).term v δ (N.prod (⊥ : (W.generic I).State A)).flag -
      ((((g + u) • N).prod Y).flag + (W.generic I).one _ (-u)).term v δ (N.map ((Hom.id B).prod f)).flag := by
  obtain ⟨b, hb⟩ := l.above_le
  have le : ((g + u) • N).prod Y ≤ (g • N).prod (max g b • P) + u • 1 := by
    rw [← one_prod_one, smul_prod, prod_add_prod, State.add_smul g0 l.pos.le]
    exact prod_mono (State.add_le_add le_rfl (State.smul_le_smul le_rfl hN.le_one))
      (above_le_iff.1 (hb.trans (State.smul_le_smul (le_max_right _ _) le_rfl)))
  have m := (le_iff_mor.1 le).sum (Flag.mor_one (a := -u) _ le_rfl)
  rw [flag_add, flag_smul_one l.pos.le, (isState _).add_one_add_one, add_neg_cancel, Flag.one_zero, add_zero] at m
  have up := (((isState _).add (Flag.isState_one _)).term_le (v := v) (δ := δ) m (n.map ((Hom.id B).prod f))).trans
    (L.term_graph_le good (n.map _) (map_mono hN.le_one) l.isSelfPairedNoise (State.smul_le_smul le_rfl hN.le_one) g0 (le_max_left _ _))
  rw [← smul_prod, smul_term g0] at up
  rw [mul_sub]
  refine sub_le_sub (le_of_eq_of_le ?_ Flag.pair_le_term) up
  rw [(isState _).pair_add_one (isState _)]
  change _ = State.pair _ _ + -u * State.dim _
  simp only [pair_prod, smul_pair (add_nonneg g0 l.pos.le), hN.pair_self, pair_bot, dim_prod, dim_bot]
  ring

end Laws
end FiniteCoverTheory.DivisibilityMarkings
