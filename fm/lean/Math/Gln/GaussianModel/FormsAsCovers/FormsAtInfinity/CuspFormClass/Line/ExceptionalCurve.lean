import Gln.GaussianModel.FormsAsCovers.NearClass.CycleDegrees.Cycles

namespace FormsAsCovers.Infinity.True

open Filter Topology Finset Tests Tests.Space Tests.Sheaves Near Near.Cross
open MvPolynomial (X)

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Tests.Space P} {W B z Ω : P → ℝ}

theorem res_node (dW : W ∈ Y.Div) (dz : z ∈ Y.Div) (pW : 0 ≤ W) (pz : 0 ≤ z) (fW : X W ∈ Y.null (W ⊓ z)) (fz : X z ∈ Y.null (W ⊓ z)) :
    ∀ᶠ T in Y.rich, ∀ (O : T.Formal z) a t, T.IsTest (T.LiesOn (W ⊓ z)) a t → O.res z (T.res W t) = -O.res (W ⊓ z) (T.op (X (W ⊓ z)) t) := by
  have dm := inf_div dW dz
  filter_upwards [eventually_div dW, eventually_div dz, eventually_div dm, eventually_null fW dm, eventually_null fz dm, eventually_inf dW dz,
    eventually_inf (sub_mem dW dm) (sub_mem dz dm)] with T mW mz mm fW fz inf apart O a t test
  have eW : T.Eff W := ⟨mW, pW⟩
  have em : T.Eff (W ⊓ z) := ⟨mm, le_inf pW pz⟩
  have e₁ : T.Eff (W - W ⊓ z) := ⟨sub_mem mW mm, sub_nonneg.2 inf_le_left⟩
  have e₂ : T.Eff (z - W ⊓ z) := ⟨sub_mem mz mm, sub_nonneg.2 inf_le_right⟩
  have bm : Below (W ⊓ z) z := .of_le em.2 inf_le_right
  have b₂ : Below (z - W ⊓ z) z := .of_le e₂.2 (sub_le_self _ em.2)
  have q := T.thick_liesOn z
  have add : T.Additive (fun N => T.LiesOn z N ∧ T.LiesOn W N) t := test.additive.mono fun _ h => inf _ h.2 h.1
  have split := O.in_self.res_add q (q.additive_res eW add) em e₂ bm b₂
  rw [add_sub_cancel] at split
  rw [split, O.in_self.res_congr q em bm (s := 0) fun N _ on => ((thick_liesOn _).res_eq_op eW test.additive on).trans (fW test on), map_zero, zero_add,
    O.in_self.res_congr q e₂ b₂ (s := T.res (W ⊓ z) t) fun N x on => ?_, O.res_res e₂ em b₂ bm, ← map_neg]
  · refine O.in_self.res_congr q em bm fun N _ on => ?_
    rw [(thick_liesOn _).res_eq_op e₂ test.additive on, Pi.neg_apply, eq_neg_iff_add_eq_zero, ← (thick_liesOn _).op_X_add test.additive on e₂.1 mm, sub_add_cancel, fz test on]
  have := q.res_add em e₁ (t := t) (by rwa [add_sub_cancel]) x
  rw [add_sub_cancel] at this
  rw [this, (thick_liesOn _).res_congr e₁ (t := t) (s := 0) (fun N x y => ?_) on, map_zero, Pi.zero_apply, add_zero]
  have zero := (apart N y x).mass_eq (by rw [← inf_sub, sub_self])
  exact test.additive.zero ((thick_liesOn _).zero zero) zero

theorem exists_node {A : Tests.Atlas Y k Λ ι L} (N : A.Net) {H m S g} (bounded : N.Bounded H m) (h : IsCrossing Y W B z Ω) (flat : X W ∈ Y.null (W ⊓ z))
    (deep : ∀ p, 0 < z p → z p < W p → B p = z p) (b : A.Admits S (W ⊓ z) 1) (main : ∀ i p, 0 < (A.patch i).e p → 0 ≤ (A.patch i).main p) :
    ∃ G : ℕ → Fin k × Fin k → P → ℝ, (∀ l x, G l x ∈ Y.Div ∧ 0 ≤ G l x ∧ G l x ≤ W ⊓ z) ∧ (N.Rapid S g → Y.Formally z Ω W fun T F => F.In (T.LiesOn (W ⊓ z)) →
      ∀ O : T.Formal z, F.cone z = T.cone W (O.cone z) → ∀ a t, T.IsTest (T.LiesOn (W ⊓ z)) a t →
      (∀ l x, O.res (G l x) (T.op ((A.patch (N.chart l)).form (A.weight (N.chart l) (N.part l * g)) x.1 x.2) (T.op (X (W ⊓ z)) t)) = 0) →
        F.signed B (T.act (T.todd W) (N.test T g (W ⊓ z) t)) = 0) := by
  have pos l := le_inf b.nonneg (A.patch (N.chart l)).isLabel.nonneg
  choose G split using fun l => (A.patch (N.chart l)).exists_split (inf_div b.div (A.patch _).isLabel.div) (pos l) (.of_le (pos l) inf_le_right)
  refine ⟨G, fun l x => ⟨(split l).div x, (split l).nonneg x, (single_le_sum (fun x _ => (split l).nonneg x) (mem_univ x)).trans ((split l).sum.trans_le inf_le_left)⟩, fun r => ?_⟩
  obtain ⟨⟨dW, pW⟩, ⟨dz, pz⟩, big, sB, concavity, fB, fz⟩ := h
  have sz : z ∈ Y.small .univ Ω := mem_small.2 ⟨dz, big⟩
  have rel := isRel (Y := Y) (z := Ω) (inf_div (sub_mem dW dz) dz)
  have same : (1 : Tests.Poly P) • Y.rel Ω ((W - z) ⊓ z) B = (1 : Tests.Poly P) • Y.rel Ω ((W - z) ⊓ z) z := by
    rw [← sub_add_cancel B z, rel.add (sub_mem sB sz) sz, smul_add, rel.null (sub_mem sB sz) (null_empty fun p q => ?_), zero_add]
    simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, sub_pos, Pi.abs_apply, abs_pos, sub_ne_zero] at q
    exact q.2 (deep p q.1.2 q.1.1)
  refine (formally_of_deep dW pW dz pz sB sz fB fz).mp ?_
  filter_upwards [smul_rel_eq.1 same, res_node dW dz pW pz flat fz, N.isTest bounded b concavity r, eventually_div dW,
    Number.hasSum_cycles N bounded b concavity r b.div b.nonneg le_rfl (fun _ _ => le_rfl) (.of_le b.nonneg le_rfl) split fun l => ⟨b.div, inf_le_left, 1, zero_le_one, fun p q ne => by
      have x := (b.patch (N.part_smooth l r.smooth) (N.part_core l g) ((Function.support_mul_subset_right ..).trans r.support)).le p q ne
      have y := main _ p q
      rw [Pi.inf_apply (W ⊓ z)]; clear * - x y; grind⟩] with T same node far mW sum F eq on O cone a t test zero
  obtain ⟨E, far⟩ := far
  replace far := (far a t test).2
  obtain ⟨c, s⟩ := (thick_liesOn _).exists_act far (T.todd W)
  rw [eq _ _ _ _ s s fun F on => by simpa using same F on _ _ (s.mono fun _ m => m.mono fun p _ => min_le_min (sub_le_self _ (pz p)) le_rfl),
    on.signed_nonneg (thick_liesOn _) s.additive pz, Formal.res_apply, cone, ← Module.End.mul_apply, ← map_mul, ← act_res_apply ⟨mW, pW⟩, ← Formal.res_apply, node O _ _ far,
    neg_eq_zero]
  let O' := O.mono (.of_le b.nonneg inf_le_right)
  have := sum O' O'.in_self a t (T.log (W ⊓ z)) test
  rw [← op_X, O'.in_self.signed_nonneg (thick_liesOn _) ((thick_liesOn _).additive_op far.additive _) b.nonneg] at this
  exact this.unique (hasSum_zero.congr_fun fun l => sum_eq_zero fun x _ => zero l x)

end FormsAsCovers.Infinity.True
