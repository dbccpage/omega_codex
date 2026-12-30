import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Tests.Hecke Filter NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)

variable {P : Type} [Divisors P] {Z Z' U J J' : P → ℝ} {d : ℕ} [NeZero d]

variable (Z Z' U J J' d) in
def Same (Φ Φ' : Operator P) : Prop := ∀ᶠ T in theories P d, ∀ ⦃a a' χ χ'⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z') a' χ' →
  (∀ M, T.LiesOn U M → χ (T.cone J M) = χ' (T.cone J' M)) → ∀ M, T.LiesOn U M → Φ T χ (T.cone J M) = Φ' T χ' (T.cone J' M)

theorem Same.comp {Φ Φ' Ψ Ψ'} (h : Same Z Z' U J J' d Φ Φ') (k : Same Z Z' U J J' d Ψ Ψ') (a : IsLocal Z d Ψ) (b : IsLocal Z' d Ψ') :
    Same Z Z' U J J' d (fun T χ => Φ T (Ψ T χ)) fun T χ => Φ' T (Ψ' T χ) := by
  filter_upwards [h, k, a.bound, b.bound] with T h k ⟨_, a⟩ ⟨_, b⟩ _ _ _ _ t t' e using h (a t) (b t') (k t t' e)

variable (Z U J) in
structure Crosses : Prop where
  div : J ∈ (whole P).Div
  nonneg : 0 ≤ J
  below : Below (J ⊓ U) Z

theorem Crosses.eventually (h : Crosses Z U J) (u : U ∈ (whole P).Div) : ∀ᶠ T in theories P d, T.Eff J ∧ ∀ M, T.LiesOn U M → T.LiesOn Z (T.cone J M) := eventually_theories_of_rich <| by
  filter_upwards [eventually_div h.1, eventually_inf h.1 u] with T j inf
  exact ⟨⟨j, h.2⟩, fun M m => (inf _ (liesOn_cone ⟨j, h.2⟩ M) ((thick_liesOn U).cone ⟨j, h.2⟩ m)).of_isBelow h.3⟩

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

variable (Z U pr σ) in
def IsOwn : Prop := ∃ m : ℕ, ∀ p s, 0 < Z p → |s - σ| ≤ 1 / 4 → 0 < graph (pr p).det s → U p ≤ m * graph (pr p).det s

namespace IsSpecial
variable (h : IsSpecial Z N pr) (w : IsShort f σ) (u : U ∈ (whole P).Div) (j : Crosses Z U J) (own : IsOwn Z U pr σ)
include h w u j own

theorem far_cone (K : Infinity.True.FiniteCharts N pr) (l) : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
    IsFar (K.patch (K.net.chart l)) T (K.atlas.weight (K.net.chart l) (K.net.part l * f)) U (fun M => χ (T.cone J M)) fun M => term K T f Z χ l (T.cone J M) := by
  obtain ⟨m, le⟩ := own
  have rest := sub_mem u (Submodule.smul_mem _ (m : ℝ) (outer_div (K.patch (K.net.chart l))))
  have zero := far_vanishes (d := d) h.1 (h.admits K (w.rapid K).1 (w.rapid K).2 l).choose_spec (inf_div h.1.div rest) m.cast_nonneg fun p q e z => by
    rw [show K.atlas.weight _ _ ((K.patch _).label p) = _ from Atlas.weight_eq (K.net.part_smooth l (w.rapid K).1) e] at z
    have a := (K.of_core e (K.net.part_core l f z)).1
    have b : _ = graph (pr p).det (spot (K.point _ p)) - _ := (K.isChart _).main e
    rw [Tube.view_zParameter, h.fibre.level p (lt_min_iff.1 q).1] at a
    have := le p (spot (K.point (K.net.chart l) p)) (lt_min_iff.1 q).1 (w.2 (right_ne_zero_of_mul z)) (((pr p).chain.fibreWeight_nonneg N).trans_lt (h.fibre.lt_graph K e))
    refine inf_le_right.trans ?_
    dsimp
    grw [this, ← le_outer, a, b]; linarith
  filter_upwards [h.terms K w, j.eventually u, zero, eventually_theories_of_rich (eventually_inf h.1.div rest)] with T ⟨_, _, k⟩ ⟨e, on⟩ zero inf a χ t
  replace k := (k l t).1
  refine ⟨fun _ _ _ x a b c => k.1 (T.cone_ext e x) (on _ a) (on _ b) (on _ c),
    fun x y => (k.cycle (on _ x) ((thick_liesOn _).cone e y)).trans (act_comp_cone e _).symm, m, fun M y => ?_⟩
  have x := on M (y.mono fun p _ => sub_le_self _ (mul_nonneg m.cast_nonneg (outer_nonneg _ p)))
  exact zero t k _ x (inf _ x ((thick_liesOn _).cone e y))

variable (h' : IsSpecial Z' N pr) (j' : Crosses Z' U J') (own' : IsOwn Z' U pr σ)
include h' j' own'

theorem same : Same Z Z' U J J' d (fun T => test pr T f Z) fun T => test pr T f Z' := by
  filter_upwards [eventually_countable_forall.2 fun l => (h.far_cone (d := d) w u j own h.charts l).and <| (h'.far_cone w u j' own' h.charts l).and <|
    eventually_theories_of_rich (far_congr (h.charts.patch (h.charts.net.chart l)) u u)] with T k _ _ χ χ' t t' e M m
  rw [h.test_eq, h'.test_eq]
  exact tsum_congr fun l => (k l).2.2 ((k l).1 t) ((k l).2.1 t') (fun M m _ => e M m) M m m

theorem res_same : ∀ᶠ T in theories P d, ∀ ⦃a a' χ χ'⦄ ⦃c : ℝ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z') a' χ' →
    (∀ M, T.LiesOn U M → T.res J χ M = c * T.res J' χ' M) → ∀ M, T.LiesOn U M → T.res J (test pr T f Z χ) M = c * T.res J' (test pr T f Z' χ') M := by
  filter_upwards [h.same w u j own h' j' own', (h.isLocal w).act, (h'.isLocal w).act, j.eventually u, j'.eventually u] with T same a b x y _ _ χ χ' c t t' e M m
  have := same ((thick_liesOn Z).exists_act t (T.todd J)).choose_spec ((thick_liesOn Z').exists_act t' (c • T.todd J')).choose_spec (by simpa [res_apply] using e) M m
  rw [a t _ _ (x.2 M m), b t' _ _ (y.2 M m)] at this
  simpa [res_apply] using this

end IsSpecial
end FormsAsCovers.Summit.Fibres
