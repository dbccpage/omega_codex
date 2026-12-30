import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LinkedQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit MulOpposite Robustness.Values
open Summit.Near (EvenSiteBaseChange)
open Weak (ample)
open Summit.Model.Over (mem_step)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {P ι : Type} [Fintype ι] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} (𝕋 : EvenSiteBaseChange Y) {v : P → ℝ} {r ε : ℝ≥0∞} {T T' : Set Site}

local notation "𝕂" => 𝕋.base.C

structure IsFar (v : P → ℝ) (T : Set Site) (s : ι → Y.Ring) (c : ι → 𝕂) : Prop where
  mem (i) : s i ∈ Y.all.sec v
  unit : IsUnit (∑ i, 𝕋.change.hom (Y.fn (s i)) * emb 𝕂 _ (c i))
  far ⦃x⦄ : Lies T x → ∀ i, Commute (ev (c i)) x

variable {𝕋} {V W V' W' : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] [AddCommGroup W] [Module 𝕋.base.Cᵐᵒᵖ W] [AddCommGroup V'] [Module 𝕋.base.Cᵐᵒᵖ V']
  [AddCommGroup W'] [Module 𝕋.base.Cᵐᵒᵖ W'] (f : Y.Ring → V →ₗ[𝕋.base.Cᵐᵒᵖ] W)

theorem IsFar.mono {s} {c : ι → 𝕂} (h : IsFar 𝕋 v T s c) (l : T' ⊆ T) : IsFar 𝕋 v T' s c := ⟨h.1, h.2, fun _ k => h.3 (k.mono l)⟩

def spanned (u : Set V) (s : ι → Y.Ring) (c : ι → 𝕂) : Submodule 𝕂ᵐᵒᵖ W := span _ ((fun x => ∑ i, op (ev (c i)) • f (s i) x) '' u)

def Fills (v : P → ℝ) (U : Submodule 𝕂ᵐᵒᵖ V) (U₁ U₀ : Submodule 𝕂ᵐᵒᵖ W) (r : ℝ≥0∞) : Prop := ∃ u : Set V, u.Finite ∧ u ⊆ U ∧ ∃ T : Set Site, T.Countable ∧
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s⦄ ⦃c : ι → 𝕂⦄, IsFar 𝕋 v T s c → Rk U₁ (spanned f u s c ⊔ U₀) ≤ r

theorem exists_shrink {u : Set V} (fin : u.Finite) (v) (U : Submodule 𝕂ᵐᵒᵖ V) (pos : ε ≠ 0) : ∃ w : Set V, w.Finite ∧ w ⊆ U ∧ ∃ T : Set Site, T.Countable ∧
    ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s⦄ ⦃c : ι → 𝕂⦄, IsFar 𝕋 v T s c → Rk (spanned f u s c) (spanned f w s c) ≤ Rk (span _ u) U + ε := by
  have := fin.fintype
  let g := Free.comb (C := 𝕂) fun x : u => x.1
  obtain ⟨_, sub, ⟨t, rfl⟩, near⟩ := Rk.exists_fg_near (X := U.comap g) (Rk.ne_top _ ⊥) pos
  obtain ⟨T, cT, lies⟩ := exists_lies fun x : t => x.1
  refine ⟨g '' t, t.finite_toSet.image g, Set.image_subset_iff.2 (subset_span.trans sub), T, cT, fun ι _ s c k => ?_⟩
  let φ := Free.comb (C := 𝕂) fun x : u => ∑ i, op (ev (c i)) • f (s i) x
  refine (Rk.mono (X' := .map φ ⊤) (Y' := (span _ t).map φ) ?_ ?_).trans ((Rk.map_le ..).trans
    ((Rk.triangle ..).trans (add_le_add ((Rk.map_left g ⊤ U).ge.trans_eq ?_) (sup_bot_eq (span 𝕂ᵐᵒᵖ (t : Set (u → 𝕂))) ▸ near.le))))
  · rw [Submodule.map_top, Free.range_comb, spanned, Set.image_eq_range]
  · refine (Submodule.map_span_le ..).2 fun x m => subset_span ⟨_, ⟨x, m, rfl⟩, ?_⟩
    simp only [φ, g, Free.comb_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ← op_mul, (k.far ((lies.apply ⟨x, m⟩).apply _) _).eq]
    exact Finset.sum_comm
  rw [Submodule.map_top, Free.range_comb, Subtype.range_coe]

namespace Fills

variable {f} {f' : Y.Ring → V' →ₗ[𝕋.base.Cᵐᵒᵖ] W'} {U U' : Submodule 𝕋.base.Cᵐᵒᵖ V} {U₁ U₀ : Submodule 𝕋.base.Cᵐᵒᵖ W}

theorem iSup {A : ι → _} (h : ∀ i, Fills f v U (A i) U₀ r) : Fills f v U (⨆ i, A i) U₀ (Fintype.card ι * r) := by
  choose u fin sub T cT h using h
  exact ⟨⋃ i, u i, Set.finite_iUnion fin, Set.iUnion_subset sub, ⋃ i, T i, Set.countable_iUnion cT, fun _ _ s c k => (Rk.iSup_le_sum ..).trans ((Finset.sum_le_sum fun i _ =>
    (Rk.anti_right (sup_le_sup_right (Submodule.span_mono (Set.image_mono (Set.subset_iUnion u i))) _)).trans (h i (k.mono (Set.subset_iUnion T i)))).trans (by simp))⟩

variable (h : Fills f v U U₁ U₀ r)
include h

theorem mono {A₁ A₀ x} (l : U ≤ U') (k : U₀ ≤ A₀) (e : Rk A₁ U₁ + r ≤ x) : Fills f v U' A₁ A₀ x := let ⟨u, fin, sub, T, cT, h⟩ := h
  ⟨u, fin, sub.trans l, T, cT, fun _ _ _ _ far => (Rk.triangle ..).trans ((add_le_add le_rfl ((Rk.anti_right (sup_le_sup_left k _)).trans (h far))).trans e)⟩

theorem shrink (U') (pos : ε ≠ 0) : Fills f v U' U₁ U₀ (r + (Rk U U' + ε)) := by
  obtain ⟨u, fin, sub, T, cT, h⟩ := h
  obtain ⟨w, fin, mem, S, cS, k⟩ := exists_shrink f fin v U' pos
  refine ⟨w, fin, mem, _, cT.union cS, fun _ _ _ _ far => (Rk.triangle ..).trans (add_le_add (h (far.mono Set.subset_union_left)) ((Rk.sup_sup ..).trans ?_))⟩
  grw [Rk.eq_zero (le_refl U₀), add_zero, k (far.mono Set.subset_union_right), Rk.mono_left (span_le.2 sub)]

theorem of_rel {Z : Submodule 𝕂ᵐᵒᵖ (V × V')} {Z' : Submodule 𝕂ᵐᵒᵖ (W × W')} (le : U ≤ bwd Z ⊤) (comm : ∀ s ∈ Y.all.sec v, ∀ x y, (x, y) ∈ Z → (f s x, f' s y) ∈ Z') :
    Fills f' v ⊤ (fwd Z' U₁) (fwd Z' U₀) r := by
  obtain ⟨u, fin, sub, T, cT, h⟩ := h
  choose! g _ rel using fun x (m : x ∈ u) => mem_relationPreimage_iff.1 (le (sub m))
  refine ⟨g '' u, fin.image g, Set.subset_univ _, T, cT, fun _ _ s c k => (Rk.mono (X' := (Z' ⊓ U₁.comap (.fst ..)).map (.snd _ W W'))
    (Y' := (Z' ⊓ (spanned f u s c ⊔ U₀).comap (.fst ..)).map (.snd _ W W')) (fun y m => let ⟨x, a, b⟩ := mem_fwd.1 m; ⟨(x, y), ⟨b, a⟩, rfl⟩) ?_).trans
    ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (by grw [Rk.eq_zero le_rfl, zero_add, Rk.comap_le, h k])))⟩
  rintro _ ⟨⟨x, y⟩, ⟨i, m⟩, rfl⟩
  obtain ⟨a, inside, b, n, rfl : a + b = x⟩ := Submodule.mem_sup.1 m
  obtain ⟨z, m, j⟩ := mem_relationPreimage_iff.1 ((span_le (p := bwd Z' (spanned f' (g '' u) s c))).2 (Set.forall_mem_image.2 fun x m => mem_relationPreimage_iff.2 ⟨_, subset_span ⟨_, ⟨x, m, rfl⟩, rfl⟩, by
    simpa only [Prod.smul_mk, ← prod_mk_sum] using Z'.sum_mem (t := .univ) fun i _ => Z'.smul_mem (op (ev (c i))) (comm _ (k.mem i) _ _ (rel x m))⟩) inside)
  exact Submodule.mem_sup.2 ⟨z, m, y - z, mem_fwd.2 ⟨b, n, by simpa using Z'.sub_mem i j⟩, add_sub_cancel ..⟩

theorem map (φ : V →ₗ[𝕂ᵐᵒᵖ] V') (ψ : W →ₗ[𝕂ᵐᵒᵖ] W') {A} (le : U₀ ≤ Submodule.comap ψ A) (comm : ∀ s ∈ Y.all.sec v, ∀ x, f' s (φ x) = ψ (f s x)) : Fills f' v ⊤ (U₁.map ψ) A r :=
  (h.of_rel (Z := φ.graph) (Z' := ψ.graph) (fun x _ => mem_relationPreimage_iff.2 ⟨φ x, trivial, rfl⟩) fun s m x y (e : y = _) => e ▸ comm s m x).mono le_rfl
    (fun y m => let ⟨_, m, (e : y = _)⟩ := mem_fwd.1 m; e ▸ le m) (by rw [Rk.eq_zero (Submodule.map_le_iff_le_comap.2 fun x m => mem_fwd.2 ⟨x, m, rfl⟩), zero_add])

end Fills

variable {H : (convex P).Convex} {a b e g : Deg H} {M M' : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

variable (M) in
def FillsRow (v : P → ℝ) (a b : Deg H) : ℝ≥0∞ → Prop := Fills (𝕋 := 𝕋) (fun s => (M.act a b (Y.all.of (b - a) s)).hom) v ⊤ ⊤ ⊥

theorem FillsRow.hom (h : FillsRow M v a b r) (φ : M ⟶ M') : FillsRow M' v a b (Rk ⊤ (φ.app b).hom.range + r) :=
  (Fills.map h (φ.app a).hom (φ.app b).hom bot_le fun _ _ x => congr($((φ.comm a b _).symm) x)).mono le_rfl le_rfl (by rw [Submodule.map_top])

open Transport.Frame (rowModuleFunctor) in
theorem FillsRow.near {N N' : RamanujanBound.GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕂ᵐᵒᵖ)} (h : FillsRow ((rowModuleFunctor _ _).obj N) v a b r) (φ : N ⟶ N') :
    FillsRow ((rowModuleFunctor _ _).obj N') v a b (.ofReal (RamanujanBound.isoError (φ.app b)) + r) := Fills.mono (h.hom ((rowModuleFunctor _ _).map φ)) le_rfl le_rfl <| by
  rw [Rk.eq_zero le_rfl, zero_add]
  refine add_le_add_left ((ENNReal.le_ofReal_iff_toReal_le (Rk.ne_top _ _) (RamanujanBound.isoError_nonneg _)).2 ((Summit.Products.Rough.ex_of_le le_top).trans_le ?_)) _
  rw [Summit.Products.Rough.length_range_rowModule_map, Summit.Products.Rough.length_top_rowModule, ← RamanujanBound.len_cokernel]
  exact le_add_of_nonneg_left (RamanujanBound.len_nonneg _)

theorem FillsRow.twist (h : FillsRow M v (a + g) (b + g) r) : FillsRow (M.twist g) v a b r := by rwa [FillsRow, add_sub_add_right_eq_sub] at h

theorem FillsRow.space {A : Space H 𝕋} {Z : Rel M A.R} (h : FillsRow M v a b r) (k : Z.IsMap) (gen : Generated A.R) (eq : a + e = b) (l : v ≤ e.1) (p : ample H b)
    (ce : IsConvex e.1) (cg : IsConvex g.1) (low : IsConvex (b - d • e).1) (next : IsConvex (b + e - d • g).1) (pos : ε ≠ 0) :
    Fills (𝕋 := 𝕋) (Mx.lin <| A.R.act (b + g) (b + e + g) ·) v ⊤ (A.whole _) (Z.image ⊥ _) ((d + 1) * ((d + 1) * r + (Rk ⊤ (bwd (Z.row b) ⊤) + ε))) := by
  obtain ⟨⟨x, chart, -⟩, y, chart', -⟩ := And.intro (Summit.Near.exists_chart_eq Y ⟨_, ce⟩) (Summit.Near.exists_chart_eq Y ⟨_, cg⟩)
  have mx i := mem_step (H := H) (u := e) (Y.mem_of_isChart chart i)
  have my i := mem_step (H := H) (u := g) (Y.mem_of_isChart chart' i)
  have sec {s} (m : s ∈ Y.all.sec v) := mem_step (H := H) (u := e) (Y.sec_le l m)
  have q := (ample H).add p ce
  subst eq
  replace h := ((Fills.iSup fun i => Fills.map h (f' := fun s => (M.act (a + e) (a + e + e) (Y.all.of (a + e + e - (a + e)) s)).hom) (A := ⊥)
    (M.act a (a + e) (Y.all.of (a + e - a) (x i))).hom (M.act _ (a + e + e) (Y.all.of (a + e + e - (a + e)) (x i))).hom bot_le fun s m w =>
    congr($((Tests.Filtration.act_of M (mx i a) (sec m _)).trans (.trans (by rw [Subring.mem_center_iff.1 (x i).2]) (Tests.Filtration.act_of M (sec m a) (mx i _)).symm)) w)).shrink
    (bwd (Z.row _) ⊤) pos).of_rel (f' := (Mx.lin <| A.R.act _ _ ·)) le_rfl fun s m _ _ => Z.mem p q (sec m _)
  replace h := h.mono (A₁ := A.whole _) le_rfl le_rfl <| (add_le_add (b := 0) ((Rk.mono_left (gen p low rfl chart)).trans (Rk.iSup_eq_zero.2 fun i => by
    rw [← A.R.mul_one (mx i _), Mx.img_mul, Rk.map_left]
    exact bot_unique ((Rk.anti_right fun w m => let ⟨_, _, r⟩ := mem_fwd.1 m; mem_fwd.2 ⟨_, Submodule.mem_iSup_of_mem i ⟨_, trivial, rfl⟩, Z.mem p q (mx i _) r⟩).trans
      (k p).1.le)).le) le_rfl).trans (zero_add _).le
  refine (Fills.iSup fun i => h.map (f' := (Mx.lin <| A.R.act (a + e + g) (a + e + e + g) ·)) (A := Z.image ⊥ _) (Mx.lin (A.R.act _ _ (y i))) (Mx.lin (A.R.act _ _ (y i)))
    (fun _ => (Z.keeps ⊥).mem (Weak.isConvex_of_ample q) (Weak.isConvex_of_ample ((ample H).add q cg)) (my i _)) fun s m w => ?_).mono le_rfl le_rfl ?_
  · simp only [Mx.lin_apply, Matrix.mulVec_mulVec]
    rw [A.R.mul q (sec m _) (my i _), A.R.mul ((ample H).add p cg) (my i _) (mem_shift (sec m _) g), Subring.mem_center_iff.1 (y i).2]
  rw [Rk.eq_zero ((gen q next rfl chart').trans (iSup_mono fun i => by rw [← Mx.img_mul, A.R.mul_one (my i _)]))]
  simp

end FormsAsCovers.Summit.Far.Fine
