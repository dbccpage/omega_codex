import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.HallCokernelBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NearlyRegularComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open QuaternionForms Grand.Limit Robustness.Values Transport Transport.Frame
open Summit.Near (EvenSiteBaseChange)
open Weak (ample)
open Products.Rough (ex dm ex_mono ex_triangle ex_nonneg ex_map_le HasLengths)
open Language.Thick (coh)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {h v : Deg H} {η δ m x : ℝ}

variable (X) in
structure IsSlight (h v : Deg H) : Prop where
  ample : IsAmple (X.self.all.rich H) v
  eff : ∃ c > (0 : ℝ), c • H.1 ≤ v.1
  dom : IsConvex (h - v).1

omit [NeZero d] in
theorem ample_nsmul' (am : ample H h) {n : ℕ} (p : 0 < n) : ample H (n • h) := by
  convert ample_ray am (Weak.isConvex_of_ample am) (n - 1) using 1; rw [sub_nsmul _ p]; module

omit [NeZero d] in
theorem links_mono [Fact (X.IsBig H)] {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {F : 𝕋.base.flat.Mod H} {S : Products.GradedSubmodules F} {K}
    (link : LinksFreely h K δ M S) (l : δ ≤ η) : LinksFreely h K η M S := let ⟨A, Z, R, x, y, t⟩ := link; ⟨A, Z, R, x, y, fun K a n b => have t := t K a n b
  ⟨t.1.trans (by gcongr), t.2.trans l, t.3, t.4, t.5, t.6.trans l, t.7, fun _ _ v i => (t.8 v i).trans (by gcongr)⟩⟩

set_option maxHeartbeats 1600000 in
theorem coker_le_of_fills [big : Fact (X.IsBig H)] {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {F : 𝕋.base.flat.Mod H} [HasLengths F]
    {S : Products.GradedSubmodules F} {K n s} (link : LinksFreely h K η M S) (am : ample H h) (slight : IsSlight X h v) (low : d * (d + 2) < n) (high : n < K) (η0 : 0 < η)
    (fills : FillsRow M v (n • h - v) (n • h) (.ofReal η)) (le : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj ((n + 1) • h))) + η ≤ m) (i : x ∈ Set.Icc 0 2⁻¹) (δ0 : 0 < δ)
    (mem : s ∈ 𝕋.base.flat.all.sec ↑(x • v)) (unit : IsUnit s) {a b} (top : (n + 1) • h = b) (src : b - x • v = a) :
    ex ⊤ ((F.act a b (𝕋.base.flat.all.of (b - a) s)).hom.range ⊔ S.1 b) ≤ (d + 3) ^ 2 * η + δ * m + 4 * d * x * m / δ := by
  obtain ⟨A, Z, R, ⟨k, gen⟩, -, ties⟩ := link
  have ch := Weak.isConvex_of_ample am
  have cv : IsConvex v.1 := slight.ample.nef
  have cone {a} (y z : ℝ) (e : y • h + z • (h - v) = a) (p : 0 ≤ y) (q : 0 ≤ z) : IsConvex a.1 := e ▸ Divisors.add_mem (Divisors.smul_mem p ch) (Divisors.smul_mem q slight.dom)
  have good {a} (c : IsConvex (a - h).1) : ample H a := add_sub_cancel h a ▸ (ample H).add am c
  have d0 := d.cast_nonneg (α := ℝ)
  have large : d * (d + 2) + 1 ≤ (n : ℝ) := mod_cast low
  have few : d + 1 ≤ (n : ℝ) := by nlinarith only [large, d0]
  have p := ample_nsmul' am (n := n) (by omega)
  have old := ties K le_rfl n ⟨by omega, high.le⟩
  have new := ties K le_rfl (n + 1) ⟨by omega, high⟩
  rw [top] at new le
  have pa : ample H a := good (cone (n - x) x (by rw [← src, ← top]; module) (by linarith only [few, d0, i.2]) i.1)
  have pb : ample H b := top ▸ ample_nsmul' am n.succ_pos
  have whole {a} (p : ample H a) : A.cl (Z.image ⊤) a = Mx.img (A.rows.act a a 1) := by rw [Space.cl, k.plus_top p, Space.grow_whole]
  have dom : Rk ⊤ (bwd (Z.row (n • h)) ⊤) ≤ .ofReal η := (ENNReal.le_ofReal_iff_toReal_le (Rk.ne_top _ _) η0.le).2 <| (Products.Rough.ex_of_le le_top).trans_le <|
    sub_le_iff_le_add'.2 (old.old.trans (add_le_add_left ((ex_mono (U' := fwd _ (bwd (Z.row (n • h)) ⊤))
      (fun w m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ r => ⟨mem_relationPreimage_iff.2 ⟨w, trivial, r.2⟩, r.2⟩)) le_rfl).trans ex_fwd_le) _))
  replace fills := (fills.space (g := h - v) k gen (sub_add_cancel ..) le_rfl p cv slight.dom (cone (n - d) d (by module) (by linarith only [few]) d0)
    (by rw [show n • h + v - d • (h - v) = (n - d : ℝ) • h + (d + 1 : ℝ) • v by module]
        exact Divisors.add_mem (Divisors.smul_mem (by linarith only [few]) ch) (Divisors.smul_mem (by positivity) cv))
    (ENNReal.ofReal_pos.2 η0).ne').mono (x := .ofReal ((d + 1) * ((d + 1) * η + (η + η)))) le_rfl le_rfl (by
      grw [Rk.eq_zero le_rfl, dom]; simp (disch := positivity) [ENNReal.ofReal_mul, ENNReal.ofReal_add])
  rw [show n • h + v + (h - v) = b by rw [← top]; module] at fills
  have first := fills.ex_le (V := Z.image ⊥) (by positivity) (Z.keeps ⊥) ((ample H).add p slight.dom)
    (le_of_eq (congrArg Subtype.val (by rw [← top]; module))) cv slight.eff (Robustness.Covers.vol_pos big.out slight.ample)
    i (src ▸ pa) δ0 ((add_pos_of_nonneg_of_pos (ex_nonneg ..) η0).trans_le le) η0
    (by rw [← whole pb]; linarith only [le, (abs_le.1 new.new).2]) mem unit
  rw [src] at first
  have second := Space.coker_le (a := n • h) (b := a) (g := h - x • v) gen (R.keeps ⊤) (cone (1 - x) x (by module) (by linarith only [i.2]) i.1) (good (by
    rw [show n • h - (d * (d + 2)) • (h - x • v) - h = (n - (d * (d + 2) + 1) : ℝ) • h + (d * (d + 2) * x) • v by module]
    exact Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 large) ch) (Divisors.smul_mem (mul_nonneg (by positivity) i.1) cv))) 1 (by rw [← src, ← top]; module)
  rw [← whole p, pow_one] at second
  replace mem : s ∈ 𝕋.base.flat.all.sec ↑(b - a) := by rwa [← src, sub_sub_cancel]
  refine (ex_mono (whole pb ▸ new.top).ge fun y m => ?_).trans ((excess_relationPreimage_le (U' := (R.image ⊤ a).map (Mx.lin (A.rows.act a b s)) ⊔ A.cl (Z.image ⊥) b)).trans
    (((ex_triangle ..).trans (add_le_add first (le_trans ?_ (second.trans (mul_le_mul_of_nonneg_left old.onto (by positivity)))))).trans (by nlinarith only [d0, η0])))
  · obtain ⟨_, m, r⟩ := mem_relationPreimage_iff.1 m
    obtain ⟨_, ⟨w, image, rfl⟩, z, inside, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨u, -, t⟩ := mem_fwd.1 image
    exact Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, new.bot.le (mem_relationPreimage_iff.2 ⟨_, (add_sub_cancel_left _ z).symm ▸ inside, (R.row b).sub_mem r (R.mem pa pb mem t)⟩), add_sub_cancel ..⟩
  refine ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.sup_sup ..).trans ?_)
  rw [Rk.eq_zero (le_refl (A.cl _ b)), add_zero]
  exact (Rk.mono_left (by rw [← Mx.img_mul, A.rows.mul_one mem])).trans (Rk.map_le ..)

omit [NeZero d] in
theorem miss_quot {F : Y.Mod H} [HasLengths F] (S : Products.GradedSubmodules F) (g a b s) : Tame.miss (spaces ((Products.GradedSubmodules.quot S).twist g)) a b s ≤
    ex ⊤ ((F.act (a + g) (b + g) s).hom.range ⊔ S.1 _) := by
  rw [Tame.miss, len_spaces, show RamanujanBound.rank ((spaces ((Products.GradedSubmodules.quot S).twist g)).act a b s) = dm (((Products.GradedSubmodules.quot S).twist g).act a b s).hom.range from
    (Language.Thick.rank_eq_erank _ (((Products.GradedSubmodules.quot S).twist g).act a b s) (.refl _)).trans (congrArg _ (Robustness.Sub.erank_eq _)), ← Products.Rough.ex_of_le le_top]
  refine (ex_mono (by simp) ?_).trans (ex_map_le (S.1 (b + g)).mkQ ..)
  rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨(S.1 _).mkQ w, congr($(((Products.GradedSubmodules.proj S).comm (a + g) (b + g) s)) w)⟩

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_thin : ∃ K, ∃ C > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ [Fact (X.IsBig H)] ⦃𝕋 : EvenSiteBaseChange Y⦄ ⦃Γ : Bed H 𝕋⦄
    ⦃h v D M Q⦄ ⦃η δ m : ℝ⦄, IsAmple (Y.all.rich H) h → IsSlight X h v → Γ.IsFree → IsConverted Γ h D K η M Q → 0 < η → δ ∈ Set.Ioc 0 2⁻¹ → size h Q ≤ m →
    (∀ n ∈ Set.Icc 1 (K + (d + 2)), FillsRow ((rowModuleFunctor _ _).obj M) v (n • h - v) (n • h) (.ofReal η) ∧ RamanujanBound.len (M.obj (n • h)) + η ≤ m) →
      thin (injective _ H) h (δ ^ 2 • v) Q ≤ C * (η + δ * m) := by
  obtain ⟨p, middle⟩ := Tame.exists_middle d
  obtain ⟨o, eq⟩ : ∃ o, o = p + d * (d + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨N, C, C1, middle⟩ := middle (o + d)
  have c₁ := cost_twist_constant_pos d (2 * d + 3 : ℕ); have c₂ := Tame.nearRegularLossBoundCost_pos d (o + 1)
  refine ⟨N + o + 2 * d + 2, cost d (2 * d + 3 : ℕ) * (Tame.nearRegularLossBoundCost d (o + 1) * ((d + 3) ^ 2 + 2 + 2 * C + 4 * d + cost d (2 * d + 3 : ℕ))), by positivity, ?_⟩
  rintro P _ X Y H big 𝕋 Γ h v D M _ η δ m am slight free ⟨E, S, Q, rfl, -, -, ⟨ε, le, -, link⟩, ε', le', ⟨_, _, _, close⟩, full⟩ η0 ⟨δ0, δ1⟩ size fills
  replace am : IsAmple (𝕋.base.flat.all.rich H) h := am
  have m0 := (size_nonneg ..).trans size
  have small : δ ^ 2 ≤ δ := by nlinarith only [δ0, δ1]
  have dom : Dom (𝕋.base.flat.all.rich H) (δ • h) (δ ^ 2 • v) := Dom.of_le (x := δ ^ 2) am.nef
    ((Dom.of_nef (A := 𝕋.base.flat.all.rich H) (by exact slight.ample.nef) (by exact slight.dom)).smul (sq_nonneg δ)).congr small
  have one := dom.of_le (y := 1) am.nef (δ1.trans (by norm_num))
  have reg {c} := middle ⟨𝕋.base.flat.all.rich H, ⟨𝕋.base.flat.Cᵐᵒᵖ⟩⟩ (c := c) (X := Q) am fun n i => (close n (Finset.Icc_subset_Icc_right (by omega) i)).2.2.trans le'
  grw [thin_tw am.nef (dom_nsmul am.nef _).2, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (thin_le_units (by positivity) fun s mem unit => (loss_eq_sum ..).ge.trans <| (Tame.loss_le_rows (a := o • h - δ ^ 2 • v) (K := o + 1)
    (x := (d + 3) ^ 2 * η + δ * m + 4 * d * δ * m + 2 * η + (C * η + C * η)) am ⟨δ0.le, δ1.trans (by norm_num)⟩ dom ((dom_nsmul am.nef o).1.sub one).congr fun n l => ?_).trans
    (mul_le_mul_of_nonneg_left ?_ c₂.le)) c₁.le
  · obtain ⟨k, rest⟩ := exists_add_of_le l
    have nef (n : ℕ) := nsmul_mem am.nef n
    rw [show n • h + δ ^ 2 • v + (o • h - δ ^ 2 • v) = (n + o) • h by module]
    refine add_le_add ((full _ (Finset.mem_Icc.2 (by omega)) ..).trans (add_le_add ((miss_quot ..).trans ?_) (by linarith only [le']))) (add_le_add
      (reg (by convert add_mem (nef (n + d * (d + 2))) one.2 using 1; rw [eq]; module)
        (by convert add_mem (nef k) (slight.ample.smul (pow_pos δ0 2)).nef using 1; rw [congrArg (o + ·) rest]; module))
      (reg (by convert nef (n + d * (d + 2) + 1) using 1; rw [eq]; module) (by convert nef k using 1; rw [congrArg (o + ·) rest]; module)))
    have key := coker_le_of_fills (n := n + o + d) (x := δ ^ 2) (m := m) (b := (n + o) • h + (d + 1) • h) (a := n • h + (o • h - δ ^ 2 • v) + (d + 1) • h)
      (links_mono (link free) le) (ample_of am) slight (by omega) (by omega) η0
      (.twist (.twist (by convert (fills (n + o + d + (d + 2)) ⟨by omega, by omega⟩).1 using 1 <;> module)))
      (le_of_eq_of_le (congrArg (· + η) ((Products.Rough.length_top_rowModule ..).trans (congrArg (RamanujanBound.len <| M.obj ·) (by module)))) (fills (n + o + d + (d + 3)) ⟨by omega, by omega⟩).2)
      ⟨sq_nonneg δ, small.trans δ1⟩ δ0 mem unit (by module) (by module)
    rw [show (n + o) • h + (d + 1) • h - (n • h + (o • h - δ ^ 2 • v) + (d + 1) • h) = δ ^ 2 • v by module] at key
    exact key.trans_eq (by field_simp)
  grw [size_back am.nef (2 * d + 3) Q, size, ← sub_nonneg]
  generalize cost d (2 * d + 3 : ℕ) = c at c₁
  ring_nf; positivity

end FormsAsCovers.Summit.Far.Fine
