import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.GroundModuleConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.DeepNormComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ComparableProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration ZeroObject
open Robustness.Values hiding sp stage
open Robustness.Ranks (IsRank IsFit Stage koszulHomologyLength₃ koszulHomologyLength_shortExact_le abs_koszulHomologyLength_sub_le_sum_isoError)
open Robustness (Sub)
open Robustness.Inner (shift)
open Grand.Limit (Divisors)
open Summit.Near (EvenSiteBaseChange)
open scoped NNReal FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

attribute [local instance high] PartialClassEmbedding.instGauged

section
variable {r N n : ℕ} {l : Stage r} {V ι : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {m x y : ℝ} {η : ℝ≥0} {T : PartialClassEmbedding.Test l.𝔸}

theorem flaw_sp_le_of_pair (p : T.Pair N Γ Z m x y η) (e : l.𝔸.h = l.h) (one : 1 ≤ n) (le : n + r < N) :
    koszulHomologyLength₃ l.ample.axes (Γ.sp Z) (n • l.h) ≤ 16 * 2 ^ (r + 1) * (r + 2) * (r + 1) * η := by
  obtain ⟨⟨_, _, top, -⟩, _, sub, gap, _, _, bot, -⟩ := And.intro p.top p.bot
  obtain ⟨_, _, _, exact⟩ := sup_of_le_left (show PartialClassEmbedding.none ≤ Z from fun _ => bot_le) ▸ p.finite.exists_short p.le PartialClassEmbedding.none
  have u := (top.isNear (K := 0) p.finite le_rfl (by simp) e le_rfl).irregularity_le_of_near one le
  have v := (bot.isNear (K := 0) (p.finite.mono p.le) sub gap e le_rfl).irregularity_le_of_near one le
  simp only [show ∀ A : Sub l.𝒜 ρ, shift A (0 • l.h) = A from fun _ => Robustness.Sub.ext (by ext1; simp)] at u v
  linarith only [u, v, (koszulHomologyLength_shortExact_le (𝔸 := l.ample.axes) (c := n • l.h) exact).2.1]

theorem flaw_le_of_isoError_le {O M : l.Mod} (p : T.Pair N Γ Z m x y η) (e : l.𝔸.h = l.h) (one : 1 ≤ n) (le : n + r < N) (u : O ⟶ Γ.sp Z) (v : O ⟶ M)
    (left : ∀ n ∈ Icc 1 N, isoError (u.app (n • l.h)) ≤ η) (right : ∀ n ∈ Icc 1 N, isoError (v.app (n • l.h)) ≤ η) :
    koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ (1 + 2 ^ (r + 1) * (r + 2) * (16 * r + 18)) * η := by
  linarith only [flaw_sp_le_of_pair p e one le, η.coe_nonneg, (abs_le.1 ((abs_koszulHomologyLength_sub_le_sum_isoError u).trans (PartialClassEmbedding.sum_ray (f := (isoError <| u.app ·)) left one le))).2,
    (abs_le.1 ((abs_koszulHomologyLength_sub_le_sum_isoError v).trans (PartialClassEmbedding.sum_ray (f := (isoError <| v.app ·)) right one le))).1]

set_option backward.isDefEq.respectTransparency true in
theorem rank_span {𝒰 : Ultrafilter ι} {L : ι → Stage r} {σ} (rank : IsRank 𝒰 N σ) (unit : ∀ i, (L i).κ.unit = ∅) {M M' : ∀ i, (L i).Mod}
    (h : ∀ᶠ i in 𝒰, ∃ (O : _) (u : O ⟶ M i) (v : O ⟶ M' i), ∀ n ∈ Icc 1 N, letI a := n • (L i).h; isoError (u.app a) ≤ x ∧ isoError (v.app a) ≤ x ∧ len ((M i).obj a) ≤ m) :
    |σ M - σ M'| ≤ 2 * (N * (N * x)) := by
  obtain ⟨s, mem : ∀ᶠ i in 𝒰, i ∈ s, h⟩ := h.exists_mem
  have _ (i) : Nonempty (L i).Mod := ⟨M i⟩
  choose! O h using h
  choose! u v a b c using h
  have fit : IsFit 𝒰 N M := ⟨m, mem.mono fun i o n k => ⟨c i o n k, by simp [Robustness.Ranks.Kind.Inverts, unit]⟩⟩
  have mid := (PartialClassEmbedding.isFit_iff unit u (mem.mono a)).2 fit
  have near {M : ∀ i, (L i).Mod} (f : ∀ i, O i ⟶ M i) (h : ∀ i ∈ s, ∀ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ x) : |σ O - σ M| ≤ N * (N * x) :=
    rank.near f mid ((PartialClassEmbedding.isFit_iff unit f (mem.mono h)).1 mid) (mem.mono fun i o => (sum_le_sum (h i o)).trans (by simp))
  linarith only [near u a, near v b, abs_sub_le (σ M) (σ O) (σ M'), abs_sub_comm (σ M) (σ O)]

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self}

local notation "𝐡" => Tests.Space.polar H

instance : Nonempty (Bed H 𝕋) := ⟨{
  G := ⊤, n _ := 0, R := ⟨fun _ _ _ => 0, by simp, by simp, by simp, X.self.all.one_mem_sub⟩, smul _ _ := Subsingleton.elim .., const _ _ := Subsingleton.elim ..
  hall _ _ _ p := ⟨1, one_pos, fun _ _ _ _ => ⟨by simp [Weak.Rows.dim, Weak.Rows.Kernels, p.le], .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, by simp [rk_empty, p.le]⟩⟩⟩ }⟩

theorem isFree_of_polar {B : Bed H 𝕋} (large : IsLarge H.1) (all : B.G = ⊤) (h : ∀ a, ∀ x ≥ (0 : ℝ), Hall B.R a (x • 𝐡) 0) : B.IsFree := fun a v _ cv => by
  obtain ⟨x, pos, le⟩ := ((eventually_ge_atTop 0).and (large.eventually_le cv)).exists
  have one : 1 ∈ X.self.all.sec ↑(a + x • 𝐡 - (a + v)) := by rw [add_sub_add_left_eq_sub]; exact X.self.all.one (sub_nonneg.2 le)
  have mem {s} (m : s ∈ X.self.all.sec v) : s ∈ X.self.all.sec ↑(x • 𝐡) := by
    simpa only [one_mul, add_sub_cancel_left] using X.self.all.mul_mem_sub (Model.Over.mem_step m a) one
  have mul {s} (m : s ∈ X.self.all.sec v) := ((B.R.mul (by rw [all]; trivial) (Model.Over.mem_step m a) one).trans (congrArg _ (one_mul s))).symm
  refine ⟨fun s m u => by grw [(h a x pos).unit _ (mem m) u, mul m, QuaternionForms.Mx.rk_mul_le_right], (h a x pos).large.mono fun _ k ι _ s fixed Ξ Z Λ ρ m z l =>
    (k fixed Ξ (mem <| m ·) z l).imp fun c => .imp_right fun k =>
      k.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_) (QuaternionForms.Mx.rk_mul_le_right (B.R.act (a + v) (a + x • 𝐡) 1) _)) le_rfl)⟩
  simp only [mul (m _), ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.mul_smul]

theorem shape_of_near {𝒦 : Set (Deg H)} {K ε} {M : (stage 𝕋 𝒦).Mod} {Q : (stage 𝕋 𝒦).Cx} (pos : 0 ≤ H.1) (z : 0 ≤ ε) (has : (stage 𝕋 𝒦).κ.Has 𝐡 Q) : PartialClassEmbedding.Near (l := stage 𝕋 𝒦) K ε M Q → Shape (F := X.self.all) 𝐡 K (3 * ε) M Q.obj.chi
  | ⟨_, _, f, g, k, near⟩ => ⟨Q, .of_thin (U := injective X.self H) (fun _ z => ⟨_, 1, X.self.all.one (smul_nonneg z.le pos), isUnit_one, rfl⟩) has.thick, rfl,
    (((Close.hom (F := X.self.all) (g := 𝐡) f z (near · · |>.1)).symm.trans (.hom g z (near · · |>.2.1))).trans (.symm (.hom k z (near · · |>.2.2.1)))).mono le_rfl (by linarith only []),
      fun n o => (near n o).2.2.2.trans (by linarith only [z])⟩

theorem lin_apply (T : PartialClassEmbedding.Test (X.self.all.axes H)) (f) : T.lin f = ∑ a ∈ T.t.support, T.t a * f a := by simp [PartialClassEmbedding.Test.lin]

theorem hasNorm_lin {T : PartialClassEmbedding.Test (X.self.all.axes H)} (plain : T.IsPlain) (e : T.γ = 𝐡) : HasNorm X T.lin 𝐡 1 := ⟨zero_le_one, fun R _ _ _ Q t => by
  rw [lin_apply, one_mul]
  refine (T.bound Q (t.congr' (eventually_mem_nhdsWithin.mono fun θ z => ?_))).trans (size_polar Q).ge
  dsimp only; rw [← size_polar, Robustness.Hodge.size_res, ← of_value (T.ξ θ).mem, plain.2 θ z, T.powers.deg, e]; rfl⟩

set_option maxHeartbeats 800000 in
theorem AdaptedToRay.exists_covers {V : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {ρ : _ →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {Γ Z : Sub (X.self.all.deg H) ρ} {𝒦 T N K ν m x y η}
    (bed : AdaptedToRay 𝕋 N ν η Γ) (p : PartialClassEmbedding.Test.Pair (l := stage 𝕋 𝒦) T N Γ Z m x y η) (far : K + d < N) (small : AreSmall X.self (Subtype.val '' 𝒦) ((K : ℝ)⁻¹ • 𝐡)) :
    ∃ (B : Bed H 𝕋) (M : _), (B.G = ⊤ ∧ (∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall B.R a v ω) ∧ ∀ x ∈ Set.Icc (1 : ℝ) N, B.R.dim (x • 𝐡) ≤ ν) ∧
      Covers B (Subtype.val '' 𝒦) 𝐡 K ((1 + 2 ^ (d + 1) * (d + 2) * (16 * d + 18)) * η) M ∧ (∀ n ∈ Icc 1 K, len (M.obj (n • 𝐡)) ≤ m) ∧
        ∃ (O : _) (u : O ⟶ Γ.sp Z) (v : O ⟶ M), ∀ n ∈ Icc 1 K, isoError (u.app (n • 𝐡)) ≤ η ∧ isoError (v.app (n • 𝐡)) ≤ η ∧ len ((Γ.sp Z).obj (n • 𝐡)) ≤ m := by
  obtain ⟨B, M, ι, f, all, of, hall, dim, comm, fills⟩ := bed
  let I : Sub (X.self.all.deg H) ρ := ⟨(f · |>.range), fun _ _ _ m _ ⟨v, e⟩ => ⟨_, e ▸ comm m v⟩⟩
  have fin : I.IsFinite := fun a => (Frame.gauge_eq ..).trans_ne (ne_top_of_le_ne_top (QuaternionForms.Rk.ne_top (Submodule.map (ι a) ⊤) ⊥) (by
    change QuaternionForms.Rk (f a).range ⊥ ≤ _
    grw [LinearMap.range_eq_map, QuaternionForms.Rk.map_bot, QuaternionForms.Rk.map_bot, QuaternionForms.Rk.anti_right bot_le, QuaternionForms.Rk.triangle _ (ι a).ker, (of.shows (by rw [all]; trivial)).ker, add_zero]))
  obtain ⟨⟨u, left⟩, v, right⟩ := And.intro (PartialClassEmbedding.exists_incl (l := stage 𝕋 𝒦) p.finite (inf_le_right (a := I)) Z) (PartialClassEmbedding.exists_incl (l := stage 𝕋 𝒦) fin (inf_le_left (b := Γ)) Z)
  replace left (n) (o : n ∈ Icc 1 N) := left (n • 𝐡) η ((QuaternionForms.Gauge.anti_right _ (le_inf le_rfl (fills n o).1)).trans (fills n o).2)
  replace right (n) (o : n ∈ Icc 1 N) := right (n • 𝐡) η ((QuaternionForms.Gauge.eq_zero _ (le_inf le_rfl (fills n o).1)).trans_le bot_le)
  have mem : Icc 1 K ⊆ Icc 1 N := Icc_subset_Icc_right (by omega)
  have size {n U} (o : n ∈ Icc 1 K) (l : U ≤ Γ.row (n • 𝐡)) : (Grand.ParametrisedFamilies.gauge _ U (Z.row (n • 𝐡))).toReal ≤ m := (ENNReal.toReal_mono (p.finite _) (QuaternionForms.Gauge.mono _ l bot_le)).trans
    (p.bounded _ (PartialClassEmbedding.sub_mem_nef (X.self.all.rich H) (mem_Icc.1 (mem o)).2))
  refine ⟨B, I.sp Z, ⟨all, hall, dim⟩, ⟨?_, ⟨(stage 𝕋 𝒦).ample.axes, rfl, fun n o => ?_⟩, small, ?_⟩, fun n o => fin.len_sp_obj_eq_toReal.trans_le (size o (fills n (mem o)).1), _, u, v,
    fun n o => ⟨left n (mem o), right n (mem o), p.finite.len_sp_obj_eq_toReal.trans_le (size o le_rfl)⟩⟩
  · obtain ⟨g, null⟩ := Robustness.Exact.exists_points (eqToIso (fin.sp_eq Z))
    let e : M ⟶ I.mod Z := GrMod.homMk (fun a => ModuleCat.ofHom (Robustness.Sub.cls a ∘ₗ (f a).rangeRestrict)) fun a b x m => ModuleCat.hom_ext (LinearMap.ext fun v =>
      congrArg (Submodule.mkQ _) (Subtype.ext ((comm m v).trans (congrArg (ρ · (f a v)) (DirectSum.decompose_of_mem_same (X.self.all.deg H) m).symm))))
    refine ⟨M, ι, e ≫ g, of, fun n _ => le_trans (QuaternionForms.Rk.anti_right ?_) (((Frame.gauge_eq ..).symm.trans (add_eq_zero.1 (null (n • 𝐡))).2).trans_le bot_le)⟩
    rintro _ ⟨⟨_, v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
  · exact flaw_le_of_isoError_le p rfl o.1 (by have := o.2; omega) u v left right
  intro g o n _
  have kill := p.kill _ ⟨g, Subtype.val_injective.mem_set_image.1 o, rfl⟩ (n • 𝐡)
  rw [show ((X.self.all.cox H).form g).x = _ from ite_eq_left (small _ o).1] at kill
  exact rank_eq_zero_iff.1 ((fin.rank_act (by simpa using of_mem ..)).trans (congrArg _ (QuaternionForms.Gauge.eq_zero _ ((Submodule.map_mono (fills n (mem (mem_Icc.2 ‹_›))).1).trans kill))))

set_option maxHeartbeats 1600000 in
theorem hasLinks (d : ℕ) [NeZero d] : ∀ᶠ N in atTop, HasLinks d N := by
  obtain ⟨K, C, zC, same⟩ := exists_converted d
  obtain ⟨N₁, ranks, far⟩ := ((exists_ranks d K).and (eventually_ge_atTop (K + (d + 1)))).exists
  obtain ⟨N₂, C₂, one, round⟩ := PartialClassEmbedding.exists_deep d (K + 1)
  obtain ⟨c, pc, ec⟩ : ∃ c > (0 : ℝ), 1 + 2 ^ (d + 1) * (d + 2 : ℝ) * (16 * d + 18) = c := ⟨_, by positivity, rfl⟩
  filter_upwards [eventually_gt_atTop (N₁ + d), eventually_ge_atTop N₂, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * N₁ * N₁ + N₁ * c + C * (N₁ * c + 2 + 3 * C₂) + C₂)] with N l₁ l₂ cost
  intro P ι _ X 𝒰 H 𝕋 𝒦 T a large good small ⟨pa, la⟩ deep
  have _ (i) := Fact.mk (good i).1
  have little {n : ℕ} (z : 0 < n) (l : n ≤ N) := small.mono fun i h g m => (h g m).imp_right (·.of_le (H i).2 (show (N : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ by gcongr))
  have areSmall : ∀ᶠ i in 𝒰, AreSmall X.self (Subtype.val '' 𝒦 i) ((N₁ : ℝ)⁻¹ • (convex P).polar (H i)) :=
    (little (n := N₁) (by omega) (by omega)).mono fun i h => Set.forall_mem_image.2 fun g m => (h g m).imp_right (⟨g, rfl, ·⟩)
  obtain ⟨σ, rank, values⟩ := ranks 𝒰 𝕋 (fun i => (stage (𝕋 i) (𝒦 i)).ample) (fun i => (stage (𝕋 i) (𝒦 i)).κ) (areSmall.mono fun i h => ⟨⟨1, one_pos, (one_smul ..).le⟩, h⟩)
  replace deep := Fibres.deep_smul (a' := 1) deep tendsto_id a⁻¹ (by rw [abs_of_pos (inv_pos.2 pa), inv_mul_cancel₀ pa.ne'])
  refine ⟨σ fun i => a⁻¹ • (T i).lin, by simpa only [one_mul] using! isRank_mul (K := N) (rank _ deep) zero_le_one (by omega) (by rw [one_mul]; norm_cast; omega), fun M m ν x η pos pairs => ?_⟩
  have _ (i) : Nonempty (stage (𝕋 i) (𝒦 i)).Mod := ⟨M i⟩
  have data : ∀ᶠ i in 𝒰, ∃ (B : Bed (H i) (𝕋 i)) (M' : (stage (𝕋 i) (𝒦 i)).Mod), letI h := (convex P).polar (H i)
      ((B.G = ⊤ ∧ (∀ a v ω, 0 ≤ v.1 → 0 ≤ ω → Hall B.R a v ω) ∧ ∀ x ∈ Set.Icc (1 : ℝ) N, B.R.dim (x • h) ≤ ν) ∧ Covers B (Subtype.val '' 𝒦 i) h N₁ (c * η) M' ∧
        ∀ n ∈ Icc 1 N₁, len (M'.obj (n • h)) ≤ m) ∧
      (∃ (O : _) (u : O ⟶ M i) (v : O ⟶ M'), ∀ n ∈ Icc 1 N₁, isoError (u.app (n • h)) ≤ η ∧ isoError (v.app (n • h)) ≤ η ∧ len ((M i).obj (n • h)) ≤ m) ∧
        ∃ p, Shape h (K + 1) (3 * (C₂ * η)) ((M i).twist (d • h)) (p <| · + d • h) ∧ |(T i).lin p - x i| ≤ C₂ * η := by
    filter_upwards [pairs, areSmall, little one l₂] with i ⟨V, ρ, Γ, Z, b, p, bed, e⟩ areSmall little
    obtain ⟨B, M', u, v, w, span⟩ := bed.exists_covers p l₁ areSmall
    obtain ⟨Q, has, -, near, test⟩ := round (good i).2.2 ⟨Set.forall_mem_image.2 (little · · |>.2), nofun⟩ (p.mono l₂)
    have z : (0 : ℝ) ≤ C₂ * η := by positivity
    rw [e]
    refine ⟨B, M', ⟨u, ec ▸ v, w⟩, span, (Q.obj.chi <| · - d • (convex P).polar (H i)),
      ?_, ?_⟩
    · simpa only [add_sub_cancel_right] using! (shape_of_near (good i).1.nonneg z has near).iso (Robustness.Inner.nonempty_shift p.finite Z _).some
    simpa [PartialClassEmbedding.Test.back, PartialClassEmbedding.value, lin_apply, Large.chi, ← sub_eq_add_neg] using! test
  obtain ⟨B, data⟩ := Filter.skolem.1 data
  obtain ⟨M', data⟩ := Filter.skolem.1 data
  obtain ⟨Q, -, value, converted⟩ := values (M := M') (Γ := B) (D' := (Subtype.val '' 𝒦 ·)) (η := c * η) (m := m + c * η) (by positivity)
    ⟨ν, fun ω z => eventually_mem_nhdsWithin.mono fun θ (p : 0 < θ) => data.mono fun i k x o =>
      ⟨k.1.1.2.2 x ⟨o.1, o.2.trans (Nat.cast_le.2 (by omega))⟩, k.1.1.2.1 _ _ _ (smul_nonneg p.le (good i).1.nonneg) z.le⟩⟩
    (data.mono fun i k => ⟨le_rfl, k.1.2.1, fun n o => add_le_add (k.1.2.2 n (mem_Icc.2 o)) le_rfl⟩)
  have near := rank_span (rank _ deep) (fun _ => rfl) (data.mono fun _ k => k.2.1)
  filter_upwards [data, value _ deep, converted] with i ⟨⟨⟨all, hall, _⟩, _⟩, ⟨_, u, v, span⟩, p, shape, test⟩ value converted
  have more : N₁ * (c * η) ≤ (N₁ * c + 2 + 3 * C₂) * η := by linarith only [show 0 ≤ (2 + 3 * C₂ : ℝ) * η by positivity]
  have last := same (M := M' i) (p := p) (stage (𝕋 i) (𝒦 i)).ample (good i).1.nonneg
    (isFree_of_polar (large i) all fun _ _ z => hall _ _ 0 (smul_nonneg z (good i).1.nonneg) le_rfl)
    converted more
    ((shape.close (((Close.hom v η.coe_nonneg (span · · |>.2.1)).symm.trans (.hom u η.coe_nonneg (span · · |>.1))).twist d (by omega))).succ (H i).2 |>.mono le_rfl
      (by linarith only [show 0 ≤ N₁ * c * η by positivity])) (hasNorm_lin (good i).2.1 (good i).2.2.γ)
  have sum := mul_le_mul la ((abs_sub_le ..).trans (add_le_add near value)) (abs_nonneg _) zero_le_one
  nth_rw 1 [← abs_of_pos pa] at sum
  rw [← abs_mul, mul_sub, show a * Transport.value _ (Q i) = Transport.value (T i).lin (Q i) from mul_inv_cancel_left₀ pa.ne' _] at sum
  refine (abs_sub_le ..).trans ((add_le_add sum ((abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le last) test))).trans ?_)
  grw [← cost]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal.SheafComparison
