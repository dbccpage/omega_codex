import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Product
import Gln.GaussianModel.FiniteCovers.Averages.RampFunctions
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Grid
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Host
open GaussianFoundations FiniteCoverTheory.Flags
variable {W : Lin} [World W] {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)}

theorem embed_emb {V V' : Lin} [Ranked V] [Complete V] [Ranked V'] [Complete V'] (e : Emb V V') :
    (GaussianFoundations.Flag.Map.ofEmb e : GaussianFoundations.Flag.Map (V.Sub Unit) (V'.Sub Unit)).IsEmb := GaussianFoundations.Flag.Map.isEmb_ofEmb e

theorem IsEmb.embed (h : IsEmb φ) : GaussianFoundations.Flag.Map.IsEmb φ := by
  obtain ⟨e, a⟩ := h.exists_emb
  rw [show φ = .ofEmb e from DFunLike.ext _ _ fun X => by simp only [GaussianFoundations.Flag.Map.ofEmb_apply, a]]; exact embed_emb e

theorem left_embed {V : Lin} [Sited V] [Complete V] : GaussianFoundations.Flag.Map.IsEmb (left : GaussianFoundations.Flag.Map (V.Sub Unit) _) := embed_emb _

theorem embed_right {V : Lin} [Sited V] [Complete V] : GaussianFoundations.Flag.Map.IsEmb (right : GaussianFoundations.Flag.Map (V.Sub Unit) _) := embed_emb _

theorem indep_left_right (X Y : W.Sub Unit) : Indep (left X) (right Y) := On.indep (on_left X) (on_right Y) disjoint_compl_right

theorem len_left_inf_right (X Y : W.Sub Unit) : GaussianFoundations.rk (left X ⊓ right Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y :=
  (indep_left_right X Y).rk_inf.trans (by simp -failIfUnchanged [left, right])

theorem Reduced.grade_red (R : Reduced W) : GaussianFoundations.Flag.Map.IsSpec R.red :=
  GaussianFoundations.Flag.Map.isSpec_ofSpec R.spec

export Reduced (grade_red)

end Host

namespace Av.NeutralBundleDegrees
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory
open scoped ENNReal

section
variable {L M : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} {X Y : L} {y z : GaussianFoundations.Flag L} {a b : ℝ}

@[simp] theorem len_indic (X : L) : GaussianFoundations.Flag.mean (GaussianFoundations.Flag.ind X) = GaussianFoundations.rk X := GaussianFoundations.Flag.mean_ind X

@[simp] theorem pair_indic_indic (X Y : L) : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) (GaussianFoundations.Flag.ind Y) = GaussianFoundations.rk (X ⊓ Y) := pair_ind X Y

@[simp] theorem indic_top : GaussianFoundations.Flag.ind (⊤ : L) = GaussianFoundations.Flag.const 1 := GaussianFoundations.Flag.ext fun t => by
  rw [GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.const_apply]; split_ifs <;> first | rfl | linarith

@[simp] theorem indic_bot : GaussianFoundations.Flag.ind (⊥ : L) = 0 := GaussianFoundations.Flag.ext fun t => by simp [GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.zero_apply]

theorem inCap_indic (X : L) : GaussianFoundations.Flag.ind X ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1) := by
  constructor <;> refine GaussianFoundations.Flag.le_def.2 fun t => ?_ <;> rw [GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.const_apply] <;> split_ifs <;> first | linarith | simp

theorem step_indic_of_mem {t : ℝ} (X : L) (h : 0 < t) (k : t ≤ 1) : (GaussianFoundations.Flag.ind X) t = X := by
  rw [GaussianFoundations.Flag.ind_apply, ite_eq_right h.not_ge, ite_eq_left k]

theorem map_apply_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (y : GaussianFoundations.Flag L) (t : ℝ) : (GaussianFoundations.Flag.map y f) t = f (y t) := rfl

theorem map_ind_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (X : L) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.ind X) f = GaussianFoundations.Flag.ind (f X) := GaussianFoundations.Flag.ext fun t => by
  simp only [map_apply_of_isSpec h, GaussianFoundations.Flag.ind_apply, apply_ite f, f.top, f.bot]

theorem map_smul_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (a : ℝ) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.map ((a : ℝ) • y) f = ((a : ℝ) • GaussianFoundations.Flag.map y f) :=
  GaussianFoundations.Flag.map_smul y _ a

theorem map_clip_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (y : GaussianFoundations.Flag L) (a b : ℝ) : GaussianFoundations.Flag.map (clip y a b) f = clip (GaussianFoundations.Flag.map y f) a b :=
  map_clip f y a b

theorem map_shift_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (y : GaussianFoundations.Flag L) (a : ℝ) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.shift y a) f = GaussianFoundations.Flag.shift (GaussianFoundations.Flag.map y f) a :=
  GaussianFoundations.Flag.map_shift y _ a

theorem len_grade (h : GaussianFoundations.Flag.Map.IsSpec f) (X : L) : GaussianFoundations.rk (f X) = GaussianFoundations.rk X := h.rk_eq X

theorem mean_map_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.mean (GaussianFoundations.Flag.map y f) = GaussianFoundations.Flag.mean y := (h.scales.mean y).trans (one_mul _)

theorem gap_grade_le (h : GaussianFoundations.Flag.Map.IsSpec f) (X Y : L) : GaussianFoundations.exc (f X) (f Y) ≤ GaussianFoundations.exc X Y := h.exc_map_map_le X Y

theorem gap_embed (h : GaussianFoundations.Flag.Map.IsEmb f) (X Y : L) : GaussianFoundations.exc (f X) (f Y) = GaussianFoundations.exc X Y := h.excess_map₃ X Y

theorem dist_map_le_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) (y z : GaussianFoundations.Flag L) : dist (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) ≤ dist y z :=
  h.dist_map_le y z

theorem continuous_map_of_isSpec (h : GaussianFoundations.Flag.Map.IsSpec f) : Continuous (GaussianFoundations.Flag.map · f) := h.continuous_map

theorem integrable_gap (y z : GaussianFoundations.Flag L) : Integrable fun t => GaussianFoundations.exc (y t) (z t) := integrable_gap_cut y z

theorem le_step_of_forall_lt (h : ∀ t < a, Y ≤ y t) : Y ≤ y a :=
  ge_of_tendsto (f := (⇑y)) ((GaussianFoundations.Flag.tendsto_left y a).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self))
    (eventually_nhdsWithin_of_forall h)

theorem len_modular (X Y : L) : GaussianFoundations.rk (X ⊓ Y) + GaussianFoundations.rk (X ⊔ Y) = GaussianFoundations.rk X + GaussianFoundations.rk Y := by linarith [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X Y, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub X Y]

theorem len_le_len (h : X ≤ Y) : GaussianFoundations.rk X ≤ GaussianFoundations.rk Y := GaussianFoundations.rk_strictMono.monotone h

def closedLattice (S : Set L) (h : GaussianFoundations.Flag.IsLat (· ∈ S)) (c : IsClosed S) : CompleteSublattice L := .mk' S
  (fun s l => by
    rw [(sSup_le fun X m => GaussianFoundations.Flag.le_lub (fun X : s => X.1) ⟨X, m⟩).antisymm (GaussianFoundations.Flag.lub_le fun X => le_sSup X.2)]
    exact h.lub c fun X => l X.2)
  fun s l => by
    rw [(le_sInf fun X m => GaussianFoundations.Flag.glb_le (fun X : s => X.1) ⟨X, m⟩).antisymm' (GaussianFoundations.Flag.le_glb fun X => sInf_le X.2)]
    exact h.glb c fun X => l X.2

theorem step_add_mem_cone₂ {D : CompleteSublattice L} (h : ∀ t, y t ∈ D) (k : ∀ t, z t ∈ D) (t : ℝ) : (y + z) t ∈ D := by
  rw [show (y + z) t = ⨅ a : ℚ, y a ⊔ z (t - a) from (le_iInf (GaussianFoundations.Flag.glb_le _)).antisymm (GaussianFoundations.Flag.le_glb (iInf_le _))]
  exact D.sInfClosed (Set.forall_mem_range.2 fun _ => D.supClosed (h _) (k _))

def above (X : L) (y : GaussianFoundations.Flag L) : ℝ := GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y

end

variable {W : Lin} [World W] {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {X Y Z lo hi : W.Sub Unit}

@[simp] theorem total_eq {V : Lin} [GaussianFoundations.Ranked V] [GaussianFoundations.Complete V] : GaussianFoundations.rk (⊤ : V.Sub Unit) = 1 := by simp -failIfUnchanged []

theorem len_le_one (X : W.Sub Unit) : GaussianFoundations.rk X ≤ 1 := (GaussianFoundations.Flag.rk_le_top X).trans_eq total_eq

theorem ht_bot : extendedHeight (⊥ : W.Sub Unit) = 0 := by simp

theorem ht_top : extendedHeight (⊤ : W.Sub Unit) = 0 := by simp

theorem ht_sup_le (X Y : W.Sub Unit) : extendedHeight (X ⊔ Y) ≤ extendedHeight X + extendedHeight Y := GaussianFoundations.Flag.eheight_sup_le X Y

theorem ht_inf_le (X Y : W.Sub Unit) : extendedHeight (X ⊓ Y) ≤ extendedHeight X + extendedHeight Y := GaussianFoundations.Flag.eheight_inf_le X Y

theorem ht_sup_ne (h : extendedHeight X ≠ ∞) (k : extendedHeight Y ≠ ∞) : extendedHeight (X ⊔ Y) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (ht_sup_le X Y)

theorem ht_inf_ne (h : extendedHeight X ≠ ∞) (k : extendedHeight Y ≠ ∞) : extendedHeight (X ⊓ Y) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (ht_inf_le X Y)

theorem ht_sup_zero (h : extendedHeight X = 0) (k : extendedHeight Y = 0) : extendedHeight (X ⊔ Y) = 0 := by simpa [h, k] using ht_sup_le X Y

theorem ht_inf_zero (h : extendedHeight X = 0) (k : extendedHeight Y = 0) : extendedHeight (X ⊓ Y) = 0 := by simpa [h, k] using ht_inf_le X Y

theorem ht_ne_of_zero (h : extendedHeight X = 0) : extendedHeight X ≠ ∞ := h ▸ ENNReal.zero_ne_top

variable (W) in
def neutralSublattice : CompleteSublattice (W.Sub Unit) := closedLattice {X | extendedHeight X = 0} ⟨ht_bot, ht_top, ht_inf_zero, ht_sup_zero⟩ <| by
  simpa [Set.preimage] using (GaussianFoundations.Flag.lowerSemicontinuous_eheight (L := W) (ι := Unit)).isClosed_preimage 0

theorem mem_neutrals : X ∈ neutralSublattice W ↔ extendedHeight X = 0 := .rfl

open GaussianFoundations GaussianFoundations.Motives in
theorem ht_emb (h : IsEmb φ) (X : W.Sub Unit) : extendedHeight (φ X) = extendedHeight X := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨τ, g, e⟩ := h.exists_perm c
  rw [e X o, ← Flag.height_ind, ← Aut.smul_ind]; simp

theorem ht_left (X : W.Sub Unit) : extendedHeight (left X) = extendedHeight X := ht_emb isEmb_left X

theorem indep (h : IsProd φ ψ) : Shtuka₂.Indep φ ψ := ⟨total_eq, h.left.embed, h.right.embed, fun X Y => by
  obtain ⟨χ, f, a, b⟩ := h.exists_emb
  rw [← a, ← b, ← f.embed.inf, f.embed.rk_eq, len_left_inf_right]⟩

theorem rk_sup_inf_of_isProd (h : IsProd φ ψ) (le : lo ≤ hi) (Z : W.Sub Unit) : GaussianFoundations.rk (φ lo ⊔ φ hi ⊓ ψ Z) = GaussianFoundations.rk lo + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.rk Z := by
  have := len_modular (φ lo) (φ hi ⊓ ψ Z)
  rw [← inf_assoc, inf_eq_left.2 (φ.mono le), (indep h).len_inf, (indep h).len_inf, h.left.embed.rk_eq] at this
  linarith

open GaussianFoundations in
theorem ht_cylinder (i : Indep lo Z) (j : Indep hi Z) (le : lo ≤ hi) (a : Bdl lo) (b : Bdl hi) (c : Bdl Z) :
    ht (lo ⊔ hi ⊓ Z) = (1 - rk Z) * ht lo + rk Z * ht hi + (rk hi - rk lo) * ht Z := by
  have x := ht_sup_add_inf a (Bdl.inf b c)
  have y := ht_sup_add_inf (Bdl.sup a (Bdl.inf b c)) c
  rw [show lo ⊓ (hi ⊓ Z) = lo ⊓ Z by order] at x
  rw [show (lo ⊔ hi ⊓ Z) ⊓ Z = hi ⊓ Z by order, show lo ⊔ hi ⊓ Z ⊔ Z = lo ⊔ Z by order] at y
  linarith [i.ht_inf a c, j.ht_inf b c, i.ht_sup a c]

open GaussianFoundations GaussianFoundations.Flag in
theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.eht_sup_inf_eq (h : IsProd φ ψ) (le : lo ≤ hi) (a : extendedHeight lo ≠ ∞) (b : extendedHeight hi ≠ ∞) (c : extendedHeight Z ≠ ∞) :
    extendedHeight (φ lo ⊔ φ hi ⊓ ψ Z) = .ofReal (1 - GaussianFoundations.rk Z) * extendedHeight lo + .ofReal (GaussianFoundations.rk Z) * extendedHeight hi + .ofReal (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * extendedHeight Z := by
  obtain ⟨χ, f, l, r⟩ := h.exists_emb
  rw [← l, ← l, ← r, ← f.embed.inf, ← f.embed.sup, ht_emb f, ← ht_left lo, ← ht_left hi, ← ht_emb isEmb_right Z]
  rw [← ht_left, eheight_ne_top] at a b
  rw [← ht_emb isEmb_right, eheight_ne_top] at c
  have p := sub_nonneg.2 (len_le_one Z)
  have q := sub_nonneg.2 (FiniteCoverTheory.Flags.rk_monotone le)
  have n := GaussianFoundations.rk_nonneg Z
  have := ht_nonneg a; have := ht_nonneg b; have := ht_nonneg c
  rw [eht_eq_ofReal_of_finiteHeight (Bdl.sup a (Bdl.inf b c)), eht_eq_ofReal_of_finiteHeight a, eht_eq_ofReal_of_finiteHeight b, eht_eq_ofReal_of_finiteHeight c,
    ht_cylinder (indep_left_right ..) (indep_left_right ..) (GaussianFoundations.Flag.Map.mono Host.left le) a b c, ← ENNReal.ofReal_mul p, ← ENNReal.ofReal_mul q,
    ← ENNReal.ofReal_mul n, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp -failIfUnchanged only [left_embed.rk_eq, embed_right.rk_eq]

theorem gap_red (R : Reduced W) (h : extendedHeight X = 0) (k : extendedHeight Y = 0) : GaussianFoundations.exc (R.red X) (R.red Y) = GaussianFoundations.exc X Y := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← len_grade R.grade_red (X ⊓ Y), len_grade R.grade_red X]
  simp only [Reduced.red, GaussianFoundations.Flag.Map.ofSpec_apply, R.spec_inf (GaussianFoundations.Flag.eheight_eq_zero.1 h) (GaussianFoundations.Flag.eheight_eq_zero.1 k)]

variable [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {S : Finset ℕ} {d : ℝ}
open GaussianFoundations.Motives GaussianFoundations.Integers

theorem exists_typical (𝒟 : PrimeDivisors W Nat.Primes) (p) {Δ : ℝ} (pos : 0 < Δ) (h : extendedHeight X ≠ ∞) (k : extendedHeight Y = 0) : ∃ᵐ ω ∂placesOver 𝒟 p,
    GaussianFoundations.exc X Y ≤ GaussianFoundations.exc ((deepAt ω (Δ * 𝒟.ord p ω)).red X) ((deepAt ω (Δ * 𝒟.ord p ω)).red Y) + (extendedHeight X).toReal / Δ := by
  have l := integral_response_le_pair_add_height (x := .ind Y) (y := .ind X) 𝒟 p pos (GaussianFoundations.Flag.height_eq_zero.1 (by simpa)) (by simpa)
  have i : Integrable (fun v => response v (Δ * 𝒟.ord p v) (.ind Y) (.ind X)) (placesOver 𝒟 p) :=
    .of_bound (measurable_id.response ((GaussianFoundations.Places.measurable_order _).const_mul _)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)
  refine (frequently_ae_iff.2 (measure_le_integral_pos i).ne').mp ((ae_liesOver 𝒟 p).mono fun v o le => ?_)
  have := Values.le_rampPairing_of_small_defect_centred (v := v) (mul_pos pos o.pos) le_rfl Y X
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, len_grade (grade_red _), inf_comm, inf_comm (Reduced.red _ X)]
  simp only [Values.centred, rampPairing_shift_left, GaussianFoundations.Flag.mean_ind, GaussianFoundations.Flag.pair_ind, GaussianFoundations.Flag.meanOn_ind, GaussianFoundations.Flag.height_ind] at this l
  change _ - GaussianFoundations.rk (Y ⊓ X) ≤ _ - GaussianFoundations.rk (redAt v _ Y ⊓ redAt v _ X) + _
  linarith

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Lies.emb (h : Lies 𝒟 S Y X d) (e : IsEmb φ) : Lies 𝒟 S (φ Y) (φ X) d := by
  obtain ⟨T, c, x, y⟩ := GaussianFoundations.Site.exists_large ((GaussianFoundations.eventually_on X).and (GaussianFoundations.eventually_on Y))
  obtain ⟨τ, g, e⟩ := e.exists_perm c
  obtain ⟨s, Δ, E, le, h⟩ := h
  refine ⟨s, Δ, E, le, fun p m => ⟨(h p m).1, (h p m).2.1, (h p m).2.2.1, ?_⟩⟩
  filter_upwards [(h p m).2.2.2, ae_liesOver 𝒟 p] with v k o
  simpa [e X x, e Y y, o.regular.reductionLE_iff_redAt_le (mul_pos (h p m).2.1 o.pos), ← Aut.smul_redAt, ← perm_redAt] using k

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Lies.zero (S : Finset ℕ) (Y X : W.Sub Unit) : Lies 𝒟 S Y X 0 := ⟨∅, 0, fun _ => ∅, by simp, by simp⟩

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Lies.mono {X' Y' : W.Sub Unit} (h : Lies 𝒟 S Y X d) (a : Y' ≤ Y) (b : X ≤ X') : Lies 𝒟 S Y' X' d := by
  obtain ⟨s, Δ, E, le, h⟩ := h
  refine ⟨s, Δ, E, le, fun p m => ⟨(h p m).1, (h p m).2.1, (h p m).2.2.1, ?_⟩⟩
  filter_upwards [(h p m).2.2.2, ae_liesOver 𝒟 p] with v k o n
  have q := mul_pos (h p m).2.1 o.pos
  exact ((ReductionLE.of_le a).trans (k n) q).trans (.of_le b) q

end Av.NeutralBundleDegrees
end FiniteCoverTheory.DivisibilityMarkings
