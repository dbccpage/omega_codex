import Gln.GaussianModel.AllRanks.Code.NearestFlag
import Gln.GaussianModel.Ramanujan.Pigeonhole.DephasingByReading
import Gln.GaussianModel.Ramanujan.Pigeonhole.GateMaps
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.SignChanges
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent RamanujanBound Lin.Sub Finset Function
open RamanujanBound.Pigeon (moves Lawful)

variable {L : Lin} {ι κ σ c β : Type} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype c] {X Y : L.Sub ι} {U S : Set Site}

def act (u : ι → Op L) : L.Map ι ι := ⟨fun x p => u p (x p), (Pigeon.lawful_ops u id).imp fun _ => And.right⟩

@[simp] theorem act_apply (u : ι → Op L) (x) : act u x = fun p => u p (x p) := rfl

theorem hasMap_act {P : Class L} {u : ι → Op L} (h : ∀ p, P (u p).graph) : P.HasMap (act u) := by
  obtain ⟨Γ, m, e⟩ := Lawful.ops h id
  rwa [show Γ = (act u).graph by ext v; rw [← Sum.elim_comp_inl_inr v]; exact (e ..).trans (Lin.Map.rel_graph (f := act u)).symm] at m

variable [Tensor L]

def spread (u : κ → ι → Op L) : Flag.Map (L.Sub ι) (L.Sub ι) :=
  ⟨fun X => X ⊔ univ.sup fun v => (act (u v)).image X, fun _ _ l => sup_le_sup l (sup_mono_fun fun _ _ => Lin.Map.image_mono _ l), by simp, by simp,
    1 + #(univ : Finset κ), fun X Y l => (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)).trans <| (excess_sup_sup ..).trans <| by
      rw [← excess_of_ge₂ l, one_add_mul]; gcongr
      induction (univ : Finset κ) using Finset.cons_induction with
      | empty => simp
      | cons a s n ih => grw [sup_cons, sup_cons, excess_sup_sup, ih, Lin.Map.excess_image_le₄, card_cons]; push_cast; linarith⟩

variable {u : κ → ι → Op L}

theorem spread_apply : spread u X = X ⊔ univ.sup fun v => (act (u v)).image X := rfl

theorem spread_le : spread u X ≤ Y ↔ X ≤ Y ∧ ∀ v, ∀ x ∈ X, (fun p => u v p (x p)) ∈ Y := by
  simp only [spread_apply, _root_.sup_le_iff, Finset.sup_le_iff, Lin.Map.image_le_iff]; simp [SetLike.le_def]

theorem le_spread : X ≤ spread u X := le_sup_left
theorem mem_spread {x} (h : x ∈ X) (v) : (fun p => u v p (x p)) ∈ spread u X := (spread_le.1 le_rfl).2 v x h

theorem enlarges_spread : Enlarges (spread u) := ⟨fun _ => le_spread, fun _ _ => by
  simp only [spread_apply, Lin.Map.image_sup]; rw [sup_sup_sup_comm, ← sup_sup]; rfl⟩

theorem perm_spread (o : ∀ v p, Lies U (u v p)) {g : Laurent.Sym} (e : ∀ s ∈ U, g s = s) : perm g (spread u X) = spread u (perm g X) := by
  have this (v) : perm g (act (u v)).graph = (act (u v)).graph := On.fixed (hasMap_act fun _ => Op.lies_iff.1 (o ..)) e
  simp only [spread_apply, Hom.map_sup, Hom.map_finsetSup, Lin.Map.image, Hom.map_relImage, this]

structure Scale (L : Lin) [Tensor L] (U : Set Site) (c : Type) where
  cluster : c → ℕ
  u : c → c → Op L
  lies (v w) : Lies U (u v w)
  self (v) : u v v = 1
  other (v w) : cluster w = cluster v → w ≠ v → u v w = 0

namespace Scale
variable (s : Scale L U c) (f : ι → c)

abbrev along : Flag.Map (L.Sub ι) (L.Sub ι) := spread fun v p => s.u v (f p)

variable {f} (o : On Uᶜ X)
include o

omit [Fintype c] in
theorem apply_mem {x} (m : x ∈ X) (v w) : (fun p => s.u v w (x p)) ∈ X := Op.apply_mem (On.indep_compl (Op.lies_iff.1 (s.lies v w)) o).symm m

theorem along_eq (h : Splits f X) : s.along f X = X :=
  le_spread.antisymm' (spread_le.2 ⟨le_rfl, fun v _ m => h.glue _ (s.apply_mem o m v)⟩)

theorem splits_along (h : Splits (fun p => s.cluster (f p)) X) : Splits f (s.along f X) := splits_iff_fibres.2 fun b => by
  have k (x) (m : x ∈ X) : {p | f p = b}.indicator x ∈ s.along f X := by
    convert mem_spread (u := fun v p => s.u v (f p)) (h {s.cluster b} x m) b using 2 with p
    by_cases e : f p = b; simp [e, s.self]
    by_cases k : s.cluster (f p) = s.cluster b <;> simp [e, k, s.other]
  have : s.along f X ≤ (s.along f X).comap (mask {p | f p = b}) := spread_le.2 ⟨fun x m => by simpa using k x m, fun v x m => by
    rw [mem_comap, mask_app]; convert k _ (s.apply_mem o m v b) using 1; exact Set.indicator_congr fun p (e : _ = _) => by simp [e]⟩
  simpa [SetLike.le_def] using this

end Scale

structure FlagSplittingStep (U : Set Site) (f : ι → β) (F : GaussianFoundations.Flag (L.Sub ι) → GaussianFoundations.Flag (L.Sub ι)) : Prop where
  lies {S y} : Disjoint U S → y.In (On S ·) → (F y).In (On S ·)
  d2_le (y z) : (F y).d2 (F z) ≤ y.d2 z
  splits {γ : Type} {g : ι → γ} {y} : y.In (Splits g) → (F y).In (Splits g)
  fix {x} : x.In (On Uᶜ ·) → x.In (Splits f) → F x = x

namespace FlagSplittingStep
variable {f : ι → β} {F G : GaussianFoundations.Flag (L.Sub ι) → GaussianFoundations.Flag (L.Sub ι)} (h : FlagSplittingStep U f F) (y : GaussianFoundations.Flag (L.Sub ι))
include h

theorem comp (k : FlagSplittingStep U f G) : FlagSplittingStep U f fun y => F (G y) :=
  ⟨fun d o => h.lies d (k.lies d o), fun _ _ => (h.d2_le ..).trans (k.d2_le ..), fun s => h.splits (k.splits s), fun o s => by rw [k.fix o s, h.fix o s]⟩

theorem pair_le {x : GaussianFoundations.Flag (L.Sub ι)} (o : x.In (On Uᶜ ·)) (s : x.In (Splits f)) : y.pair x ≤ (F y).pair x := le_of_not_gt fun l => by
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) (‖y‖ ^ 2)
  have := pow_le_pow_left₀ (Flag.d2_nonneg ..) (h.d2_le y ((n : ℝ) • x)) 2
  rw [h.fix (o.smul (Flag.isLat_class _) _) (s.smul (isLat_splits _) _)] at this
  simp only [Flag.d2_sq, Flag.pair_smul_right _ _ n.cast_nonneg, nsmul_eq_mul] at this k
  linarith [sq_nonneg ‖y‖, sq_nonneg ‖F y‖]

theorem mean : (F y).mean = y.mean :=
  have k (a) := h.pair_le y ((Flag.isLat_class _).const a) ((isLat_splits _).const a)
  le_antisymm (by simpa using k (-1)) (by simpa using k 1)

end FlagSplittingStep

variable [Complete L] (cell : σ → ι → c)

omit [Fintype c] in
theorem exists_last [Nonempty ι] (s : Finset σ) : ∃ F, FlagSplittingStep (L := L) U (swap cell) F ∧ (∀ y, ∀ i ∈ s, (F y).In (Splits (cell i))) ∧
    ∀ (y x) (t : σ → L.Sub ι), x.In (Splits (swap cell)) → (Pairwise fun k i => Splits (cell k) (t i)) →
      ∑ i, y.meanOn (t i) - ∑ i, (F y).meanOn (t i) ≤ Nat.card ι * (√(#s) * normalisedDist y x) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨id, ⟨fun _ => id, by simp, id, by simp⟩, by simp⟩
  | cons a s n ih =>
    obtain ⟨F, h, sp, loss⟩ := ih
    have one {x : GaussianFoundations.Flag (L.Sub ι)} (m : x.In (Splits (swap cell))) : x.In (Splits (cell a)) := fun t => (m t).mono fun _ _ e => congrFun e a
    refine ⟨_, h.comp (G := nearestSplitFlag (cell a)) ⟨fun _ o => nearestSplitFlag_mem (On.closed _) o _,
      fun _ _ => Pigeon.d2_nearest_le (nearest_nearestSplitFlag ..) (nearest_nearestSplitFlag ..), (splits_nearestSplitFlag_of · _), fun _ m => nearestSplitFlag_eq_self (one m)⟩,
      fun y => (forall_mem_cons ..).2 ⟨h.splits (splits_nearestSplitFlag _ _), sp _⟩, fun y x t m k => ?_⟩
    have first : ∑ i, y.meanOn (t i) - ∑ i, (nearestSplitFlag (cell a) y).meanOn (t i) ≤ Nat.card ι * normalisedDist y (nearestSplitFlag (cell a) y) := by
      classical
      rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ a)]; simp only [← Flag.pair_ind]
      refine add_le_of_le_of_nonpos ((le_of_abs_le (Flag.abs_pair_sub_le ..)).trans ?_)
        (sum_nonpos fun i m => sub_nonpos.2 ((nearest_nearestSplitFlag ..).pair_le ((isLat_splits _).ind (k (ne_of_mem_erase m).symm))))
      grw [Flag.norm_ind, rk_le_card, d2_eq_normalisedDist, mul_right_comm, Real.mul_self_sqrt] <;> simp
    have p := nearestSplitFlag_pythagoras y (one m)
    have : normalisedDist y (nearestSplitFlag (cell a) y) + √(#s) * normalisedDist (nearestSplitFlag (cell a) y) x ≤ √(#(s.cons a n)) * normalisedDist y x := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
      grw [mul_pow, ← p, Real.sq_sqrt (Nat.cast_nonneg _), card_cons, Nat.cast_succ]
      conv_rhs => rw [← Real.sq_sqrt (#s).cast_nonneg]
      linarith [sq_nonneg (√(#s) * normalisedDist y (nearestSplitFlag (cell a) y) - normalisedDist (nearestSplitFlag (cell a) y) x)]
    grw [← this]; linarith [loss (nearestSplitFlag (cell a) y) x t m k]

variable (two : ∀ x : L.M, x + x = 0 → x = 0) (cU : U.Countable) [Nonempty ι]
include two cU

open Maass.HardSubspace₂.SeparatingFlags₂.Mixing (negate mem_negate) in
theorem exists_step (s : Scale L U c) : ∃ F, FlagSplittingStep U (swap cell) F ∧ ∀ y : GaussianFoundations.Flag (L.Sub ι), y.In (On Uᶜ ·) →
    phase (swap cell) (F y) ≤ phase (swap cell) y / 4 + phase (fun p i => s.cluster (cell i p)) y ∧
    ∀ (t : σ → L.Sub ι), ∀ γ ≥ 0, (∀ i, On Uᶜ (t i)) → (Pairwise fun k i => Splits (cell k) (t i)) → (∀ i, exc (s.along (cell i) (t i)) (t i) ≤ γ ^ 2 * Nat.card ι) →
      ∑ i, y.meanOn (t i) - ∑ i, (F y).meanOn (t i) ≤ Nat.card ι * √(Fintype.card σ) * (8 * γ * phase (swap cell) y) := by
  classical
  have big (i) : Enlarges (s.along (cell i)) := enlarges_spread
  choose F h using exists_isProximalFlag big (Flag.isLat_class (On Uᶜ)) (On.closed _ _)
  have still {x : GaussianFoundations.Flag (L.Sub ι)} {i} (o : x.In (On Uᶜ ·)) (k : x.In (Splits (cell i))) : moves (s.along (cell i)) x = 0 :=
    Flag.d2_eq_zero.2 (GaussianFoundations.Flag.ext fun t => (s.along_eq (o t) (k t)).symm)
  have bound (y) {x : GaussianFoundations.Flag (L.Sub ι)} (o) (k : x.In (Splits (swap cell))) :=
    (h y).le_of_still o fun i => still o fun t => (k t).mono fun _ _ e => congrFun e i
  have calm : FlagSplittingStep U (swap cell) F := by
    refine ⟨fun {S y} d o t => ?_, fun y z => (h y).d2_le (h z), fun {_ g y} k t B x m => ?_, fun {x} o k => ?_⟩
    · obtain ⟨T, cT, oT⟩ := Maass.exists_on_of_stronglyMeasurable y.antitone.stronglyMeasurable
      refine On.mono (On.inter ((h y).mem t) ((on_iff (cU.union (cT.mono (Set.inter_subset_left (t := S))))).2 fun g e => ?_)) (by grind)
      have u : ∀ s ∈ U, g s = s := fun s m => e s (.inl m)
      exact congr($((h y).fixed big (Flag.Map.isEmb_ofEmb (perm g)) (fun X o => by
        simpa [g.image_compl, Site.image_of_fix u] using On.image o g) (fun _ _ => (perm_spread (fun _ _ => s.lies ..) u).ge)
        (GaussianFoundations.Flag.ext fun t => On.fixed (On.inr (On.inter (oT t) (o t))) e)) t)
    · have e := Maass.HardSubspace₂.SeparatingFlags₂.Mixing.isEmb (L := L) (Maass.HardSubspace₂.SeparatingFlags₂.Mixing.unimodular_sign (g ⁻¹' B))
      have : (F y).map (negate (g ⁻¹' B)) = F y := (h y).fixed big e (fun _ => (On _).map)
        (fun i X => spread_le.2 ⟨Flag.Map.mono _ le_spread, fun v x m => (mem_negate _).2 (by
          simpa [apply_ite (s.u v _)] using mem_spread (u := fun v p => s.u v (cell i p)) ((mem_negate _).1 m) v)⟩)
        (Flag.eq_of_le_of_mean_le (fun t x m => (mem_negate _).2 (by
          convert sub_mem (k t Bᶜ x m) (k t B x m) using 2 with p; by_cases b : g p ∈ B <;> simp [b])) (e.mean _).le).symm
      exact Maass.HardSubspace₂.SeparatingFlags₂.Mixing.indicator_mem _ two m (this.ge t m)
    · exact Flag.d2_eq_zero.1 ((sq_nonpos_iff _).1 (le_of_add_le_of_nonneg_right ((bound x o k).trans (by simp)) (by positivity)))
  have total {y : GaussianFoundations.Flag (L.Sub ι)} (o : y.In (On Uᶜ ·)) : 64 * ∑ i, moves (s.along (cell i)) (F y) ^ 2 ≤ Nat.card ι * phase (swap cell) y ^ 2 := by
    rw [phase, normalisedDist_sq, mul_div_cancel₀ _ (by simp)]
    exact le_of_add_le_of_nonneg_left (bound y (nearestSplitFlag_mem (On.closed _) o _) (splits_nearestSplitFlag _ _)) (sq_nonneg _)
  refine ⟨F, calm, fun y o => ⟨?_, fun t γ γ0 ot st small => ?_⟩⟩
  · set x := nearestSplitFlag (fun p i => s.cluster (cell i p)) y
    have a (i) : phase (fun p v => decide (cell i p = v)) (F x) ^ 2 ≤ moves (s.along (cell i)) (F x) ^ 2 / Nat.card ι := by
      rw [moves, ← normalisedDist_sq]; gcongr; simp
      exact phase_le fun t => (s.splits_along ((h x).mem t) ((calm.splits (splits_nearestSplitFlag _ y) t).mono fun _ _ e => congrFun e i)).mono (by simp +contextual)
    have b : phase (swap cell) (F x) ≤ phase (swap cell) x / 4 := by
      refine (phase_mono (f := fun p i v => decide (cell i p = v)) (fun p q e => funext fun i => by simpa using congr($e i (cell i q))) _).trans
        (le_of_sq_le_sq ((phase_pi_sq ..).trans ?_) (div_nonneg (by simp) (by simp)))
      grw [a, ← sum_div, ← mul_div_assoc, div_le_iff₀ (mod_cast Nat.card_pos)]
      linarith [total (y := x) (nearestSplitFlag_mem (On.closed _) o _)]
    refine (phase_le (splits_nearestSplitFlag _ (F x))).trans ((normalisedDist_triangle _ (F x) _).trans ((add_comm ..).trans_le
      (add_le_add (b.trans ?_) (normalisedDist_le_normalisedDist (calm.d2_le ..)))))
    gcongr; exact nearestSplitFlag_after ..
  · have a (i) : y.meanOn (t i) - (F y).meanOn (t i) ≤ 64 * (moves (s.along (cell i)) (F y) * (γ * √(Nat.card ι))) := by
      have o := (Flag.isLat_class (On Uᶜ)).ind (ot i)
      have := (h y).pair_le big (Flag.isLat_class _) (On.closed _ _) o
      rw [Fintype.sum_eq_single i fun k n => by rw [still o ((isLat_splits _).ind (st n)), mul_zero], Flag.pair_ind, Flag.pair_ind] at this
      refine this.trans ?_; gcongr; exact Flag.d2_nonneg ..
      grw [moves, Flag.map_ind, Flag.d2_ind, dist_of_le le_spread, ← excess_of_ge₂ le_spread, small, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq γ0]
    grw [← sum_sub_distrib, a, ← mul_sum, ← sum_mul]
    have p : 0 ≤ phase (swap cell) y := phase_nonneg
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    grw [sq_sum_le_card_mul_sum_sq, card_univ]
    linarith [mul_le_mul_of_nonneg_left (total o) (show 0 ≤ Fintype.card σ * γ ^ 2 * Nat.card ι by positivity)]

theorem exists_gentle (s : ℕ → Scale L U c) (m : ℕ) : ∃ F, FlagSplittingStep U (swap cell) F ∧ (∀ y i, (F y).In (Splits (cell i))) ∧
    ∀ (y : GaussianFoundations.Flag (L.Sub ι)) (t : σ → L.Sub ι) (μ d : ℝ), y.In (On Uᶜ ·) → (∀ i, On Uᶜ (t i)) → (Pairwise fun k i => Splits (cell k) (t i)) →
      (∀ l < m, ∀ i, exc ((s l).along (cell i) (t i)) (t i) ≤ Nat.card ι / 8 ^ l) → phase (swap cell) y ≤ d →
      (∀ l < m, phase (fun p i => (s l).cluster (cell i p)) y ≤ 2 ^ l * μ) →
        ∑ i, y.meanOn (t i) - ∑ i, (F y).meanOn (t i) ≤ Nat.card ι * √(Fintype.card σ) * (64 * (3 / 8) ^ m * d + 256 * (1 - (3 / 8) ^ m * 2 ^ m) * μ) := by
  induction m with
  | zero =>
    obtain ⟨F, h, sp, loss⟩ := exists_last (L := L) (U := U) cell univ
    refine ⟨F, h, by simpa using sp, fun y t μ d _ _ st _ far _ => (loss y _ t (splits_nearestSplitFlag _ y) st).trans ?_⟩
    rw [mul_assoc, card_univ, ← phase]; gcongr; linarith [phase_nonneg.trans far]
  | succ m ih =>
    obtain ⟨⟨F, h, sp, loss⟩, G, k, step⟩ := And.intro ih (exists_step cell two cU (s m))
    refine ⟨_, h.comp k, fun _ => sp _, fun y t μ d o ot st small far near => ?_⟩
    have a := (step y o).2 t ((3 / 8) ^ m) (by positivity) ot st fun i => (small m (by simp) i).trans (by
      rw [div_eq_inv_mul, pow_right_comm, ← inv_pow]; gcongr; norm_num)
    have b := loss (G y) t μ (d / 4 + 2 ^ m * μ) (k.lies disjoint_compl_right o) ot st (fun l h => small l (by omega))
      (by linarith [(step y o).1, near m (by simp)]) fun l h =>
        (phase_le (k.splits (splits_nearestSplitFlag _ y))).trans ((normalisedDist_le_normalisedDist (k.d2_le ..)).trans (near l (by omega)))
    grw [far] at a
    simp only [pow_succ]; linarith

end Grand.Code
