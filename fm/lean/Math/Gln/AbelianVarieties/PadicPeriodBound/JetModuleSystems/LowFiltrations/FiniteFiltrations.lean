import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Finite
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Kt
open MeasureTheory ValLat
variable {L L' : Type} [RkLat L] [RkLat L'] {x y : Fil L} {R R' : ℝ}

theorem lev (f : (Set.range x.step).Finite) (w : x.Within R) : ∃ β : L → ℝ, ∀ a, x.step a ≠ ⊥ → x.step (β (x.step a)) = x.step a ∧ a ≤ β (x.step a) := by
  refine ⟨fun S => sSup {a | x.step a = S}, fun a n => ?_⟩
  have b : BddAbove {c | x.step c = x.step a} := ⟨R, fun c h => not_lt.1 fun l => n (h ▸ w.high c l)⟩
  have l := le_csSup b (show a ∈ _ from rfl)
  refine ⟨(x.anti l).antisymm ?_, l⟩
  obtain ⟨c, k, e⟩ := Fil.exists_lt_step_eq f (sSup {c | x.step c = x.step a})
  obtain ⟨d, m, k⟩ := exists_lt_of_lt_csSup (s := {c | x.step c = x.step a}) ⟨a, rfl⟩ k
  exact (show x.step d = _ from m).ge.trans ((x.anti k.le).trans e.le)
theorem box_rep (f : (Set.range x.step).Finite) (w : x.Within R) (f' : (Set.range y.step).Finite) (w' : y.Within R') : ∃ β : L × L → ℝ, ∀ c,
    (x ⊞₂ y).step c = ((f.toFinset.erase ⊥ ×ˢ f'.toFinset.erase ⊥).filter (c ≤ β ·)).sup fun p => p.1 ⊓ p.2 := by
  obtain ⟨β, h⟩ := lev f w
  obtain ⟨γ, h'⟩ := lev f' w'
  refine ⟨fun p => β p.1 + γ p.2, fun c => ?_⟩
  rw [Fil.box_step]
  refine le_antisymm ?_ (le_iInf₂ fun c' l => Finset.sup_le fun p m => ?_)
  · set s := f.toFinset.erase ⊥ ×ˢ f'.toFinset.erase ⊥
    obtain ⟨c', l, k⟩ : ∃ c' < c, ∀ p ∈ s, c' ≤ β p.1 + γ p.2 → c ≤ β p.1 + γ p.2 := by
      have : ∀ᶠ c' in nhdsWithin c (Set.Iio c), c' < c ∧ ∀ p ∈ s, c' ≤ β p.1 + γ p.2 → c ≤ β p.1 + γ p.2 :=
        eventually_mem_nhdsWithin.and ((eventually_all_finset s).2 fun p _ => (le_or_gt c (β p.1 + γ p.2)).elim (fun a => .of_forall fun _ _ => a)
          fun a => (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds a)).mono fun _ u v => (u.not_ge v).elim)
      exact this.exists
    refine iInf₂_le_of_le c' l (iSup_le fun a => ?_)
    by_cases n : x.step a = ⊥
    · simp [n]
    by_cases n' : y.step (c' - a) = ⊥
    · simp [n']
    have m : (x.step a, y.step (c' - a)) ∈ s := by simp [s, n, n']
    exact Finset.le_sup (f := fun p : L × L => p.1 ⊓ p.2) (Finset.mem_filter.2 ⟨m, k _ m (by linarith [(h _ n).2, (h' _ n').2])⟩)
  · obtain ⟨S, T⟩ := p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, Set.Finite.mem_toFinset] at m
    obtain ⟨⟨⟨n, a, rfl⟩, n', b, rfl⟩, k⟩ := m
    refine le_iSup_of_le (β (x.step a)) (inf_le_inf (h a n).1.ge ((h' b n').1.ge.trans (y.anti ?_)))
    linarith [show c' < c from l]
theorem cnt {P : Type} (s : Finset P) (β : P → ℝ) (g : Finset P → L) : (Set.range fun c => g (s.filter (c ≤ β ·))).encard ≤ (s.card + 1 : ℕ) := by
  have : (Set.range fun c => g (s.filter (c ≤ β ·))) ⊆ insert (g ∅) ((fun p => g (s.filter (β p ≤ β ·))) '' s) := by
    rintro _ ⟨c, rfl⟩
    rcases (s.filter (c ≤ β ·)).eq_empty_or_nonempty with e | e
    · exact .inl (congrArg g e)
    · obtain ⟨p, m, k⟩ := Finset.exists_min_image _ β e
      rw [Finset.mem_filter] at m
      exact .inr ⟨p, m.1, congrArg g (Finset.filter_congr fun q u => ⟨m.2.trans, fun v => k q (Finset.mem_filter.2 ⟨u, v⟩)⟩)⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_insert_le _ _).trans ?_)
  push_cast
  exact add_le_add ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard s).le) le_rfl
theorem filtration_within_mono (w : x.Within R) (l : R ≤ R') : x.Within R' := ⟨fun a h => w.low a (by linarith), fun a h => w.high a (l.trans_lt h)⟩
theorem within_boxAdd (w : x.Within R) (w' : y.Within R') : (x ⊞₂ y).Within (R + R') := by
  constructor <;> intro c h <;> rw [Fil.box_step]
  · exact top_unique (le_iInf₂ fun c' l => le_iSup_of_le (-R) (by
      rw [w.low _ le_rfl, w'.low _ (by linarith [show c' < c from l]), inf_idem]))
  · refine bot_unique (iInf₂_le_of_le ((c + (R + R')) / 2) (Set.mem_Iio.2 (by linarith)) (iSup_le fun a => ?_))
    rcases le_or_gt a R with l | l
    · rw [w'.high _ (by linarith), inf_bot_eq]
    · rw [w.high _ l, bot_inf_eq]
theorem within_map_fil (e : LengthPreservingMonotoneMap L L') (w : x.Within R) : (e.fil x).Within R :=
  ⟨fun a h => by rw [LengthPreservingMonotoneMap.fil_step, w.low a h, e.ht], fun a h => by rw [LengthPreservingMonotoneMap.fil_step, w.high a h, Fil.map_bot_of_val _ e.hv]⟩
theorem within_addConst₂ (w : x.Within R) {c : ℝ} (h : |c| ≤ R') : (x.addConst c).Within (R + R') :=
  ⟨fun a k => w.low _ (by linarith [(abs_le.1 h).1]), fun a k => w.high _ (by linarith [(abs_le.1 h).2])⟩
theorem within_round₂ (w : x.Within R) {δ : ℝ} (h : 0 < δ) : (x.round δ 0 h).Within (R + δ) := by
  constructor <;> intro a k <;> simp only [Fil.round_step, zero_add, sub_zero]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) h
    rw [mul_add, mul_div_cancel₀ _ h.ne'] at this
    exact w.low _ (by linarith)
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) h.le
    rw [mul_div_cancel₀ _ h.ne'] at this
    exact w.high _ (by linarith)
theorem cnt_round (w : x.Within R) {δ : ℝ} (h : 0 < δ) (R0 : 0 ≤ R) (k : 2 * (R / δ) + 3 ≤ R') : (Set.range (x.round δ 0 h).step).encard ≤ ⌊R'⌋₊ := by
  set n := ⌊R / δ⌋₊ + 1
  have l : R < δ * n := (div_lt_iff₀' h).1 (by simpa [n] using Nat.lt_floor_add_one (R / δ))
  have : Set.range (x.round δ 0 h).step ⊆ (fun i : ℤ => x.step (δ * i)) '' (Finset.Icc (-n : ℤ) n) := by
    rintro _ ⟨a, rfl⟩
    simp only [Fil.round_step, zero_add, sub_zero]
    generalize ⌈a / δ⌉ = i
    rcases le_or_gt i n with u | u
    · rcases le_or_gt (-n : ℤ) i with v | v
      · exact ⟨i, by simp [u, v], rfl⟩
      · have : (i : ℝ) ≤ -n := by exact_mod_cast v.le
        exact ⟨-n, by simp, (w.low _ (by push_cast; linarith)).trans (w.low _ (by nlinarith)).symm⟩
    · have : (n : ℝ) ≤ i := by exact_mod_cast u.le
      exact ⟨n, by simp, (w.high _ (by push_cast; linarith)).trans (w.high _ (by nlinarith)).symm⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc, Nat.cast_le, show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega]
  refine Nat.le_floor (le_trans ?_ k)
  have := Nat.floor_le (div_nonneg R0 h.le)
  simp only [n]; push_cast; linarith
theorem mean_le (hm : mass L = 1) : |x.mean - y.mean| ≤ dist x y :=
  abs_le_of_sq_le_sq' (by rw [Fil.dist_sq_eq_dist_centered_sq_add hm x y]; exact le_add_of_nonneg_left (sq_nonneg _)) dist_nonneg |> abs_le.2
theorem lay (e : LengthPreservingMonotoneMap L L') (R0 : 0 ≤ R) (w : x.Within R) {ε} (h : ∀ a, ip (Fil.ind (e.f (x.step a))) (e.fil y) ≤ ip (Fil.ind (x.step a)) y + ε) :
    ip (e.fil x) (e.fil y) ≤ ip x y + 2 * R * ε := by
  rw [Fil.inner_eq_layerCake_integral R0 (w.low _ le_rfl) w.high, Fil.inner_eq_layerCake_integral R0 ((within_map_fil e w).low _ le_rfl) (within_map_fil e w).high,
    show (e.fil y).mean = _ from Fil.mean_mapVal _ _ _ _, add_assoc]
  refine add_le_add le_rfl ((intervalIntegral.integral_mono_on (g := fun a => ip (Fil.ind (x.step a)) y + ε) (by linarith)
    (Fil.intervalIntegrable_inner_ind_step _ _ _ _) ((Fil.intervalIntegrable_inner_ind_step x y _ _).add intervalIntegrable_const)
    fun a _ => by rw [LengthPreservingMonotoneMap.fil_step]; exact h a).trans_eq ?_)
  rw [intervalIntegral.integral_add (Fil.intervalIntegrable_inner_ind_step x y _ _) intervalIntegrable_const]
  simp [two_mul]
theorem inner_map_filtration_le_add_defect (e : LengthPreservingMonotoneMap L L') (R0 : 0 ≤ R) (w : x.Within R) (w' : y.Within R) {ε}
    (h : ∀ a b, val (e.f (x.step a) ⊓ e.f (y.step b)) ≤ val (x.step a ⊓ y.step b) + ε) : ip (e.fil x) (e.fil y) ≤ ip x y + 2 * R * (2 * R * ε) :=
  lay e R0 w fun a => by
    have i : e.fil (Fil.ind (x.step a)) = _ := Fil.mapVal_ind _ _ _ _
    rw [coneInner_comm, coneInner_comm _ y, ← i]
    exact lay e R0 w' fun b => by rw [i, Fil.inner_indicator_indicator₂, Fil.inner_indicator_indicator₂, inf_comm, inf_comm (y.step b)]; exact h a b
theorem f2 (e : LengthPreservingMonotoneMap L L') (x y : Fil L) : dist (e.fil (x ⊞₂ y)) (e.fil x ⊞₂ e.fil y) ^ 2 ≤ 2 * (ip (e.fil x) (e.fil y) - ip x y) ∧
    dist x y ^ 2 - dist (e.fil x) (e.fil y) ^ 2 = 2 * (ip (e.fil x) (e.fil y) - ip x y) := by
  have n : ∀ z, nrm (e.fil z) = nrm z := fun z => (Fil.inner_le_mapVal _ _ _ z z).2
  have i : ∀ z u, ip z u ≤ ip (e.fil z) (e.fil u) := fun z u => (Fil.inner_le_mapVal _ _ _ z u).1
  have a := dist_sq_eq x (x ⊞₂ y)
  have b := dist_sq_eq y (y ⊞₂ x)
  rw [dist_box_self, coneInner_comm] at a b
  rw [box_comm y] at b
  have c := coneInner_box_superadditive (e.fil (x ⊞₂ y)) (e.fil x) (e.fil y)
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, nrm_box_sq, n, n, n]
  exact ⟨by linarith [i (x ⊞₂ y) x, i (x ⊞₂ y) y, nrm_box_sq x y], by ring⟩

variable {G : ℝ → L → Prop} {H H' : ℝ}
def IsLowFiltrationFor (G : ℝ → L → Prop) (H R : ℝ) (x : Fil L) : Prop := (Set.range x.step).encard ≤ ⌊R⌋₊ ∧ x.Within R ∧ ∀ c, G H (x.step c)
theorem IsLowFiltrationFor.fin (h : IsLowFiltrationFor G H R x) : (Set.range x.step).Finite := Set.finite_of_encard_le_coe h.1
theorem IsLowFiltrationFor.top (h : IsLowFiltrationFor G H R x) : G H ⊤ := h.2.1.low _ le_rfl ▸ h.2.2 _
theorem IsLowFiltrationFor.bot (h : IsLowFiltrationFor G H R x) : G H ⊥ := h.2.1.high _ (lt_add_one R) ▸ h.2.2 _
theorem IsLowFiltrationFor.card (h : IsLowFiltrationFor G H R x) : h.fin.toFinset.card ≤ ⌊R⌋₊ := by
  have := h.1; rwa [h.fin.encard_eq_coe_toFinset_card, Nat.cast_le] at this
theorem IsLowFiltrationFor.mono (h : IsLowFiltrationFor G H R x) (l : R ≤ R') : IsLowFiltrationFor G H R' x := ⟨h.1.trans (Nat.cast_le.2 (Nat.floor_mono l)), filtration_within_mono h.2.1 l, h.2.2⟩
theorem IsLowFiltrationFor.smul (h : IsLowFiltrationFor G H R x) (R0 : 0 ≤ R) {c : ℝ≥0} (l : c ≤ 1) : IsLowFiltrationFor G H R (c • x) := by
  have s : Set.range (c • x).step ⊆ Set.range x.step ∧ (c • x).Within R := by
    rcases eq_or_ne c 0 with rfl | e
    · rw [HCone.zero_smul]
      refine ⟨?_, fun a k => if_pos (by linarith), fun a k => if_neg (by linarith)⟩
      rintro _ ⟨a, rfl⟩; rw [Fil.zero_step]; split_ifs
      exacts [⟨_, h.2.1.low _ le_rfl⟩, ⟨_, h.2.1.high _ (lt_add_one R)⟩]
    · have c0 : (0 : ℝ) < c := by positivity
      have c1 : R * c ≤ R := mul_le_of_le_one_right R0 l
      refine ⟨by rintro _ ⟨a, rfl⟩; exact ⟨_, (Fil.smul_step e _ _).symm⟩, fun a k => ?_, fun a k => ?_⟩ <;> rw [Fil.smul_step e]
      exacts [h.2.1.low _ ((div_le_iff₀ c0).2 (by linarith)), h.2.1.high _ ((lt_div_iff₀ c0).2 (by linarith))]
  exact ⟨(Set.encard_le_encard s.1).trans h.1, s.2, fun a => let ⟨_, e⟩ := s.1 ⟨a, rfl⟩; e ▸ h.2.2 _⟩
theorem IsLowFiltrationFor.add (h : IsLowFiltrationFor G H R x) {c : ℝ} (w : (x.addConst c).Within R) : IsLowFiltrationFor G H R (x.addConst c) :=
  ⟨(Set.encard_le_encard (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)).trans h.1, w, fun _ => h.2.2 _⟩
theorem norm (hm : mass L = 1) (h : ∀ c, G H (x.step c)) (t : G H ⊤) (b : G H ⊥) {r : ℝ≥0} (l : 3 ≤ r) :
    ∃ y, IsLowFiltrationFor G H (r ^ 3) y ∧ y.Within (r + 1) ∧ dist y (x.clip r) ≤ (r : ℝ)⁻¹ ∧ IsLowFiltrationFor G H (r ^ 3) (y.addConst (-y.mean)) := by
  have l : (3 : ℝ) ≤ r := l
  have δ : (0 : ℝ) < (r : ℝ)⁻¹ := by positivity
  have w := filtration_within_mono (within_round₂ (x.within_clip_self r) δ) (add_le_add le_rfl (inv_le_one_of_one_le₀ (by linarith)))
  have u : 3 * (r : ℝ) ^ 2 ≤ r ^ 3 := by nlinarith
  have k : IsLowFiltrationFor G H (r ^ 3) ((x.clip r).round _ 0 δ) := ⟨cnt_round (x.within_clip_self r) δ r.2 (by rw [div_inv_eq_mul]; nlinarith),
    filtration_within_mono w (by nlinarith), fun c => by rw [Fil.round_step, Fil.step_clip_eq_ite]; split_ifs; exacts [t, h _, b]⟩
  refine ⟨_, k, w, by simpa [hm, dist_comm] using Fil.dist_round (θ := 0) δ (x.clip r), k.add (filtration_within_mono (within_addConst₂ (R' := r + 1) w ?_) (by nlinarith))⟩
  have := mean_le (x := (x.clip r).round _ 0 δ) (y := 0) hm
  rw [Fil.mean_zero, sub_zero] at this
  rw [abs_neg]
  exact this.trans (abs_le_of_sq_le_sq' (by simpa [hm, nrm] using Fil.nrm_sq_le_of_range (w.low _ le_rfl) w.high) (by linarith)).2

theorem Mk.mono {f g} (h : HasTotalWeightAtMost H f) (l : H ≤ H') (k : ∀ q, g q ≤ f q) : HasTotalWeightAtMost H' g := fun s =>
  (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (k q) (Real.log_natCast_nonneg _)).trans ((h s).trans l)
theorem Mk.sum {P : Type} (s : Finset P) {f : P → Nat.Primes → ℝ} (h : ∀ p ∈ s, HasTotalWeightAtMost H (f p)) {c : ℝ} (c0 : 0 ≤ c) :
    HasTotalWeightAtMost (c * (s.card * H)) fun q => c * ∑ p ∈ s, f p q := fun t => by
  rw [Finset.sum_congr rfl fun q _ => (mul_left_comm _ c _).trans (congrArg _ (Finset.mul_sum _ _ _)), ← Finset.mul_sum, Finset.sum_comm, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun p m => h p m t) c0
variable {Lq : Nat.Primes → Type} [∀ q, RkLat (Lq q)] {r : ∀ q, LengthPreservingMonotoneMap L (Lq q)} {m : ℝ}
structure LowFiltrationHypotheses (G : ℝ → L → Prop) (r : ∀ q, LengthPreservingMonotoneMap L (Lq q)) (m : ℝ) : Prop where
  mono : ∀ {h h' S}, h ≤ h' → G h S → G h' S
  lat : ∀ {h h' S S'}, G h S → G h' S' → G (h + h' + m) (S ⊔ S') ∧ G (h + h' + m) (S ⊓ S') ∧
    HasTotalWeightAtMost (h + h' + m) fun q => val ((r q).f S ⊓ (r q).f S') - val (S ⊓ S')
theorem pw {c : ℕ} (R2 : 2 ≤ R) : (c : ℝ) + 1 ≤ R ^ c :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two R2 c)
theorem LowFiltrationHypotheses.box (g : LowFiltrationHypotheses G r m) {c : ℕ} (hc : m ≤ c * H) (H0 : 0 ≤ H) (R2 : 2 ≤ R) (h : IsLowFiltrationFor G H R x) (h' : IsLowFiltrationFor G H R y) :
    IsLowFiltrationFor G (R ^ (c + 8) * H) (R ^ 2) (x ⊞₂ y) ∧ HasTotalWeightAtMost (R ^ (c + 8) * H) (fun q => dist ((r q).fil (x ⊞₂ y)) ((r q).fil x ⊞₂ (r q).fil y) ^ 2) ∧
      HasTotalWeightAtMost (R ^ (c + 8) * H) fun q => dist x y ^ 2 - dist ((r q).fil x) ((r q).fil y) ^ 2 := by
  obtain ⟨β, e⟩ := box_rep h.fin h.2.1 h'.fin h'.2.1
  have R0 : 0 ≤ R := by linarith
  have n := h.card
  have n' := h'.card
  have nn : ((h.fin.toFinset ×ˢ h'.fin.toFinset).card : ℝ) ≤ R ^ 2 := by
    rw [Finset.card_product, sq, Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.2 n).trans (Nat.floor_le R0)) ((Nat.cast_le.2 n').trans (Nat.floor_le R0)) (Nat.cast_nonneg _) R0
  set s := h.fin.toFinset.erase ⊥ ×ˢ h'.fin.toFinset.erase ⊥
  have ss : s ⊂ h.fin.toFinset ×ˢ h'.fin.toFinset := ⟨Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _), fun k => by
    simpa [s] using k (x := (⊥, ⊥)) (by simpa using ⟨⟨_, h.2.1.high _ (lt_add_one R)⟩, _, h'.2.1.high _ (lt_add_one R)⟩)⟩
  have sc : ((s.card + 1 : ℕ) : ℝ) ≤ R ^ 2 := (Nat.cast_le.2 (Finset.card_lt_card ss)).trans nn
  have gp : ∀ p ∈ h.fin.toFinset ×ˢ h'.fin.toFinset, G H p.1 ∧ G H p.2 := fun p k => by
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at k
    obtain ⟨⟨a, u⟩, b, v⟩ := k
    exact ⟨u ▸ h.2.2 a, v ▸ h'.2.2 b⟩
  have M : H + m ≤ R ^ c * H := by nlinarith [mul_le_mul_of_nonneg_right (pw (c := c) R2) H0]
  have M' : H ≤ R ^ c * H := le_mul_of_one_le_left H0 (one_le_pow₀ (by linarith))
  have R4 : 16 ≤ R ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two R2 4)
  have fin : 8 * R ^ 2 * (R ^ 2 * (2 * (R ^ c * H))) ≤ R ^ (c + 8) * H := by
    rw [show 8 * R ^ 2 * (R ^ 2 * (2 * (R ^ c * H))) = 16 * (R ^ (c + 4) * H) by ring, show R ^ (c + 8) * H = R ^ 4 * (R ^ (c + 4) * H) by ring]
    gcongr
  have mk : HasTotalWeightAtMost (R ^ (c + 8) * H) fun q => 2 * (ip ((r q).fil x) ((r q).fil y) - ip x y) := by
    refine Mk.mono (Mk.sum _ (fun p k => Mk.mono (H' := 2 * (R ^ c * H)) (g.lat (gp p k).1 (gp p k).2).2.2 (by linarith) fun _ => le_rfl)
      (c := 8 * R ^ 2) (by positivity)) (le_trans (by gcongr) fin) fun q => ?_
    have := inner_map_filtration_le_add_defect (r q) R0 h.2.1 h'.2.1 fun a b => sub_le_iff_le_add'.1 (Finset.single_le_sum (s := h.fin.toFinset ×ˢ h'.fin.toFinset)
      (f := fun p => val ((r q).f p.1 ⊓ (r q).f p.2) - val (p.1 ⊓ p.2))
      (fun p _ => sub_nonneg.2 (((r q).hv _).ge.trans (val_le_val ((r q).f.monotone.map_inf_le _ _)))) (a := (x.step a, y.step b)) (by simp))
    linarith
  refine ⟨⟨(funext e ▸ cnt s β fun t => t.sup fun p => p.1 ⊓ p.2).trans (Nat.cast_le.2 (Nat.le_floor sc)),
    filtration_within_mono (within_boxAdd h.2.1 h'.2.1) (by nlinarith), fun a => ?_⟩, Mk.mono mk le_rfl fun q => (f2 _ x y).1, Mk.mono mk le_rfl fun q => (f2 _ x y).2.le⟩
  have k : ∀ t ⊆ s, G ((t.card + 1 : ℕ) * (2 * (R ^ c * H))) (t.sup fun p => p.1 ⊓ p.2) := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => g.mono (by simp; linarith) h.bot
    | insert p t n ih =>
      intro u
      have v := gp p (ss.1 (u (Finset.mem_insert_self _ _)))
      rw [Finset.sup_insert, Finset.card_insert_of_notMem n]
      exact g.mono (by push_cast; linarith) (g.lat (g.lat v.1 v.2).2.1 (ih ((Finset.subset_insert _ _).trans u))).1
  rw [e]
  refine g.mono (le_trans ?_ fin) (k _ (Finset.filter_subset _ _))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by nlinarith))
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Nat.succ_le_succ (Finset.card_filter_le _ _))).trans sc) (by positivity)

end Kt
end JetModuleSystems.U
