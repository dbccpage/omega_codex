import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.IntegralCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
open PeriodBoundGradedLattices PeriodBoundGradedLattices.Gd Finset
section
variable {L L' : Type} [RkLat L] [RkLat L'] (e : LengthPreservingMonotoneMap L L')
def cs (a b : L) : ℝ := val (e.f (a ⊔ b)) - val (e.f a ⊔ e.f b)
theorem cs_nn (a b : L) : 0 ≤ cs e a b := sub_nonneg.2 (val_mono (e.f.monotone.le_map_sup a b))
theorem latticeDist_le_val_add_val_sub {a b z : L} (h : z ≤ a) (h' : z ≤ b) : d1 a b ≤ val a + val b - 2 * val z := by
  linarith [d1_triangle a z b, d1_comm a z, d1_of_le h, d1_of_le h']
variable {c : ℕ → L} {n : ℕ}
theorem gr_near (h : Chn c n) (x : L) : ∑ b ∈ range n, d1 (e.f x ⊓ e.f (c b) ⊔ e.f (c (b + 1))) (e.f (x ⊓ c b ⊔ c (b + 1))) ≤
    2 * ∑ b ∈ range n, cs e (x ⊓ c b) (c (b + 1)) := by
  refine (sum_le_sum fun b _ => latticeDist_le_val_add_val_sub (z := e.f (x ⊓ c b) ⊔ e.f (c (b + 1)))
    (sup_le_sup_right (e.f.monotone.map_inf_le _ _) _) (e.f.monotone.le_map_sup _ _)).trans (le_of_eq ?_)
  have t := sum_graded_pieces_telescope h x
  have t' := sum_graded_pieces_telescope (chain_map_valuation_map e h) (e.f x)
  simp only [cs, e.hv, sum_sub_distrib, sum_add_distrib, ← mul_sum] at t t' ⊢
  linarith
def cj (c : ℕ → L) (n : ℕ) (x y : L) : ℝ := ∑ b ∈ range n, (cs e (x ⊓ c b) (c (b + 1)) + cs e (y ⊓ c b) (c (b + 1)) +
  cs e (x ⊓ c b ⊔ c (b + 1)) (y ⊓ c b ⊔ c (b + 1)))
theorem joinColength_nonneg (x y : L) : 0 ≤ cj e c n x y := sum_nonneg fun _ _ => add_nonneg (add_nonneg (cs_nn _ _ _) (cs_nn _ _ _)) (cs_nn _ _ _)
theorem abs_joinSum_sub_le (h : Chn c n) (x y : L) : |jt (fun b => e.f (c b)) n (e.f x) (e.f y) - jt c n x y| ≤ 2 * cj e c n x y := by
  rw [jt, jt, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun b =>
    d1 (e.f x ⊓ e.f (c b) ⊔ e.f (c (b + 1))) (e.f (x ⊓ c b ⊔ c (b + 1))) + d1 (e.f y ⊓ e.f (c b) ⊔ e.f (c (b + 1))) (e.f (y ⊓ c b ⊔ c (b + 1))) +
      2 * cs e (x ⊓ c b ⊔ c (b + 1)) (y ⊓ c b ⊔ c (b + 1))) fun b _ => ?_).trans ?_)
  · rw [e.hv, sub_sub_sub_cancel_right, sup_sup_distrib_right, sup_sup_distrib_right (x ⊓ c b), ← e.hv (_ ⊔ _)]
    have a := abs_join (⟨OrderHom.id, fun _ => rfl, rfl⟩ : LengthPreservingMonotoneMap L' L') (e.f x ⊓ e.f (c b) ⊔ e.f (c (b + 1)))
      (e.f y ⊓ e.f (c b) ⊔ e.f (c (b + 1))) (e.f (x ⊓ c b ⊔ c (b + 1))) (e.f (y ⊓ c b ⊔ c (b + 1)))
    have := cs_nn e (x ⊓ c b ⊔ c (b + 1)) (y ⊓ c b ⊔ c (b + 1))
    simp only [OrderHom.id_coe, id] at a
    unfold cs at this ⊢
    rw [abs_le] at a ⊢
    constructor <;> linarith [a.1, a.2]
  · simp only [cj, sum_add_distrib, ← mul_sum]
    linarith [gr_near e h x, gr_near e h y]
theorem height_telescope_chain (h : Chn c n) {w : L → Prop} (ws : ∀ a b, w a → w b → w (a ⊔ b) ∧ w (a ⊓ b)) (t : L → ℝ) (δ : L → L → ℝ) {m : ℝ}
    (hδ : ∀ a b, w a → w b → δ a b + t (a ⊔ b) + t (a ⊓ b) ≤ t a + t b + m) (lo : ∀ a, w a → -m ≤ t a) (hc : ∀ b, w (c b) ∧ t (c b) ≤ m)
    {x y : L} (hx : w x) (hy : w y) : ∑ b ∈ range n, (δ (x ⊓ c b) (c (b + 1)) + δ (y ⊓ c b) (c (b + 1)) +
      δ (x ⊓ c b ⊔ c (b + 1)) (y ⊓ c b ⊔ c (b + 1))) ≤ t x + t y + (7 * n + 2) * m := by
  refine (sum_le_sum (g := fun b => (t (x ⊓ c b) - t (x ⊓ c (b + 1))) + (t (y ⊓ c b) - t (y ⊓ c (b + 1))) + 7 * m) fun b _ => ?_).trans ?_
  · have a := (ws _ _ hx (hc b).1).2
    have a' := (ws _ _ hy (hc b).1).2
    have k := hδ _ _ a (hc (b + 1)).1
    have k' := hδ _ _ a' (hc (b + 1)).1
    rw [inf_assoc, inf_eq_right.2 (h.1 (Nat.le_succ b))] at k k'
    have s := (ws _ _ a (hc (b + 1)).1).1
    have s' := (ws _ _ a' (hc (b + 1)).1).1
    linarith [hδ _ _ s s', lo _ (ws _ _ s s').1, lo _ (ws _ _ s s').2, (hc (b + 1)).2]
  · rw [sum_add_distrib, sum_add_distrib, sum_range_sub' (fun b => t (x ⊓ c b)), sum_range_sub' (fun b => t (y ⊓ c b)), h.2.1,
      inf_top_eq, inf_top_eq, sum_const, card_range, nsmul_eq_mul]
    linarith [lo _ (ws _ _ hx (hc n).1).2, lo _ (ws _ _ hy (hc n).1).2]
theorem sep {K : Set L} {x : Fil L} (h : ∀ a, x.step a ∈ cl K) : ∃ D ⊆ K, D.Countable ∧ ∀ a, x.step a ∈ cl D := by
  choose s hs hd using fun (q : ℚ × ℕ) => h q.1 (1 / (q.2 + 1)) (by positivity)
  refine ⟨Set.range s, Set.range_subset_iff.2 hs, Set.countable_range _, fun a ε hε => ?_⟩
  haveI : Nonempty (Set.Iio a) := ⟨⟨a - 1, sub_one_lt a⟩⟩
  have t := RkLat.tendsto_val_iInf (a := fun b : Set.Iio a => x.step b) fun _ _ l => x.anti l
  rw [iInf_subtype, ← x.left a] at t
  obtain ⟨b, hb⟩ := (t.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).exists
  obtain ⟨q, l, l'⟩ := exists_rat_btwn (show b.1 < a from b.2)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨_, ⟨(q, k), rfl⟩, (d1_triangle _ (x.step q) _).trans_lt ?_⟩
  linarith [d1_of_le (x.anti l'.le), val_mono (x.anti l.le), hd (q, k)]
theorem eq_cl (e' : LengthPreservingMonotoneMap L L') {D : Set L} (h : ∀ a ∈ D, e.f a = e'.f a) {a} (ha : a ∈ cl D) : e.f a = e'.f a :=
  eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨s, hs, d⟩ := ha (ε / 2) (half_pos hε)
    have := d1_map_le e'.f.monotone e'.hv a s
    rw [← h s hs, d1_comm] at this
    linarith [d1_triangle (e.f a) (e.f s) (e'.f a), d1_map_le e.f.monotone e.hv a s]) (d1_nonneg _ _))
end
variable {α N : Type} [RkLat N] {𝓜 : Filter α} [CountableInterFilter 𝓜] {K : Set N} {G : α → Type} [∀ v, RkLat (G v)]
theorem most_eq (e e' : ∀ v, LengthPreservingMonotoneMap N (G v)) (h : ∀ a ∈ K, ∀ᶠ v in 𝓜, (e v).f a = (e' v).f a) {x : Fil N} (hx : ∀ a, x.step a ∈ cl K) :
    ∀ᶠ v in 𝓜, (e v).fil x = (e' v).fil x := by
  obtain ⟨D, s, c, d⟩ := sep hx
  exact ((eventually_countable_ball c).2 fun a ha => h a (s ha)).mono fun v k => Fil.ext (funext fun a => eq_cl _ _ k (d a))
theorem most_dist {G' : Type} [RkLat G'] (e : ∀ v, LengthPreservingMonotoneMap N (G v)) (e' : LengthPreservingMonotoneMap N G')
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ᶠ v in 𝓜, val ((e v).f a ⊔ (e v).f b) = val (e'.f a ⊔ e'.f b)) {x y : Fil N} (hx : ∀ a, x.step a ∈ cl K)
    (hy : ∀ a, y.step a ∈ cl K) : ∀ᶠ v in 𝓜, dist ((e v).fil x) ((e v).fil y) = dist (e'.fil x) (e'.fil y) := by
  obtain ⟨D, s, c, d⟩ := sep hx
  obtain ⟨D', s', c', d'⟩ := sep hy
  exact ((eventually_countable_ball c).2 fun a ha => (eventually_countable_ball c').2 fun b hb => h a (s ha) b (s' hb)).mono fun v k =>
    le_antisymm (dist_le_cl _ _ (fun a ha b hb => (k a ha b hb).le) d d') (dist_le_cl _ _ (fun a ha b hb => (k a ha b hb).ge) d d')

end Gw
end PeriodBoundConeSystems
