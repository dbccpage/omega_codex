import Gln.GaussianModel.Arakelov.Places.DiagonalTransport
import Gln.GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Moduli Lin.Sub Filter Topology GaussianVarieties.Pascal RankTwoForms.Planes Set
open Maass (Scale AllFields)
open GaussianFoundations.Moduli.Tripod (Leg Plane RankedSubquotient tri tri_le_add)
open RankTwoForms.Integers.Pascal.Intrinsic (stair)
variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {M : Width τ} [M.Linear] (F G : Frame W M) {ε δ : ℝ} {S : Set Site} {n : ℕ}
  (y : L.Sub Unit →o Ω.Sub Unit)

structure Keeps (S : Set Site) (δ : ℝ) : Prop where
  on (m) : On S (y (step F.toActs m))
  loss (t a c) : rk (y (step F.toActs (none, t)) ⊓ y (step F.toActs (some 0, a)) ⊓ y (step F.toActs (some 1, c))) ≤
    rk (step F.toActs (none, t) ⊓ step F.toActs (some 0, a) ⊓ step F.toActs (some 1, c)) + δ

theorem rk_three (t a c) : rk (step F.toActs (none, t) ⊓ step F.toActs (some 0, a) ⊓ step F.toActs (some 1, c)) = max (clamp t - clamp a - clamp c) 0 := by
  rw [← rk_tripod F.toActs (clamp_mem t) (clamp_mem a).1 (clamp_mem c).1]; simp only [step_clamp_eq_step]

variable (Ω) in
abbrev fullSlabOn (S : Set Site) : RankedSubquotient Ω Unit := ⟨⊥, ⊤, 1, On S, bot_le, one_pos, Class.bot _, Class.top _⟩

def slabLatticeHom : BoundedLatticeHom (fullSlabOn Ω S).Sub (Ω.Sub Unit) := ⟨⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩

theorem rank_slab_sub_eq_rank_val (a : (fullSlabOn Ω S).Sub) : rk a = rk a.1 := by simp [RankedSubquotient.rk_eq]

variable {F G y} (r : ∀ X, rk (y X) = rk X)

def Keeps.leg (h : Keeps F y S ((n : ℝ)⁻¹ ^ 2)) : Leg n (fullSlabOn Ω S).Sub :=
  let f m : (fullSlabOn Ω S).Sub := ⟨_, h.on m, bot_le, le_top⟩
  have top {m} (e : step F.toActs m = ⊤) : f m = ⊤ := RankedSubquotient.Sub.ext (rk_eq_card.1 (by simp [f, r, e]))
  { A t := f (none, t), x t := f (some 0, t), m t := f (some 1, t)
    mono _ _ l := y.mono (step_mono F l), anti_x _ _ l := y.mono (step_anti F _ l), anti_m _ _ l := y.mono (step_anti F _ l)
    A_one := top (step_one _), x_zero := top (step_zero ..), m_zero := top (step_zero ..)
    near {t} l a c := by
      have lo := (r _).ge.trans (rk_mono ((y.mono.map_inf_le _ (step F.toActs (some 1, c))).trans (inf_le_inf_right _ (y.mono.map_inf_le (step F.toActs (none, t)) (step F.toActs (some 0, a))))))
      rw [rank_slab_sub_eq_rank_val, show max (t - max a 0 - max c 0) 0 = max (clamp t - clamp a - clamp c) 0 by clear * - l; grind (splits := 40) [clamp], ← rk_three F]
      exact (abs_of_nonneg (sub_nonneg.2 lo)).trans_le (sub_le_iff_le_add'.2 (h.loss ..)) }

include r

set_option maxHeartbeats 800000 in
theorem Keeps.alike {p : ℕ} (big : 2 ≤ p) (size : n = 12 * (p ^ 2) ^ 2) (dis : Disjoint F.sites G.sites) (f : Keeps F y S ((n : ℝ)⁻¹ ^ 2)) (g : Keeps G y Sᶜ ((n : ℝ)⁻¹ ^ 2)) :
    Alike (100 / p) (y <| step F.toActs ·) (y <| step G.toActs ·) := by
  let X := step F.toActs; let Y := step G.toActs
  have n0 : (0 : ℝ) < n := by rw [size]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c + 6 = 12 * p ^ 3 := ⟨_, Nat.sub_add_cancel (by grw [← big]; simp)⟩
  have fit : c + 6 ≤ n := by rw [hc, size, ← pow_mul]; gcongr <;> omega
  have unit : ((c + 6 : ℕ) / n : ℝ) = (p : ℝ)⁻¹ := by rw [hc, size]; push_cast; field_simp
  have mesh : (12 / n : ℝ) = ((p : ℝ)⁻¹ ^ 2) ^ 2 := by rw [size]; push_cast; field_simp
  have band : ((p ^ 2 : ℕ) : ℝ)⁻¹ = (p : ℝ)⁻¹ ^ 2 := by simp
  obtain ⟨θ0, θ1⟩ : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 2⁻¹ := ⟨by positivity, by gcongr; exact mod_cast big⟩
  rw [div_eq_mul_inv]; generalize (p : ℝ)⁻¹ = θ at *
  obtain ⟨E, I, rank⟩ := exists_ideals F G dis n0
  replace rank {w} (l : w ≤ n) : rk (E (c + 6) w) = tri (w / n - θ) := by
    rw [rank _ _ l, tri, ← unit, ← sub_div, ← zero_div (n : ℝ), max_div_div_right n0.le]; congr 3
    obtain l | l := le_total w (c + 6)
    exacts [by rw [Nat.sub_eq_zero_of_le l, max_eq_right (sub_nonpos.2 (mod_cast l)), Nat.cast_zero], by rw [← Nat.cast_sub l]; simp]
  have ind m m' : Indep (X m) (Y m') := On.indep (on_step F _) (on_step G _) dis
  have ind' m m' : Indep (y (X m)) (y (Y m')) := On.indep_compl (f.on _) (g.on _)
  have sup m m' : y (X m) ⊔ y (Y m') = y (X m ⊔ Y m') := eq_of_le_of_rk_le (y.mono.le_map_sup ..) (by simp only [r, (ind ..).rk_sup, (ind' ..).rk_sup, le_rfl])
  have inf m m' : y (X m ⊓ Y m') = y (X m) ⊓ y (Y m') := eq_of_le_of_rk_le (y.mono.map_inf_le ..) (by simp only [r, (ind ..).rk_inf, (ind' ..).rk_inf, le_rfl])
  have ex A B : exc (y A) (y B) ≤ exc A B := by grw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, r, ← y.mono.map_inf_le, r]
  have st o {w : ℕ} {t : ℝ} (l : o.elim (w / n ≤ t) fun _ => t ≤ w / n) :
      y (stair (grid X n) (grid Y n) o o w) ≤ Tripod.stair n (fun s => y (X (o, s))) (fun s => y (Y (o, s))) t := by
    suffices ∀ s s', s + s' = t → y (stair (grid X n) (grid Y n) o o w) ≤ y (X (o, s)) ⊔ y (Y (o, s')) from
      Finset.le_inf fun s _ => le_inf (this _ _ (by ring)) ((this _ _ (by ring)).trans (sup_comm ..).le)
    refine fun s s' e => (y.mono (Finset.sup_le fun k m => ?_)).trans (sup ..).ge
    have : (k / n + (w - k : ℕ) / n : ℝ) = w / n := by rw [Nat.cast_sub (Finset.mem_range_succ_iff.1 m)]; ring
    cases o <;> dsimp only [Option.elim] at l <;> obtain h | h := le_total (k / n : ℝ) s
    exacts [inf_le_left.trans (le_sup_of_le_left (step_mono F h)), inf_le_right.trans (le_sup_of_le_right (step_mono G (by linarith))),
      inf_le_right.trans (le_sup_of_le_right (step_anti G _ (by linarith))), inf_le_left.trans (le_sup_of_le_left (step_anti F _ h))]
  let P : Plane n _ _ _ := ⟨mod_cast n0, f.leg r, g.leg r, slabLatticeHom, slabLatticeHom, fun a b => by simp only [rank_slab_sub_eq_rank_val]; exact (On.indep_compl a.2 b.2).rk_inf⟩
  have one {w : ℕ} (l : w ≤ n) : w / n - θ ≤ 1 := by linarith [div_le_one_of_le₀ (Nat.cast_le.2 l : (w : ℝ) ≤ n) n0.le]
  have graph : P.IsStep (p ^ 2) (y (E (c + 6) (n - 1))) θ := ⟨by positivity, by rw [band]; exact mesh.le, ⟨θ0.le, by linarith⟩, fun {t} ⟨t0, t1⟩ => by
    rw [band, ← mesh]
    have order b : exc (y (E (c + 6) (n - 1))) (Tripod.stair n (fun s => y (X (some b, s))) (fun s => y (Y (some b, s))) t) ≤ tri (t - θ) + 12 / n := by
      have small {w} (l : w ≤ n) (k : w ≤ ⌈t * n⌉₊ + 2) : rk (E (c + 6) w) ≤ tri (t - θ) + 12 / n := (rank l).trans_le <| tri_le_add (one l) (by positivity) <| by
        rify at k; field_simp; linarith [Nat.ceil_lt_add_one (mul_nonneg t0 n0.le)]
      refine (excess_mono₃ le_rfl (st (some b) (w := ⌈t * n⌉₊) ((le_div_iff₀ n0).2 (Nat.le_ceil _)))).trans ((ex ..).trans ?_)
      by_cases l : ⌈t * n⌉₊ + 2 ≤ n
      · exact (excess_mono₃ (I.order _ b l) le_rfl).trans ((excess_sup_le₂ ..).trans (by grw [excess_le_rk₂, small l le_rfl]; simp [X, Y]))
      exact (excess_le_rk₂ ..).trans (small (by omega) (by omega))
    refine ⟨?_, order 0, order 1⟩
    have l : ⌊t * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
    refine le_trans ?_ (rk_mono (le_inf (y.mono (I.mono _ (w := ⌊t * n⌋₊ - 2) (by omega) (by omega))) ((y.mono ?_).trans
      (st none (w := ⌊t * n⌋₊) ((div_le_iff₀ n0).2 (Nat.floor_le (by positivity)))))))
    · rw [r, rank (by omega), sub_le_iff_le_add]
      have : (⌊t * n⌋₊ : ℝ) ≤ (⌊t * n⌋₊ - 2 : ℕ) + 2 := mod_cast le_tsub_add
      exact tri_le_add (by linarith) (by positivity) (by field_simp; linarith [Nat.lt_floor_add_one (t * n)])
    obtain k | k := le_total 2 ⌊t * n⌋₊
    · simpa only [Nat.sub_add_cancel k] using I.low (c + 6) (w := ⌊t * n⌋₊ - 2) (by omega)
    exact (rk_eq_zero.1 (by simp [Nat.sub_eq_zero_of_le k, rank, tri, θ0.le])).trans_le bot_le⟩
  have tiny : (12 / n : ℝ) ≤ θ ^ 2 := mesh.trans_le (pow_le_of_le_one (by positivity) (by nlinarith) (by simp))
  have rkθ (F : Frame W M) : rk (step F.toActs (none, θ)) = θ := unit ▸ rk_grid F fit
  have times {Λ : Lin} [Tensor Λ] {X X' Q : Λ.Sub Unit} (h : Indep X Q) (h' : Indep X' Q) : exc (X ⊓ Q) (X' ⊓ Q) = exc X X' * rk Q := by simpa using excess_inf_pow₃ h h'
  have last : exc (E (c + 6) n) (E (c + 6) (n - 1)) ≤ 1 / n := by
    rw [excess_of_ge₂ (I.mono _ (by omega) le_rfl), rank le_rfl, rank (by omega), sub_le_iff_le_add']
    exact tri_le_add (one le_rfl) (by positivity) (by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination)
  have cut (F : Frame W M) {Q} (q : rk Q = θ) (i : Indep (y (step F.toActs (none, 1 - θ))) Q)
      (h : rk (y (step F.toActs (none, 1 - θ)) ⊓ Q ⊓ y (E (c + 6) (n - 1))) ≤ 17 * ((p ^ 2 : ℕ) : ℝ)⁻¹) : rk (Q ⊓ y (E (c + 6) n)) ≤ 18 * θ ^ 2 + 1 / n := by
    have := times .top_left i
    rw [top_inf_eq, excess_of_ge₂ le_top, r, rk_step, q] at this
    grw [rk_le_rk_add_excess _ (y (step F.toActs (none, 1 - θ)) ⊓ Q ⊓ y (E (c + 6) (n - 1))), h, excess_inf_inf, this, ex, last, band]
    simp [clamp, θ0.le, show θ ≤ 1 by linarith]; linarith
  have z₁ := cut F ((r _).trans (rkθ G)) (ind' ..) (graph.rk_inf_le (t := 1 - θ) (by simp) le_rfl)
  have z₂ := cut G ((r _).trans (rkθ F)) (ind' ..).symm (graph.flip.rk_inf_le (t := 1 - θ) (by simp) le_rfl)
  have near (F : Frame W M) o {k : ℕ} {t e : ℝ} (h : |k - t * n| ≤ e) : dist (step F.toActs (o, k / n)) (step F.toActs (o, t)) ≤ e / n :=
    (dist_step F o).trans (by rwa [le_div_iff₀ n0, ← abs_of_pos n0, ← abs_mul, abs_of_pos n0, sub_mul, div_mul_cancel₀ _ n0.ne'])
  have link m : linkError θ (y (E (c + 6) n)) (y (X (none, θ))) (y (Y (none, θ))) (y (X m)) (y (Y m)) ≤ 100 * θ * θ := by
    have e₁ : exc (X m ⊓ Y (none, θ)) (X (none, θ) ⊓ Y m ⊔ E (c + 6) n) ≤ 2 * θ ^ 2 + 6 / n := by
      clear * - near unit fit I ind times rkθ n0
      obtain ⟨o, t⟩ := m
      simp only [X, Y, ← step_clamp_eq_step _ o t]; have z := (clamp_mem t).1; generalize clamp t = t at *
      obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, a ≤ t * n ∧ t * n < a + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
      have h₁ := near F o (k := a) (t := t) (e := 1) (by clear * - lo hi; grind)
      have h₂ := near F none (k := n - (c + 4)) (t := 1) (e := c + 4) (by rw [Nat.cast_sub (by omega)]; simp [abs_le]; linarith [c.cast_nonneg (α := ℝ)])
      have h₃ := near G o (k := o.elim (a + (c + 6)) fun _ => a - (c + 6)) (t := t) (e := c + 7) <| by
        have : ∀ k, k = o.elim (a + (c + 6)) (fun _ => a - (c + 6)) → k ≤ a + (c + 6) ∧ a ≤ k + (c + 6) := by cases o <;> simp <;> omega
        specialize this _ rfl; rify at this; rw [abs_le]; constructor <;> linarith
      have h₄ := near G none (k := c) (t := θ) (e := 6) (by simp [← unit, n0.ne'])
      have le := I.divide o a c le_rfl
      rw [← inf_assoc] at le; simp only [grid, unit] at le
      rw [step_one] at h₂; rw [dist_comm] at h₁ h₂ h₄
      have u := (times (ind (o, t) (none, θ)) ((ind ..).inf_left (ind ..))).trans_le (mul_le_mul_of_nonneg_right ((excess_le_dist₂ ..).trans
        (by simpa using (dist_inf_inf ..).trans (add_le_add h₁ h₂) : dist _ (X (o, a / n) ⊓ X (none, (n - (c + 4) : ℕ) / n)) ≤ (n : ℝ)⁻¹ + (c + 4) / n)) (rk_nonneg _))
      have v := (times (ind (none, θ) _).symm (ind _ _).symm).trans_le (mul_le_mul_of_nonneg_right ((excess_le_dist₂ ..).trans h₃) (rk_nonneg _))
      rw [inf_comm (step F.toActs (none, θ))]
      refine ((excess_triangle₄ ..).trans (add_le_add u ((excess_triangle₄ ..).trans (add_le_add ((excess_inf_inf ..).trans (add_le_add (excess_self₃ _).le ((excess_le_dist₂ ..).trans h₄)))
        ((excess_mono₃ (le.trans (sup_le_sup_left inf_le_left _)) le_rfl).trans ((excess_sup_right_le ..).trans v)))))).trans_eq ?_
      simp only [X, Y, rkθ]; rw [← unit]; push_cast; ring
    replace e₁ := (ex ..).trans e₁
    have e₂ := excess_of_ge₂ (y.mono.le_map_sup (X (none, θ) ⊓ Y m) (E (c + 6) n)); have e₃ := rk_sup_le (X (none, θ) ⊓ Y m) (E (c + 6) n)
    have e₄ : rk (y (X m ⊓ Y (none, θ))) = rk (y (X (none, θ) ⊓ Y m)) := by rw [r, r, (ind ..).rk_inf, (ind ..).rk_inf]; simp only [X, Y, rk_step, mul_comm]
    have l₁ := rk_mono (inf_le_inf_right (y (E (c + 6) n)) (y.mono (inf_le_right (a := X m) (b := Y (none, θ)))))
    have l₂ := rk_mono (inf_le_inf_right (y (E (c + 6) n)) (y.mono (inf_le_left (a := X (none, θ)) (b := Y m))))
    rw [linkError, inf_comm (y (Y m)), ← inf, ← inf, r, r, rkθ F, rkθ G, sub_self, abs_zero, dist_eq_two_mul_excess]
    simp only [← r] at e₃
    generalize y (X m ⊓ Y (none, θ)) = A, y (X (none, θ) ⊓ Y m) = B, y (X (none, θ) ⊓ Y m ⊔ E (c + 6) n) = C, y (E (c + 6) n) = D at e₁ e₂ e₃ e₄ l₁ l₂ z₁ z₂
    have := excess_sup_le₂ A D (B ⊔ D); rw [excess_eq_zero₂.2 (le_sup_right : D ≤ _)] at this
    simp only [div_eq_mul_inv] at tiny e₁ z₁ z₂
    linarith [excess_triangle₄ A C (B ⊔ D), rk_sup_add_inf A D, rk_sup_add_inf B D, rk_nonneg (B ⊓ D), sq_nonneg θ]
  exact ⟨.of_link (ind' · _) (ind' _ · |>.symm) θ0 link,
    .of_link (D := y (E (c + 6) n)) (ind' (none, θ) · |>.symm) (ind' · (none, θ)) θ0 fun m => (link m).trans_eq' (by rw [linkError, dist_comm, linkError]; ring)⟩

end Arakelov.Places
