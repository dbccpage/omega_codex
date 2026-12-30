import Gln.GaussianModel.FiniteCovers.Square.Basic

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {B X X' Y : L.Sub Unit} {J : L.Place → ℝ} {w : ℕ}

theorem frame_good (w) (b : P.Rat B) (o : On P.sitesᶜ B) (k : Bdl B) : (P.frame w).Good B := ⟨⟨(P.off w b o).reg, (P.off w b o).on⟩, k⟩

theorem Γ_eq_sec (w) (b : P.Rat B) (o : On P.sitesᶜ B) (k : Bdl B) : P.Γ w B = P.sec w (sheaf B) := (P.frame w).Γ_eq (P.frame_good w b o k) le_rfl rfl

theorem rk_sec_T (n : 0 < w) {F : L.Sheaf Unit} (d : (P.frame w).Dom F) {x : ℝ} (l : x ≤ w) : w * rk (P.sec w F ⊓ P.T w x) = H0 ⊥ F x := by
  obtain p | p := le_total x 0
  · rw [T, (P.F w).T_of_nonpos p, inf_bot_eq, rk_bot, mul_zero]
    exact (H0_nonneg bot_le x).antisymm ((H0_bot_le F x).trans (by simp [p]))
  let f := P.frame w
  have := f.rank_place (Class.inf _ (f.off_Γ d) (Class.left _ (f.off (P.c.σ.on_T f.k x))))
  rw [P.c.σ.rk_inf_T (k := f.k) (f.dom d) p (P.le_width n l), f.place_inf₂, f.place_left_eq_pack] at this
  exact P.width n ▸ this

variable (n : 0 < w) (b : P.Rat B) (o : On P.sitesᶜ B)
include n b o

theorem excess_sections_le_excessMod (f : Bdl B) (r : P.c.Regular J) (c : P.Const X) (k : On P.sitesᶜ X) : w * exc (P.Γ w B) (X ⊔ P.van w J) ≤ excMod J B X := by
  have := (P.F w).excess_le_length (P.off w b o).reg f (P.off w b o).on c (P.off w (P.rat_of_const c) k).on 0 ⟨J, r⟩
  erw [Factor.van_zero, inf_top_eq, zero_add, P.width n] at this; exact this

theorem excess_sections_van_le (r : P.c.Regular J) (c : P.Const X) (k : On P.sitesᶜ X) : w * exc (P.Γ w B) (X ⊔ P.van w J) ≤ exc B X * ∫ v, J v := by
  rw [Γ, ← (P.F w).Γ_peak B (P.off w b o)]
  exact (P.excess_sections_le_excessMod n (P.c.square.alg_peak b _) (on_peak o _) (subbundle_peak ..) r c k).trans ((excMod_le_exc_mul_integral r.integrable r.nonneg ..).trans
    (mul_le_mul_of_nonneg_right (excess_mono₃ (peak_le ..) le_rfl) (integral_nonneg_of_ae r.nonneg)))

theorem rk_Γ_le : rk (P.Γ w B) ≤ rk B := by
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 n)
  rw [P.rk_Γ n b o, h0_eq_peak]
  linarith [Degrees.ht_nonneg (subbundle_peak B w), mul_le_mul_of_nonneg_left (rk_mono (peak_le B w)) w.cast_nonneg]

theorem excess_sections_le₅ (c : P.Const X) (k : On P.sitesᶜ X) : exc (P.Γ w B) X ≤ exc B X :=
  sub_le_sub_right ((rk_mono (sup_le ((P.F w).Γ_mono le_sup_left) ((P.Γ_const w c k).ge.trans ((P.F w).Γ_mono le_sup_right)))).trans
    (P.rk_Γ_le n (Class.sup _ b (P.rat_of_const c)) (Class.sup _ o k))) _

theorem rk_Γ_inf_le' (k : On P.sites Y) : rk (P.Γ w B ⊓ Y) ≤ rk B * rk Y := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have n' : (0 : ℝ) < w := Nat.cast_pos.2 n
  obtain ⟨δ, p, thin⟩ := (P.F w).values b (P.off w b o).on _ (div_pos pos n')
  obtain ⟨α, ⟨m, e⟩, d⟩ := ((P.c.square.frequently_thin n').and_eventually (P.c.square.eventually_diagonal p)).exists
  let f (Y : L.Sub Unit) := rk (P.Γ w B ⊓ Y) - rk B * rk Y
  have step {Y} (k : On P.sites Y) u : f Y ≤ f (Y ⊓ P.K w (Z.shift u α)) + ε / w * mass α := by
    have near : exc (P.Γ w B) (P.K w (Z.shift u α) ⊔ P.c.tr u B) ≤ ε / w * mass α := by
      refine .trans (le_of_eq ?_) (thin α d.thin)
      conv_lhs => rw [← P.tr_K w d.fin.profile, ← P.c.tr_const (u := u) (X := P.Γ w B) (P.const_Γ w B), ← PHom.map_sup _ (P.rat_K w α) b]
      exact PartialRankEmbedding.exc_apply_apply _ (P.rat_of_const (P.const_Γ w B)) (Class.sup _ (P.rat_K w α) b)
    have oK := P.on_K w (Z.shift u α)
    have oA : On P.sitesᶜ (P.c.tr u B) := P.c.square.on_tr b o u
    have r : rk (P.c.tr u B) = rk B := P.c.rk_tr ..
    generalize P.K w (Z.shift u α) = K at *; generalize P.c.tr u B = A at *
    have tens {X : L.Sub Unit} (h : On P.sites X) : rk (X ⊓ A) = rk X * rk B := r ▸ Indep.rk_inf ⟨_, h, oA⟩
    have a := excess_triangle₄ (P.Γ w B ⊓ Y) ((K ⊔ A) ⊓ (Y ⊔ K)) K
    have a' := excess_inf_inf (P.Γ w B) Y (K ⊔ A) (Y ⊔ K)
    have c : exc ((K ⊔ A) ⊓ (Y ⊔ K)) K = rk B * exc Y K := by
      rw [sup_inf_assoc_of_le _ le_sup_right, exc, sup_right_comm, sup_idem, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (le_sup_right : K ≤ _),
        inf_comm, inf_comm A, tens oK, tens (Class.sup _ k oK), exc]; ring
    rw [excess_eq_zero₂.2 (le_sup_left : Y ≤ _)] at a'
    rw [c, excess_eq_rank_sub_rank_inf₂ _ K, excess_eq_rank_sub_rank_inf₂ _ K, inf_assoc] at a
    simp only [f]; linarith
  have all (m : ℕ) : ∃ ψ, IsProfile ψ ∧ mass ψ = m * mass α ∧ f Y ≤ f (Y ⊓ P.K w ψ) + ε / w * mass ψ := by
    induction m with
    | zero => exact ⟨0, .zero, by simp [mass], by simp [mass]⟩
    | succ m h =>
      obtain ⟨ψ, q, e, l⟩ := h
      obtain ⟨u, z⟩ := Cross.exists_shift_disjoint d.fin.profile q
      have s := (d.fin.shift u).1.profile
      refine ⟨_, q.add s, by rw [mass_add q s, mass_shift, e]; push_cast; ring, ?_⟩
      rw [P.K_add w q s z, mass_add q s, mass_shift, ← inf_assoc]
      linarith [step (Class.inf _ k (P.on_K w ψ)) u]
  obtain ⟨ψ, q, e', l⟩ := all m
  rw [e] at e'
  have : P.K w ψ = ⊥ := rk_eq_zero.1 (by simp [P.rk_K n q e'.le, e', n.ne'])
  simpa [f, this, e', n.ne', add_comm] using l

theorem rk_Γ_inf_le (c : P.Const Y) (k : On P.sites Y) : rk (P.Γ w B ⊓ Y) ≤ rk B * rk Y := P.rk_Γ_inf_le' n b o k

end FiniteCoverTheory.Plane
