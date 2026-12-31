import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.SubquotientPieces

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes
open Filter (atTop)
open Tiles.Space (gc)
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {B : Bundle S r D₀} {u v q A R D : P → ℝ} {j Λ k s t : ℕ} {x ξ : Fˣ} {𝓐 : Set F}
  {ε : ℝ} {δ : ℝ≥0∞} {b : B.Sub}

theorem gauge_inf {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {X Z W : Submodule R N} (Y) (l : Z ≤ W) : G (X ⊓ W) Z ≤ G X (Y ⊔ Z) + G (Y ⊓ W) Z := by
  grw [gauge_split G (X ⊓ W) (le_sup_right : Z ≤ Y ⊔ Z), add_comm]
  refine add_le_add (G.mono_left inf_le_left) (gauge_trans G ((inf_le_inf_right _ inf_le_right).trans ?_))
  rw [← inf_sup_assoc_of_le _ l, inf_comm]

namespace Twisted
variable (Z : Twisted B) (h : IsScalar S v ξ)
include h

theorem map_row (D) : ∀ n : ℕ, (Z.row D).map (B.φ ξ ^ n) = Z.row (D + n • v)
  | 0 => by simp [Module.End.one_eq_id]
  | n + 1 => by
    rw [pow_succ', ← Chain.map_map, map_row D n, succ_nsmul, ← add_assoc]
    exact (Z.keeps _ h.2.1 h.2.2).antisymm fun w m => ⟨_, Z.congr (by module) (Z.keeps _ h.3.1 h.3.2 (mem_map_of_mem m)), by rw [← Module.End.mul_apply, ← map_mul]; simp⟩

theorem piece_unit (n : ℕ) : (Z.piece R D).map (B.φ ξ ^ n) = Z.piece R (D + n • v) :=
  (Submodule.map_iSup ..).trans (iSup_congr fun _ => (Z.map_row h ..).trans (congrArg _ (by module)))

theorem divide (mR : R ∈ S.cone) (a : ℕ) (l : r ≤ t) : Z.piece R ((t + a) • v⁺) ≤ (Z.piece R (t • v⁺)).map (B.φ ξ ^ a) ⊔ Z.piece R ((a + r) • v⁺) := iSup_le fun n => by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [Z.piece_unit h]
  exact (Z.congr).trans ((Z.iter h.2.1 a t (nsmul_mem (show R⁺ ∈ _ from S.sup_mem mR (zero_mem _)) n)).trans (sup_le_sup (Z.le_piece n) (Z.le_piece n)))

end Twisted

structure TwistedSubquotient.IsSteady (β : TwistedSubquotient B A R k) (v : P → ℝ) (b b' : B.Sub) (T T' : ℕ) (δ : ℝ≥0∞) : Prop where
  le : b ≤ β.Y.row 0
  spans : ∀ t ≤ T, β.Y.piece R (t • v⁺) ≤ b' ⊔ β.N.piece R (t • v⁺)
  near : B.G b' b ≤ δ
  pure : B.G (b ⊓ β.N.row (T' • A)) (β.N.piece R 0) ≤ δ

theorem TwistedSubquotient.IsSteady.fills {β : TwistedSubquotient B A R k} {b' T T'} (h : β.IsSteady v b b' T T' δ) (l : t ≤ T) : B.G (β.Y.piece R (t • v⁺)) (b ⊔ β.N.piece R (t • v⁺)) ≤ δ :=
  (gauge_trans B.G ((h.spans t l).trans (sup_le_sup_left le_sup_right _))).trans ((B.G.anti_right le_sup_left).trans h.near)

namespace Crosses
variable (h : Crosses S u v q x ξ) (l : j < Λ)

local notation "𝐑" => (u + j • v⁺) ⊔ q
set_option quotPrecheck false in
local notation "𝐗" => h.cross Λ

include l

theorem piece_eq (Z : Twisted B) (t : ℕ) : Z.piece (𝐑) (t • (𝐗).A) = Z.piece (𝐑) ((t * Λ) • v⁺) := by
  rw [mul_smul]; exact le_antisymm (iSup_le fun n => Z.le_piece _ (h.poles_le l t n).2.2) (iSup_le fun n => Z.le_piece _ (h.poles_le l t n).1)

variable [Limit.Divisors P]

variable (r D₀) (ge : (u + j • v⁺) ⊔ q ≤ u + j • v⁺ + 2 • ((u + j • v⁺) ⊔ q)⁺)
include ge

theorem eventually_steady (tame : (𝐗).degrees.IsTame 𝓐) (one : 1 ∈ 𝓐) (M : ℕ) (ε0 : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ ⦃B : Bundle S r D₀⦄ ⦃β : TwistedSubquotient B (𝐗).A (𝐑) k⦄ ⦃b b' δ⦄ ⦃t : ℕ⦄,
    β.IsSteady v b b' (M * k * Λ) (4 * (M * k) + 3 * (polesPerDepth r + 8) * k) δ → t ≤ M * k * Λ → letI Y := β.Y.piece (𝐑) (t • v⁺); letI N := β.N.piece (𝐑) (t • v⁺)
    B.G (Y ⊓ B.G.closure (B.mul 𝓐 (β.N.piece (𝐑) ((M * k * Λ) • v⁺)))) N ≤ 2 * δ + 2 * .ofReal (ε * (k ^ 2 * B.u)) ∧
      ∀ a ≤ M * k, t + (4 * k + 1) * Λ ≤ a * Λ → B.G (Y ⊓ (𝐗).lo B a a 0) N ≤ 2 * δ + 3 * .ofReal (ε * (k ^ 2 * B.u)) := by
  filter_upwards [h.eventually_word r D₀ l ge tame one M ε0, h.eventually_inside r D₀ l ge M ε0] with k word inside B β b b' δ t steady le
  simp only [h.piece_eq l] at word inside
  have up {a b : ℕ} (l : a ≤ b) := (β.N.piece_mono (R := 𝐑) (nsmul_le_nsmul_left (posPart_nonneg v) l)).trans ((le_times (φ := B.φ) one).trans (B.G.le_closure _))
  refine (and_iff_left_of_imp fun first a high low => ?_).2 ?_
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_right (le_add_self.trans low) (by omega))
    refine (B.G.triangle _ (β.Y.piece (𝐑) (t • v⁺) ⊓ (𝐗).lo B (a' + (4 * k + 1)) (a' + (4 * k + 1)) 0 ⊓ β.N.piece (𝐑) (((a' + 2 * k) * Λ) • v⁺)) _).trans <|
      (add_le_add ((B.G.self_inf ..).trans_le ((B.G.mono_left (inf_le_inf_right _ (β.Y.piece_mono (nsmul_le_nsmul_left (posPart_nonneg v) (by linarith only [low]))))).trans
        (inside β (t := a') (by omega) high))) ((B.G.mono_left (inf_le_inf inf_le_left (up (Nat.mul_le_mul_right _ (by omega))))).trans first)).trans_eq ?_
    ring
  refine (gauge_inf B.G b (up le)).trans <| (add_le_add (steady.fills le) ((B.G.triangle ..).trans (add_le_add ((B.G.self_inf ..).trans_le
    ((B.G.mono_left (inf_le_inf_right _ (steady.le.trans (β.Y.mono (nsmul_nonneg (𝐗).nonneg _))))).trans (word β le_rfl).2))
    ((B.G.mono (inf_le_inf_right _ inf_le_left) (β.N.piece_mono (nsmul_nonneg (posPart_nonneg v) t))).trans steady.pure)))).trans_eq ?_
  ring

end FormsAsCovers.Summit.Far.Long.Crosses
