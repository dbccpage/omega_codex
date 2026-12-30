import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.BundleChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lengths

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r j Λ : ℕ} {D₀ : S.Excess} (B : Bundle S r D₀) {u v q D : P → ℝ} {x ξ : Fˣ}

variable (S u v q x ξ) in
structure Crosses : Prop where
  slow : IsScalar S u x
  fast : IsScalar S v ξ
  mem : q ∈ S.cone
  apart (p) : v p < 0 → 0 < q p → 0 ≤ q p + u p
  same : S.dot v = 0
  null : S.dot v⁺ v⁺ = 0

namespace Crosses
variable (h : Crosses S u v q x ξ)

variable (Λ) in
def cross : Cross S (Λ • v⁺) :=
  have pos {U} (m : U ∈ S.cone) : U⁺ ∈ S.cone := S.sup_mem m (zero_mem _)
  have a := pos h.mem; have b := pos (add_mem a h.slow.2.1); have f := nsmul_mem (pos h.fast.2.1) Λ; have z := nsmul_mem h.fast.3.1 Λ
  { A := q⁺ + (q⁺ + u)⁺ + Λ • v⁺
    mem := add_mem (add_mem a b) f
    nonneg := add_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _)) (nsmul_nonneg (posPart_nonneg _) _)
    U := (q⁺ + u)⁺ - (q⁺ + u)
    z := Λ • (v⁺ - v)
    band := ⟨S.congr (add_mem (add_mem (add_mem b b) f) h.slow.3.1), S.congr (add_mem (add_mem (add_mem a a) f) h.slow.2.1)⟩
    fibre := ⟨S.congr (add_mem (add_mem (add_mem a b) (add_mem f f)) z), S.congr (add_mem (add_mem a b) (nsmul_mem h.fast.2.1 Λ))⟩
    apart := funext fun p => by
      have := Λ.cast_nonneg (α := ℝ); have apart (l : Λ * v p < 0) := h.apart p (neg_of_mul_neg_right l this)
      clear * - this apart
      simp only [posPart_def, Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul (α := ℝ), mul_sub, mul_max_of_nonneg _ _ this, mul_zero]
      grind only [min_def, max_def]
    fast := ⟨f, S.congr (nsmul_mem h.fast.2.1 Λ), nsmul_nonneg (posPart_nonneg _) _, le_add_of_nonneg_left (add_nonneg (posPart_nonneg _) (posPart_nonneg _))⟩
    same := by rw [map_nsmul, map_sub, h.same, sub_zero, map_nsmul]
    null := by simp only [map_nsmul, LinearMap.smul_apply, h.null, smul_zero] }

local notation "R" => (u + j • v⁺) ⊔ q

theorem bounds (l : j < Λ) : R⁺ + v⁺ ≤ (h.cross Λ).A ∧ (h.cross Λ).A ≤ 3 • R⁺ + Λ • v⁺ ∧ 0 ≤ (h.cross Λ).U + u + (h.cross Λ).A := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p <;>
    simp only [cross, posPart_def, Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul (α := ℝ), Nat.cast_ofNat]
  all_goals
    have a : 0 ≤ j * max (v p) 0 := by positivity
    have b : j * max (v p) 0 + max (v p) 0 ≤ Λ * max (v p) 0 := by rw [← add_one_mul]; gcongr; exact mod_cast l
    generalize j * max (v p) 0 = s, Λ * max (v p) 0 = t at *
    grind only [max_def]

theorem twists_le (l : j < Λ) (s) : twists B v R D s ≤ (h.cross Λ).hi B D := iSup_le fun n => B.row_le_loc (h.cross Λ).toChart (s + r + n) <| by
  grw [← (h.bounds l).1]
  exact sub_nonneg.1 ((add_nonneg (nsmul_nonneg (posPart_nonneg R) (s + r)) (nsmul_nonneg (posPart_nonneg v) n)).trans_eq (by module))

theorem hi_le (l : j < Λ) : (h.cross Λ).hi B D ≤ ⨆ s, twists B v R D s := iSup_le fun n => le_iSup_of_le (n * Λ) <| row_le_twists B (n * 3) <| by
  grw [(h.bounds l).2.1]
  exact sub_nonneg.1 ((nsmul_nonneg (posPart_nonneg v) r).trans_eq (by module))

variable [Limit.Divisors P] (b : IsBranch u v ((u + j • v⁺) ⊔ q) j)

theorem mem_branch (h : Crosses S u v q x ξ) : R ∈ S.cone := S.sup_mem (add_mem h.slow.2.1 (nsmul_mem (S.sup_mem h.fast.2.1 (zero_mem _)) j)) h.mem

include b

theorem deep_le (l : j < Λ) (a s : ℕ) : twists B v R (D + a • R) s ≤ (h.cross Λ).hi B (D - a • (h.cross Λ).U) := by
  obtain ⟨k, ge⟩ := b.ge
  have one : (h.cross Λ).U + u ≤ (h.cross Λ).A := sub_nonneg.1 ((add_nonneg (nsmul_nonneg (posPart_nonneg q) 2) (nsmul_nonneg (posPart_nonneg v) Λ)).trans_eq (by unfold cross; module))
  have two := nsmul_le_nsmul_right ((le_add_of_nonneg_left (posPart_nonneg _)).trans (h.bounds l).1) j
  have three := nsmul_le_nsmul_right ((le_add_of_nonneg_right (posPart_nonneg _)).trans (h.bounds l).1) k
  refine (h.twists_le B (D := D + a • R) l s).trans ?_
  exact B.loc_le (h.cross Λ).toChart (a * (1 + j + k)) <| sub_nonneg.1 <|
    (nsmul_nonneg (sub_nonneg.2 (add_le_add (add_le_add ge one) (add_le_add two three))) a).trans_eq (by module)

theorem row_le (l : j < Λ) (mD : D ∈ S.cone) (k n : ℕ) : B.row (D + n • R⁺) ≤ B.row (D + (k + r) • (h.cross Λ).A) ⊔ (h.cross Λ).hi B (D - k • (h.cross Λ).U) := by
  have iter := row_iter B (h.mem_branch (j := j)) (zero_mem _) k n mD
  rw [← posPart_def, smul_zero, add_zero, sup_comm (B.row _)] at iter
  exact (B.mono (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg _) (by omega)))).trans <| iter.trans <| sup_le_sup
    (B.mono (add_le_add le_rfl (nsmul_le_nsmul_right ((le_add_of_nonneg_right (posPart_nonneg _)).trans (h.bounds l).1) _)))
    ((row_le_twists B (n + r) (add_le_add (le_add_of_nonneg_right (nsmul_nonneg (posPart_nonneg v) _)) le_rfl)).trans (h.deep_le B b l k 0))

theorem exists_ker (mD : D ∈ S.cone) {ε : ℝ≥0∞} (pos : ε ≠ 0) : ∃ C ≠ ∞, ∀ ⦃Λ a s : ℕ⦄, j < Λ → s + j * a ≤ Λ * a →
    B.G (twists B v R D s ⊓ (h.cross Λ).lo B a a D) (twists B v R (D + a • R) s) ≤ 2 * a * (ε * (Λ * a : ℕ) + C) := by
  refine ((b.onBundle B h.slow h.fast h.mem_branch mD).exists_ker pos).imp fun C => .imp_right fun main Λ a s l long =>
    (B.G.mono (inf_le_inf_left _ ?_) (b.onBundle_deep B h.slow h.fast h.mem_branch mD a s)).trans (main long)
  have one {w y} (k : IsScalar S w y) (n : ℕ) : (h.cross Λ).hi B (D + n • w) ≤ (⨆ s, twists B v R D s).map (B.φ y ^ n) := by
    rw [Submodule.map_iSup]; exact (h.hi_le B l).trans (iSup_mono fun s => (k.map_twists B s n).ge)
  exact sup_le_sup ((B.loc_le (h.cross Λ).toChart a (sub_nonneg.1 ((nsmul_nonneg (h.bounds l).2.2 a).trans_eq (by module)))).trans (one h.slow a))
    ((B.loc_le (h.cross Λ).toChart 0 (sub_nonneg.1 ((nsmul_nonneg (posPart_nonneg v) (Λ * a)).trans_eq (by unfold cross; module)))).trans (one h.fast _))

end FormsAsCovers.Summit.Far.Long.Crosses
