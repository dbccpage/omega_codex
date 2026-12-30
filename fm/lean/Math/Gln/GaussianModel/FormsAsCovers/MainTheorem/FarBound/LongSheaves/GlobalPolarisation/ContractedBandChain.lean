import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LatticeChainInjection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleGrid

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand.Limit Submodule Wild.Base

variable {P : Type} [Divisors P] {d j : ℕ} {X : Model P d} (Y : X.Over) {u v R : P → ℝ}

structure IsBranch (u v R : P → ℝ) (j : ℕ) : Prop where
  convex : IsConvex R
  le : u + j • v⁺ ≤ R
  ge : ∃ k : ℕ, R ≤ u + j • v⁺ + k • R⁺

def branch (y V v : P → ℝ) (j : ℕ) : P → ℝ := (-y + (2 * j) • v⁺) ⊔ (y - 2 • V)

omit [Divisors P] in
theorem branch_eq {y V : P → ℝ} {p} (l : y p ≤ V p + j * v⁺ p) : branch y V v j p = -y p + 2 * j * v⁺ p :=
  (max_eq_left (by simp at l ⊢; linarith)).trans (by simp)

omit [Divisors P] in
theorem le_branch (y V : P → ℝ) : -V + j • v⁺ ≤ branch y V v j := fun p => le_max_iff.2 (by simp; grind)

theorem isBranch {y V : P → ℝ} (unit : y ∈ units P) (concavity : IsConvex (-V)) (cv : IsConvex v) (l : ∀ p, 0 < V p → y p ≤ V p + j * v⁺ p) : IsBranch (-y) v (branch y V v j) (2 * j) where
  convex := .max ((Summit.convex P).Convex.add_mem (IsConvex.of_unit (neg_mem unit)) (nsmul_mem (cv.max .zero) _))
    (((IsConvex.of_unit unit).add (concavity.add concavity)).congr fun _ => by simp; ring)
  le := le_sup_left
  ge := ⟨2, fun p => by
    have := l p; have : 0 ≤ j * v⁺ p := mul_nonneg j.cast_nonneg (posPart_nonneg v p)
    change max (-y p + (2 * j) • v⁺ p) (y p - 2 • V p) ≤ -y p + (2 * j) • v⁺ p + 2 • max (max (-y p + (2 * j) • v⁺ p) (y p - 2 • V p)) 0
    simp only [nsmul_eq_mul]; push_cast; grind⟩

def contracted (v R : P → ℝ) (s : ℕ) : (space Y).Sub := ⨆ n : ℕ, row Y (s • v⁺ + n • R⁺)

namespace IsBranch
variable {Y} {x ξ : (Fn Y)ˣ} (h : IsBranch u v R j) (slow : IsMonomial Y u x) (fast : IsMonomial Y v ξ)
include h fast

theorem convex_deg (s n : ℕ) : IsConvex (s • v⁺ + n • R⁺) := (Summit.convex P).Convex.add_mem (fast.poles s) (nsmul_mem (h.convex.max .zero) n)

theorem keeps {y w} {s t n : ℕ} (m : y ∈ sec Y (t • v⁺ + n • R⁺)) (i : w ∈ contracted Y v R s) : (space Y).φ y w ∈ contracted Y v R (s + t) :=
  (iSup_le fun k _ i => mem_comap.2 <| mem_iSup_of_mem (n + k) <| row_congr (by module) (act_mem Y (h.convex_deg fast t n) (h.convex_deg fast s k) m i) :
    contracted Y v R s ≤ (contracted Y v R (s + t)).comap ((space Y).φ y)) i

theorem map_eq {u x} (slow : IsMonomial Y u x) (s) : (contracted Y v R s).map ((space Y).φ x) = ⨆ n : ℕ, row Y (u + (s • v⁺ + n • R⁺)) :=
  (Submodule.map_iSup ..).trans (iSup_congr fun n => slow.map_row (h.convex_deg fast s n))

include slow

def chain : Chain (space Y).N (space Y).G where
  V := contracted Y v R
  x := (space Y).φ x
  ξ := (space Y).φ ξ
  j := j
  mono _ t l := iSup_mono fun n => row_mono Y (h.convex_deg fast t n) (add_le_add (nsmul_le_nsmul_left (posPart_nonneg v) l) le_rfl)
  injective := ((Module.End.isUnit_iff _).1 (x.isUnit.map (space Y).φ)).1
  comm := (slow.central _).map _
  lower s := (h.map_eq fast slow _).trans_le <| iSup_le fun n => le_iSup_of_le (n + 1) <| row_mono Y (h.convex_deg fast ..) <|
    le_of_eq_of_le (by module) ((add_le_add (h.le.trans (le_posPart R)) (le_refl (s • v⁺ + n • R⁺))).trans_eq (by module))
  raise s := map_le_iff_le_comap.2 fun _ => h.keeps fast (t := 1) (n := 0) (sec_mono (by simpa using le_posPart v) fast.mem)
  divide s t := (Gauge.iSup_eq_zero _).2 fun n => by
    refine bot_unique (le_trans (Rk.mono (row_congr (by module)) ?_) (fast.divide (h.convex_deg fast 0 n) s t).le)
    have le s : row Y (0 • v⁺ + n • R⁺ + s • v⁺) ≤ contracted Y v R s := by rw [zero_smul, zero_add, add_comm]; exact le_iSup (fun n : ℕ => row Y (s • v⁺ + n • R⁺)) n
    rw [← map_pow]; exact sup_le_sup (le s) (map_mono (le t))
  finite s := by
    obtain ⟨k, ge⟩ := h.ge
    have : contracted Y v R s ≤ (contracted Y v R (s + j)).map ((space Y).φ x) ⊔ row Y (s • v⁺ + (1 + d) • R⁺) := iSup_le fun n => by
      have iter : row Y (s • v⁺ + (1 + n + d) • R⁺) ≤ row Y (s • v⁺ + 1 • R + (n + d) • R⁺) ⊔ row Y (s • v⁺ + n • 0 + (1 + d) • R⁺) := row_iter (fast.poles s) h.convex .zero 1 n
      rw [h.map_eq fast slow]
      exact (row_mono Y (h.convex_deg fast ..) (add_le_add le_rfl (nsmul_le_nsmul_left (posPart_nonneg R) (by omega)))).trans <| iter.trans <| sup_le_sup
        (le_iSup_of_le (k + n + d) (row_mono Y ((Summit.convex P).Convex.add_mem slow.convex (h.convex_deg fast ..))
          ((add_le_add (add_le_add le_rfl (nsmul_le_nsmul_right ge 1)) le_rfl).trans_eq (by module)))) row_congr
    refine ne_top_of_le_ne_top ((Rk_row Y (h.convex_deg fast s (1 + d))).trans_ne ENNReal.ofReal_ne_top) ((Rk.mono_left this).trans ?_)
    rw [sup_comm, Rk.sup_self]; exact Rk.anti_right bot_le

theorem deep_le (a s : ℕ) : (h.chain slow fast).deep a s ≤ ⨆ n : ℕ, row Y (a • R + (s • v⁺ + n • R⁺)) := by
  refine (le_of_eq (by simp [Chain.deep, chain])).trans <| (h.map_eq fast (slow.pow a) (s + j * a)).trans_le <| iSup_mono fun n =>
    row_mono Y ((Summit.convex P).Convex.add_mem (nsmul_mem h.convex a) (h.convex_deg fast s n)) ?_
  exact le_of_eq_of_le (by module) (add_le_add (nsmul_le_nsmul_right h.le a) le_rfl)

end FormsAsCovers.Summit.Far.Long.IsBranch
