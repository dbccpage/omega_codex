import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.WordCells
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.BallPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
  [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {i j : ℕ}

variable (𝔖 R) in
structure Tour where
  u : List C.Node
  le : u.length ≤ 2 * 𝔖.radius
  m : Gal R
  closed : Over G 𝔊 u w m

namespace Tour
section
variable (t t' : Tour R 𝔖) (a : R →ₐ[𝔊.k] S)

def ch (j : ℕ) : GL n R⸨X⸩ := G.chamber (t.u ++ w) t.m (t.u.length + j)

theorem ball_chamber_succ (l : j < w.length) : t.ch (j + 1) = t.ch j * G.loopSL w[j].aff (t.m (t.u.length + j)) := by
  rw [ch, ← add_assoc, G.chamber_succ _ _ (by simpa)]; simp [ch]

def map : Tour S 𝔖 := ⟨t.u, t.le, _, t.closed.map (a : R →+* S)⟩

theorem ball_chamber_map (j) : (t.map a).ch j = .map (Loop.map a) (t.ch j) := (G.map_chamber ..).symm

def Equiv : Prop := ∀ j ≤ w.length, Like G (t.ch j) (t'.ch j)

open Classical in
def moving : Finset (Fin w.length) := {j | ¬Like G (t.ch j) (t.ch (j + 1))}

def ball (γ : G.points 𝔊.F.K) : Ball 𝔖 := ⟨γ, γ.2, t.u, t.le⟩
def path [IsReduced R] (γ : G.points 𝔊.F.K) : Path R 𝔖 := (t.ball γ).path t.closed

theorem map_path [IsReduced R] [IsReduced S] (γ) : (t.path γ).map a = (t.map a).path γ := Ball.map_path ..

variable {t t'}

theorem mem_moving {j} : j ∈ t.moving ↔ ¬Like G (t.ch j) (t.ch (j + 1)) := by simp [moving]

theorem mem_moving' {j} : j ∈ t.moving ↔ t.m (t.u.length + j) 1 0 ≠ 0 := mem_moving.trans (G.stays_iff (by simp)).not

theorem moving_map : (t.map a).moving ⊆ t.moving := fun j => by simpa only [mem_moving, ball_chamber_map] using mt fun p => Like.map p _

theorem moving_inj (inj : Function.Injective a) : t.moving ⊆ (t.map a).moving := fun j => by
  simpa only [mem_moving, ball_chamber_map] using mt fun p => Like.of_map (φ := (a : R →+* S)) p inj

namespace Equiv
variable (h : t.Equiv t')
include h

theorem symm : t'.Equiv t := fun j l => (h j l).symm
theorem trans {t''} (h' : t'.Equiv t'') : t.Equiv t'' := fun j l => (h j l).trans (h' j l)
theorem map : (t.map a).Equiv (t'.map a) := fun j l => by simpa only [ball_chamber_map] using (h j l).map _
theorem moving : t.moving = t'.moving := by ext j; rw [mem_moving, mem_moving, (h j j.2.le).congr (h _ j.2)]

end Equiv
end

variable (t : Tour 𝔊.k 𝔖) {t' : Tour 𝔊.k 𝔖}

def pos (j : ℕ) : C.AffWeyl := G.pos (loop 𝔊.k) (t.ch j)

open Classical in
def free : Finset (Fin w.length) := {j | ¬(t.pos (j + 1) • w[j.1].aff).Pos}

def score : ℕ → ℕ
  | 0 => (t.pos 0).length
  | j + 1 => 2 * score j + if ∃ l, ⟨j, l⟩ ∈ t.free then 1 else 0

def rank : ℕ := t.score w.length

theorem ballRank_div_two_pow (l : i ≤ j) : t.score j / 2 ^ (j - i) = t.score i := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j l ih => rw [← ih, Nat.sub_add_comm l, pow_succ', ← Nat.div_div_eq_div_mul, score]; congr 1; split <;> omega

theorem rank_lt_iff {a} : t.rank < (a + 1) * 2 ^ w.length ↔ (t.pos 0).length ≤ a :=
  (Nat.div_lt_iff_lt_mul (by positivity)).symm.trans ((iff_of_eq (congrArg (· < _) (t.ballRank_div_two_pow (Nat.zero_le w.length)))).trans Nat.lt_succ_iff)

theorem length_le : (t.pos 0).length ≤ t.u.length := by
  obtain ⟨e, h⟩ := G.exists_retracts (t.u ++ w) t.m
  rw [pos, ch, h _ (by simp)]; exact length_path_le ..

variable {t}

theorem mem_free {j} : j ∈ t.free ↔ ¬(t.pos (j + 1) • w[j.1].aff).Pos := by simp [free]

theorem rank_lt (l : j ≤ w.length) (h : t.score j < t'.score j) : t.rank < t'.rank := by
  rw [← t.ballRank_div_two_pow l, ← t'.ballRank_div_two_pow l] at h; exact Nat.lt_of_div_lt_div h

theorem ballRank_congr (h : ∀ i ≤ j, t.pos i = t'.pos i) : t.score j = t'.score j := by
  induction j with
  | zero => simp [score, h]
  | succ j ih => 
    rw [score, score, ih fun i l => h i (by omega)]
    exact congrArg _ (if_congr (exists_congr fun _ => by rw [mem_free, mem_free, h _ le_rfl]) rfl rfl)

theorem Equiv.pos (h : t.Equiv t') (j) (l : j ≤ w.length) : t.pos j = t'.pos j := (h j l).pos
theorem Equiv.rank (h : t.Equiv t') : t.rank = t'.rank := ballRank_congr h.pos

theorem pos_stay {j} (h : j ∉ t.moving) : t.pos (j + 1) = t.pos j := (mem_moving.not_left.1 h).pos.symm

variable (t)

theorem pos_last : t.pos w.length = t.pos 0 := ((Like.symm t.closed).pos.trans ((Loop.maps _).pos G (G.chamber_mem _ _ _))).symm

theorem card_moving : t.moving.card ≤ 2 * (t.free ∩ t.moving).card := by
  have (j : Fin w.length) : (if j ∈ t.moving then 1 else 0) + ((t.pos (j + 1)).length - (t.pos j).length : ℤ) ≤ 2 * if j ∈ t.free ∩ t.moving then 1 else 0 := by
    by_cases move : j ∈ t.moving
    swap; simp [move, pos_stay move]
    by_cases free : j ∈ t.free
    · obtain ⟨e, h⟩ := G.exists_retracts (t.u ++ w) t.m
      have := length_path (t.u ++ w) e (i := t.u.length + j) (j := t.u.length + (j + 1)) (by omega)
      rw [← h _ (by simp), ← h _ (by simp)] at this
      simp [move, free, pos, ch]; omega
    have e : t.ch (j + 1) * G.affineRootSL2 (loop 𝔊.k) w[j.1].aff ((t.m (t.u.length + j)).map PowerSeries.C)⁻¹ = t.ch j := by simp [t.ball_chamber_succ j.2, loopSL]
    have := pos_move (g := t.ch (j + 1)) (G.chamber_mem _ _ _) (mem_free.not_left.1 free) (e.symm ▸ mt Like.symm (mem_moving.1 move))
    rw [e] at this
    simp [move, free, pos, this]
  replace this := Finset.sum_le_sum (s := .univ) fun j _ => this j
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range fun j => ((t.pos (j + 1)).length - (t.pos j).length : ℤ),
    Finset.sum_range_sub fun j => ((t.pos j).length : ℤ), pos_last, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem] at this
  simp at this; omega

theorem like_one (all : ∀ s, s ∈ w) (h : t.free = ∅) (l : j ≤ w.length) : Like G 1 (t.ch j) := by
  have stay (j) (l : j ≤ w.length) : Like G (t.ch 0) (t.ch j) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans ((mem_moving (j := ⟨j, l⟩)).not_left.1 (by simp [show t.moving = ∅ by simpa [h] using t.card_moving]))
  refine .trans ?_ (stay j l)
  rw [Like, inv_one, one_mul]
  refine (G.pos_eq_one _ (G.chamber_mem _ _ _)).1 (by_contra fun ne => ?_)
  obtain ⟨s, down⟩ := AffWeyl.exists_descent ne
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem (all s)
  exact Finset.notMem_empty _ (h ▸ (mem_free (j := ⟨j, l⟩)).2 (by rwa [pos, ← (stay _ l).pos]))

end Tour
end ArthurParameters.Carrier.Extend
