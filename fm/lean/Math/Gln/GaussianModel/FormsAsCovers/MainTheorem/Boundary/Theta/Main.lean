import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Theta.UnitBound
import Gln.GaussianModel.FormsAsCovers.Cover.Model.Places

namespace FormsAsCovers.Summit.Boundary
open FormsAsCovers.Graph FormsAsCovers.Period Grand Grand.Place Grand.Limit Finset
open Over (Wide val)

variable {n m d : ℕ} [HasField n] {P : Type} {x : P → Pair n × (ℕ → ℝ)} {Y : Numbers (Wide n) m} {Q : Val (Wide n) → ℝ} {S : Set (Pair n × (ℕ → ℝ))}

variable (x) in
def baseUnits : Set (P → ℝ) := .range fun φ : _ × _ => fun p => val (x p) ((0, φ.1), φ.2)

theorem abs_mem_moduli {B : Set (P → ℝ)} {u} (m : u ∈ B) : |u| ∈ moduli B := Submodule.subset_span ⟨u, m, rfl⟩

variable (x) in
theorem exists_sum_le {ι : Type} (s : Finset ι) (φ : ι → Wide n) :
    ∃ b ∈ moduli (baseUnits x), ∀ p, ∑ i ∈ s, |val (x p) (φ i)| ≤ ∑ i ∈ s, |(x p).1.chain.val (φ i).1.1| + b p := by
  refine ⟨_, sum_mem (t := s) fun i _ => abs_mem_moduli ⟨((φ i).1.2, (φ i).2), rfl⟩, fun p => ?_⟩
  rw [Finset.sum_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ => le_of_eq_of_le (by simp [Over.val, Pair.val, add_assoc]) (abs_add_le ..)

variable [Meets d P]

theorem exists_theta (h : Cover.Model.Carries x Y Q S) : ∃ φ, IsMajorant Y d Q φ ∧ (∀ p u, HasSum (fun i => |val (x p) (φ i)|) u → weak p ≤ u) ∧
    ∃ C > (0 : ℝ), ∀ s : Finset ℕ, ∃ θ ∈ units P, 0 ≤ θ + C • majorant ∧
      ∃ b ∈ moduli (baseUnits x), ∀ p, ∑ i ∈ s, |val (x p) (φ i)| ≤ θ p + C * majorant p + b p := by
  obtain ⟨φ, major, le, T, sum⟩ := h.order
  obtain ⟨C, pC, theta⟩ := Theta.exists_theta ⟨h.chains.2, h.chains.3⟩
  choose θ unit above using fun i : ℕ => theta (φ i).1.1 ((1 / 2) ^ i) (by positivity)
  have pos (i) : 0 ≤ (φ i).1.1.val.sobolev (n + 6) := Build.size_nonneg ..
  have pT := sum.nonneg fun i => mul_nonneg (by positivity) (pos i)
  refine ⟨φ, major, le, C * T + 2, by positivity, fun s => ?_⟩
  have key (p) : ∑ i ∈ s, |(x p).1.chain.val (φ i).1.1| ≤ (∑ i ∈ s, θ i) p + (C * T + 2) * majorant p := by
    have := majorant_pos p
    grw [← sum_le_hasSum s (fun i _ => by have := pos i; positivity) ((sum.mul_left C).add hasSum_geometric_two), Finset.sum_apply, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => above i p
  exact ⟨_, sum_mem fun i _ => unit i, fun p => (sum_nonneg fun _ _ => abs_nonneg _).trans (key p),
    (exists_sum_le x s φ).imp fun _ k => ⟨k.1, fun p => (k.2 p).trans (add_le_add_left (key p) _)⟩⟩

theorem exists_le_units (h : Over.Realises x Y S) {u : P → ℝ} (c : IsConvex u) {δ : ℝ} (pos : 0 < δ) :
    ∃ (k : ℕ) (φ : Fin k → Exponent n), ∃ b ∈ moduli (baseUnits x), ∀ p, u p ≤ ∑ i, |(x p).1.chain.val (φ i)| + b p + δ * weak p := by
  obtain ⟨K, ⟨s, ne, unit, e⟩, near⟩ := Meets.dense c δ pos
  choose φ eq using fun i => (h.mem_units _).1 (unit _ (s.equivFin.symm i).2)
  obtain ⟨b, m, le⟩ := exists_sum_le x univ φ
  refine ⟨_, (φ · |>.1.1), b, m, fun p => (sub_le_iff_le_add'.1 (le_of_abs_le (near p))).trans (add_le_add_left (le_trans ?_ (le p)) _)⟩
  refine (e p).trans_le (sup'_le _ _ fun v k => le_trans ?_ (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ (s.equivFin ⟨v, k⟩))))
  simpa [congrFun (eq _) p] using le_abs_self _

end FormsAsCovers.Summit.Boundary
