import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Identities
import Gln.GaussianModel.FiniteCovers.GenericPrime.Twist
import Gln.GaussianModel.FiniteCovers.CostFunction.LowCostFlags

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Plane.Band Cost
open Integers (placesOver PrimePlace)

theorem Tests.dist_le_d2 {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (one : rk (⊤ : α) = 1) (y z : GaussianFoundations.Flag α) : dist y z ≤ d2 y z :=
  le_of_sq_le_sq (by simpa [one] using GaussianFoundations.Flag.dist_sq_le y z) (d2_nonneg ..)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {B : P.Band} {S : Finset Nat.Primes} {ε ε' η c : ℝ} {Y Y' : B.BandFlag}
  {F F' : Z → PrimePlace L → L.SubspaceFlag}

def Follows (S : Finset Nat.Primes) (ε : ℝ) (Y : B.BandFlag) (F : Z → PrimePlace L → L.SubspaceFlag) : Prop :=
  ∃ y, CellIn P.IsSubspaceOfW y ∧ dist Y (B.cells y) ≤ ε ∧ ∀ z, B.ψ z ≠ 0 → Fits P S 1 ε (y z) (F z)

namespace Follows

theorem const {y : Z → L.SubspaceFlag} (n : S.Nonempty) (c : CellIn P.ConstW y) (h : d2 Y (B.cells y) ≤ ε) : Follows S ε Y fun z _ => y z :=
  ⟨y, c.mono fun _ => And.right, (Tests.dist_le_d2 B.rk_top ..).trans h, fun z _ => (Fits.const n one_pos (c.2 z)).mono ((d2_nonneg ..).trans h)⟩

variable (h : Follows S ε Y F)
include h

theorem nonneg : 0 ≤ ε := h.elim fun _ a => dist_nonneg.trans a.2.1

theorem mono (l : ε ≤ ε') : Follows S ε' Y F := h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun z n => (a.2.2 z n).mono l⟩

theorem of_dist (l : dist Y' Y ≤ η) : Follows S (η + ε) Y' F :=
  h.imp fun _ a => ⟨a.1, (dist_triangle ..).trans (add_le_add l a.2.1), fun z n => (a.2.2 z n).mono (le_add_of_nonneg_left (dist_nonneg.trans l))⟩

theorem congr (p : 0 ≤ η) (c : ∀ z ω, (F' z ω).In P.ConstW) (l : ∀ z, B.ψ z ≠ 0 → ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, d2 (F z (q, v)) (F' z (q, v)) ≤ η) :
    Follows S (ε + η) Y F' :=
  h.imp fun _ a => ⟨a.1, by linarith [a.2.1], fun z n => (a.2.2 z n).congr (fun ω t => P.neutral_of_const (c z ω t).1) fun q m =>
    (l z n q m).mono fun _ => (Tests.dist_le_d2 (by simp) ..).trans⟩

theorem gate (g : P.Gates) : Follows S ε (g • Y) fun z ω => g.1 z • F z ω :=
  have ⟨_, c, d, f⟩ := h; ⟨_, c.gate g, by rwa [← gate_smul_cells g c, dist_gate_smul], fun z n => (f z n).gate (g.2.2 z)⟩

theorem smul (p : 0 ≤ c) : Follows S (c * ε) (c • Y) fun z ω => c • F z ω :=
  have ⟨y, i, d, f⟩ := h
  ⟨(c • y ·), ⟨i.1.comp _, fun z => (i.2 z).smul B.fibred.lat c⟩,
    by rw [cells, B.fibred.cellFlag_smul i, GaussianFoundations.Flag.dist_smul _ _ p]; exact mul_le_mul_of_nonneg_left d p, fun z n => (f z n).smul p⟩

theorem add (k : Follows S ε' Y' F') : Follows S (5 * (ε + ε')) (Y + Y') fun z ω => F z ω + F' z ω := by
  have ⟨y, c, d, f⟩ := h; have ⟨y', c', d', f'⟩ := k
  have w (z) : (y z + y' z).In P.IsSubspaceOfW := (c.2 z).add (c'.2 z) B.fibred.lat (factors_on (disjoint_compl_left (a := P.sites))).closed_left
  refine ⟨fun z => y z + y' z, ⟨c.1.map₂ c'.1 _, w⟩, ?_, fun z n => (f z n).add (f' z n)⟩
  rw [cells, B.fibred.cellFlag_add c c' w]
  exact (GaussianFoundations.Flag.dist_add_add_le ..).trans ((add_le_add d d').trans (by linarith [h.nonneg, k.nonneg]))

theorem dist_le (k : Follows S ε' Y' F') (l : ∀ z, B.ψ z ≠ 0 → ∀ ω, d2 (F z ω) (F' z ω) ≤ η) : dist Y Y' ≤ η + 4 * (ε + ε') := by
  have ⟨y, c, d, f⟩ := h; have ⟨y', c', d', f'⟩ := k
  have : dist (B.cells y) (B.cells y') ≤ η + 3 * (ε + ε') := (B.fibred.dist_cellFlag c c').trans_le <|
    meanOver_le B.profile B.pos (c.1.map₂ c'.1 _) (.of_forall fun z n => (f z n).dist_le (f' z n) fun _ _ =>
      .of_forall fun _ => (Tests.dist_le_d2 (by simp) ..).trans (l z n _))
  linarith [dist_triangle4_right Y Y' (B.cells y) (B.cells y')]

theorem moves_le {g : P.Gates} (l : ∀ z, B.ψ z ≠ 0 → ∀ ω, d2 (g.1 z • F z ω) (F z ω) ≤ η) : moves g Y ≤ η + 8 * ε :=
  ((h.gate g).dist_le h l).trans_eq (by ring)

end Follows

theorem exists_boundedHeightApproximants [Linear Z] (T : Target P) (c : ℝ) (p : 0 < ε) : ∃ R, ∀ {ξ : ℝ} {Y : T.B.BandFlag} {𝓕 : Z → ℕ → L.SubspaceFlag}, T.FunctionalBoundedBy c Y → ‖Y‖ ≤ c →
    Follows (window ξ) (ε / 2) Y (fun z ω => 𝓕 z ω.1) → BoundedHeightApproximants T ξ R ε 𝓕 := by
  obtain ⟨C, -, h⟩ := T.exists_near_flag_height_le
  refine ⟨C * (|c| + max c 1 ^ 2) / min (ε / 2) 1 ^ 2, fun {ξ Y 𝓕} ch n ⟨y, i, d, f⟩ => ?_⟩
  obtain ⟨Y', e, k⟩ := h c (max c 1) Y ch (le_max_of_le_left n) (le_max_right ..) (min (ε / 2) 1) ⟨by positivity, min_le_right ..⟩
  exact ⟨y, i, ⟨Y', by linarith [dist_triangle_left (T.B.cells y) Y' Y, min_le_left (ε / 2) 1], fun t => (k t).2⟩, fun z n => (f z n).mono (by linarith)⟩

end FiniteCoverTheory.Generic
