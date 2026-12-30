import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Frame
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Basic

open Matrix Filter Discrete Discrete.PartitionProfile Real
open scoped NNReal

noncomputable section

namespace Gaussian

open Label

local notation "Λ" => PartitionProfile × ℝ

@[ext] structure GaussianRank (O : Type) [CommRing O] extends SylvesterRank O Λ where
  convexOn_prod : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : κ → LocalPerm) (g' : ι → LocalPerm) m,
    ConvexOn ℝ .univ fun z : _ × _ => rank (frames g z.1) (frames g' z.2) m
  rank_frame_one : ∀ g b a, rank (fun _ : Unit => frame g b) (fun _ : Unit => frame g a) 1 =
    laplace (a.1 - b.1, a.2 + b.2)
  rank_localPerm_smul : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : LocalPerm) (b : κ → Λ) (a : ι → Λ) m,
    rank (Prod.map (g • ·) id ∘ b) (Prod.map (g • ·) id ∘ a) m = rank b a m

namespace GaussianRank

variable {O : Type} [CommRing O] (N : GaussianRank O)

def rotate (c : {c : Fin 2 → ℝ≥0 // c 0 ^ 2 + c 1 ^ 2 = 1}) : GaussianRank O where
  rank b a := N.rank (Prod.map (.rotate c) id ∘ b) (Prod.map (.rotate c) id ∘ a)
  rank_mul_mul_le m _ _ hp hq := N.rank_mul_mul_le m
    (hp · · · |>.imp_left (congrArg (PartitionProfile.rotate c)))
    (hq · · · |>.imp_left (congrArg (PartitionProfile.rotate c)))
  rank_sum_le _ _ := N.rank_sum_le _ _
  sum_le_rank _ _ := N.sum_le_rank _ _
  convexOn_prod g g' m := by
    choose k hk using exists_map_rotate_frame
    let T := (rotateCoeffs c).prodMap (.id (M := ℝ))
    simpa only [Function.comp_def, frames, hk] using!
      (N.convexOn_prod (k ∘ g) (k ∘ g') m).comp_linearMap (.prodMap (T.compLeft _) (T.compLeft _))
  rank_frame_one g b a := by
    obtain ⟨k, hk⟩ := exists_map_rotate_frame g
    simp [Function.comp_def, hk, N.rank_frame_one, laplace, ← map_sub,
      siteVariance_rotateCoeffs c.2]
  rank_localPerm_smul g b a m := by
    obtain ⟨k, hk⟩ := exists_smul_rotate g
    simpa only [Function.comp_def, Prod.map, hk] using!
      N.rank_localPerm_smul k (Prod.map (.rotate c) id ∘ b) (Prod.map (.rotate c) id ∘ a) m

theorem rotate_comm (c d) : (N.rotate c).rotate d = (N.rotate d).rotate c := by
  ext _ _ _ _ b a m
  let twice (c d) (p : Λ) : Λ := (.rotate c (.rotate d p.1), p.2)
  obtain ⟨e, exchangedPairs⟩ := exists_eventually_smul_rotate_rotate
  have comm (p) : ∀ᶠ g in relabelFilter e, Prod.map (g • ·) id (twice d c p) = twice c d p :=
    (exchangedPairs d c p.1).mono fun _ eq => Prod.ext eq rfl
  obtain ⟨g, rows, columns⟩ :=
    ((eventually_all.2 (comm <| b ·)).and (eventually_all.2 (comm <| a ·))).exists
  calc N.rank (twice c d ∘ b) (twice c d ∘ a) m
      = N.rank (Prod.map (g • ·) id ∘ twice d c ∘ b) (Prod.map (g • ·) id ∘ twice d c ∘ a) m := by
        simp only [Function.comp_def, rows, columns]
    _ = N.rank (twice d c ∘ b) (twice d c ∘ a) m := N.rank_localPerm_smul ..

variable {κ ι κ' ι' : Type} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι']

def dilationSlope (t : ℝ≥0) : ValuedModule.LabelledMatrixFun O Λ :=
  fun ρ _ _ _ v p => (N.rank 0 (t • p) v - Fintype.card ρ) / t

theorem convexOn (b : κ → Λ) (g : ι → LocalPerm) (m : Matrix κ ι O) :
    ConvexOn ℝ .univ fun a => N.rank b (frames g a) m := by
  obtain ⟨g', b, rfl⟩ := exists_frames b
  exact (N.convexOn_prod g' g m).comp_affineMap (.prod (.const ℝ _ b) (.id ..))

theorem rank_smul_le {θ : ℝ≥0} (le_one : θ ≤ 1) (b : κ → Λ) (a : ι → Λ) (a' : ι' → Λ) (m) :
    N.rank b (Sum.elim a (θ • a')) m ≤
      (1 - θ) * N.rank b (Sum.elim a 0) m + θ * N.rank b (Sum.elim a a') m := by
  obtain ⟨g, z, rfl⟩ := exists_frames a
  obtain ⟨g', z', rfl⟩ := exists_frames a'
  convert (N.convexOn b (Sum.elim g g') m).2 (x := Sum.elim z 0) (y := Sum.elim z z') trivial
    trivial (sub_nonneg.2 le_one) θ.2 (sub_add_cancel ..) using 2 <;> congr <;>
    simp [funext_iff, ← add_smul, ← frame_smul, NNReal.smul_def]

theorem rank_one [DecidableEq ι] (g : ι → LocalPerm) (β α) :
    N.rank (frames g β) (frames g α) (1 : Matrix ι ι O) =
      ∑ i, laplace ((α i).1 - (β i).1, (α i).2 + (β i).2) :=
  (N.toSylvesterRank.rank_one ..).trans (Finset.sum_congr rfl fun _ _ => N.rank_frame_one ..)

theorem rank_const_le (g b q) (m : Matrix κ ι O) : N.rank (frame g ∘ b) (fun _ => frame g q) m ≤
    ∑ k, laplace (q.1 - (b k).1, q.2 + (b k).2) := by
  classical
  simpa [← N.rank_one (fun _ => g) b fun _ => q] using!
    N.rank_mul_right_le (frame g ∘ b) (fun _ => frame g q) _ 1 m .const

end GaussianRank

end Gaussian
