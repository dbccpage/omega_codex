import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix
open SiegelEffective.U.FibrePowerBlockStatement (mem_realSpan_iff_map_mem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem BlockSumLieAlgebras.mul {g h : ℕ} {R : Type} [CommRing R] (A A' : Mat g R) (B B' : Mat h R) :
    up A B * up A' B' - up A' B' * up A B = up (A * A' - A' * A) (B * B' - B' * B) := by
  simp only [up, AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul, sub_eq_add_neg, AbelianUniformBounds.P.MarkedBlockSum.neg_blockSum, AbelianUniformBounds.P.MarkedBlockSum.blockSum_add]

theorem BlockSumLieAlgebras.inj {g h : ℕ} {A A' : Mat g ℚ} {B B' : Mat h ℚ} (e : up A B = up A' B') : A = A' ∧ B = B' := by
  have k := congrArg (fun M : Mat (g + h) ℚ => M.submatrix (AbelianUniformBounds.P.MarkedBlockSum.ee finSumFinEquiv) (AbelianUniformBounds.P.MarkedBlockSum.ee finSumFinEquiv)) e
  simp only [up, AbelianUniformBounds.P.MarkedBlockSum.bl, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at k
  obtain ⟨a, -, -, b⟩ := Matrix.fromBlocks_inj.1 k
  exact ⟨a, b⟩

def BlockSumLieAlgebras.U (g h : ℕ) : (Mat g ℚ × Mat h ℚ) →ₗ[ℚ] Mat (g + h) ℚ where
  toFun A := up A.1 A.2
  map_add' A B := by simp only [up, Prod.fst_add, Prod.snd_add, AbelianUniformBounds.P.MarkedBlockSum.blockSum_add]
  map_smul' c A := by simp only [up, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, AbelianUniformBounds.P.MarkedBlockSum.smul_blockSum]

theorem BlockSumLieAlgebras.fib {g h : ℕ} (rS : AndrePinkZannierTheory.RealSpanCharacterisation) (l1 : SiegelZilberPink.L1) (𝔥 : Pair g h) (𝔪 : Lie (g + h))
    (hm : ∀ A, A ∈ 𝔥 ↔ up A.1 A.2 ∈ 𝔪) (s : Pt h) (hs : s ∈ siegel h) : fibre 𝔥 s = pb s (domain 𝔪) := by
  have key : ∀ τ ∈ siegel g, blk τ s ∈ domain 𝔪 ↔ (cx τ, cx s) ∈ rspan 𝔥 := by
    intro τ t
    have sg : blk τ s ∈ siegel (g + h) := AbelianUniformBounds.P.MarkedBlockSum.sg finSumFinEquiv t hs
    have cb : cx (blk τ s) = up (cx τ) (cx s) := AbelianUniformBounds.P.MarkedBlockSum.cxb finSumFinEquiv t hs
    rw [(rS g h).2.2 𝔥 (cx τ, cx s)]
    constructor
    · rintro ⟨-, J, a, b⟩ l
      obtain rfl := (((l1 (g + h)).1 _ sg).2.2.2.2 J).1 b
      rw [cb] at a
      have m := (mem_realSpan_iff_map_mem _ _).1 a l
      rw [up, AbelianUniformBounds.P.MarkedBlockSum.blockSum_map _ _ _ _ (map_zero l)] at m
      exact (hm _).2 m
    · intro k
      refine ⟨sg, _, ?_, (((l1 (g + h)).1 _ sg).2.2.2.2 _).2 rfl⟩
      rw [cb]
      refine (mem_realSpan_iff_map_mem _ _).2 fun l => ?_
      rw [up, AbelianUniformBounds.P.MarkedBlockSum.blockSum_map _ _ _ _ (map_zero l)]
      exact (hm _).1 (k l)
  ext τ
  exact ⟨fun ⟨t, m⟩ => ⟨t, (key τ t).2 m⟩, fun ⟨t, m⟩ => ⟨t, (key τ t).1 m⟩⟩

theorem slc (rS : AndrePinkZannierTheory.RealSpanCharacterisation) (l1 : SiegelZilberPink.L1) : AndrePinkZannierTheory.BlockSumLieSlices := by
  refine fun g h => ⟨fun 𝔪 => ⟨(𝔪.toSubmodule).comap (BlockSumLieAlgebras.U g h), fun A ha B hb => ?_, fun A => Iff.rfl,
    fun s hs => BlockSumLieAlgebras.fib rS l1 _ _ (fun A => Iff.rfl) s hs⟩, fun 𝔥 li => ?_⟩
  · show up (A.1 * B.1 - B.1 * A.1) (A.2 * B.2 - B.2 * A.2) ∈ 𝔪
    rw [← BlockSumLieAlgebras.mul, ← Ring.lie_def]
    exact 𝔪.lie_mem ha hb
  obtain ⟨𝔪, hm⟩ : ∃ 𝔪 : Lie (g + h), ∀ X, X ∈ 𝔪 ↔ ∃ A ∈ 𝔥, X = up A.1 A.2 :=
    ⟨{ toSubmodule := 𝔥.map (BlockSumLieAlgebras.U g h)
       lie_mem' := by
         rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
         refine ⟨A * B - B * A, li A a B b, ?_⟩
         rw [Ring.lie_def]
         exact (BlockSumLieAlgebras.mul _ _ _ _).symm },
     fun X => ⟨fun ⟨A, a, e⟩ => ⟨A, a, e.symm⟩, fun ⟨A, a, e⟩ => ⟨A, a, e.symm⟩⟩⟩
  refine ⟨𝔪, hm, fun s hs => BlockSumLieAlgebras.fib rS l1 𝔥 𝔪 (fun A => ⟨fun a => (hm _).2 ⟨A, a, rfl⟩, fun m => ?_⟩) s hs⟩
  obtain ⟨B, b, e⟩ := (hm _).1 m
  obtain ⟨e1, e2⟩ := BlockSumLieAlgebras.inj e
  rwa [Prod.ext e1 e2]

end AndrePinkZannierTheory.P
