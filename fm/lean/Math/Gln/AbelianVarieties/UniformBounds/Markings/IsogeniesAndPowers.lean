import Gln.AbelianVarieties.UniformBounds.Markings.IsogenousSystems
import Gln.ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import Gln.ZilberPink.Shimura.SiegelSpace.DiagonalPowers

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.IsogenousMarking
open Matrix
open scoped Kronecker
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem blockDiagonal_const_eq_kronecker_one {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem eq_blockDiagonal_submatrix {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : ShimuraZilberPink.PS.dl e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [ShimuraZilberPink.PS.diagonalPower_eq_kronecker, blockDiagonal_const_eq_kronecker_one]

theorem mul_submatrix_id_right {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem submatrix_id_mul_left₂ {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem submatrix_id_mul_submatrix_id {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem intCastMatrix_blockDiagonal_submatrix {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    zc R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => zc R a).submatrix id c := by
  ext; simp only [zc, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : Fld) (L : Sys (FixingAutomorphisms k) ι) (hm : IsMarkedOver k L) : IsMarkedOver k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, hJ, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := ShimuraZilberPink.PS.pow_pt ε hs
  refine ⟨_, ShimuraZilberPink.PS.dl ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (ShimuraZilberPink.PS.ee ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← ShimuraZilberPink.PS.diagonalPower_symplecticJ ε ℚ, ← hJ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_blockDiagonal_submatrix, intCastMatrix_blockDiagonal_submatrix, transpose_submatrix, blockDiagonal_transpose, submatrix_id_mul_left₂, submatrix_id_mul_submatrix_id]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, eq_blockDiagonal_submatrix, intCastMatrix_blockDiagonal_submatrix, Matrix.mul_neg, submatrix_mul_equiv, mul_submatrix_id_right]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * zc ℝ (φ i)) = -(fun _ : κ => zc ℝ (φ i) * SiegelZilberPink.cx τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨ShimuraZilberPink.PS.dl (ShimuraZilberPink.PS.ee ε) ProfiniteIntegerRing u, ⟨fun N => ShimuraZilberPink.PS.dl (ShimuraZilberPink.PS.ee ε) ℤ (u' N),
      ShimuraZilberPink.PS.mark_pow ε SiegelZilberPink.L1_holds hM, fun N => ?_⟩, fun i => ?_⟩
    · show (ShimuraZilberPink.PS.dl _ ProfiniteIntegerRing u).map (fun x : ProfiniteIntegerRing => x.1 N) = (ShimuraZilberPink.PS.dl _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [ShimuraZilberPink.PS.diagonalPower_map (ShimuraZilberPink.PS.ee ε) (fun x : ProfiniteIntegerRing => x.1 N) rfl u, ShimuraZilberPink.PS.diagonalPower_map (ShimuraZilberPink.PS.ee ε) _ Int.cast_zero (u' N)]
      exact congrArg (ShimuraZilberPink.PS.dl (ShimuraZilberPink.PS.ee ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [eq_blockDiagonal_submatrix, intCastMatrix_blockDiagonal_submatrix, submatrix_mul_equiv, mul_submatrix_id_right]
      simp only [← blockDiagonal_mul, hu i]

end AbelianUniformBounds.P.IsogenousMarking

theorem AbelianUniformBounds.P.markingIsogeny_of_coherentResidues (zh : AbelianUniformBounds.CoherentResidueProperties) : AbelianUniformBounds.MarkingIsogeny := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => AbelianUniformBounds.P.IsogenousMarking.isog zh k L L' hi hm, AbelianUniformBounds.P.IsogenousMarking.pow k L⟩
