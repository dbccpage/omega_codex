import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.CartanInduction

open NumberField IsDedekindDomain RamanujanSelberg Matrix

namespace GeneralLinearForms.Proofs₂.CartanDecompositionByRank
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SymmetricFunctions

theorem mem_maximalCompact_of_integral_entries {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (hX : ∀ i j, X i j ∈ v.adicCompletionIntegers k)
    (hY : ∀ i j, Y i j ∈ v.adicCompletionIntegers k) (h : X * Y = 1) (h' : Y * X = 1) :
    (⟨X, Y, h, h'⟩ : GL (Fin n) (v.adicCompletion k)) ∈ KO v n := by
  set f := (v.adicCompletionIntegers k).subtype with hf
  set A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := of fun i j => ⟨X i j, hX i j⟩ with hA
  set B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := of fun i j => ⟨Y i j, hY i j⟩ with hB
  have eA : A.map f = X := by ext i j; rfl
  have eB : B.map f = Y := by ext i j; rfl
  have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) => M.map f :=
    Matrix.map_injective Subtype.val_injective
  have h1 : A * B = 1 := inj (by
    show (A * B).map f = (1 : Matrix _ _ _).map f
    rw [Matrix.map_mul, eA, eB, h, Matrix.map_one _ (map_zero f) (map_one f)])
  have h2 : B * A = 1 := inj (by
    show (B * A).map f = (1 : Matrix _ _ _).map f
    rw [Matrix.map_mul, eA, eB, h', Matrix.map_one _ (map_zero f) (map_one f)])
  exact ⟨⟨A, B, h1, h2⟩, Units.ext eA⟩

theorem main : St_base → LocalCartanDecomposition := by
  intro _ k _ _ v n g
  obtain ⟨L, R, D, ⟨L', hL, hL', h1, h2⟩, ⟨R', hR, hR', h3, h4⟩, h⟩ :=
    car_fin_holds (v.adicCompletionIntegers k) n g.val
  have hu : IsUnit (diagonal D) := by
    rw [← h]
    have uL : IsUnit L := ⟨⟨L, L', h1, h2⟩, rfl⟩
    have uR : IsUnit R := ⟨⟨R, R', h3, h4⟩, rfl⟩
    exact (uL.mul g.isUnit).mul uR
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] at hu
  refine ⟨⟨L', L, h2, h1⟩, mem_maximalCompact_of_integral_entries v n _ _ hL' hL _ _, ⟨R', R, h4, h3⟩, mem_maximalCompact_of_integral_entries v n _ _ hR' hR _ _,
    fun i => (hu i).unit, Units.ext ?_⟩
  have e : (dg fun i => (hu i).unit).val = diagonal D := by
    simp [dg]
  rw [Units.val_mul, Units.val_mul, e, ← h]
  show g.val = L' * (L * g.val * R) * R'
  rw [Matrix.mul_assoc L, ← Matrix.mul_assoc L', h2, Matrix.one_mul, Matrix.mul_assoc, h3,
    Matrix.mul_one]

end GeneralLinearForms.Proofs₂.CartanDecompositionByRank
