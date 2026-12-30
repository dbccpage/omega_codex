import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SmithNormalForm

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCartanDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → CartanDecompositionLocal := by
  intro hb hc _ k _ _ v n ϖ hϖ g
  have hI : ∀ x : kv v, Valued.v x ≤ 1 → ‖x‖ ≤ 1 := fun x hx => ((hb k).nrm v x).1.2 hx
  have hval : ∀ x : kv v, x ≠ 0 → ∃ l : ℤ, Valued.v x = Valued.v ϖ.val ^ l := fun x hx => by
    refine ⟨-WithZero.log (Valued.v x), ?_⟩
    rw [hϖ, ← WithZero.exp_zsmul]
    have h0 : (Valued.v x : WithZero (Multiplicative ℤ)) ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    simp [WithZero.exp_log h0]
  have hdet : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  obtain ⟨l, hl, X, X', ⟨hX, N, hN, hXN⟩, ⟨hX', N', hN', hXN'⟩, h⟩ := sorted (Valued.v : Valuation (kv v) _) n ϖ.ne_zero hval g.val hdet
  refine ⟨l, hl, ⟨X, N, hXN, mul_eq_one_comm.1 hXN⟩, ((hc k n).ko v _).2 fun a b => ⟨hI _ (hX a b), hI _ (hN a b)⟩,
    ⟨X', N', hXN', mul_eq_one_comm.1 hXN'⟩, ((hc k n).ko v _).2 fun a b => ⟨hI _ (hX' a b), hI _ (hN' a b)⟩, ?_⟩
  apply Units.ext
  rw [h]
  simp [dg, Units.val_zpow_eq_zpow_val]

end GeneralLinearForms.Proofs₂.SphericalCartanDecomposition
