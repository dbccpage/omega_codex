import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TilesAndValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU MvPolynomial UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {w : ℕ → Ax → PS n K} {o : BoxSides c.b (Fin n)} {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)}
theorem rep' (hz : z ∈ c.Z) (h : IsJet z o w Ψ) (F : Fil e o) {t : Mat c.cov.S κ ι} {θ} (r : Rep e t θ) : c.S.AsymptoticMatrixCondition (onM Ψ t) ∧ ∀ y x, c.bk.Val Ψ y x →
    c.bk.Val (e := e) Ψ (c.S.op (mc e θ) y) (c.S.op (onM Ψ t) x) := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches hz w
  obtain ⟨f, a⟩ := Filter.skolem.1 r.2.2
  have q := quasiInvertible_onModule_of_full (t := fun j => f j • t j) ⟨_, _, D.qi F⟩ r.1 r.2.1 a
  refine (co_val F.1 r.1 a (quasiInvertible_of_summand q ((UltrafilterModuleSystem.sim_of_mul q.sim).mul (.refl _)) c.d_pos ((D.hom h).mono fun j b => ⟨(card_β ι _ j).2, (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ _,
    (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ _, (1 : Matrix (κ.ι j) (κ.ι j) K) ⊗ₖ via (jH (o.e j)) (D.s' j), by rw [← mul_kronecker_mul, b.2.2, one_mul, one_kronecker_one], ?_⟩))).2.imp_right
    fun h y => (h y).2
  exact one_kronecker_mul_comm_of_blocks (fun a i => Ψ.ψ j (f j * t j a i)) (fun a i => (D.full o).ψ j (f j * t j a i)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => b.2.1 _
theorem cst' (Ψ : c.cov.CoverModuleFamily ν) (t : Mat (fun _ => K) κ ι) (y) (G : c.cov.Good e) (q : c.S.AsymptoticMatrixCondition t) : (Fam e (o₂ c.S e t y) ↔ Fam e y) ∧
    ∀ x, c.bk.Val Ψ y x → c.bk.Val Ψ (o₂ c.S e t y) (o₁ c.S ν t x) := by
  have := fun x => (c.bk.op Ψ (fun j => (t j).map (c.oK j)) (fun j => (t j ⊗ₖ (1 : Matrix (c.β.ι j) (c.β.ι j) K)).map C) _ y x G
    (fun ε p => .of_forall fun j _ _ v => ((congrArg Nat.cast (degreeOf_C _ _)).trans Nat.cast_zero).trans_le (by positivity)) (.of_forall fun j a i => ⟨fun x => by simp [one_apply, apply_ite],
      fun _ _ => by simp [Ψ.lin]⟩) (c.lw.quasiIso_kronecker _ _ q (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ν)))).2
  simp only [← Vl.atM_J, Vl.evalAtModule_map_C] at this
  exact ⟨(this 0).1, fun x => (this x).2⟩
end Cx

end TranscendenceDegreeOne.E
