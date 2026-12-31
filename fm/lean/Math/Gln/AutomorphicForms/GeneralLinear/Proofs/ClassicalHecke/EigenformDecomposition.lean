import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.RotationFixedEigenforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeEigenformDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Proofs₂.RotationFixedEigenforms

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.St_near → ClassicalMaassForms.InfinitesimalCharacterSubspace → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_q2 → CharacterLevelSubspaceStable → StableSpaceSpannedByEigenforms → AdelicMaassEigenformCombination := by
  intro hb hnear hinf hq0 hq2 hpc hsp _ n N χ τ e M l Φ hM hMN hl hA hΦ
  have hn : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨P0, hP0, hP0t⟩ := hinf (n + 1) (G ℚ (n + 1)) (infinitePlaceEmbedding _ e) l hA.inf.1
  obtain ⟨P1, hP1, hP1s⟩ := hpc n N χ
  set P : Submodule ℂ (G ℚ (n + 1) → ℂ) := (P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e)) ⊓ P1 with hP
  have tr : ∀ Ψ ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e), ∀ y : G ℚ (n + 1), (∀ x, Commute y (infinitePlaceEmbedding _ e x)) → (fun g => Ψ (g * y)) ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) := fun Ψ hΨ y hy =>
    ⟨(hP0t Ψ hΨ.1 y).2 hy, rot_tr hΨ.2 y hy⟩
  have hStb : IsStableUnderCentreAndUnramified M P := by
    intro Ψ hΨ
    refine ⟨fun z => ⟨tr Ψ hΨ.1 _ fun x => scalar_mul_comm₂ z _, (hP1s M hMN Ψ hΨ.2).1 z⟩,
      fun v y hv => ⟨tr Ψ hΨ.1 _ fun x => ?_, (hP1s M hMN Ψ hΨ.2).2 v y hv⟩⟩
    exact (hq0 (n + 1) τ e).2.2.2.2.1 _ x (((hq0 (n + 1) τ e).2.2.2.1 _).2 ((hb.cmp ℚ (n + 1)).jF v y).1)
  obtain ⟨C, hC⟩ := bd_l l
  obtain ⟨U, hU, hUn⟩ := hnear ℚ (n + 1) M C hn
  obtain ⟨B, hB⟩ := hA.bdd
  let Φb : AdelicBoundedContinuous ℚ (n + 1) := BoundedContinuousFunction.ofNormedAddCommGroup Φ hA.cont B hB
  have hΦb : (⇑Φb : G ℚ (n + 1) → ℂ) = Φ := rfl
  have h := hsp ℚ (n + 1) M P Φb hn hM hStb U hU
    (fun φ hv hp y hy => hUn φ (fun _ => l) ⟨φ.continuous, ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩, hv.1.1, hv.2.1⟩ hv.2.2
      ((hq2 (n + 1) τ e φ).2 hp.1.2) (fun τ' => ⟨(hq2 (n + 1) τ e φ).1 l ((hP0 _).1 hp.1.1) τ', hl, hC⟩) y hy)
    ⟨hA.cu, hA.zi, hA.lev⟩ ⟨⟨(hP0 _).2 hA.inf, hA.rot⟩, (hP1 _).2 hΦ⟩
  exact ⟨_, Φb, hΦb, h, fun ψ hψ => ⟨hψ.2.2.1, hψ.1.2.2, (hP1 _).1 hψ.2.1.2, hψ.2.1.1.2, (hP0 _).1 hψ.2.1.1.1, hψ.2.2.2⟩⟩

end GeneralLinearForms.Proofs₂.HeckeEigenformDecomposition
