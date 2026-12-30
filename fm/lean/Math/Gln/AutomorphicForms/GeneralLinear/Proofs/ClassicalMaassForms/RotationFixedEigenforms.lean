import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RotationFixedEigenforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem scalar_mul_comm₂ {R : Type} [CommRing R] {n : ℕ} (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]

def RotationFixedSubmodule {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) : Submodule ℂ (H → ℂ) where
  carrier := {φ | IsSpecialOrthogonalInvariant j φ}
  add_mem' := by
    intro a b ha hb o h1 h2 g
    simp only [Pi.add_apply, ha o h1 h2 g, hb o h1 h2 g]
  zero_mem' := by
    intro o _ _ g
    rfl
  smul_mem' := by
    intro c a ha o h1 h2 g
    simp only [Pi.smul_apply, ha o h1 h2 g]

theorem rot_tr {n : ℕ} {H : Type} [Group H] {j : GL (Fin n) ℝ →* H} {φ : H → ℂ} (h : IsSpecialOrthogonalInvariant j φ) (y : H)
    (hy : ∀ x, Commute y (j x)) : IsSpecialOrthogonalInvariant j fun g => φ (g * y) := by
  intro o h1 h2 g
  show φ (g * j o * y) = φ (g * y)
  rw [mul_assoc, ← (hy o).eq, ← mul_assoc]
  exact h o h1 h2 _

theorem bd_l (l : Multiset ℂ) : ∃ C : ℝ, ∀ z ∈ l, ‖z‖ ≤ C :=
  ⟨(l.map norm).sum, fun z hz => Multiset.single_le_sum (fun x hx => by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _) _ (Multiset.mem_map_of_mem _ hz)⟩

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.St_near → ClassicalMaassForms.InfinitesimalCharacterSubspace → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_q2 → ClassicalMaassForms.StableSpaceHasEigenform → ClassicalMaassForms.SphericalCuspFormOfAdelicMaass := by
  intro hb hnear hinf hq0 hq2 heg0 _ n τ e M l Φ hn hM hl hA hΦ
  obtain ⟨P0, hP0, hP0t⟩ := hinf n (G ℚ n) (infinitePlaceEmbedding _ e) l hA.inf.1
  set P : Submodule ℂ (G ℚ n → ℂ) := P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) with hP
  have tr : ∀ Ψ ∈ P, ∀ y : G ℚ n, (∀ x, Commute y (infinitePlaceEmbedding _ e x)) → (fun g => Ψ (g * y)) ∈ P := fun Ψ hΨ y hy =>
    ⟨(hP0t Ψ hΨ.1 y).2 hy, rot_tr hΨ.2 y hy⟩
  have hStb : IsStableUnderCentreAndUnramified M P := by
    intro Ψ hΨ
    refine ⟨fun z => tr Ψ hΨ _ fun x => scalar_mul_comm₂ z _, fun v y _ => tr Ψ hΨ _ fun x => ?_⟩
    exact (hq0 n τ e).2.2.2.2.1 _ x (((hq0 n τ e).2.2.2.1 _).2 ((hb.cmp ℚ n).jF v y).1)
  obtain ⟨C, hC⟩ := bd_l l
  obtain ⟨U, hU, hUn⟩ := hnear ℚ n M C hn
  obtain ⟨B, hB⟩ := hA.bdd
  let Φb : AdelicBoundedContinuous ℚ n := BoundedContinuousFunction.ofNormedAddCommGroup Φ hA.cont B hB
  have hΦb : (⇑Φb : G ℚ n → ℂ) = Φ := rfl
  obtain ⟨φ, h1, h2, -, -, h5⟩ := heg0 ℚ n M P Φb hn hM hStb U hU
    (fun φ hv hp y hy => hUn φ (fun _ => l) ⟨φ.continuous, ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩, hv.1.1, hv.2.1⟩ hv.2.2
      ((hq2 n τ e φ).2 hp.2) (fun τ' => ⟨(hq2 n τ e φ).1 l ((hP0 _).1 hp.1) τ', hl, hC⟩) y hy)
    ⟨hA.cu, hA.zi, hA.lev⟩ ⟨(hP0 _).2 hA.inf, hA.rot⟩ (fun h0 => hΦ (by rw [← hΦb, h0]; rfl))
  exact ⟨φ, h2, h5, h1.2, (hP0 _).1 h1.1⟩

end GeneralLinearForms.Proofs₂.RotationFixedEigenforms
