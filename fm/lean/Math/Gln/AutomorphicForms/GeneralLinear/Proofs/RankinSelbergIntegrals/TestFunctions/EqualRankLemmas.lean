import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EqualRankTestFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section one
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem in_mono [AdeleTopologyProperties k] {η : (Ad k)ˣ →* ℂ} {S S' : Set (Pl k)} {a : Sys k} {φ : G k n → ℂ} (h : S ⊆ S') (hφ : In η S a φ) : In η S' a φ :=
  ⟨hφ.1, hφ.2.1, fun v hv => hφ.2.2 v (fun hs => hv (h hs))⟩
theorem cuspidal_zero [AdeleTopologyProperties k] : IsCuspidalFunction₂ ((0 : AdelicBoundedContinuous k n) : G k n → ℂ) :=
  ⟨fun _ _ _ => rfl, fun i _ _ g => by simp [avg]⟩
theorem int_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [CompleteSpace V]
    (S : Submodule ℂ V) (hS : IsClosed (S : Set V)) {f : Y → V} (h : ∀ y, f y ∈ S) : ∫ y, f y ∂μ ∈ S := by
  have := hS.completeSpace_coe
  exact (show ∫ y, f y ∂μ = _ from S.subtypeₗᵢ.integral_comp_comm (μ := μ) fun y => ⟨f y, h y⟩) ▸ Subtype.prop _
theorem co_zero [AdeleTopologyProperties k] {c : k} (C1 : CoefficientOperatorProperties k n c) (p : ℕ) : co c p ((0 : AdelicBoundedContinuous k n) : G k n → ℂ) = 0 := by
  obtain ⟨L, -, hL⟩ := C1.clm p
  rw [← hL, map_zero]; rfl
theorem nat_le_one (B : AdeleComponentProperties k) (v : Pl k) (r : ℕ) : ‖(r : v.adicCompletion k)‖ ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    exact ((B.nrm v _).2.2 1).2.trans (max_le ih (by simp))
theorem cut_clopen (B : AdeleComponentProperties k) [AdeleTopologyProperties k] (M : (Ad k)ˣ) : IsClopen {x : Fin n → Ad k | cut M x} := by
  have : {x : Fin n → Ad k | cut M x} = ⋂ i, (fun x : Fin n → Ad k => (M⁻¹).val * (x i - lastRow₄ 1 i)) ⁻¹' {y | IsIntegralAdele₂ y} := by
    ext x; simp [cut]
  rw [this]
  exact isClopen_iInter_of_finite fun i => B.opn.preimage (continuous_const.mul ((continuous_apply i).sub continuous_const))
end one

section two
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {n : ℕ}
theorem tau_n (Mt : MatApi (Ad k') n) (t' : Fin n → (Ad k')ˣ) : tau n t' = 1 := by
  have e : (fun i : Fin n => if i.val < n then (1 : (Ad k')ˣ) else t' i) = 1 := funext fun i => by simp [i.2]
  have h1 := Mt.dg.1 1 1
  simp only [mul_one] at h1
  unfold tau
  rw [e]
  exact (mul_eq_left.1 h1.symm)
end two

end GeneralLinearForms.Proofs₂.EqualRankTestFamily
