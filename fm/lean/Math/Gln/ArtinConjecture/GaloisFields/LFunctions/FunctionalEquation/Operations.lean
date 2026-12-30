import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.TensorDual
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.Pair
open ArtinGalois.Aut (orient)
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem dual_real_eq_map (P : RealParameter₄) : dualReal P = P.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2) := rfl

theorem dual_complex_eq_map (P : ComplexParameter₅) : dualComplex P = P.map fun c => (-c.1, -c.2) := rfl

theorem D_dual' (k : ℕ) (t : ℝ) : (SymmetricPowerDeduction.RI.D k t).map SymmetricPowerDeduction.RI.dual = SymmetricPowerDeduction.RI.D k (-t) := by
  unfold SymmetricPowerDeduction.RI.D; split_ifs <;> simp [SymmetricPowerDeduction.RI.dual]

theorem dual_complex_sum {α : Type} [Fintype α] (f : α → ComplexParameter₅) : dualComplex (∑ i, f i) = ∑ i, dualComplex (f i) :=
  map_sum (Multiset.mapAddMonoidHom fun c : ℤ × ℂ => (-c.1, -c.2)) f Finset.univ

theorem weilInductionComplexReal_dual (P : ComplexParameter₅) : dualReal (AutomorphicRepresentationsGL.weilInductionComplexReal P) = AutomorphicRepresentationsGL.weilInductionComplexReal (dualComplex P) := by
  rw [dual_real_eq_map, dual_complex_eq_map, AutomorphicRepresentationsGL.weilInductionComplexReal, AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.map_map]
  simp only [Int.natAbs_neg, Complex.neg_im, Complex.neg_re, ← D_dual', Multiset.map_map]
  rfl

theorem dual_restrict_real_complex (P : RealParameter₄) : dualComplex (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) = AutomorphicRepresentationsGL.restrictRealParameterToComplex (dualReal P) := by
  rw [dual_real_eq_map, dual_complex_eq_map, AutomorphicRepresentationsGL.restrictRealParameterToComplex, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨a | a, u⟩ := a
  · simp [SymmetricPowerDeduction.RI.dual, add_comm]
  · simp [SymmetricPowerDeduction.RI.dual, add_comm]
    exact Multiset.cons_swap _ _ _

theorem orient_dual (v : InfinitePlace F) (w : InfinitePlace K) (P : ComplexParameter₅) :
    dualComplex (orient v w P) = orient v w (dualComplex P) := by
  unfold orient
  split_ifs
  · rfl
  · simp only [dual_complex_eq_map, Multiset.map_map]
    rfl

theorem dualR_real_tensor_parameter (P Q : RealParameter₄) : dualReal (tensorReal P Q) = tensorReal (dualReal P) (dualReal Q) := by
  simp only [dual_real_eq_map, tensorReal, SymmetricPowerDeduction.Loc.tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ => ?_
  show Multiset.map _ (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1) = Multiset.map _ (SymmetricPowerDeduction.RI.realWeilTensorDecomposition (SymmetricPowerDeduction.RI.dual a.1) (SymmetricPowerDeduction.RI.dual b.1))
  have e : (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map SymmetricPowerDeduction.RI.dual = SymmetricPowerDeduction.RI.realWeilTensorDecomposition (SymmetricPowerDeduction.RI.dual a.1) (SymmetricPowerDeduction.RI.dual b.1) := by
    rcases a.1 with c | c <;> rcases b.1 with d | d <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_add, D_dual'] <;>
      simp [SymmetricPowerDeduction.RI.dual, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, add_comm]
  rw [← e, Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp [add_comm]

theorem dualC_complex_tensor_parameter (P Q : ComplexParameter₅) : dualComplex (tensorComplex P Q) = tensorComplex (dualComplex P) (dualComplex Q) := by
  simp only [dual_complex_eq_map, tensorComplex, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  simp [add_comm]

theorem res_fam {φ φ' : Fam F} {ψ ψ' : Fam K} (hd : Dual φ φ') (hd' : Dual ψ ψ') (h : Res φ ψ) : Res φ' ψ' := by
  obtain ⟨n, φf, φr, φc, _, _, _⟩ := φ
  obtain ⟨n', φf', φr', φc', _, _, _⟩ := φ'
  obtain ⟨m, ψf, ψr, ψc, _, _, _⟩ := ψ
  obtain ⟨m', ψf', ψr', ψc', _, _, _⟩ := ψ'
  obtain ⟨e1, d1, r1, c1⟩ := hd
  obtain ⟨e2, d2, r2, c2⟩ := hd'
  obtain ⟨e3, d3, r3, c3, c3'⟩ := h
  dsimp only at *
  obtain rfl : n = n' := e1
  obtain rfl : m = m' := e2
  obtain rfl : n = m := e3
  refine ⟨rfl, fun w e he => res_dual (d3 w e he) (d1 _) (d2 w), fun w hw hv => ?_, fun w hw hv => ?_, fun w hw hv => ?_⟩
  · dsimp only; rw [r2, r1, r3]
  · dsimp only; rw [c2, r1, c3 w hw hv, dual_restrict_real_complex]
  · dsimp only; rw [c2, c1, c3' w hw hv, orient_dual]

theorem ind_fam {φ φ' : Fam F} {ψ ψ' : Fam K} (hd : Dual φ φ') (hd' : Dual ψ ψ') (h : Ind ψ φ) : Ind ψ' φ' := by
  obtain ⟨n, φf, φr, φc, _, _, _⟩ := φ
  obtain ⟨n', φf', φr', φc', _, _, _⟩ := φ'
  obtain ⟨m, ψf, ψr, ψc, _, _, _⟩ := ψ
  obtain ⟨m', ψf', ψr', ψc', _, _, _⟩ := ψ'
  obtain ⟨e1, d1, r1, c1⟩ := hd
  obtain ⟨e2, d2, r2, c2⟩ := hd'
  obtain ⟨d3, r3, c3⟩ := h
  dsimp only at *
  obtain rfl : n = n' := e1
  obtain rfl : m = m' := e2
  refine ⟨fun v ι _ w e he => ind_dual (d3 v ι w e he) (fun i => d2 _) (d1 v), fun v hv => ?_, fun v hv => ?_⟩
  · dsimp only
    rw [r1, r3 v hv, dual_real_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [r2]
    · rw [c2, weilInductionComplexReal_dual]
  · dsimp only
    rw [c1, c3 v hv, dual_complex_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [c2, orient_dual]
    · rfl

theorem tensor_family_dual {φ ψ η φ' ψ' η' : Fam F} (hd : Dual φ φ') (hd' : Dual ψ ψ') (hd'' : Dual η η') (h : IsTensorFamily₃ φ ψ η) :
    IsTensorFamily₃ φ' ψ' η' := by
  obtain ⟨n, φf, φr, φc, _, _, _⟩ := φ
  obtain ⟨n', φf', φr', φc', _, _, _⟩ := φ'
  obtain ⟨m, ψf, ψr, ψc, _, _, _⟩ := ψ
  obtain ⟨m', ψf', ψr', ψc', _, _, _⟩ := ψ'
  obtain ⟨l, ηf, ηr, ηc, _, _, _⟩ := η
  obtain ⟨l', ηf', ηr', ηc', _, _, _⟩ := η'
  obtain ⟨e1, d1, r1, c1⟩ := hd
  obtain ⟨e2, d2, r2, c2⟩ := hd'
  obtain ⟨e3, d3, r3, c3⟩ := hd''
  obtain ⟨d4, r4, c4⟩ := h
  dsimp only at *
  obtain rfl : n = n' := e1
  obtain rfl : m = m' := e2
  obtain rfl : l = l' := e3
  refine ⟨fun v => isTensor_dual (d4 v) (d1 v) (d2 v) (d3 v), fun w hw => ?_, fun w hw => ?_⟩
  · dsimp only; rw [r3, r4, r1, r2, dualR_real_tensor_parameter]
  · dsimp only; rw [c3, c4, c1, c2, dualC_complex_tensor_parameter]

end ArtinGaloisProofs.FunctionalEquationOperations

theorem ArtinGalois.LocalConstantReductions.nOpsFE_holds : ArtinGalois.LocalConstantReductions.NOpsFE := by
  unfold ArtinGalois.LocalConstantReductions.NOpsFE
  intro hP _ hO a ε r hL F K _ _ _ _ _
  have hE : IsEps a ε := hL.2.1
  have hdual : ∀ φ : Fam F, ∃ η, Dual φ η := fun φ => ((hO a ε r hL F F).1 φ φ).2.1
  refine ⟨fun k l φ θ θ' hs _ hθ hθ' => ArtinGaloisProofs.FunctionalEquationOperations.functional_equation_virtual_sum hE hdual hs (fun i => (hθ i).2) (fun j => (hθ' j).2),
    fun φ ψ η => ⟨fun h h1 => ArtinGaloisProofs.FunctionalEquationOperations.nice_iso hP hL hE hdual h h1,
      fun h _ _ h1 h2 => ArtinGaloisProofs.FunctionalEquationOperations.nice_add hP hL hE hdual h h1 h2, fun η' h => ArtinGaloisProofs.FunctionalEquationOperations.add_unique h⟩,
    fun φ φ' ψ ψ' hd hd' => ⟨ArtinGaloisProofs.FunctionalEquationOperations.ind_fam hd hd', ArtinGaloisProofs.FunctionalEquationOperations.res_fam hd hd'⟩,
    fun φ ψ η φ' ψ' η' hd hd' hd'' h => ArtinGaloisProofs.FunctionalEquationOperations.tensor_family_dual hd hd' hd'' h⟩
end
