import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

def affineProductPow (mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c) (a : affineFunctionSpace p c) : ℕ → affineFunctionSpace p c
  | 0 => (1, 0)
  | n + 1 => mul a (affineProductPow mul a n)

def supportedOnEdgeOrbit (i : Fin k) (a : affineFunctionSpace p c) : Prop := ∀ e : procyclicCosetSpace c, e.1 ≠ i → a.2 e = 0

def edgeValueAt (i : Fin k) (h : F) (a : affineFunctionSpace p c) : ZMod p := a.2 (h • baseEdge c i)

theorem smul_edge_fst (h : F) (e : procyclicCosetSpace c) : (h • e).1 = e.1 := by
  obtain ⟨j, x⟩ := e; rfl

theorem exists_smul_baseEdge_eq (e : procyclicCosetSpace c) : ∃ h : F, h • baseEdge c e.1 = e := by
  obtain ⟨j, x⟩ := e
  induction x using QuotientGroup.induction_on with
  | H y =>
    refine ⟨y, ?_⟩
    simp only [baseEdge, Sigma.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

variable {c}

theorem edgeMeasureSmul_one (m : measureModP p (procyclicCosetSpace c)) : measureSmul p (1 : F) m = m := by
  ext f
  simp only [measureSmul, LinearMap.coe_comp, Function.comp_apply]
  congr 1
  ext x
  show f ((1 : F) • x) = f x
  rw [one_smul]

theorem edgeCrossed_map_one {d : F → measureModP p (procyclicCosetSpace c)} (hd : isCrossedMeasureMap p d) : d 1 = 0 := by
  have h := hd.1 1 1
  rw [mul_one, edgeMeasureSmul_one] at h
  calc d 1 = (d 1 + d 1) - d 1 := by abel
    _ = d 1 - d 1 := by rw [← h]
    _ = 0 := sub_self _

theorem evalAtTranslatedShiftedBase_eq_evalAtShiftedBase (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c)) (a : affineFunctionSpace p c)
    (h : F) (i : Fin k) :
    evalAtTranslatedShiftedBase p c d μ a h i = evalAtShiftedBase p c μ (affineFunctionAction p c d h⁻¹ a) i := by
  simp only [evalAtTranslatedShiftedBase, evalAtShiftedBase, affineEval, affineFunctionAction, measureSmul, inv_inv, one_mul, LinearMap.add_apply,
    LinearMap.coe_comp, Function.comp_apply]
  rw [add_assoc]
  rfl

theorem actA_inv_snd_baseEdge_eq_edgeValue (d : F → measureModP p (procyclicCosetSpace c)) (a : affineFunctionSpace p c) (h : F) (i : Fin k) :
    (affineFunctionAction p c d h⁻¹ a).2 (baseEdge c i) = edgeValueAt p c i h a := by
  simp only [affineFunctionAction, edgeValueAt, inv_inv]
  rfl

section spl
variable {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν : Fin k → ZMod p} {κ : Fin k → ZMod p}

theorem evalAtTranslatedShiftedBase_mul (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (i : Fin k) (h : F)
    (a b : affineFunctionSpace p c) :
    evalAtTranslatedShiftedBase p c d μ (mul a b) h i = evalAtTranslatedShiftedBase p c d μ a h i * evalAtTranslatedShiftedBase p c d μ b h i +
      κ i * edgeValueAt p c i h a * edgeValueAt p c i h b := by
  rw [evalAtTranslatedShiftedBase_eq_evalAtShiftedBase, evalAtTranslatedShiftedBase_eq_evalAtShiftedBase, evalAtTranslatedShiftedBase_eq_evalAtShiftedBase, hs.2.2.2.2.1, ← actA_inv_snd_baseEdge_eq_edgeValue p d a h i,
    ← actA_inv_snd_baseEdge_eq_edgeValue p d b h i]
  have := hq i (affineFunctionAction p c d h⁻¹ a) (affineFunctionAction p c d h⁻¹ b)
  linear_combination this

theorem edgeValue_mul (hs : isEquivariantProduct p c d μ mul ν) (i : Fin k) (h : F) (a b : affineFunctionSpace p c) :
    edgeValueAt p c i h (mul a b) = evalAtTranslatedShiftedBase p c d μ a h i * edgeValueAt p c i h b +
      edgeValueAt p c i h a * evalAtTranslatedShiftedBase p c d μ b h i +
      (1 + ν i) * edgeValueAt p c i h a * edgeValueAt p c i h b :=
  hs.2.2.2.2.2 a b i h

theorem evalAtTranslatedShiftedBase_one (i : Fin k) (h : F) : evalAtTranslatedShiftedBase p c d μ ((1, 0) : affineFunctionSpace p c) h i = 1 := by
  simp [evalAtTranslatedShiftedBase, affineEval]

theorem edgeValue_one (i : Fin k) (h : F) : edgeValueAt p c i h ((1, 0) : affineFunctionSpace p c) = 0 := by
  simp [edgeValueAt]

theorem evalAtTranslatedShiftedBase_of_snd_eq_zero (i : Fin k) (h : F) (a : affineFunctionSpace p c) (ha : a.2 = 0) :
    evalAtTranslatedShiftedBase p c d μ a h i = a.1 := by
  simp [evalAtTranslatedShiftedBase, affineEval, ha]

theorem edgeTypeSupport_mul (hs : isEquivariantProduct p c d μ mul ν) (i : Fin k) {a b : affineFunctionSpace p c}
    (ha : supportedOnEdgeOrbit p c i a) (hb : supportedOnEdgeOrbit p c i b) : supportedOnEdgeOrbit p c i (mul a b) := by
  intro e he
  obtain ⟨h, hh⟩ := exists_smul_baseEdge_eq c e
  generalize e.1 = j at hh he
  subst hh
  have hj : (h • baseEdge c j).1 ≠ i := by rwa [smul_edge_fst]
  rw [hs.2.2.2.2.2 a b j h, ha _ hj, hb _ hj]
  ring

theorem edgeTypeSupport_pow (hs : isEquivariantProduct p c d μ mul ν) (i : Fin k) {a : affineFunctionSpace p c}
    (ha : supportedOnEdgeOrbit p c i a) (n : ℕ) : supportedOnEdgeOrbit p c i (affineProductPow p c mul a n) := by
  induction n with
  | zero => intro e _; rfl
  | succ n ih => exact edgeTypeSupport_mul p hs i ha ih

theorem snd_eq_zero_of_edgeValue_eq_zero (i : Fin k) {a : affineFunctionSpace p c} (ha : supportedOnEdgeOrbit p c i a)
    (hR : ∀ h : F, edgeValueAt p c i h a = 0) : a.2 = 0 := by
  ext e
  by_cases he : e.1 = i
  · obtain ⟨h, hh⟩ := exists_smul_baseEdge_eq c e
    have := hR h
    rw [edgeValueAt, ← he, hh] at this
    simpa using this
  · simpa using ha e he

end spl
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
