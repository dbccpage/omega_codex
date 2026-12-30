import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.NormBound

set_option linter.unusedSectionVars false

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace LatticeRepSmall

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums Classical

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K} {L : Type} [Field L]
  [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
  {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} {m : Type} [Fintype m] [DecidableEq m]
  {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem rho_small
    (hT1 : ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) →
      IsOpen {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S | ∃ g : X.G, g.1 ∈ U ∧ g.1 ∈ HE.barPart p X.G ∧ ∀ t, rs g t = σ t})
    {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} (hW : ∀ i k, Continuous fun g => (W g).val i k)
    (j : O →+* EllAdicAlgClosure l) (hj : ∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c)
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O))
    (hcomp : ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G → (∀ t, rs g t = σ t) →
      ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f)) (c : ℕ) :
    ∃ U : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), IsOpen (U : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)) ∧
      ∀ u ∈ U, ∀ v, CurveTraceFormula.dualRep ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Module.Dual O (m → O))) := by
  set δ : ℝ := ‖(l : EllAdicAlgClosure l)‖ ^ c / (Fintype.card m + 1) with hδdef
  have hδ : 0 < δ := div_pos (pow_pos LatticeNormIdeal.norm_prime_pos₉ c) (by positivity)
  let A : X.G → Matrix m m (EllAdicAlgClosure l) := fun g => (P⁻¹).val * (W g).val * P.val - 1
  have hA : ∀ i k, Continuous fun g => A g i k := by
    have hWm : Continuous fun g => (W g).val := continuous_pi fun i => continuous_pi fun k => hW i k
    have hAc : Continuous A := ((continuous_const.matrix_mul hWm).matrix_mul continuous_const).sub continuous_const
    intro i k
    exact (continuous_apply k).comp ((continuous_apply i).comp hAc)
  set N : Set X.G := ⋂ i, ⋂ k, {g | ‖A g i k‖ < δ} with hNdef
  have hNo : IsOpen N := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_lt ((hA i k).norm) continuous_const
  have h1N : (1 : X.G) ∈ N := by
    have hA1 : A 1 = 0 := by simp [A]
    simp only [hNdef, Set.mem_iInter, Set.mem_setOf_eq]
    intro i k
    rw [hA1]
    simpa using hδ
  obtain ⟨O', hO', hOu⟩ := isOpen_induced_iff.mp hNo
  have h1O : (1 : HE.GK K) ∈ O' := by
    have : (1 : X.G) ∈ Subtype.val ⁻¹' O' := by rw [hOu]; exact h1N
    exact this
  obtain ⟨E, _, hEsub⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).mp (hO'.mem_nhds h1O)
  let U : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) :=
    { carrier := {σ | ∃ g : X.G, g.1 ∈ E.fixingSubgroup ∧ g.1 ∈ HE.barPart p X.G ∧ ∀ t, rs g t = σ t}
      mul_mem' := by
        rintro a b ⟨g1, h1E, h1b, e1⟩ ⟨g2, h2E, h2b, e2⟩
        refine ⟨g1 * g2, E.fixingSubgroup.mul_mem h1E h2E, CocycleOnGenerators.bar_mul h1b h2b, fun t => ?_⟩
        rw [map_mul]
        show rs g1 (rs g2 t) = a (b t)
        rw [e2, e1]
      one_mem' := ⟨1, E.fixingSubgroup.one_mem, CocycleOnGenerators.bar_one, fun t => by simp⟩
      inv_mem' := by
        rintro a ⟨g, hE, hb, e⟩
        refine ⟨g⁻¹, E.fixingSubgroup.inv_mem hE, CocycleOnGenerators.bar_inv hb, fun t => ?_⟩
        have h1 : rs g (a⁻¹ t) = t := by
          rw [e]; show a (a.symm t) = t; exact a.apply_symm_apply t
        rw [map_inv]
        show (rs g).symm t = a.symm t
        conv_lhs => rw [← h1]
        exact (rs g).symm_apply_apply _ }
  refine ⟨U, hT1 _ (IntermediateField.fixingSubgroup_isOpen E), ?_⟩
  rintro u ⟨g, hgE, hgb, hgu⟩ v
  have hgN : g ∈ N := by
    have : g ∈ Subtype.val ⁻¹' O' := hEsub hgE
    rwa [hOu] at this
  rw [LatticeNormIdeal.mem_J_iff]
  intro i
  rw [hj]
  set w : m → EllAdicAlgClosure l := fun i => j (v (Pi.single i 1)) with hwdef
  set w' : m → EllAdicAlgClosure l := fun i => j (CurveTraceFormula.dualRep ρ u v (Pi.single i 1)) with hw'def
  have hc : P.val.mulVec w' = (W g).val.mulVec (P.val.mulVec w) := hcomp g u hgb hgu v
  have hw' : w' = ((P⁻¹).val * (W g).val * P.val).mulVec w := by
    have e2 := congrArg (fun x => (P⁻¹).val.mulVec x) hc
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at e2
    rw [e2, Matrix.mul_assoc]
  have hval : j ((CurveTraceFormula.dualRep ρ u v - v) (Pi.single i 1)) = (A g).mulVec w i := by
    rw [LinearMap.sub_apply, map_sub]
    change w' i - w i = _
    rw [hw']
    simp [A, Matrix.sub_mulVec]
  rw [hval]
  have hcard : (Fintype.card m : ℝ) * δ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c := by
    rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg (norm_nonneg (l : EllAdicAlgClosure l)) c]
  calc ‖(A g).mulVec w i‖ ≤ ∑ k, ‖A g i k‖ * 1 := by
        simp only [Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (LatticeNormIdeal.norm_map_le_one_of_mem_span_iff j hj _) (norm_nonneg _)))
    _ ≤ ∑ _k : m, δ := Finset.sum_le_sum fun k _ => by
        rw [mul_one]
        exact le_of_lt (Set.mem_iInter.mp (Set.mem_iInter.mp hgN i) k)
    _ = (Fintype.card m : ℝ) * δ := by simp
    _ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c := hcard

end LatticeRepSmall
end AffineCurveCorrespondences
end G
end PadicSections
