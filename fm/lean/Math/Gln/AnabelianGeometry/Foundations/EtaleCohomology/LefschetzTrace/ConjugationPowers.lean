import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.Continuity

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section Tr

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {m : Type} [Fintype m] [DecidableEq m] {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {O : Type} [CommRing O] {j : O →+* EllAdicAlgClosure l} {P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {hint : ∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o}

theorem trace_contragredientLatticeRep (hj : Function.Injective j) (g : X.G) :
    j (LinearMap.trace O _ (contragredientLatticeRep (hint := hint) hj g⁻¹)) = (W g).val.trace := by
  simp only [contragredientLatticeRep, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
  rw [LinearMap.trace_eq_matrix_trace O (Pi.basisFun O m), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', Matrix.trace_transpose]
  rw [show j (latticeMatrix j P W hint g).trace = ((latticeMatrix j P W hint g).map j).trace by
    simp [Matrix.trace, Matrix.map_apply, map_sum]]
  rw [latticeMatrix_spec, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

theorem rhoX_dual (hj : Function.Injective j) (g : X.G) :
    j (LinearMap.trace O _ (contragredientLatticeRep (hint := hint) hj g⁻¹).dualMap) = (W g).val.trace := by
  rw [show (contragredientLatticeRep (hint := hint) hj g⁻¹).dualMap = Module.Dual.transpose (contragredientLatticeRep (hint := hint) hj g⁻¹) from rfl,
    LinearMap.trace_transpose', trace_contragredientLatticeRep]

theorem latticeTrace_term (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) (hj : Function.Injective j) (γ h0 : X.G)
    (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (e : ∀ t, rs γ t = σ t) :
    j (LinearMap.trace O _ (CurveTraceFormula.dualRep (towerLatticeRep (hint := hint) h hW hj) σ ∘ₗ
      ((latticeActionEquiv (hint := hint) hj h0).symm : (m → O) →ₗ[O] (m → O)).dualMap)) = (W (γ * h0)).val.trace := by
  have e' : ∀ t, rs γ⁻¹ t = σ⁻¹ t := fun t => by
    rw [map_inv]
    change (rs γ).symm t = σ.symm t
    apply (rs γ).injective
    rw [RingEquiv.apply_symm_apply, e, AlgEquiv.apply_symm_apply]
  have : CurveTraceFormula.dualRep (towerLatticeRep (hint := hint) h hW hj) σ ∘ₗ
      ((latticeActionEquiv (hint := hint) hj h0).symm : (m → O) →ₗ[O] (m → O)).dualMap =
      (contragredientLatticeRep (hint := hint) hj (γ * h0)⁻¹).dualMap := by
    apply LinearMap.ext; intro f
    change (f ∘ₗ contragredientLatticeRep (hint := hint) hj h0⁻¹) ∘ₗ towerLatticeRep (hint := hint) h hW hj σ⁻¹ = _
    rw [towerLatticeRep_eq h hW hj _ _ e', LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, ← mul_inv_rev]
    rfl
  rw [this, rhoX_dual]

theorem trace_latticeActionEquiv (hj : Function.Injective j) (h0 : X.G) :
    j (LinearMap.trace O _ ((latticeActionEquiv (hint := hint) hj h0).symm : (m → O) →ₗ[O] (m → O)).dualMap) =
      (W h0).val.trace :=
  rhoX_dual hj h0

end Tr

theorem isCocycleConjugation_pow {K : Type} [Field K] {p l : ℕ} [Fact l.Prime] {X : Cv K} {m : Type} [Fintype m] [DecidableEq m]
    {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)} {g₀ : X.G} {T : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] GeometricCocycles p l X W}
    (hT : IsCocycleConjugation p l X W g₀ T) (n : ℕ) : IsCocycleConjugation p l X W (g₀ ^ n) (T ^ n) := by
  have conj : ∀ (g h : X.G), h.1 ∈ HE.barPart (K := K) p X.G → (g⁻¹ * h * g).1 ∈ HE.barPart (K := K) p X.G := by
    intro g h hh
    refine ⟨(g⁻¹ * h * g).2, fun x hx => ?_⟩
    have hgx : g.1 x ∈ HE.kSet (K := K) p := by
      obtain ⟨N, hN, e⟩ := hx; exact ⟨N, hN, by rw [← map_pow, e]⟩
    change g.1.symm (h.1 (g.1 x)) = x
    rw [hh.2 _ hgx]; exact g.1.symm_apply_apply x
  induction n with
  | zero =>
    intro z h _
    simp only [pow_zero, Module.End.one_apply, map_one, Units.val_one, Matrix.one_mulVec, inv_one, one_mul, mul_one]
  | succ n ih =>
    intro z h hh
    rw [pow_succ' T, Module.End.mul_apply, hT _ h hh, ih _ _ (conj g₀ h hh)]
    rw [pow_succ' g₀, show (g₀ ^ n)⁻¹ * (g₀⁻¹ * h * g₀) * g₀ ^ n = (g₀ * g₀ ^ n)⁻¹ * h * (g₀ * g₀ ^ n) by group,
      map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]

end AffineCurveCorrespondences
end G
end PadicSections
