import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.GeometricElements

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section Rho

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}
  {m : Type} [Fintype m] [DecidableEq m] {W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {O : Type} [CommRing O] {j : O →+* EllAdicAlgClosure l} {P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)}
  {hint : ∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o}

theorem towerLatticeRep_W_eq (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) {g g' : X.G} (e : ∀ t, rs g t = rs g' t) :
    W g = W g' := by
  have h8 := h.2.2.2.2.2.2.2.1
  have h1 : rs (g⁻¹ * g') = 1 := by
    apply RingEquiv.ext; intro t
    rw [map_mul, map_inv]
    change (rs g).symm (rs g' t) = t
    rw [← e t]; exact (rs g).symm_apply_apply t
  have := hW.2.2 _ ((h8 _).1 h1)
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this

theorem towerLatticeRep_X_eq (hj : Function.Injective j) {g g' : X.G} (e : W g = W g') :
    contragredientLatticeRep (hint := hint) hj g = contragredientLatticeRep (hint := hint) hj g' := by
  simp only [contragredientLatticeRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [latticeMatrix_eq hj (show W g⁻¹ = W g'⁻¹ by rw [map_inv, map_inv, e])]

def towerGroupLift (h : GeometricFunctionFieldClauses p l X L S rs) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) : X.G :=
  Classical.choose (h.2.2.2.2.2.2.2.2.1 σ)

theorem towerGroupLift_spec (h : GeometricFunctionFieldClauses p l X L S rs) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (t) :
    rs (towerGroupLift h σ) t = σ t :=
  Classical.choose_spec (h.2.2.2.2.2.2.2.2.1 σ) t

def towerLatticeRep (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) (hj : Function.Injective j) :
    Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O) where
  toFun σ := contragredientLatticeRep (hint := hint) hj (towerGroupLift h σ)
  map_one' := by
    rw [towerLatticeRep_X_eq hj (towerLatticeRep_W_eq h hW (g' := 1) fun t => by rw [towerGroupLift_spec, map_one]; rfl), map_one]
  map_mul' σ τ := by
    rw [← map_mul]
    exact towerLatticeRep_X_eq hj (towerLatticeRep_W_eq h hW fun t => by
      rw [towerGroupLift_spec, map_mul]
      change σ (τ t) = rs (towerGroupLift h σ) (rs (towerGroupLift h τ) t)
      rw [towerGroupLift_spec, towerGroupLift_spec])

theorem towerLatticeRep_eq (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) (hj : Function.Injective j) (g : X.G)
    (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (e : ∀ t, rs g t = σ t) :
    towerLatticeRep (hint := hint) h hW hj σ = contragredientLatticeRep (hint := hint) hj g :=
  towerLatticeRep_X_eq hj (towerLatticeRep_W_eq h hW fun t => by rw [towerGroupLift_spec, e])

theorem towerLatticeRep_le (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) (hj : Function.Injective j) (g : X.G)
    (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (e : ∀ t, rs g t = σ t) (f : Module.Dual O (m → O)) :
    LatticeFormVector j P (CurveTraceFormula.dualRep (towerLatticeRep (hint := hint) h hW hj) σ f) = (W g).val.mulVec (LatticeFormVector j P f) := by
  have e' : ∀ t, rs g⁻¹ t = σ⁻¹ t := fun t => by
    rw [map_inv]
    change (rs g).symm t = σ.symm t
    apply (rs g).injective
    rw [RingEquiv.apply_symm_apply, e, AlgEquiv.apply_symm_apply]
  change LatticeFormVector j P (f ∘ₗ towerLatticeRep (hint := hint) h hW hj σ⁻¹) = _
  rw [towerLatticeRep_eq h hW hj _ _ e']
  exact traceFormulaAsLSeries_le_rho hj g f

def latticeActionEquiv (hj : Function.Injective j) (g : X.G) : (m → O) ≃ₗ[O] (m → O) :=
  LinearEquiv.ofLinear (contragredientLatticeRep (hint := hint) hj g) (contragredientLatticeRep (hint := hint) hj g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

theorem latticeActionEquiv_le (hj : Function.Injective j) (g : X.G) (f : Module.Dual O (m → O)) :
    LatticeFormVector j P (((latticeActionEquiv (hint := hint) hj g).symm : (m → O) →ₗ[O] (m → O)).dualMap f) =
      (W g).val.mulVec (LatticeFormVector j P f) :=
  traceFormulaAsLSeries_le_rho hj g f

theorem towerRepresentation_compat (h : GeometricFunctionFieldClauses p l X L S rs) (hW : Rp p l X W) (hj : Function.Injective j) (h0 : X.G)
    (σ σ' : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (hc : twIsConj (rs h0) σ σ') (v : m → O) :
    latticeActionEquiv (hint := hint) hj h0 (towerLatticeRep (hint := hint) h hW hj σ v) =
      towerLatticeRep (hint := hint) h hW hj σ' (latticeActionEquiv (hint := hint) hj h0 v) := by
  set γ := towerGroupLift h σ
  have e' : ∀ t, rs (h0 * γ * h0⁻¹) t = σ' t := fun t => by
    rw [hc t, map_mul, map_mul, map_inv]
    change rs h0 (rs γ ((rs h0).symm t)) = _
    rw [towerGroupLift_spec]
  rw [towerLatticeRep_eq h hW hj _ _ e']
  change ((contragredientLatticeRep (hint := hint) hj h0 * towerLatticeRep (hint := hint) h hW hj σ : Module.End O (m → O))) v =
    ((contragredientLatticeRep (hint := hint) hj (h0 * γ * h0⁻¹) * contragredientLatticeRep (hint := hint) hj h0 : Module.End O (m → O))) v
  rw [show towerLatticeRep (hint := hint) h hW hj σ = contragredientLatticeRep (hint := hint) hj γ from rfl]
  rw [← map_mul, ← map_mul, inv_mul_cancel_right]

end Rho

end AffineCurveCorrespondences
end G
end PadicSections
