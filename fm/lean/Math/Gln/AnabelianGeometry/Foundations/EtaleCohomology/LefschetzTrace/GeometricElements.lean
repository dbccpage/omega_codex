import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLatticeStatement

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section Tw

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}
  {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

theorem geometricPart_fixes_base_of_clauses (h : GeometricFunctionFieldClauses p l X L S rs) (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) (x : L) :
    rs g (algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) x) = algebraMap L _ x := by
  obtain ⟨-, h2, -, -, -, -, h7, -⟩ := h
  apply Subtype.ext
  rw [h7]
  change g.1 (algebraMap L (HE.Cl K) x) = algebraMap L (HE.Cl K) x
  have mem : algebraMap L (HE.Cl K) x ∈ (algebraMap L (HE.Cl K)).fieldRange := ⟨x, rfl⟩
  rw [h2] at mem
  have hle : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      RingHom.eqLocusField (g.1 : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 y hy
    · exact hg.2 y hy
  exact hle mem

def towerElementOfGeometric (h : GeometricFunctionFieldClauses p l X L S rs) (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) :
    towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S :=
  AlgEquiv.ofRingEquiv (f := rs g) (geometricPart_fixes_base_of_clauses h g hg)

theorem towerElementOfGeometric_apply (h : GeometricFunctionFieldClauses p l X L S rs) (g : X.G) (hg : g.1 ∈ HE.barPart (K := K) p X.G) (t) :
    towerElementOfGeometric h g hg t = rs g t := rfl

end Tw

section Mat

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] {m : Type} [Fintype m] [DecidableEq m] {O : Type} [CommRing O]
  (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l))
  (hint : ∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o)

def latticeMatrix (g : G) : Matrix m m O := fun i k => Classical.choose (hint g i k)

theorem latticeMatrix_spec (g : G) : (latticeMatrix j P W hint g).map j = (P⁻¹ * W g * P).val := by
  ext i k; exact (Classical.choose_spec (hint g i k)).symm

variable {j P W hint}

theorem latticeMatrix_eq (hj : Function.Injective j) {g h : G} (e : W g = W h) :
    latticeMatrix j P W hint g = latticeMatrix j P W hint h :=
  Matrix.map_injective hj (by dsimp only; rw [latticeMatrix_spec, latticeMatrix_spec, e])

theorem latticeMatrix_mul (hj : Function.Injective j) (g h : G) :
    latticeMatrix j P W hint (g * h) = latticeMatrix j P W hint g * latticeMatrix j P W hint h := by
  apply Matrix.map_injective hj
  dsimp only
  rw [Matrix.map_mul, latticeMatrix_spec, latticeMatrix_spec, latticeMatrix_spec, map_mul]
  simp only [Units.val_mul]
  have hPP : P.val * (P⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.val (P⁻¹).val ((W h).val * P.val), hPP, Matrix.one_mul]

theorem latticeMatrix_one (hj : Function.Injective j) : latticeMatrix j P W hint 1 = 1 := by
  apply Matrix.map_injective hj
  dsimp only
  rw [latticeMatrix_spec, map_one, mul_one, inv_mul_cancel, Units.val_one, Matrix.map_one (f := j) (map_zero j) (map_one j)]

def contragredientLatticeRep (hj : Function.Injective j) : G →* Module.End O (m → O) where
  toFun g := Matrix.toLin' (latticeMatrix j P W hint g⁻¹).transpose
  map_one' := by rw [inv_one, latticeMatrix_one hj, Matrix.transpose_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by
    rw [mul_inv_rev, latticeMatrix_mul hj, Matrix.transpose_mul, Matrix.toLin'_mul]; rfl

theorem traceFormulaAsLSeries_dual_eq (f : Module.Dual O (m → O)) (x : m → O) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [show x = ∑ k, x k • (Pi.single k 1 : m → O) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; simp [map_smul]

theorem traceFormulaAsLSeries_le_rho (hj : Function.Injective j) (g : G) (f : Module.Dual O (m → O)) :
    LatticeFormVector j P (f ∘ₗ contragredientLatticeRep (hint := hint) hj g⁻¹) = (W g).val.mulVec (LatticeFormVector j P f) := by
  have hv : ∀ i, (f ∘ₗ contragredientLatticeRep (hint := hint) hj g⁻¹) (Pi.single i 1) =
      (latticeMatrix j P W hint g).mulVec (fun i => f (Pi.single i 1)) i := by
    intro i
    simp only [LinearMap.comp_apply, contragredientLatticeRep, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv, Matrix.toLin'_apply]
    rw [traceFormulaAsLSeries_dual_eq f]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  unfold LatticeFormVector
  have : (fun i => j ((f ∘ₗ contragredientLatticeRep (hint := hint) hj g⁻¹) (Pi.single i 1))) =
      ((latticeMatrix j P W hint g).map j).mulVec fun i => j (f (Pi.single i 1)) := by
    ext i; rw [hv]; simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]
  rw [this, latticeMatrix_spec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  simp only [Units.val_mul, ← Matrix.mul_assoc]
  rw [show P.val * (P⁻¹).val = 1 from by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], Matrix.one_mul]

end Mat

end AffineCurveCorrespondences
end G
end PadicSections
