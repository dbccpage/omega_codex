import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.IntegralCochainIdentification IntegralDuality.GroupRingExtSplitting
variable {Γ : Type} [Group Γ]

def rowVectorRegularRep (m : ℕ) : Representation ℤ Γ (Fin m → MonoidAlgebra ℤ Γ) where
  toFun g := DistribMulAction.toLinearMap ℤ _ (MonoidAlgebra.single g (1 : ℤ))
  map_one' := by
    apply LinearMap.ext; intro x
    change MonoidAlgebra.single (1 : Γ) (1 : ℤ) • x = x
    rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' a b := by
    apply LinearMap.ext; intro x
    change MonoidAlgebra.single (a * b) (1 : ℤ) • x = MonoidAlgebra.single a (1 : ℤ) • MonoidAlgebra.single b (1 : ℤ) • x
    rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one]

theorem d_mul_d (Fr : FiniteFreeGroupRingResolution Γ PUnit) (k : ℕ) : Fr.d (k + 1) * Fr.d k = 0 := by
  refine Matrix.ext fun i l => ?_
  have h := (Fr.ex k (Pi.single i 1 ᵥ* Fr.d (k + 1))).2 ⟨_, rfl⟩
  have h2 := congrFun h l
  rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at h2
  simpa using h2

def Bd (Fr : FiniteFreeGroupRingResolution Γ PUnit) (k : ℕ) : Submodule ℤ (Fin (Fr.m k) → MonoidAlgebra ℤ Γ) where
  carrier := {x | ∃ z, x = z ᵥ* Fr.d k}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (Matrix.add_vecMul _ _ _).symm⟩
  zero_mem' := ⟨0, (Matrix.zero_vecMul _).symm⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, (Matrix.smul_vecMul _ _ _).symm⟩

theorem Bd_inv (Fr : FiniteFreeGroupRingResolution Γ PUnit) (k : ℕ) (g : Γ) : Bd Fr k ≤ (Bd Fr k).comap (rowVectorRegularRep (Fr.m k) g) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨MonoidAlgebra.single g (1 : ℤ) • a, by
    change MonoidAlgebra.single g (1 : ℤ) • (a ᵥ* Fr.d k) = _
    rw [Matrix.smul_vecMul]⟩

abbrev boundarySubrepresentation (Fr : FiniteFreeGroupRingResolution Γ PUnit) (k : ℕ) : Representation ℤ Γ (Bd Fr k) :=
  (rowVectorRegularRep (Fr.m k)).subrepresentation (Bd Fr k) (Bd_inv Fr k)

theorem coe_groupRing_action_boundary (Fr : FiniteFreeGroupRingResolution Γ PUnit) (k : ℕ) (r : MonoidAlgebra ℤ Γ) (v : Bd Fr k) :
    ((groupRingAction₂ (boundarySubrepresentation Fr k) r v : Bd Fr k) : Fin (Fr.m k) → MonoidAlgebra ℤ Γ) = r • (v : Fin (Fr.m k) → MonoidAlgebra ℤ Γ) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [groupRingAction_zero_left]
  | add a b ha hb => rw [groupRingAction_add_left, Submodule.coe_add, ha, hb, add_smul]
  | single g c =>
    rw [groupRingAction_single, Submodule.coe_smul]
    change c • (MonoidAlgebra.single g (1 : ℤ) • (v : Fin (Fr.m k) → MonoidAlgebra ℤ Γ)) = _
    rw [← smul_assoc]
    congr 1
    simp [MonoidAlgebra.smul_single']

theorem exists_differential_inner_inverse (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ) (hcd : ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (ρ : Representation Λ Γ N) (j : ℕ), nn < j → Subsingleton (groupCohomology (Rep.of ρ) j)) :
    ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn := by
  have hs : Subsingleton (finiteComplexCohomology Fr (boundarySubrepresentation Fr nn) (nn + 1)) := by
    obtain ⟨e⟩ := cohFin Γ PUnit ℤ (Bd Fr nn) Fr (boundarySubrepresentation Fr nn) (nn + 1)
    haveI := hcd ℤ (PUnit → Bd Fr nn) (ArithmeticGroupCohomology.funRho PUnit (Rep.of (boundarySubrepresentation Fr nn))) (nn + 1) (Nat.lt_succ_self nn)
    exact e.symm.injective.subsingleton
  let φ : Fin (Fr.m (nn + 1)) → Bd Fr nn := fun i => ⟨Pi.single i 1 ᵥ* Fr.d nn, ⟨_, rfl⟩⟩
  have hφ : φ ∈ LinearMap.ker (cochainDifferentialLinear (boundarySubrepresentation Fr nn) (Fr.d (nn + 1))) := by
    rw [LinearMap.mem_ker]
    funext i
    apply Subtype.ext
    change ((∑ j, groupRingAction₂ (boundarySubrepresentation Fr nn) (Fr.d (nn + 1) i j) (φ j) : Bd Fr nn) : Fin (Fr.m nn) → MonoidAlgebra ℤ Γ) = 0
    rw [Submodule.coe_sum]
    simp only [coe_groupRing_action_boundary, φ, Matrix.single_one_vecMul]
    funext l
    have h := congrFun (congrFun (d_mul_d Fr nn) i) l
    rw [Matrix.mul_apply] at h
    simpa [Finset.sum_apply] using h
  have h0 : (Submodule.Quotient.mk ⟨φ, hφ⟩ : finiteComplexCohomology Fr (boundarySubrepresentation Fr nn) (nn + 1)) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨ψ, hψ⟩ := h0
  choose y hy using fun j => (show ∃ z, (ψ j : Fin (Fr.m nn) → MonoidAlgebra ℤ Γ) = z ᵥ* Fr.d nn from (ψ j).2)
  refine ⟨Matrix.of fun j l => y j l, ?_⟩
  refine Matrix.ext fun i l => ?_
  have h1 := congrArg (fun f => ((f i : Bd Fr nn) : Fin (Fr.m nn) → MonoidAlgebra ℤ Γ) l) hψ
  change ((∑ j, groupRingAction₂ (boundarySubrepresentation Fr nn) (Fr.d nn i j) (ψ j) : Bd Fr nn) : Fin (Fr.m nn) → MonoidAlgebra ℤ Γ) l =
    (Pi.single i 1 ᵥ* Fr.d nn) l at h1
  rw [Submodule.coe_sum] at h1
  simp only [coe_groupRing_action_boundary, Matrix.single_one_vecMul, Finset.sum_apply] at h1
  rw [show Fr.d nn i l = (Fr.d nn).row i l from rfl, ← h1, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, hy j]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

end ArtinGaloisProofs.HomComplexMatrixModel
