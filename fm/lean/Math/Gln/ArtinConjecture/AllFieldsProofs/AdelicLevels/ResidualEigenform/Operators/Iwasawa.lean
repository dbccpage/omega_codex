import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Operators.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.Ops
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem blockTriangular_of_unitriangular₂ {A : Type} [CommRing A] {N : ℕ} (v : GL (Fin N) A) (hv : SymplecticTransfer.UniT v) :
    (v : Matrix (Fin N) (Fin N) A).BlockTriangular id := by
  intro i j hij
  have := hv i j (le_of_lt hij)
  rw [this]
  exact Matrix.one_apply_ne (ne_of_gt hij)

theorem iwasawa_step_at_place (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (hn : 1 ≤ n) (w : Pl k)
    (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hc : cP w ≠ w) (h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    ∃ x, (∀ v, prW v (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw x).1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K v) ∧
      (∀ v, v ≠ w → v ≠ cP w → prW v (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw x).1 = 1) ∧
      ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw (prW w (h * (unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw x)⁻¹).1)).val.BlockTriangular id := by
  set Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so
  obtain ⟨c1, c2, c3, c4, -⟩ := hD k n unr so w hw hn hc
  obtain ⟨v, μ, x, hx, hv, e⟩ := SymplecticTransfer.iwasawa_GL (Z.gl hw (prW w h.1))
  have hK : ∀ u, prW u (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K u := by
    intro u
    have hw' : prW w (unitaryElementAtSplitPlace Z w hw x).1 ∈ Z.K w := (c4 x).2 hx
    by_cases e1 : u = w
    · subst e1; exact hw'
    by_cases e2 : u = cP w
    · subst e2; exact unitary_integral_conjPlace Z _ w hw'
    rw [c2 x u e1 e2]; exact one_mem _
  refine ⟨x, hK, fun u e1 e2 => c2 x u e1 e2, ?_⟩
  have : Z.gl hw (prW w (h * (unitaryElementAtSplitPlace Z w hw x)⁻¹).1) = v * SymplecticTransfer.tμ (2 * n + 1) w μ := by
    show Z.gl hw (prW w (h.1 * (unitaryElementAtSplitPlace Z w hw x).1⁻¹)) = _
    rw [map_mul, map_inv, map_mul, map_inv, c1 x, e]
    group
  rw [this, Units.val_mul]
  exact (blockTriangular_of_unitriangular₂ v hv).mul (Matrix.blockTriangular_diagonal _)

theorem hasIwasawaDecomposition_conjTransposeFrame (hD : SplitPlaceDecomposition) (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (hn : 1 ≤ n) (p : ℕ) (W₀ P : Finset (Pl k))
    (hP : IsHalf p W₀ P) : HasIwasawaDecomposition (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p P := by
  set Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so
  intro g
  have key : ∀ P' : Finset (Pl k), P' ⊆ P → ∃ u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w, prW w u.1 ∈ Z.K w) ∧
      (∀ w, w ∉ P' → cP w ∉ P' → prW w u.1 = 1) ∧
      ∀ w ∈ P', ∀ hw : w ∉ Z.SB, (Z.gl hw (prW w (g * u⁻¹).1)).val.BlockTriangular id := by
    intro P'
    induction P' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun w => ?_, fun w _ _ => ?_, fun w hw => absurd hw (Finset.notMem_empty w)⟩
      · show prW w (1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ) ∈ Z.K w
        rw [map_one]; exact one_mem _
      · show prW w (1 : (FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))ˣ) = 1
        rw [map_one]
    | insert a P' ha ih =>
      intro hsub
      obtain ⟨u, hK, h1, hup⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have haP : a ∈ P := hsub (Finset.mem_insert_self a P')
      have hca : cP a ∉ P := (hP.mem a haP).2
      have hc : cP a ≠ a := fun e => hca (by rw [e]; exact haP)
      have hwa : a ∉ Z.SB := Finset.notMem_empty a
      obtain ⟨x, hxK, hx1, hxup⟩ := iwasawa_step_at_place hD unr so hn a hwa hc (g * u⁻¹)
      refine ⟨unitaryElementAtSplitPlace Z a hwa x * u, fun w => ?_, fun w e1 e2 => ?_, fun w hw hw' => ?_⟩
      · show prW w ((unitaryElementAtSplitPlace Z a hwa x).1 * u.1) ∈ Z.K w
        rw [map_mul]; exact mul_mem (hxK w) (hK w)
      · show prW w ((unitaryElementAtSplitPlace Z a hwa x).1 * u.1) = 1
        have ea : w ≠ a := fun e => e1 (e ▸ Finset.mem_insert_self a P')
        have eca : w ≠ cP a := fun e => e2 (by rw [e, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self]; exact Finset.mem_insert_self a P')
        rw [map_mul, hx1 w ea eca, one_mul]
        exact h1 w (fun h => e1 (Finset.mem_insert_of_mem h)) (fun h => e2 (Finset.mem_insert_of_mem h))
      · have e : g * (unitaryElementAtSplitPlace Z a hwa x * u)⁻¹ = g * u⁻¹ * (unitaryElementAtSplitPlace Z a hwa x)⁻¹ := by group
        rw [e]
        rcases Finset.mem_insert.1 hw with rfl | hwP
        · exact hxup
        · have ea : w ≠ a := fun e => ha (e ▸ hwP)
          have hwP' : w ∈ P := hsub (Finset.mem_insert_of_mem hwP)
          have eca : w ≠ cP a := fun e => (hP.mem w hwP').2 (by rw [e, UnitaryBaseChange.LocB.conjPlace_conjPlace_eq_self]; exact haP)
          have : prW w (g * u⁻¹ * (unitaryElementAtSplitPlace Z a hwa x)⁻¹).1 = prW w (g * u⁻¹).1 := by
            show prW w ((g * u⁻¹).1 * (unitaryElementAtSplitPlace Z a hwa x).1⁻¹) = _
            rw [map_mul, map_inv, hx1 w ea eca, inv_one, mul_one]
          rw [this]
          exact hup w hwP hw'
  obtain ⟨u, hK, -, hup⟩ := key P subset_rfl
  exact ⟨g * u⁻¹, u, fun w hw hw' => hup w hw hw', fun w _ => hK w, by group⟩

end ArtinAllFieldsProofs.ResidualEigenfunction.Ops
