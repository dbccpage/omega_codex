import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulEquivariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ
open scoped Kronecker Classical
namespace ArtinAllFieldsLemmas.ParabolicMatrixModel

variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]

theorem commC (U : (κ → ℝ) → Matrix δ δ ℂ) (Wm : Matrix δ δ ℂ) (A B : Matrix κ κ ℂ) (hAB : A * B = 1)
    (h : ∀ j, Wm * CoordinateDerivativeAtZero U j = ∑ l, A l j • (CoordinateDerivativeAtZero U l * Wm)) :
    (UnitaryBaseChange.Lam B.transpose) ⊗ₖ Wm * koszulDifferentialMatrix U = koszulDifferentialMatrix U * (UnitaryBaseChange.Lam B.transpose) ⊗ₖ Wm := by
  rw [ArtinAllFieldsLemmas.KoszulEquivariance.koszulDifferentialMatrix_eq_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [← Matrix.mul_kronecker_mul, UnitaryBaseChange.Lam_eps, h, Finset.sum_mul, Matrix.smul_mul]
  ext ⟨S, r⟩ ⟨T, c⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  refine ArtinAllFieldsLemmas.KoszulEquivariance.contract B.transpose A ?_ _ _
  rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]

theorem deg_kron (a : Matrix κ κ ℂ) (Wm : Matrix δ δ ℂ) (i : ℕ) (v : Finset κ × δ → ℂ) (hv : Deg i v) :
    Deg i ((UnitaryBaseChange.Lam a ⊗ₖ Wm) *ᵥ v) := by
  intro S r hS
  refine Finset.sum_eq_zero fun Tc _ => ?_
  obtain ⟨T, c⟩ := Tc
  by_cases hT : T.card = i
  · show UnitaryBaseChange.Lam a S T * Wm r c * v (T, c) = 0
    rw [UnitaryBaseChange.Lam_deg a S T (by omega), zero_mul, zero_mul]
  · simp [hv T c hT]

theorem model_mat {G : Type} [Monoid G] (U : (κ → ℝ) → Matrix δ δ ℂ) (i : ℕ)
    (R : G →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ) (hc : ∀ g, R g * koszulDifferentialMatrix U = koszulDifferentialMatrix U * R g)
    (hd : ∀ g v, Deg i v → Deg i (R g *ᵥ v)) :
    ∃ (r : ℕ) (Z : Matrix (Fin r) (Finset κ × δ) ℂ) (S : Matrix (Finset κ × δ) (Fin r) ℂ)
      (R'' : G →* Matrix (Fin r) (Fin r) ℂ), (∀ g, R'' g = Z * R g * S) ∧
      (∀ w, ∃ v, Deg i v ∧ koszulDifferentialMatrix U *ᵥ v = 0 ∧ Z *ᵥ v = w) ∧
      (∀ v, Deg i v → koszulDifferentialMatrix U *ᵥ v = 0 → (Z *ᵥ v = 0 ↔ ∃ u, koszulDifferentialMatrix U *ᵥ u = v)) ∧
      ∀ g v, Deg i v → koszulDifferentialMatrix U *ᵥ v = 0 → Z *ᵥ (R g *ᵥ v) = R'' g *ᵥ (Z *ᵥ v) := by
  let N := koszulDifferentialMatrix U
  let C : Submodule ℂ (Finset κ × δ → ℂ) :=
    { carrier := {v | Deg i v ∧ N *ᵥ v = 0}
      add_mem' := fun {v w} hv hw => ⟨fun S r h => by simp [hv.1 S r h, hw.1 S r h],
        by rw [Matrix.mulVec_add, hv.2, hw.2, add_zero]⟩
      zero_mem' := ⟨fun S r h => rfl, Matrix.mulVec_zero _⟩
      smul_mem' := fun a v hv => ⟨fun S r h => by simp [hv.1 S r h],
        by rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩ }
  let B : Submodule ℂ C := (LinearMap.range N.mulVecLin).comap C.subtype
  let e := (Module.finBasis ℂ (C ⧸ B)).equivFun
  let π := e.toLinearMap ∘ₗ B.mkQ
  have hπ : Function.Surjective π := e.surjective.comp B.mkQ_surjective
  obtain ⟨ζ, hζ⟩ := π.exists_extend
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have z1 : ∀ x : C, ζ x.1 = π x := fun x => LinearMap.congr_fun hζ x
  have z2 : ∀ v (hv : Deg i v) (hn : N *ᵥ v = 0), ζ v = 0 ↔ ∃ u, N *ᵥ u = v := by
    intro v hv hn
    rw [z1 ⟨v, hv, hn⟩]
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have z3 : ∀ w, ζ (σ w).1 = w := fun w => by rw [z1]; exact LinearMap.congr_fun hσ w
  have st : ∀ g v, v ∈ C → R g *ᵥ v ∈ C := fun g v hv => ⟨hd g v hv.1, by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv.2, Matrix.mulVec_zero]⟩
  have key : ∀ g v, v ∈ C → ζ (R g *ᵥ v) = ζ (R g *ᵥ (σ (ζ v)).1) := by
    intro g v hv
    have hw : v - (σ (ζ v)).1 ∈ C := C.sub_mem hv (σ (ζ v)).2
    obtain ⟨u, hu⟩ := (z2 _ hw.1 hw.2).1 (by rw [map_sub, z3, sub_self])
    have hg := st g _ hw
    rw [← sub_eq_zero, ← map_sub, ← Matrix.mulVec_sub]
    refine (z2 _ hg.1 hg.2).2 ⟨R g *ᵥ u, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec]
    exact congrArg _ hu
  let Z := LinearMap.toMatrix' ζ
  let S := LinearMap.toMatrix' (C.subtype ∘ₗ σ)
  have hZ : ∀ v, Z *ᵥ v = ζ v := fun v => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hS : ∀ w, S *ᵥ w = (σ w).1 := fun w => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have act : ∀ g w, (Z * R g * S) *ᵥ w = ζ (R g *ᵥ (σ w).1) := fun g w => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, hZ]
  let R'' : G →* Matrix (Fin _) (Fin _) ℂ :=
    { toFun := fun g => Z * R g * S
      map_one' := Matrix.ext_of_mulVec_single fun j => by
        rw [act, map_one, Matrix.one_mulVec, z3, Matrix.one_mulVec]
      map_mul' := fun g g' => Matrix.ext_of_mulVec_single fun j => by
        rw [act (g * g'), ← Matrix.mulVec_mulVec _ (Z * R g * S) (Z * R g' * S), act g', act g, map_mul,
          ← Matrix.mulVec_mulVec]
        exact key g _ (st g' _ (σ _).2) }
  refine ⟨_, Z, S, R'', fun g => rfl, fun w => ⟨(σ w).1, (σ w).2.1, (σ w).2.2, (hZ _).trans (z3 w)⟩, ?_, ?_⟩
  · intro v hv hn
    rw [hZ]; exact z2 v hv hn
  · intro g v hv hn
    rw [hZ, hZ]
    exact (key g v ⟨hv, hn⟩).trans (act g _).symm

end ArtinAllFieldsLemmas.ParabolicMatrixModel
