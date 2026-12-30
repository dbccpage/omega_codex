import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_cell

abbrev Mxn (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

abbrev hermitianSubspace (n : ℕ) : Submodule ℝ (Mxn n) := selfAdjoint.submodule ℝ (Mxn n)

theorem star_I_smul {n : ℕ} (X : Mxn n) : star (Complex.I • X) = -(Complex.I • star X) := by
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]

def skewLin (n : ℕ) : skewAdjoint (Mxn n) ≃ₗ[ℝ] selfAdjoint (Mxn n) where
  toFun X := ⟨Complex.I • X.1, by
    rw [selfAdjoint.mem_iff, star_I_smul, skewAdjoint.mem_iff.1 X.2, smul_neg, neg_neg]⟩
  invFun Y := ⟨(-Complex.I) • Y.1, by
    rw [skewAdjoint.mem_iff, neg_smul, star_neg, star_I_smul, selfAdjoint.mem_iff.1 Y.2, neg_neg]⟩
  map_add' X Y := Subtype.ext (smul_add _ _ _)
  map_smul' r X := Subtype.ext (smul_comm _ _ _)
  left_inv X := Subtype.ext (by
    show (-Complex.I) • Complex.I • X.1 = X.1
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
  right_inv Y := Subtype.ext (by
    show Complex.I • (-Complex.I) • Y.1 = Y.1
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])

theorem finrank_herm (n : ℕ) : Module.finrank ℝ (hermitianSubspace n) = n ^ 2 := by
  have d := StarModule.decomposeProdAdjoint ℝ (Mxn n)
  have : Module.Finite ℝ (selfAdjoint (Mxn n) × skewAdjoint (Mxn n)) := Module.Finite.equiv d
  have : Module.Finite ℝ (selfAdjoint (Mxn n)) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (skewAdjoint (Mxn n))) fun x => ⟨(x, 0), rfl⟩
  have : Module.Finite ℝ (skewAdjoint (Mxn n)) :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (selfAdjoint (Mxn n)) _) fun x => ⟨(0, x), rfl⟩
  have e1 := d.finrank_eq
  have e2 := (skewLin n).finrank_eq
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_prod, e2] at e1
  simp only [Fintype.card_fin] at e1
  have e3 : Module.finrank ℝ (hermitianSubspace n) = Module.finrank ℝ (selfAdjoint (Mxn n)) := rfl
  rw [e3, sq]
  linarith

def posCone (n : ℕ) : Set (hermitianSubspace n) := {A | A.1.PosDef}
theorem posCone_open (n : ℕ) : IsOpen (posCone n) := by
  rw [isOpen_iff_mem_nhds]
  intro B hB
  obtain ⟨f, hf⟩ : ∃ f : hermitianSubspace n → (Fin n → ℂ) → ℝ,
      f = fun (A : hermitianSubspace n) x => (star x ⬝ᵥ ((A : Mxn n) *ᵥ x)).re := ⟨_, rfl⟩
  have hc : Continuous fun z : hermitianSubspace n × (Fin n → ℂ) => f z.1 z.2 := by
    subst hf
    exact Complex.continuous_re.comp ((continuous_snd.star).dotProduct
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd))
  have hp : ∀ y : Fin n → ℂ, y ≠ 0 → 0 < f B y := fun y hy => by
    subst hf
    exact (Complex.pos_iff.1 (PosDef.dotProduct_mulVec_pos hB hy)).1
  have hev := (isCompact_sphere (0 : Fin n → ℂ) 1).eventually_forall_of_forall_eventually
    (x₀ := B) (P := fun A y => 0 < f A y) fun y hy =>
      hc.continuousAt.eventually_const_lt (hp y (ne_zero_of_mem_unit_sphere ⟨y, hy⟩))
  filter_upwards [hev] with A hA
  refine PosDef.of_dotProduct_mulVec_pos (M := (A : Mxn n)) A.2 fun x hx => Complex.pos_iff.2 ⟨?_, ?_⟩
  · have hn := norm_pos_iff.2 hx
    have h := hA (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
      simp [norm_smul, inv_mul_cancel₀ hn.ne'])
    simp only [hf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)
  · exact (Matrix.IsHermitian.im_star_dotProduct_mulVec_self (A := (A : Mxn n)) A.2 x).symm


theorem posCone_convex (n : ℕ) : Convex ℝ (posCone n) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
  show ((a • x + b • y : hermitianSubspace n) : Mxn n).PosDef
  simp only [Submodule.coe_add, Submodule.coe_smul]
  exact (PosDef.smul hx ha).add (PosDef.smul hy hb)

def hermitianIdentity (n : ℕ) : hermitianSubspace n := ⟨1, (selfAdjoint.mem_iff).2 (star_one _)⟩

theorem hermitianIdentity_mem_posCone (n : ℕ) : hermitianIdentity n ∈ posCone n := PosDef.one

end ArtinGaloisProofs.t6_cell
