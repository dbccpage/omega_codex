import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.SpecialFibreDVR
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime]

theorem ext_gal {K : PadicCoeffField p} (σ : K →ₐ[ℚ_[p]] Qp p) : ∃ g : Γ p, ∀ x : K, g x = σ x :=
  ⟨AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _),
    fun x => by simpa using AlgHom.liftNormal_commutes σ (Qp p) x⟩

variable {𝒦 E : PadicCoeffField p}

theorem norm_τ (τ : SgK 𝒦 E) (b : 𝒦) : ‖((τ b : E) : Qp p)‖ = ‖(b : Qp p)‖ := by
  obtain ⟨g, hg⟩ := ext_gal (E.val.comp τ)
  rw [show ((τ b : E) : Qp p) = g b from (hg b).symm, norm_gal]

theorem ex_lies (τ : SgK 𝒦 E) : ∃ σ : Sg E, Lies σ τ := by
  obtain ⟨g, hg⟩ := ext_gal (E.val.comp τ)
  refine ⟨(g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val, fun b => ?_⟩
  calc ((g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val) (τ b) = g.symm (g (b : Qp p)) := by rw [hg b]; rfl
    _ = b := g.symm_apply_apply _

def σOf (τ : SgK 𝒦 E) : Sg E := (ex_lies τ).choose
theorem σOf_lies (τ : SgK 𝒦 E) : Lies (σOf τ) τ := (ex_lies τ).choose_spec

def jK (τ : SgK 𝒦 E) : SpecialFibreComponents E := jS (σOf τ)

theorem base_x_isTiltUniformiser (B : Base p) : Un B.𝒦 B.x :=
  ⟨inferInstance, B.π, ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩, B.h5.untilt⟩

theorem specialFibre_B (B : Base p) : IsTopologicallyNilpotentNeZero B.x := PowerSeriesFiltrations.Vv_of_Un (base_x_isTiltUniformiser B)

def WittSubringOfBase (B : Base p) : Subring (Ainf p) := (exists_isWittRingOfResidueField BreuilKisin.wkR B.𝒦 inferInstance).choose
theorem hWB (B : Base p) : IsWittRingOfResidueField B.𝒦 (WittSubringOfBase B) := (exists_isWittRingOfResidueField BreuilKisin.wkR B.𝒦 inferInstance).choose_spec

def πE (B : Base p) (τ : SgK B.𝒦 E) : OE E :=
  ⟨((τ ⟨B.π, B.unif.1⟩ : E) : Qp p), (τ _).2, by rw [norm_τ]; exact B.unif.2.2.1.le⟩

theorem πE_small (B : Base p) (τ : SgK B.𝒦 E) : ‖((πE B τ : OE E) : Qp p)‖ < 1 := by
  show ‖((τ ⟨B.π, B.unif.1⟩ : E) : Qp p)‖ < 1
  rw [norm_τ]; exact B.unif.2.2.1

variable [FiniteDimensional ℚ_[p] E]

def componentXiElement (B : Base p) (τ : SgK B.𝒦 E) : IntegersTensorAinf E :=
  1 - eps (jK τ) + eps (jK τ) * (algebraMap _ _ (πE B τ) - iT E (tm B.x))

theorem red_componentXiElement (B : Base p) (τ : SgK B.𝒦 E) (ψ : SpecialFibreComponents E) :
    red ψ (componentXiElement B τ) = if ψ = jK τ then - B.x else 1 := by
  simp only [componentXiElement, map_add, map_sub, map_mul, red_eps, red_aT, reduction_ainfInclusion, coeffZero_teichmuller, J_small ψ (πE_small B τ), map_one]
  split_ifs <;> simp

theorem nice_componentXiElement (B : Base p) (τ : SgK B.𝒦 E) : Nice (componentXiElement B τ) :=
  mem_niceTensor_iff_nice.1 (add_mem (sub_mem (one_mem _) (eps_mem_NT _)) (mul_mem (eps_mem_NT _) (sub_mem
    (Subalgebra.algebraMap_mem _ _) (iT_tm_mem_NT_of_nF_lt_one (specialFibre_B B).lt))))

theorem associated_red_componentXiElement (B : Base p) (τ : SgK B.𝒦 E) : Associated (red (jK τ) (componentXiElement B τ)) B.x := by
  rw [red_componentXiElement, if_pos rfl, tilt_associated_iff_nF_eq, fl1.neg]

theorem isUnit_red_componentXiElement_of_ne (B : Base p) (τ : SgK B.𝒦 E) (ψ : SpecialFibreComponents E) (h : ψ ≠ jK τ) : IsUnit (red ψ (componentXiElement B τ)) := by
  rw [red_componentXiElement, if_neg h]; exact isUnit_one

theorem frobenius_mem_breuilKisinImageInTilt (B : Base p) {y : Fl p} (hy : y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x) : frobenius (Fl p) p y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  refine mem_breuilKisinImageInTilt_iff.2 ⟨φA Y, SS_pow_le p ((frobenius_mem_SS_pow_iff (hWB B) (specialFibre_B B)).2 hY), ?_⟩
  rw [frobenius_def]; rfl

theorem constantTerm_mem_breuilKisinImageInTilt (B : Base p) {y : Fl p} (hy : y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x) : pi0 p y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  obtain ⟨w, hw, Y1, -, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS (hWB B) (specialFibre_B B) hY
  obtain ⟨n, hn, e⟩ := exists_pow_fixed_zerothCoeff (hWB B) hw
  have h1 : pi0 p (c0 w) = c0 w := (fl1.pi0_fix _ n hn e).1
  have h2 : pi0 p B.x = 0 := pi0_small fl1 (specialFibre_B B).lt
  refine mem_breuilKisinImageInTilt_iff.2 ⟨w, mem_closedAdjoin_of_mem hw, ?_⟩
  rw [map_add, map_mul, coeffZero_teichmuller, map_add, map_mul, h1, h2, zero_mul, add_zero]

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
