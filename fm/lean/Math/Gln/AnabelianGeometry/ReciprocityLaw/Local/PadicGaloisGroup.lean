import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)

namespace Charts

theorem presentation_iff {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G}
    {c : Fin n → G} : IsSurfacePresentation a b c ↔ PreAll a b c := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
  (θ : AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p)

def inclusion : GaloisGroup K →* padicAbsGaloisGroup p :=
  θ.autCongr.toMonoidHom.comp (.mk' (AlgEquiv.restrictScalars ℚ_[p]) fun _ _ => rfl)

theorem inclusion_apply (σ : GaloisGroup K) (z) : inclusion θ σ (θ z) = θ (σ z) :=
  congrArg (fun y => θ (σ y)) (θ.symm_apply_apply z)

theorem inclusion_injective : Function.Injective (inclusion θ) :=
  θ.autCongr.injective.comp (AlgEquiv.restrictScalars_injective ℚ_[p])

theorem continuous_inclusion : Continuous (inclusion θ) := by
  refine Weights.CurvePlace.continuous_of_isOpen_preimage _
    (fun z : PadicAlgCl p => MulAction.stabilizer _ z) stabilizer_isOpen_of_isIntegral
    (fun _ h => AlgEquiv.ext h) fun z => ?_
  convert stabilizer_isOpen_of_isIntegral (K := K) (θ.symm z) using 1
  ext σ
  exact θ.eq_symm_apply.symm

variable [FiniteDimensional ℚ_[p] K]

theorem isOpen_range : IsOpen ((inclusion θ).range : Set (padicAbsGaloisGroup p)) := by
  let i := θ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] K _)
  have : FiniteDimensional ℚ_[p] i.fieldRange := i.toLinearMap.finiteDimensional_range
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) i.fieldRange.fixingSubgroup_isOpen
  exact ⟨.ofRingEquiv (f := (θ.autCongr.symm σ).toRingEquiv) fun x =>
    θ.symm_apply_eq.2 (hσ ⟨i x, x, rfl⟩), θ.autCongr.apply_symm_apply σ⟩

def chart (X : Extension K) : Chart p X where
  θ := θ
  Γ := (inclusion θ).range
  isOpen := isOpen_range θ
  π := (inclusion θ).rangeRestrict.comp X.proj
  continuous := ((continuous_inclusion θ).comp X.continuous).subtype_mk _
  surjective := (inclusion θ).rangeRestrict_surjective.comp X.surjective
  apply _ z := (inclusion_apply θ _ z).symm
  ker := MonoidHom.ker_comp_of_injective _ _
    (MonoidHom.rangeRestrict_injective_iff.2 (inclusion_injective θ))

theorem exists_chart (X : Extension K) (ι : AlgebraicClosure K →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ c : Chart p X, c.ι = ι := by
  obtain ⟨θ⟩ : Nonempty (AlgebraicClosure K ≃ₐ[ℚ_[p]] PadicAlgCl p) := ⟨IsAlgClosure.equiv ..⟩
  let φ := ι.comp θ.symm.toAlgHom
  exact ⟨chart (θ.trans (φ.restrictNormal' (PadicAlgCl p))) X, AlgHom.ext fun z =>
    (φ.restrictNormal_commutes (PadicAlgCl p) (θ z)).trans (congrArg ι (θ.symm_apply_apply z))⟩

variable {θ} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] [TotallyDisconnectedSpace E] {π : E →* (inclusion θ).range} (hc : Continuous π)
  (hs : Function.Surjective π)

def extension : Extension K where
  E := E
  proj := (MonoidHom.ofInjective (inclusion_injective θ)).symm.toMonoidHom.comp π
  continuous := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    exact (Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MonoidHom.ofInjective (inclusion_injective θ)).toEquiv)
      ((continuous_inclusion θ).subtype_mk _)).comp hc
  surjective := (MonoidHom.ofInjective (inclusion_injective θ)).symm.surjective.comp hs
  cuspGroups := ∅

def extensionChart : Chart p (extension hc hs) where
  θ := θ
  Γ := (inclusion θ).range
  isOpen := isOpen_range θ
  π := π
  continuous := hc
  surjective := hs
  apply e z := (inclusion_apply θ _ z).symm.trans <|
    DFunLike.congr_fun (MonoidHom.apply_ofInjective_symm (inclusion_injective θ) (π e)) _
  ker :=
    let i := (MonoidHom.ofInjective (inclusion_injective θ)).symm
    (MonoidHom.ker_comp_of_injective π i.toMonoidHom i.injective).symm

end Charts

theorem Chart.hasType_iff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
    {X : Extension K} (c : Chart p X) {g : ℕ} :
    X.HasType g 0 ↔ X.cuspGroups = ∅ ∧ ∃ a b : Fin g → c.π.ker, PreAll a b (nl _) := by
  rw [c.ker]
  constructor
  · rintro ⟨a, b, x, h, hx⟩
    obtain rfl : x = nl _ := Subsingleton.elim ..
    exact ⟨by simpa using hx, a, b, Charts.presentation_iff.1 h⟩
  · rintro ⟨hx, a, b, h⟩
    exact ⟨a, b, _, Charts.presentation_iff.2 h, by simpa using hx⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
