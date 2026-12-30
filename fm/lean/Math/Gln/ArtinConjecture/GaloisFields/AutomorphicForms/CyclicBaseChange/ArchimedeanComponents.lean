import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanInduction
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicAdmissibilityWeights
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut ArtinGaloisProofs.ParameterInductionRestriction ArchimedeanWeilGroup
open LocalCorrespondence (lf)

set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem cplxEquiv (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsComplex) :
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y := by
  have c0 := (InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk τ)).continuous
  have e0 : ∀ y : F, InfinitePlace.Completion.ringEquivComplexOfIsComplex h (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y := by
    intro y
    exact InfinitePlace.Completion.extensionEmbedding_coe _ _
  rcases InfinitePlace.embedding_mk_eq τ with q | q
  · exact ⟨_, c0, fun y => (e0 y).trans (by rw [q])⟩
  · refine ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex h).trans starRingAut, Complex.continuous_conj.comp c0, fun y => ?_⟩
    show starRingEnd ℂ (InfinitePlace.Completion.ringEquivComplexOfIsComplex h (algebraMap F _ y)) = τ y
    rw [e0, q]
    simp [ComplexEmbedding.conjugate]

theorem wt_of_recAt {π : AutomorphicRepresentation.Rep F n} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} (h : π.RecAt τ a) :
    ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u := by
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with hr | hc
  · obtain ⟨b, l, u, e, x, -, hW, -⟩ := h.1 (InfinitePlace.Completion.ringEquivRealOfIsReal hr)
    exact ⟨b, l, u, hW⟩
  · obtain ⟨E, cE, hE⟩ := cplxEquiv τ hc
    obtain ⟨b, l, u, hW, -⟩ := h.2 E cE hE
    exact ⟨b, l, u, hW⟩

theorem exists_realParameter_of_recAt {π : AutomorphicRepresentation.Rep F n} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} (h : π.RecAt τ a)
    (hr : ComplexEmbedding.IsReal τ) : ∃ P, HasRealParameter₂ a P := by
  obtain ⟨b, l, u, e, x, hx, hW, hab, -⟩ := h.1 (InfinitePlace.Completion.ringEquivRealOfIsReal (InfinitePlace.isReal_mk_iff.2 hr))
  exact ⟨_, b, l, u, e, x, hx, hW, fun i hi => (hab i).1 hi, rfl⟩

theorem fin_cast {n m : ℕ} (h : n = m) (ψ : AutomorphicRepresentation.Fam F n) (v : RamanujanSelberg.Pl F) : (h ▸ ψ).fin v = h ▸ ψ.fin v := by
  subst h; rfl

theorem mkFam (hE : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) (ψ : AutomorphicRepresentation.Fam F n) (π : AutomorphicRepresentation.Rep F n) (hR : ∀ τ, π.RecAt τ (ψ.inf τ))
    (hu : ∀ᶠ v in cofinite, (ψ.fin v).Unr)
    (hc : ∀ τ P, HasComplexParameter₂ (ψ.inf τ) P → HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2))) :
    ∃ (φ : Fam F) (h : n = φ.n), IsSameParameterFamily φ (h ▸ ψ) :=
  (hE F).2.1 n ψ hu (fun τ => wt_of_recAt (hR τ)) hc fun τ hτ => exists_realParameter_of_recAt (hR τ) hτ

theorem family_archimedean_classes {φ : Fam F} {ψ : AutomorphicRepresentation.Fam F n} (h : n = φ.n) (hX : IsSameParameterFamily φ (h ▸ ψ)) :
    (∀ w hw, Cls (ψ.inf w.embedding) (trR (φ.re w hw))) ∧
    ∀ w hw, Cls (ψ.inf w.embedding) (trC (φ.co w hw)) := by
  subst h
  refine ⟨fun w hw => cls_re hX (InfinitePlace.mk_embedding w) hw, fun w hw => ?_⟩
  have := cls_co hX (InfinitePlace.mk_embedding w) hw
  rwa [rd, if_pos rfl] at this

theorem family_finite_iso {φ : Fam F} {ψ : AutomorphicRepresentation.Fam F n} (h : n = φ.n) (hX : IsSameParameterFamily φ (h ▸ ψ)) (v : RamanujanSelberg.Pl F) :
    (φ.fin v).Iso (h ▸ ψ.fin v) := by
  subst h; exact hX.1 v

theorem class_of_complexParameter {τ : F →+* ℂ} (hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {P : Multiset (ℤ × ℂ)}
    (h : HasComplexParameter₂ a P) : Cls a (trC P) := class_traceComplex_of_isC hτ h

theorem exC {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l u} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) :
    HasComplexParameter₂ a (Finset.univ.val.map fun i => (l i, u i)) :=
  ⟨b, l, u, h, (ArtinGaloisProofs.ParameterInductionRestriction.sum_single _ _).symm⟩

end ArtinGaloisProofs.CyclicAdmissibilityWeights
