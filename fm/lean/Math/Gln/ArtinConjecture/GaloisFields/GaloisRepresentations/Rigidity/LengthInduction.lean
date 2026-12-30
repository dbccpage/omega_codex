import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.QuotientDeformation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.RigidityLengthInduction
open ArtinGaloisProofs.RigidityModEta
variable {p : ℕ} [Fact p.Prime]

theorem lift_gl {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A)
    [IsLocalRing (A ⧸ I)] (Xb : GL (Fin p) (A ⧸ I)) :
    ∃ X : GL (Fin p) A, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) X = Xb := by
  let M : Matrix (Fin p) (Fin p) A := fun a b => (Ideal.Quotient.mk_surjective (Xb.val a b)).choose
  have hM : M.map (Ideal.Quotient.mk I) = Xb.val := by
    ext a b
    exact (Ideal.Quotient.mk_surjective (Xb.val a b)).choose_spec
  have hdet : IsUnit M.det := by
    have e : Ideal.Quotient.mk I M.det = Xb.val.det := by
      rw [RingHom.map_det, ← hM]
      rfl
    by_contra hnu
    have h1 := mk_max I hI _ ((IsLocalRing.mem_maximalIdeal _).2 hnu)
    rw [e, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 (Matrix.isUnits_det_units Xb)
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hdet, ?_⟩
  ext a b
  show Ideal.Quotient.mk I (M a b) = Xb.val a b
  rw [← hM]
  rfl

theorem lemma_of_step (C : Cond) (h : ConjugateOfSocleCongruence C) : LemmaB8_1Lc C := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  obtain ⟨E₀, hE₀, h'⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  refine ⟨E₀, hE₀, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hle hAt d11 Q hQ hQo hFull
  suffices key : ∀ n : ℕ, ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Module.finrank S.E A = n →
      Jet S.E A → ∀ (d : d11.gs → A), (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) → ∀ ρ ρ',
      IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
      ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹ by
    intro A _ _ _ hJ d hd ρ ρ' hρ hρ'
    exact key _ A rfl hJ d hd ρ ρ' hρ hρ'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ hn hJ d hd ρ ρ' hρ hρ'
  haveI : FiniteDimensional S.E A := hJ.fin
  by_cases hm : IsLocalRing.maximalIdeal A = ⊥
  · refine ⟨1, fun g hg => ?_⟩
    rw [base hm hρ hρ' g hg, inv_one, th_one, mul_one, one_mul]
  · obtain ⟨η, hη0, hηm, hηs⟩ := socle (E := S.E) hm
    have hI : Ideal.span {η} ≤ IsLocalRing.maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 hηm
    haveI : Nontrivial (A ⧸ Ideal.span {η}) :=
      Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
    haveI : IsLocalRing (A ⧸ Ideal.span {η}) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have hlt : Module.finrank S.E (A ⧸ Ideal.span {η}) < n := hn ▸ finrank_quot_lt η hη0
    obtain ⟨Xb, hXb⟩ := ih _ hlt (A ⧸ Ideal.span {η}) rfl (jet_quot hJ _ hI)
      (fun i => Ideal.Quotient.mk _ (d i)) (fun i => by simpa using mk_max _ hI _ (hd i)) _ _
      (typeDc_push _ hI hρ) (typeDc_push _ hI hρ')
    obtain ⟨X, hX⟩ := lift_gl _ hI Xb
    have hmod : ModEta d9.F S.δ η X ρ ρ' := by
      intro g hg a b
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have e := hXb g hg
      rw [← hX, ← map_inv, ← map_th, ← map_mul, ← map_mul] at e
      exact congrArg (fun Y : GL (Fin p) (A ⧸ Ideal.span {η}) => Y.val a b) e
    exact h' d10 S x₀ x₁ r₀ r₁ hle hAt d11 Q hQ hQo hFull A hJ d hd ρ ρ' hρ hρ' η hη0 hηm hηs X hmod

theorem continuousStep_of_adjointSelmerVanishes (hF : FiniteContinuousCocycles) (h1 : UltraContinuityTransfer) (h2 : ConjugateOnConstants) (h3 : ConjugateInLimit) (C : Cond) (hP : RigidityPremises C)
    (hS : ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes C) : ConjugateOfSocleCongruence C := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  obtain ⟨E1, f1, k1⟩ := h1 hF C hP p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  obtain ⟨E2, f2, k2⟩ := h2 C hP hS p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  obtain ⟨E3, f3, k3⟩ := h3 hF C hP p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  haveI := f1
  haveI := f2
  haveI := f3
  refine ⟨E1 ⊔ E2 ⊔ E3, IntermediateField.finiteDimensional_sup _ _, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hle hAt d11 Q hQ hQo hFull A _ _ _ hJ d hd ρ ρ' hρ hρ' η hη0 hηm hηs X hX
  have l1 : E1 ≤ S.E := le_trans (le_trans le_sup_left le_sup_left) hle
  have l2 : E2 ≤ S.E := le_trans (le_trans le_sup_right le_sup_left) hle
  have l3 : E3 ≤ S.E := le_trans le_sup_right hle
  obtain ⟨z, hz, hc, hu⟩ := k1 d10 S x₀ x₁ r₀ r₁ l1 hAt d11 Q hQ hQo hFull A hJ d hd ρ ρ' hρ hρ' η hη0 hηm hηs X hX
  obtain ⟨Y, hY, hYc⟩ := k2 d10 S x₀ x₁ r₀ r₁ l2 hAt d11 Q hQ hQo hFull A hJ d hd ρ ρ' hρ hρ' η hη0 hηm hηs X hX
    z hz hc hu
  exact ⟨Y, k3 d10 S x₀ x₁ r₀ r₁ l3 hAt d11 Q hQ hQo hFull A hJ d hd ρ ρ' hρ hρ' η hη0 hηm hηs X hX Y hY hYc⟩

theorem continuousRigidityOfSelmerVanishing_of (hF : FiniteContinuousCocycles) (h1 : UltraContinuityTransfer) (h2 : ConjugateOnConstants) (h3 : ConjugateInLimit) : ContinuousRigidityOfSelmerVanishing :=
  fun C hP hS => lemma_of_step C (continuousStep_of_adjointSelmerVanishes hF h1 h2 h3 C hP hS)

end ArtinGaloisProofs.RigidityLengthInduction
