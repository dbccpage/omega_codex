import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderCharacterContinuity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem cont_fin {p : ℕ} [Fact p.Prime] {d : ℕ} {L : Type*} [TopologicalSpace L] [CommMonoid L]
    (η : Multiplicative (Fin d → ℤ_[p]) →* Lˣ) (h : IsOfFinOrder η) :
    Continuous fun g => (η g : L) := by
  obtain ⟨m, hm, hmη⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hm0 : ((m : ℤ_[p])) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ∀ y : Fin d → ℤ_[p], η (Multiplicative.ofAdd fun i => (m : ℤ_[p]) * y i) = 1 := by
    intro y
    have e : (fun i => (m : ℤ_[p]) * y i) = m • y := by
      funext i; simp [nsmul_eq_mul]
    rw [e, ofAdd_nsmul, map_pow, ← MonoidHom.pow_apply, hmη]
    rfl
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{x | ∀ i, ‖Multiplicative.toAdd x i - Multiplicative.toAdd g i‖ < ‖(m : ℤ_[p])‖}, ?_, ?_, ?_⟩
  · rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    refine isOpen_lt ?_ continuous_const
    exact (((continuous_apply i).comp continuous_toAdd).sub continuous_const).norm
  · intro i
    simpa using hm0
  · intro x hx
    have hd : ∀ i, ∃ y, Multiplicative.toAdd x i - Multiplicative.toAdd g i = (m : ℤ_[p]) * y := by
      intro i
      have h2 := (hx i).le
      have hq : ((m : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => hm0 (PadicInt.ext (by simpa using h))
      set w := Multiplicative.toAdd x i - Multiplicative.toAdd g i with hw
      refine ⟨⟨(w : ℚ_[p]) / ((m : ℤ_[p]) : ℚ_[p]), ?_⟩, ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ h2 (norm_nonneg _)
      · apply PadicInt.ext
        show (w : ℚ_[p]) = ((m : ℤ_[p]) : ℚ_[p]) * ((w : ℚ_[p]) / ((m : ℤ_[p]) : ℚ_[p]))
        field_simp
    choose y hy using hd
    have : x = g * Multiplicative.ofAdd fun i => (m : ℤ_[p]) * y i := by
      apply Multiplicative.toAdd.injective
      funext i
      simp [← hy i]
    rw [this, map_mul, key, mul_one]

end ArtinGaloisProofs.FiniteOrderCharacterContinuity

theorem ArtinGalois.Fam.n_F10_4_holds : ArtinGalois.Fam.AxisCharacterImplication := by
  unfold ArtinGalois.Fam.AxisCharacterImplication
  intro _ hS h0 hdesc hae hloc B D A η hN hyp226 hS0 hfin
  obtain ⟨j, hj, -⟩ := (h0 B D A).1
  have hfj : IsOfFinOrder (η.comp j) := by
    obtain ⟨m, hm, hmη⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
    ext g
    have := congrArg (fun f => f (j g)) hmη
    simpa using congrArg Units.val this
  have hAri : A.Ari η := by
    refine ⟨ArtinGaloisProofs.FiniteOrderCharacterContinuity.cont_fin η hfin, j, ?_⟩
    obtain ⟨χ, hχ, -⟩ := (hS B D ⟨⊥, inferInstance⟩).2.2.2.1 (η.comp j) 1 hfj IsOfFinOrder.one
    exact ⟨χ, hj, hχ⟩
  have hMid : A.Mid D.K := by
    refine ⟨⟨sup_le D.hEK D.hFK, ?_⟩, le_sup_left⟩
    obtain ⟨σ, hσ, h1, h2⟩ := A.onto 1 1 (Or.inl rfl)
    exact ⟨σ, hσ, h1, h2⟩
  obtain ⟨φ, hφ⟩ := (hdesc B D A η hAri D.K hMid).1
  have hOK : D.SatisfiesStandingConditions := ⟨hN, hyp226⟩
  exact ⟨φ, hloc B D A η φ hOK hS0 hfin hφ (hae B D A η φ hOK hS0 hfin hφ)⟩
