import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.MumfordTate
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Prime
open Filter Matrix Forms.Siegel.Galois Motives.Adelic

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g r l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] (κ : ℂ ≃+* ℂ_[l]) (κ' : ℂ ≃+* ℂ_[l'])
  {Ω : Mat g ℂ} (R : Summand Ω r)

theorem algebraicOver_empty : algebraicOver ∅ = {z | IsAlgebraic ℚ z} :=
  have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)
  Set.ext fun _ => this.isAlgebraic_iff.symm

theorem exists_isAction (hΩ : IsVarietyOver ∅ Ω) : ∃ ρ, IsAction Ω ρ := by
  have : Algebra.IsAlgebraic ℚ (Family.moduliField Ω) := IntermediateField.isAlgebraic_adjoin <| by
    rintro z (h | ⟨β, β', rfl⟩)
    · exact .of_pow (n := 32) (by simp) (h.symm ▸ isIntegral_one)
    · exact IsAlgebraic.isIntegral (algebraicOver_empty.le (hΩ.2 β β'))
  have key (y) : ∃ x : Fin (g + g) → ℚ, ratTheta Ω y = Family.theta Ω fun i => x i := by
    refine ⟨Fin.append (-y ∘ .inr) (y ∘ .inl), ?_⟩
    rw [theta_eq_realTheta, ratTheta]
    congr with (i | i) <;> simp [toForms, -Fin.natAdd_eq_addNat]
  choose x hx using key
  refine exists_isAction_of_moduli hΩ.1 ?_
  rintro t (h | ⟨y, z, rfl⟩)
  · exact .of_pow h.orderOf_pos ((pow_orderOf_eq_one t).symm ▸ isAlgebraic_one)
  · rw [hx, hx]
    exact (Family.Varieties.isAlgebraic_theta hΩ.1 _ _).restrictScalars ℚ

def compress : Mat (g + g) ℂ →ₗ[ℂ] Mat r ℂ :=
  mulRightLinearMap _ ℂ R.incl ∘ₗ mulLeftLinearMap _ ℂ R.proj

theorem compress_apply (X : Mat (g + g) ℂ) : compress R X = R.proj * X * R.incl := rfl

theorem compress_mul {X Y : Mat (g + g) ℂ} (h : Commute X (R.incl * R.proj) ∨ Commute Y (R.incl * R.proj)) :
    compress R (X * Y) = compress R X * compress R Y := by
  trans compress R (X * (R.incl * R.proj) * Y)
  · rcases h with h | h
    · rw [h.eq]
      simp only [compress_apply, ← Matrix.mul_assoc, R.proj_mul_incl, Matrix.one_mul]
    · rw [mul_assoc, ← h.eq]
      simp only [compress_apply, Matrix.mul_assoc, R.proj_mul_incl, Matrix.mul_one]
  · simp only [compress_apply, Matrix.mul_assoc]

theorem betti_ofInt (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    betti κ (ofInt ProfiniteIntegerRing A) = (ofForms A).map (Int.cast : ℤ → ℂ) :=
  (congrArg ofForms (ofInt_map _ A)).trans (ofForms_ofInt A)

theorem commute_betti {τ Ω' v w} (hw : IsConjugate τ Ω Ω' w) (hv : v * w = 1) :
    Commute (betti κ v * betti κ' w) (R.incl * R.proj) := by
  refine Commute.span_right ?_ _ R.mem_span
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨A, rfl⟩ := ofForms.surjective φ
  obtain ⟨A', -, h⟩ := hw.exists_endomorphism ((isHom_ofForms hw.source hw.source).1 hφ)
  have h₁ := (SemiconjBy.units_inv_symm_left (a := ⟨w, v, mul_eq_one_comm.1 hv, hv⟩) h).map (betti κ)
  have h₂ := SemiconjBy.map h (betti κ')
  simp only [betti_ofInt] at h₁ h₂
  exact h₁.mul_left h₂

variable (facts : TateFacts)
include facts

theorem IsAction.compress_eq {ρ} (h : IsAction Ω ρ) (hl : l ≠ 2) (hΩ : IsVarietyOver ∅ Ω) :
    ∀ᶠ σ in numberGalois, compress R (betti κ (ρ σ)) = κ.symm.mapMatrix (R.rep κ σ) := by
  obtain ⟨U, hU, unique⟩ := (facts l g Ω ∅ hl hΩ).1
  rw [algebraicOver_empty] at hU
  filter_upwards [h, hU] with σ h hσ
  rw [Summand.rep, ← ((unique σ hσ).1 _).1 (isTateMatrix l h.1 h.2), ← ofForms_map,
    show betti κ (ρ σ) = _ from (ofForms_map (component κ) _).symm]
  simp only [Summand.block, RingEquiv.mapMatrix_apply, Matrix.map_mul, Matrix.map_map, Function.comp_def,
    RingEquiv.symm_apply_apply]
  rfl

theorem eventually_det_ne_zero (hl : l ≠ 2) (hΩ : IsVarietyOver ∅ Ω) :
    ∀ᶠ σ in numberGalois, (κ.symm.mapMatrix (R.rep κ σ)).det ≠ 0 := by
  have h := (facts l g Ω ∅ hl hΩ).2.1
  rw [algebraicOver_empty] at h
  have : Continuous (R.block κ) := (continuous_const.matrix_mul (continuous_id.matrix_map
    ((continuous_algebraMap ℚ_[l] ℂ_[l]).comp continuous_subtype_val))).matrix_mul continuous_const
  simp only [← RingEquiv.map_det, map_ne_zero]
  refine ((this.matrix_det.tendsto 1).comp h).eventually_ne ?_
  simp [Summand.block, ← Matrix.map_mul, R.proj_mul_incl]

variable (core : MumfordTateTateForms.CoreGen) (hl : l ≠ 2) (hl' : l' ≠ 2) (hΩ : IsVarietyOver ∅ Ω)
include core hl hl' hΩ

theorem isFull_of_isFull (full : IsFull numberGalois (R.rep κ)) : IsFull numberGalois (R.rep κ') := by
  obtain ⟨ρ, h⟩ := exists_isAction hΩ
  have := ((h.specialises κ' κ core).map (compress R ∘ₗ ofForms.toLinearMap)
    (h.compress_eq κ' R facts hl' hΩ) (h.compress_eq κ R facts hl hΩ)).isFull (isFull_map κ.symm full)
  simpa only [← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply] using isFull_map κ' this

theorem isLinked_of_isLinked (R' : Summand Ω r) (τ : ℂ ≃+* ℂ)
    (link : IsLinked numberGalois (R.rep κ) fun σ => R'.rep κ (τ⁻¹ * σ * τ)) :
    IsLinked numberGalois (R.rep κ') fun σ => R'.rep κ' (τ⁻¹ * σ * τ) := by
  obtain ⟨ρ, h⟩ := exists_isAction hΩ
  obtain ⟨Ω', w, hw⟩ := exists_isConjugate τ hΩ.1
  obtain ⟨v, hvw, hwv, hv⟩ := hw.exists_inverse
  let S := compress R' (betti κ v * betti κ' w)
  let T := compress R' (betti κ' v * betti κ w)
  have key (u) : compress R' (betti κ v * betti κ' (w * u * v) * betti κ w) =
      S * compress R' (betti κ' u) * T := by
    rw [← compress_mul R' (.inl (commute_betti κ κ' R' hw hvw)),
      ← compress_mul R' (.inr (commute_betti κ' κ R' hw hvw))]
    simp only [map_mul, mul_assoc]
  have inv : S * T = 1 := by
    simpa only [mul_one, hwv, map_one, ← map_mul, hvw, compress_apply, Matrix.mul_one, R'.proj_mul_incl]
      using (key 1).symm
  have special : Specialises ℂ numberGalois
      (fun σ => (κ.symm.mapMatrix (R.rep κ σ), κ.symm.mapMatrix (R'.rep κ (τ⁻¹ * σ * τ))))
      fun σ => (κ'.symm.mapMatrix (R.rep κ' σ), S * κ'.symm.mapMatrix (R'.rep κ' (τ⁻¹ * σ * τ)) * T) := by
    refine (h.specialises_pair κ κ' core (h.conj hw hv hwv)).map
      ((compress R).prodMap (compress R' ∘ₗ .mulLeftRight ℂ (betti κ v, betti κ w))) ?_ ?_
    · filter_upwards [h.compress_eq κ R facts hl hΩ,
        (tendsto_conj τ).eventually (h.compress_eq κ R' facts hl hΩ)] with σ h₁ h₂
      refine Prod.ext h₁ ((congrArg (compress R') ?_).trans h₂)
      change betti κ v * betti κ (w * _ * v) * betti κ w = _
      rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, hvw, one_mul, mul_assoc _ v, hvw, mul_one]
    · filter_upwards [h.compress_eq κ' R facts hl' hΩ,
        (tendsto_conj τ).eventually (h.compress_eq κ' R' facts hl' hΩ)] with σ h₁ h₂
      exact Prod.ext h₁ ((key _).trans (by rw [h₂]))
  have := isLinked_of_conj inv <| special.isLinked ((eventually_det_ne_zero κ R facts hl hΩ).and
    ((tendsto_conj τ).eventually (eventually_det_ne_zero κ R' facts hl hΩ)))
    ((eventually_det_ne_zero κ' R facts hl' hΩ).and <| by
      simpa only [det_mul_right_comm S _ T, inv, one_mul] using
        (tendsto_conj τ).eventually (eventually_det_ne_zero κ' R' facts hl' hΩ)) (isLinked_map κ.symm link)
  simpa only [← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply] using isLinked_map κ' this

omit hl hl' hΩ in
theorem independentOfPrime_of_core : IndependentOfPrime :=
  fun _ _ _ _ κ κ' _ _ _ R hl hl' _ hΩ full => ⟨isFull_of_isFull κ κ' R facts core hl hl' hΩ full,
    fun R' τ _ => isLinked_of_isLinked κ κ' R facts core hl hl' hΩ R' (τ ^ 1)⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Prime
