import Gln.AnabelianGeometry.TeichmullerForms.Moduli.GaloisCurve
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.ProfiniteGalois
open Rigidity MulAction
open scoped Pointwise

variable {Γ K : Type} (F : Type) {E : Type} [Group Γ] [Field K] [Field F] [Field E] [Algebra F E] [MulSemiringAction Γ E]

theorem isIntegral_and_splits [Algebra.IsInvariant F E Γ] {y : E} (h : (orbit Γ y).Finite) :
    IsIntegral F y ∧ ((minpoly F y).map (algebraMap F E)).Splits := by
  have := h.fintype
  let f : Polynomial E := ∏ z : orbit Γ y, (.X - .C z.1)
  have hf (γ : Γ) : γ • f = f := Finset.smul_prod'.trans <| Fintype.prod_equiv (toPerm γ) _ _ fun z => by simp [smul_sub]
  have hm : f.Monic := Polynomial.monic_prod_X_sub_C _ _
  obtain ⟨f₀, h₀, -, hm₀⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts f).2 fun n => Algebra.IsInvariant.isInvariant (A := F) _
      fun γ : Γ => by rw [← Polynomial.coeff_smul, hf]) hm
  have hy : f₀.aeval y = 0 := by
    rw [← Polynomial.eval_map_algebraMap, h₀, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨y, mem_orbit_self y⟩) (by simp)
  exact ⟨⟨f₀, hm₀, hy⟩, .of_dvd (g := f) (.prod fun _ _ => .X_sub_C _) hm.ne_zero
    (h₀ ▸ Polynomial.map_dvd _ (minpoly.dvd _ _ hy))⟩

variable {F} in
theorem isGaloisGroup [Algebra K E] [Nonempty (Place K E)] (free : ∀ (v : Place K E) (γ : Γ), γ • v.ring = v.ring → γ = 1)
    (h : ∀ y, y ∈ Set.range (algebraMap F E) ↔ ∀ γ : Γ, γ • y = y) : IsGaloisGroup Γ F E :=
  ⟨faithfulSMul_iff.2 fun γ hγ => free (Classical.arbitrary _) γ (smul_valuationSubring_eq_iff.2 (by simp [hγ])),
    ⟨fun γ f y => by simp [Algebra.smul_def, (h _).1 ⟨f, rfl⟩]⟩, ⟨fun y => (h y).2⟩⟩

theorem isGaloisGroup_fixedPoints [Algebra K E] [SMulCommClass Γ K E] [Nonempty (Place K E)]
    (free : ∀ (v : Place K E) (γ : Γ), γ • v.ring = v.ring → γ = 1) :
    IsGaloisGroup Γ (FixedPoints.intermediateField Γ : IntermediateField K E) E :=
  isGaloisGroup free fun y => ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

variable [IsGaloisGroup Γ F E]

theorem genus_of_free [IsAlgClosed K] [CharZero K] [Algebra K F] [Algebra K E] [IsScalarTower K F E] [IsFunctionField K F]
    [IsFunctionField K E] (free : ∀ (v : Place K E) (γ : Γ), γ • v.ring = v.ring → γ = 1) :
    (genus K E : ℤ) - 1 = Nat.card Γ * (genus K F - 1) := by
  obtain ⟨R, hR, h⟩ := riemannHurwitz K F E
  obtain rfl : R = 0 := Finsupp.ext fun w => by
    rw [hR, ramificationIndex_eq_card_stabilizer Γ, Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 (free w))]
    rfl
  rw [← IsGaloisGroup.card_eq_finrank Γ, map_zero] at h
  linarith

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [CharZero F]
  (hΓ : ∀ y : E, IsOpen (stabilizer Γ y : Set Γ))
include hΓ

theorem isGalois : IsGalois F E :=
  have : Normal F E := normal_iff.2 fun y =>
    have := Subgroup.quotient_finite_of_isOpen _ (hΓ y)
    isIntegral_and_splits F (Finite.of_equiv _ (orbitEquivQuotientStabilizer Γ y).symm)
  {}

variable {F} in
theorem exists_mem_smul_eq {N : Subgroup Γ} (hN : IsClosed (N : Set Γ)) (σ : E ≃ₐ[F] E)
    (h : ∀ y, (∀ γ ∈ N, γ • y = y) → σ y = y) : ∃ γ ∈ N, ∀ y, γ • y = σ y := by
  have := isGalois F hΓ
  have continuous := continuous_of_isOpen_stabilizer (MulSemiringAction.toAlgAut Γ F E) hΓ
  obtain ⟨γ, hγ, rfl⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨N.map _, continuous.isClosedMap _ hN⟩).le (x := σ)
    fun y => h y fun γ hγ => y.2 ⟨_, γ, hγ, rfl⟩
  exact ⟨γ, hγ, fun _ => rfl⟩

theorem exists_galoisEquiv : ∃ ψ : Γ ≃ₜ* (E ≃ₐ[F] E), ∀ γ y, ψ γ y = γ • y := by
  have := isGalois F hΓ
  have := IsGaloisGroup.faithful (G := Γ) (B := E) F
  let ψ := MulEquiv.ofBijective (MulSemiringAction.toAlgAut Γ F E) ⟨MulSemiringAction.toAlgEquiv_injective F E, fun σ =>
    (exists_mem_smul_eq hΓ (N := ⊤) isClosed_univ σ fun y hy =>
      (Algebra.IsInvariant.isInvariant (A := F) y (hy · trivial)).elim fun f e => e ▸ σ.commutes f).imp
        fun _ h => AlgEquiv.ext h.2⟩
  have h : Continuous ψ.toEquiv := continuous_of_isOpen_stabilizer ψ.toMonoidHom hΓ
  exact ⟨⟨ψ, h, h.continuous_symm_of_equiv_compact_to_t2⟩, fun _ _ => rfl⟩

variable [Algebra K E] (free : ∀ (v : Place K E) (γ : Γ), γ • v.ring = v.ring → γ = 1)
include free

theorem isUnramifiedCover : IsUnramifiedCover K F E :=
  let ⟨ψ, hψ⟩ := exists_galoisEquiv F hΓ
  killsInertia_of_mulEquiv ψ.toMulEquiv hψ fun w γ h => by simp [free w γ h]

theorem exists_galoisCurve [IsAlgClosed K] [CharZero K] [Algebra K F] [IsScalarTower K F E] [IsFunctionField K F] {g : ℕ}
    (hF : genus K F = g) {G : Type} [Group G] [Finite G] {π : Γ →* G} (hπ : Function.Surjective π)
    (closed : IsClosed (π.ker : Set Γ)) : ∃ (C : GaloisCurve K g G) (j : C.F →ₐ[K] E),
      (∀ γ f, j (π γ • f) = γ • j f) ∧ ∀ y, y ∈ j.range ↔ ∀ γ ∈ π.ker, γ • y = y := by
  have := isGalois F hΓ
  have := IsGaloisGroup.faithful (G := Γ) (B := E) F
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField F E, ∀ y, y ∈ L ↔ ∀ γ ∈ π.ker, γ • y = y :=
    ⟨FixedPoints.intermediateField π.ker, by simp⟩
  have same {γ γ' : Γ} (e : π γ = π γ') (y : L) : γ • y.1 = γ' • y.1 := by
    rw [← inv_smul_eq_iff, ← mul_smul]
    exact (hL y).1 y.2 _ (by simp [e])
  let _ : SMul Γ L := ⟨fun γ y => ⟨γ • y.1, (hL _).2 fun ν hν => (mul_smul ν γ y.1).symm.trans (same (by simpa) y)⟩⟩
  let _ : MulSemiringAction Γ L := { L.val.injective.distribMulAction L.val.toAddMonoidHom fun _ _ => rfl,
    L.val.injective.mulDistribMulAction L.val.toMonoidHom fun _ _ => rfl with }
  obtain ⟨_, act⟩ : ∃ _ : MulSemiringAction G L, ∀ γ (y : L), (π γ • y).1 = γ • y.1 :=
    ⟨.compHom L (π.liftOfSurjective hπ ⟨MulSemiringAction.toRingAut Γ L, fun γ hγ =>
      RingEquiv.ext fun y => Subtype.ext ((hL y).1 y.2 γ hγ)⟩), fun γ y => same (Function.surjInv_eq hπ _) y⟩
  have : IsGaloisGroup G F L := by
    refine ⟨faithfulSMul_iff.2 (hπ.forall.2 fun γ h => ?_),
      ⟨hπ.forall.2 fun γ f y => Subtype.ext (by simp [act, smul_comm γ])⟩, ⟨fun y h => ?_⟩⟩
    · obtain ⟨ν, hν, e⟩ := exists_mem_smul_eq hΓ closed (MulSemiringAction.toAlgEquiv F E γ) fun y hy =>
        (act γ ⟨y, (hL y).2 hy⟩).symm.trans (congrArg _ (h _))
      exact (eq_of_smul_eq_smul e : ν = γ) ▸ hν
    · exact (Algebra.IsInvariant.isInvariant (A := F) y.1 fun γ : Γ => by rw [← act, h]).imp fun _ => Subtype.ext
  have := IsGaloisGroup.finiteDimensional G F L
  have := IsFunctionField.of_finite K F L
  have := smulCommClass_constants K F L G
  have free' (v : Place K L) (γ : G) (h : γ • v.ring = v.ring) : γ = 1 :=
    (IsGaloisGroup.mulEquivAlgEquiv G F L).map_eq_one_iff.1 ((isUnramifiedCover F hΓ free).intermediateField L v _ h)
  exact ⟨⟨L, free', hF ▸ genus_of_free F free'⟩, L.val.restrictScalars K, act,
    fun y => .trans ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩ (hL y)⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.ProfiniteGalois
