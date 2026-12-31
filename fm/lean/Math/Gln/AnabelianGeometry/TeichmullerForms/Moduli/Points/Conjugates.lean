import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Points
open Transfer Function
open scoped Pointwise

variable {A K L : Type} [CommRing A] [Algebra Qbar A] [Field K] [Algebra Qbar K] [Field L] [Algebra Qbar L]

theorem isLocallyConstant_apply (X : IntermediateField Qbar K) [Algebra.IsAlgebraic X K] (a : K) :
    IsLocallyConstant fun σ : K ≃ₐ[X] K => σ a := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have : ContinuousSMul (K ≃ₐ[X] K) K := continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  exact (IsLocallyConstant.iff_continuous _).2 (continuous_id.smul (continuous_const (y := a)))

theorem exists_conjugate (X : IntermediateField Qbar K) [IsGalois X K] {w w' : Point K}
    (h : ∀ a ∈ X, w a = w' a) : ∃ σ : K ≃ₐ[X] K, ∀ a ∈ w.ring, σ a ∈ w'.ring ∧ w' (σ a) = w a := by
  obtain ⟨B, hB⟩ : ∃ B : Subring K, ∀ b, b ∈ B ↔ ∀ σ : K ≃ₐ[X] K, σ b ∈ w.ring ∧ σ b ∈ w'.ring :=
    ⟨⨅ σ : K ≃ₐ[X] K, (w.ring.toSubring ⊓ w'.ring.toSubring).comap (σ : K →+* K), fun _ => Subring.mem_iInf⟩
  have hσ (σ : K ≃ₐ[X] K) (c) : σ (algebraMap Qbar K c) = algebraMap Qbar K c := (σ.restrictScalars Qbar).commutes c
  have : IsInvariantSubring (K ≃ₐ[X] K) B := ⟨fun σ b hb => (hB _).2 fun τ => (hB b).1 hb (τ * σ)⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (K ≃ₐ[X] K) B := continuousSMul_iff_stabilizer_isOpen.2 fun b =>
    Subgroup.isOpen_mono (fun _ h => Subtype.ext h) (stabilizer_isOpen_of_isIntegral b.1)
  have : Algebra.IsInvariant (FixedPoints.subring B (K ≃ₐ[X] K)) B (K ≃ₐ[X] K) := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  have H (v : Point K) (hv : ∀ b ∈ B, b ∈ v.ring) : ∃ I : Ideal B, I.IsPrime ∧ ∀ b, b ∈ I ↔ v b = 0 :=
    ⟨_, RingHom.ker_isPrime ((v.eval _ le_rfl).toRingHom.comp ((RingHom.id K).restrict B v.subalgebra hv)),
      fun _ => .rfl⟩
  obtain ⟨I, _, hI⟩ := H w fun b hb => ((hB b).1 hb 1).1
  obtain ⟨J, _, hJ⟩ := H w' fun b hb => ((hB b).1 hb 1).2
  obtain ⟨σ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := FixedPoints.subring B (K ≃ₐ[X] K)) (G := K ≃ₐ[X] K) I J <| Ideal.ext fun b => by
      obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := X) b.1.1).2
        fun σ => congrArg Subtype.val (b.2 σ)
      exact (hI b).trans (h b.1.1 (ha ▸ a.2) ▸ (hJ b).symm)
  have hv (b) (hb : b ∈ B) : w' (σ b) = w b := by
    have hc : algebraMap Qbar K (w b) ∈ B := (hB _).2 fun τ => by simp only [hσ, Point.algebraMap_mem, and_self]
    have : w' (σ (b - algebraMap Qbar K (w b))) = 0 :=
      (hJ _).1 <| Ideal.smul_mem_pointwise_smul σ _ I <| (hI ⟨_, sub_mem hb hc⟩).2 <|
        (w.value_sub ((hB b).1 hb 1).1 (w.algebraMap_mem _)).trans (by simp)
    rwa [map_sub, hσ, w'.value_sub ((hB b).1 hb σ).2 (w'.algebraMap_mem _), w'.value_algebraMap, sub_eq_zero] at this
  refine ⟨σ, fun a ha => ?_⟩
  have hf := (isLocallyConstant_apply X a).range_finite
  obtain ⟨c, hc⟩ := ((hf.image w).union (hf.image w')).exists_notMem
  have hi (v : Point K) {f} (h : v f ≠ c) : (f - algebraMap Qbar K c)⁻¹ ∈ v.ring :=
    (v.ring.mem_or_inv_mem _).elim (fun hf => v.inv_mem <| by
      rwa [v.value_sub (by simpa using add_mem hf (v.algebraMap_mem c)) (v.algebraMap_mem c), v.value_algebraMap,
        sub_ne_zero]) id
  have he := hv (a - algebraMap Qbar K c)⁻¹ <| (hB _).2 fun τ => by
    rw [map_inv₀, map_sub, hσ]
    exact ⟨hi w fun h => hc (.inl ⟨_, ⟨τ, rfl⟩, h⟩), hi w' fun h => hc (.inr ⟨_, ⟨τ, rfl⟩, h⟩)⟩
  rw [map_inv₀, w.value_inv, w'.value_inv, inv_inj, map_sub, hσ, w.value_sub ha (w.algebraMap_mem c),
    w.value_algebraMap] at he
  have hm : σ a ∈ w'.ring := by
    simpa using add_mem (w'.mem_of_value_ne_zero (he.trans_ne (sub_ne_zero.2 fun h => hc (.inl ⟨_, ⟨1, rfl⟩, h⟩))))
      (w'.algebraMap_mem c)
  exact ⟨hm, by rwa [w'.value_sub hm (w'.algebraMap_mem c), w'.value_algebraMap, sub_left_inj] at he⟩

theorem exists_algEquiv_comp [IsAlgClosed K] [IsAlgClosed L] {η : A →ₐ[Qbar] K} {η' : A →ₐ[Qbar] L}
    (h : Injective η ∧ Algebra.IsAlgebraic η.range K) (h' : Injective η' ∧ Algebra.IsAlgebraic η'.range L) :
    ∃ σ : K ≃ₐ[Qbar] L, σ.toAlgHom.comp η = η' := by
  have : IsAlgClosure η.range K := ⟨‹_›, h.2⟩
  have : IsAlgClosure η'.range L := ⟨‹_›, h'.2⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃+* L, ∀ a, σ (η a) = η' a :=
    ⟨_, fun a => (IsAlgClosure.equivOfEquiv_algebraMap K L
      ((AlgEquiv.ofInjective η h.1).symm.trans (.ofInjective η' h'.1)).toRingEquiv (AlgEquiv.ofInjective η h.1 a)).trans
      (congrArg η' ((AlgEquiv.ofInjective η h.1).symm_apply_apply a))⟩
  exact ⟨.ofRingEquiv (f := σ) fun c => by simpa using hσ (algebraMap Qbar A c), AlgHom.ext hσ⟩

variable (A) in
theorem exists_geometricGenericPoint [IsDomain A] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K)
    (_ : Algebra Qbar K) (η : A →ₐ[Qbar] K), Injective η ∧ Algebra.IsAlgebraic η.range K := by
  let K := AlgebraicClosure (FractionRing A)
  let η := IsScalarTower.toAlgHom Qbar A K
  have hη : Injective η := (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have := Algebra.IsAlgebraic.trans A (FractionRing A) K
  exact ⟨K, _, inferInstance, Algebra.charZero_of_charZero Qbar K, _, η, hη,
    .ringHom_of_comp_eq (AlgEquiv.ofInjective η hη) (RingHom.id K) (AlgEquiv.injective _) surjective_id rfl⟩

theorem exists_finite_centre [Algebra.FiniteType Qbar A] (η : A →ₐ[Qbar] K) : ∃ S : Set K, S.Finite ∧
    ∀ w : Point K, S ⊆ w.ring → ∃ t : A →ₐ[Qbar] Qbar, ∀ a, η a ∈ w.ring ∧ w (η a) = t a := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType Qbar A›
  refine ⟨η '' s, s.finite_toSet.image _, fun w h => ?_⟩
  have h (a) : η a ∈ w.subalgebra :=
    Algebra.adjoin_le (S := w.subalgebra.comap η) (fun a ha => h ⟨a, ha, rfl⟩) (hs.ge trivial)
  exact ⟨(w.eval _ le_rfl).comp (η.codRestrict _ h), fun a => ⟨h a, rfl⟩⟩

theorem exists_centre_ne_zero [Algebra.FiniteType Qbar A] {η : A →ₐ[Qbar] K} {b : A} (hb : η b ≠ 0) {T : Set K}
    (hT : T.Finite) : ∃ (w : Point K) (t : A →ₐ[Qbar] Qbar), (∀ a, η a ∈ w.ring ∧ w (η a) = t a) ∧ t b ≠ 0 ∧
      T ⊆ w.ring := by
  obtain ⟨S, hS, h⟩ := exists_finite_centre η
  obtain ⟨w, hw⟩ := Point.exists_general ((hS.union hT).insert (η b))
  obtain ⟨t, ht⟩ := h w fun f hf => (hw f (.inr (.inl hf))).1
  exact ⟨w, t, ht, (ht b).2 ▸ (hw _ (.inl rfl)).2 hb, fun f hf => (hw f (.inr (.inr hf))).1⟩

theorem mem_of_isIntegral {R : Subalgebra Qbar K} [IsIntegrallyClosed R] {f : K}
    (h : f ∈ IntermediateField.adjoin Qbar (R : Set K)) (hf : IsIntegral R f) : f ∈ R := by
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 h
  rw [Algebra.adjoin_eq] at ha hb
  obtain ⟨φ⟩ : Nonempty (FractionRing R →ₐ[R] K) :=
    ⟨IsFractionRing.liftAlgHom (g := Algebra.ofId R K) Subtype.val_injective⟩
  obtain ⟨x, hx⟩ : ∃ x, φ x = a / b := ⟨algebraMap R _ ⟨a, ha⟩ / algebraMap R _ ⟨b, hb⟩, by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl⟩
  rw [← hx] at hf ⊢
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff φ φ.injective).1 hf)
  exact (φ.commutes c).symm ▸ c.2

end MainClauses.AnabelianReciprocity.Forms.Moduli.Points
