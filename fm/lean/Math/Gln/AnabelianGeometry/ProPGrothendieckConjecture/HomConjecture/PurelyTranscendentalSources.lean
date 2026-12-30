import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {K Θ Ω : Type} [Field K] [Field Θ] [Field Ω] [Algebra K Θ] [Algebra K Ω] [Algebra Θ Ω] [IsScalarTower K Θ Ω] [IsAlgClosed Θ]
theorem mvE : ∃ e : algebraicClosure K Θ ≃ₐ[K] algebraicClosure K Ω, ∀ x, (e x : Ω) = algebraMap Θ Ω x :=
  ⟨((algebraicClosure K Θ).equivMap (IsScalarTower.toAlgHom K Θ Ω)).trans (equivOfEq (algebraicClosure.map_eq_of_algebraicClosure_eq_bot K
    (eq_bot_of_isAlgClosed_of_isAlgebraic _))), fun _ => rfl⟩
theorem mvA {x : Ω} (h : IsAlgebraic (algebraicClosure K Ω) x) : IsAlgebraic K x := h.restrictScalars K
theorem mvX (Θ : Type) [Field Θ] (n : ℕ) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Θ Ω) (t : Fin n → Ω), IsAlgClosed Ω ∧ IsTranscendenceBasis Θ t :=
  ⟨AlgebraicClosure (FractionRing (MvPolynomial (Fin n) Θ)), _, _, _, inferInstance,
    have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin n) Θ)) (nonZeroDivisors (MvPolynomial (Fin n) Θ))
    ((IsTranscendenceBasis.mvPolynomial (Fin n) Θ).algebraMap_comp (A := FractionRing (MvPolynomial (Fin n) Θ))).algebraMap_comp⟩
theorem mvS [IsAlgClosed Ω] {n : ℕ} {t : Fin n → Ω} (h : IsTranscendenceBasis Θ t) {S : Set Θ} {M : IntermediateField K Θ} {L : IntermediateField K Ω} [Algebra.IsAlgebraic M Θ]
    (m : adjoin K S = M) (l : L = adjoin K (algebraMap Θ Ω '' S ∪ Set.range t)) : ∃ (_ : Algebra.IsAlgebraic L Ω) (ρ : (Ω ≃ₐ[L] Ω) →* Θ ≃ₐ[M] Θ), Algebra.trdeg K L = Algebra.trdeg K M + n ∧
      Continuous ρ ∧ Function.Surjective ρ ∧ ∀ s z, algebraMap Θ Ω (ρ s z) = s (algebraMap Θ Ω z) := by
  have le : M ≤ L.comap (IsScalarTower.toAlgHom K Θ Ω) := m.ge.trans (adjoin_le_iff.2 fun x o => l.ge (subset_adjoin _ _ (.inl ⟨x, o, rfl⟩)))
  let := (((algebraMap Θ Ω).comp (algebraMap M Θ)).codRestrict L fun x => le x.2).toAlgebra
  have : IsScalarTower M L Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure M Θ := ⟨‹_›, ‹_›⟩
  have al : Algebra.IsAlgebraic L Ω := ⟨fun x => by
    have a : Algebra.adjoin Θ (Set.range t) ≤ ((algebraicClosure L Ω).toSubfield.toIntermediateField (K := Θ) fun c => mem_algebraicClosure_iff.2
      (((Algebra.IsAlgebraic.isAlgebraic (R := M) c).algebraMap (A := Ω)).tower_top L)).toSubalgebra :=
      Algebra.adjoin_le fun y o => (algebraicClosure L Ω).algebraMap_mem ⟨y, l.ge (subset_adjoin _ _ (.inr o))⟩
    exact mvA ((h.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le a)⟩
  let ρ : (Ω ≃ₐ[L] Ω) →* Θ ≃ₐ[M] Θ := (AlgEquiv.restrictNormalHom Θ).comp ⟨⟨(·.restrictScalars M), rfl⟩, fun _ _ => rfl⟩
  have r : ∀ s z, algebraMap Θ Ω (ρ s z) = s (algebraMap Θ Ω z) := fun s => (s.restrictScalars M).restrictNormal_commutes Θ
  refine ⟨al, ρ, ?_, continuous_of_continuousAt_one ρ fun W w => ?_, fun σ => ?_, r⟩
  · have a := trdeg_add_eq K L (A := Ω)
    have b := trdeg_add_eq K M (A := Θ)
    rw [trdeg_eq_zero (R := L), add_zero] at a
    rw [trdeg_eq_zero (R := M), add_zero] at b
    rw [a, b, ← trdeg_add_eq K Θ, ← h.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  · rw [map_one] at w
    obtain ⟨F, f, w⟩ := (krullTopology_mem_nhds_one_iff ..).1 w
    let b := Module.finBasis M F
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := L) (algebraMap Θ Ω (b i))).mem_nhds (one_mem _)) fun s o => w fun y => ?_)
    exact LinearMap.congr_fun (b.ext (f₁ := (ρ s).toLinearMap ∘ₗ F.val.toLinearMap) (f₂ := F.val.toLinearMap) fun i => (algebraMap Θ Ω).injective ((r s _).trans (o i))) y
  let := (MvPolynomial.aeval (R := Θ) t).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin n) Θ) Ω).2 h.1
  have : IsAlgClosure (MvPolynomial (Fin n) Θ) Ω := ⟨‹_›, ⟨fun x => (h.isAlgebraic.isAlgebraic x).ringHom_of_comp_eq h.1.aevalEquiv.symm (RingHom.id Ω) h.1.aevalEquiv.symm.injective
    (RingHom.ext (h.1.aevalEquiv.surjective.forall.2 fun q => (congrArg (algebraMap _ Ω) (h.1.aevalEquiv.symm_apply_apply q)).trans (h.1.algebraMap_aevalEquiv q).symm))⟩⟩
  obtain ⟨τ, e⟩ : ∃ τ : Ω ≃+* Ω, ∀ q, τ (algebraMap _ Ω q) = algebraMap _ Ω (MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv q) := ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _⟩
  have e1 : ∀ z, τ (algebraMap Θ Ω z) = algebraMap Θ Ω (σ z) := fun z => by simpa [RingHom.algebraMap_toAlgebra] using e (.C z)
  have e2 : ∀ i, τ (t i) = t i := fun i => by simpa [RingHom.algebraMap_toAlgebra] using e (.X i)
  have e3 : L ≤ (RingHom.eqLocusField τ.toRingHom (.id Ω)).toIntermediateField fun c => by
      rw [IsScalarTower.algebraMap_apply K Θ Ω]; exact (e1 _).trans (congrArg _ ((σ.restrictScalars K).commutes c)) := l.le.trans (adjoin_le_iff.2 (by
    rintro _ (⟨x, o, rfl⟩ | ⟨i, rfl⟩)
    exacts [(e1 x).trans (congrArg _ (σ.commutes ⟨x, m.le (subset_adjoin _ _ o)⟩)), e2 i]))
  exact ⟨.ofRingEquiv (f := τ) fun x => e3 x.2, AlgEquiv.ext fun z => (algebraMap Θ Ω).injective ((r _ z).trans (e1 z))⟩
end ProPGrothendieck
