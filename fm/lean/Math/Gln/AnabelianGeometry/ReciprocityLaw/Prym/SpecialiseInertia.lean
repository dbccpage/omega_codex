import Gln.AnabelianGeometry.ReciprocityLaw.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseGauss
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.RankOneClosure

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
open NumberField Filter IntermediateField
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)

variable {K : Type} [Field K] [NumberField K] {v : Place K}

theorem exists_valuationSubring_of_isInertia {σ : GaloisGroup K} (hσ : IsInertia v σ) :
    ∃ O : ValuationSubring (AlgebraicClosure K), O ≠ ⊤ ∧ IsInertiaMap O σ ∧
      ∀ a ∉ v.asIdeal, ∀ c : AlgebraicClosure K, IsIntegral ℤ (algebraMap _ _ a * c) → c ∈ O := by
  obtain ⟨𝔓, _, hv, hσ⟩ := hσ
  obtain ⟨O, hO⟩ := exists_valuationSubring_centre (algebraMap _ (AlgebraicClosure K))
    RingOfIntegers.coe_injective 𝔓
  have hle (a : 𝓞 (AlgebraicClosure K)) : O.valuation a ≤ 1 :=
    (O.valuation_le_one_iff _).2 (hO a).1
  have hlt (a) (ha : a ∈ 𝔓) : O.valuation a < 1 := (hle a).lt_of_ne fun h => (hO a).2.1 h ha
  refine ⟨O, fun htop => ?_, fun y hy => ?_, fun a ha c hc => ?_⟩
  · obtain ⟨a, ha, h₀⟩ := 𝔓.ne_bot_iff.1 (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot 𝔓)
    exact (O.mem_nonunits_iff_or.1 (hlt a ha)).elim (by simpa using h₀) fun h => h (htop ▸ trivial)
  · obtain ⟨a, b, hb, hab⟩ : ∃ a b : 𝓞 (AlgebraicClosure K), O.valuation b = 1 ∧ y * b = a := by
      have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
      have := NumberField.of_module_finite K K⟮y⟯
      let w : Place K⟮y⟯ := ⟨𝔓.under _, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
      obtain ⟨a, b, h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (AdjoinSimple.gen K y)
      let i := algebraMap (𝓞 K⟮y⟯) (𝓞 (AlgebraicClosure K))
      have hb : O.valuation (i b) = 1 := (hO _).2.2 b.2
      obtain h | h := h
      · exact ⟨i a, i b, hb, congrArg Subtype.val h⟩
      replace h : y * i a = i b := congrArg Subtype.val h
      refine ⟨i b, i a, (hle _).antisymm ?_, h⟩
      rw [← hb, ← h, map_mul]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hy)
    have h (a : 𝓞 (AlgebraicClosure K)) : O.valuation (σ a - a) < 1 := hlt _ (hσ a)
    have : O.valuation (σ a - a - (σ b - b) * y) < 1 := O.valuation.map_sub_lt (h a)
      (by simpa using mul_lt_one_of_lt_of_le (h b) ((O.valuation_le_one_iff _).2 hy))
    rwa [show σ a - a - (σ b - b) * y = (σ y - y) * σ b by rw [← hab, map_mul]; ring, map_mul,
      O.valuation.map_eq_of_sub_lt ((h b).trans_eq hb.symm), hb, mul_one] at this
  · have h₁ : O.valuation (algebraMap _ _ a) = 1 :=
      (hO (algebraMap _ _ a)).2.2 (mt (𝔓.mem_of_liesOver v.asIdeal a).2 ha)
    have h₂ : O.valuation (algebraMap _ _ a * c) ≤ 1 := hle ⟨_, hc⟩
    rwa [map_mul, h₁, one_mul, O.valuation_le_one_iff] at h₂

theorem eventually_exists_valuationSubring (S : Finset (AlgebraicClosure K)) :
    ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ →
      ∃ O : ValuationSubring (AlgebraicClosure K), O ≠ ⊤ ∧ IsInertiaMap O σ ∧ ∀ c ∈ S, c ∈ O := by
  have := IsLocalization.isAlgebraic K (nonZeroDivisors (𝓞 K))
  have := Algebra.IsAlgebraic.trans (𝓞 K) K (AlgebraicClosure K)
  obtain ⟨a, h₀, ha⟩ := Algebra.IsAlgebraic.exists_integral_multiples (𝓞 K) S
  filter_upwards [(Ideal.finite_factors (I := Ideal.span {a})
    (by simpa using h₀)).eventually_cofinite_notMem] with v hv σ hσ
  obtain ⟨O, htop, hO, hmem⟩ := exists_valuationSubring_of_isInertia hσ
  exact ⟨O, htop, hO, fun c hc => hmem a (by simpa using hv) c
    (Algebra.smul_def a c ▸ isIntegral_trans (R := ℤ) _ (ha c hc))⟩

variable {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra κ Ω]

theorem mem_span_iff_valuation_le {O : ValuationSubring κ} {R : ValuationSubring Ω}
    (h : ∀ c, algebraMap κ Ω c ∈ R ↔ c ∈ O) (a b : O) :
    a ∈ Ideal.span {b} ↔ R.valuation (algebraMap κ Ω a) ≤ R.valuation (algebraMap κ Ω b) := by
  have e : O.valuation.IsEquiv (R.valuation.comap (algebraMap κ Ω)) :=
    Valuation.isEquiv_of_val_le_one fun c => by simp [ValuationSubring.valuation_le_one_iff, h]
  refine .trans ?_ (e a b)
  simp [O.valuation_le_iff, Ideal.mem_span_singleton', Subtype.ext_iff]

theorem isGalois_of_isAlgClosed [CharZero κ] [IsAlgClosed Ω] (h : Algebra.IsAlgebraic κ Ω) :
    IsGalois κ Ω :=
  have : IsAlgClosure κ Ω := ⟨‹_›, h⟩
  {}

variable [IsAlgClosed κ] [CharZero κ]

theorem IsGauss.rankOne [Algebra k κ] [Algebra k Ω] [IsScalarTower k κ Ω] {I : Type} {t : I → Ω}
    {O : ValuationSubring k} {R : ValuationSubring Ω} (h : IsGauss O t R)
    (ht : IsTranscendenceBasis k t) (hO : PadicSections.V.ClosedRk1 k O) :
    PadicSections.V.ClosedRk1 κ (R.comap (algebraMap κ Ω)) := by
  obtain ⟨_, -, htop, -, hrank⟩ := hO
  have hA (c) : algebraMap κ Ω c ∈ R ↔ c ∈ R.comap (algebraMap κ Ω) := .rfl
  generalize R.comap (algebraMap κ Ω) = A at hA
  have hval (a : A) : ∃ c : O, R.valuation (algebraMap κ Ω a) = R.valuation (algebraMap k Ω c) := by
    obtain ⟨S, hS⟩ := exists_finset_values ht (algebraMap κ Ω a)
    obtain ⟨c, -, hc⟩ := hS O R h
    refine ⟨⟨c, ?_⟩, hc⟩
    rw [← h.const_mem, ← R.valuation_le_one_iff, ← hc, R.valuation_le_one_iff, hA]
    exact a.2
  choose c hc using hval
  refine ⟨‹_›, ‹_›, fun e => htop (eq_top_iff.2 fun a _ => ?_), PadicSections.V.TowRedPtC_res A,
    fun a ha b hb => (hrank (c a) (fun e => ha (by simpa [e] using hc a)) (c b) ?_).imp fun n hn => ?_⟩
  · rw [← h.const_mem, IsScalarTower.algebraMap_apply k κ Ω, hA, e]
    trivial
  · rwa [O.valuation_lt_one_iff, ← ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ h.const_mem, ← hc, ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ hA,
      ← A.valuation_lt_one_iff]
  · rw [mem_span_iff_valuation_le h.const_mem] at hn
    simpa [mem_span_iff_valuation_le hA, hc] using hn

omit [IsAlgClosed κ] [CharZero κ] in
theorem IsGauss.line [Algebra k κ] [Algebra k Ω] [IsScalarTower k κ Ω] {I : Type} {b : I → κ}
    {x : Ω} {O : ValuationSubring k} {R : ValuationSubring Ω} (hb : IsTranscendenceBasis k b)
    (h : IsGauss O (Sum.elim (fun _ : Unit => x) (algebraMap κ Ω ∘ b)) R) :
    ProPGrothendieck.SurfaceActionWeightCriterion.LiesOverGaussPoint (R.comap (algebraMap κ Ω)) x R := by
  refine ⟨fun _ => .rfl, fun a ha => ((R.valuation_le_one_iff _).2
    (sub_mem (h.var_mem (.inl ())) ha)).eq_of_not_lt fun hlt => ?_⟩
  have : AlgebraicIndependent k (Sum.elim (fun _ : Unit => a) b) :=
    .of_comp (IsScalarTower.toAlgHom k κ Ω) <| h.algebraicIndependent <|
      Sum.forall.2 ⟨fun _ => (R.valuation.map_sub_swap _ _).trans_lt hlt, by simp⟩
  exact (AlgebraicIndependent.sumElim_iff.1 this).2.transcendental () (hb.isAlgebraic.isAlgebraic a)

theorem exists_inertia_lifts [IsAlgClosed Ω] (ι : AlgebraicClosure K →+* κ) {x : Ω}
    (hx : IsTranscendenceBasis κ fun _ : Unit => x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra L Ω) (_ : IsGalois L Ω)
      (r : (Ω ≃ₐ[L] Ω) →* GaloisGroup K),
      (∀ γ y, algebraMap κ Ω (ι (r γ y)) = γ (algebraMap κ Ω (ι y))) ∧
      (∀ γ : Ω ≃ₐ[L] Ω, ∃ g : RingAut κ, ∀ c, γ (algebraMap κ Ω c) = algebraMap κ Ω (g c)) ∧
      ∀ c : Finset κ, ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ →
        ∃ (A : ValuationSubring κ) (R : ValuationSubring Ω) (τ : Ω ≃ₐ[L] Ω),
          (c : Set κ) ⊆ A ∧ PadicSections.V.ClosedRk1 κ A ∧ ProPGrothendieck.SurfaceActionWeightCriterion.LiesOverGaussPoint A x R ∧ IsInertiaMap R τ ∧ r τ = σ := by
  classical
  let _ := ι.toAlgebra
  let _ := ((algebraMap κ Ω).comp ι).toAlgebra
  let _ := (ι.comp (algebraMap K _)).toAlgebra
  let _ := ((algebraMap κ Ω).comp (algebraMap K κ)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) κ := .of_algebraMap_eq' rfl
  have : IsScalarTower K (AlgebraicClosure K) Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower (AlgebraicClosure K) κ Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower K κ Ω := .of_algebraMap_eq' rfl
  obtain ⟨I, b, hb⟩ := exists_isTranscendenceBasis' K κ
  have hb' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff K (AlgebraicClosure K)).1 hb
  let t := Sum.elim (fun _ : Unit => x) (algebraMap κ Ω ∘ b)
  have ht : IsTranscendenceBasis (AlgebraicClosure K) t := hb'.sumElim_comp hx
  let L := adjoin K (Set.range t)
  have : IsGalois L Ω := isGalois_of_isAlgClosed (hb.sumElim_comp hx).isAlgebraic_field
  let r : (Ω ≃ₐ[L] Ω) →* GaloisGroup K := (AlgEquiv.restrictNormalHom (AlgebraicClosure K)).comp
    (.mk' (AlgEquiv.restrictScalars K) fun _ _ => rfl)
  have hr (γ y) : algebraMap _ Ω (r γ y) = γ (algebraMap _ Ω y) :=
    (γ.restrictScalars K).restrictNormal_commutes _ y
  refine ⟨L, _, _, inferInstance, r, hr, fun γ => ?_, fun c => ?_⟩
  · have := isGalois_of_isAlgClosed hb.isAlgebraic_field
    have hle : adjoin K (Set.range b) ≤ L.comap (IsScalarTower.toAlgHom K κ Ω) :=
      adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => subset_adjoin K _ ⟨.inr i, rfl⟩)
    let γ' : Ω ≃ₐ[adjoin K (Set.range b)] Ω :=
      .ofRingEquiv (f := γ.toRingEquiv) fun a => γ.commutes ⟨_, hle a.2⟩
    exact ⟨(γ'.restrictNormal κ).toRingEquiv, fun c => (γ'.restrictNormal_commutes κ c).symm⟩
  choose S hS using fun a => exists_finset_values ht (algebraMap κ Ω a)
  filter_upwards [eventually_exists_valuationSubring (c.biUnion S)] with v hv σ hσ
  obtain ⟨O, htop, hO, hmem⟩ := hv σ hσ
  obtain ⟨R, hR⟩ := exists_isGauss ht.1 O
  obtain ⟨s, hsC, hsX⟩ := exists_extension ht σ.toRingEquiv
  let N := adjoin (AlgebraicClosure K) (Set.range t)
  have hle : L ≤ N.restrictScalars K := adjoin_le_iff.2 (subset_adjoin (AlgebraicClosure K) _)
  obtain ⟨τ, hτ, hτs⟩ := ProPGrothendieck.SenTheoryCharts.exists_inertia_lift R (extendScalars hle)
    (.ofRingEquiv (f := s) fun z => ProPGrothendieck.ringEquiv_fixes_adjoin_of_fixes_generators s _
      (fun a : K => (hsC _).trans (congrArg _ (σ.commutes a))) (Set.forall_mem_range.2 hsX) z.1 z.2)
    fun z hz => hR.inertia (s : Ω →+* Ω) (fun a ha => by
      rw [RingHom.coe_coe, hsC, ← map_sub, ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ hR.const_mem]
      exact hO a ha) hsX hz
  refine ⟨_, R, τ, fun a ha => ?_, hR.rankOne ht (PadicSections.G.ReductionWithoutDefect.closedRk1_of_ne_top O htop), hR.line hb', hτ,
    AlgEquiv.ext fun y => (algebraMap _ Ω).injective <|
      (hr τ y).trans ((hτs _ (N.algebraMap_mem y)).trans (hsC y))⟩
  obtain ⟨y, hy, he⟩ := hS a O R hR
  change algebraMap κ Ω a ∈ R
  rw [← R.valuation_le_one_iff, he, R.valuation_le_one_iff, hR.const_mem]
  exact hmem y (Finset.mem_biUnion.2 ⟨a, ha, hy⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
