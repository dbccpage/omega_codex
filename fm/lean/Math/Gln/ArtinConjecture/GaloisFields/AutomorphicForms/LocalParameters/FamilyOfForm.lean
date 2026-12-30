import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.RealStandardModule
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
set_option autoImplicit false
open Matrix NumberField NumberField.InfinitePlace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.InducedSatakeParameters

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {r : LocalCorrespondence.Rec}

theorem has_of_isC {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {P : ComplexParameter₅} (h : HasComplexParameter₂ a P) : Has a P := by
  obtain ⟨b, l, u, hW, rfl⟩ := h
  rw [← map_univ_sum]
  exact has_of_wt hW

theorem isC_of_weights {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l u} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) :
    HasComplexParameter₂ a (Finset.univ.val.map fun i => (l i, u i)) := ⟨b, l, u, h, map_univ_sum _⟩

theorem rec_wt {π : AutomorphicRepresentation.Rep F n} {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} (h : π.RecAt τ a) :
    ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u := by
  rcases ex_e τ with ⟨⟨e⟩⟩ | ⟨e, ce, he⟩
  · obtain ⟨b, l, u, -, -, -, hW, -⟩ := h.1 e
    exact ⟨b, l, u, hW⟩
  · obtain ⟨b, l, u, hW, -⟩ := h.2 e ce he
    exact ⟨b, l, u, hW⟩

theorem recR_standard_module_data {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
    {R : Set (GL (Fin n) ℝ → ℂ) → Prop} (h : ArchimedeanLanglandsParameter.IsRealParameterOf R a) : ∃ b l u e x, IsRealStandardData a b l u e x ∧
      R {f | f ∈ ArchimedeanLanglandsParameter.principalSeries (fun i => ArchimedeanLanglandsParameter.realQuasiCharacter (e i) (u i + l i / 2)) ∧
        ∀ i i', i'.val = i.val + 1 → 0 < l i → ArchimedeanLanglandsParameter.DiscreteSeriesBlockCondition i i' (l i) f} := by
  obtain ⟨b, l, u, e, x, hx, hW, hp, hR⟩ := h
  refine ⟨b, l, u, e, x, ⟨hx, hW, fun i => ⟨(hp i).1, fun hi => ?_, (hp i).2.2⟩⟩, hR⟩
  obtain ⟨i', h1, h2, h3⟩ := (hp i).2.1 hi
  exact ⟨i', h1, h2, by simpa using h3⟩

theorem exists_recAt_conjugate {π : AutomorphicRepresentation.Rep F n} {t : F →+* ℂ} (ht : ¬ ArchimedeanWeilGroup.IsRealEmbedding t) {a : Representation ℂ (ArchimedeanLanglandsParameter.W t) (Fin n → ℂ)}
    (h : π.RecAt t a) {P : ComplexParameter₅} (hP : Has a P) :
    ∃ a', π.RecAt (ComplexEmbedding.conjugate t) a' ∧ Has a' (cjP P) := by
  have ht' : ¬ ArchimedeanWeilGroup.IsRealEmbedding (ComplexEmbedding.conjugate t) := fun r => ht (ComplexEmbedding.isReal_conjugate_iff.1 r)
  have q : InfinitePlace.mk (ComplexEmbedding.conjugate t) = InfinitePlace.mk t := mk_conjugate_eq t
  rcases ex_e t with ⟨⟨e⟩⟩ | ⟨e, ce, he⟩
  · exact (not_real ht e).elim
  obtain ⟨b, l, u, hW, hR⟩ := h.2 e ce he
  obtain rfl := has_unique hP (has_of_wt hW)
  have mem : ∀ x : ArchimedeanLanglandsParameter.W (ComplexEmbedding.conjugate t), ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * x.1 * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit⁻¹ ∈ ArchimedeanLanglandsParameter.W t := fun x => by
    obtain ⟨z, hz, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding ht' x)
    rw [hz, ArchimedeanWeilGroup.WeilGroupStructure.j_mul, mul_inv_cancel_right]
    exact ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup t _
  let c : ArchimedeanLanglandsParameter.W (ComplexEmbedding.conjugate t) →* ArchimedeanLanglandsParameter.W t :=
    { toFun := fun x => ⟨_, mem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hW' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (a.comp c) b (fun i => -l i) u := by
    refine ⟨fun x z i hx => ?_, hW.2⟩
    obtain ⟨w, hw, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding ht' x)
    have hwz : (w : ℂ) = z := by
      have := (congrArg (fun q : (Quaternion ℝ)ˣ => q.val) hw).symm.trans hx
      exact Complex.ext (congrArg QuaternionAlgebra.re this) (congrArg QuaternionAlgebra.imI this)
    have e1 : (c x).1 = ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star w) := by
      show ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * x.1 * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit⁻¹ = _
      rw [hw, ArchimedeanWeilGroup.WeilGroupStructure.j_mul, mul_inv_cancel_right]
    show a (c x) (b i) = _
    rw [hW.1 (c x) (starRingEnd ℂ (w : ℂ)) i (by rw [e1]; rfl), complexCharacter_conj₄ _ _ w.ne_zero, hwz]
  have key : ∀ v (_ : v = InfinitePlace.mk t) (E : v.Completion ≃+* ℂ), Continuous E →
      (∀ y : F, E (algebraMap F _ y) = starRingEnd ℂ (t y)) →
      π.Receives (RamanujanSelberg.infinitePlaceEmbedding v E) (ArchimedeanLanglandsParameter.principalSeries fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l i) (u i)) := by
    rintro v rfl E cE hE
    have : E = e.trans starRingAut := RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ _ _ cE (Complex.continuous_conj.comp ce) fun y => by
      rw [hE]; exact congrArg (starRingEnd ℂ) (he y).symm
    rw [this]
    exact receives_conj π _ e l u hR
  refine ⟨a.comp c, ⟨fun e' => (not_real ht' e').elim, fun e' ce' he' => ⟨b, _, u, hW', key _ q e' ce' fun y => he' y⟩⟩, ?_⟩
  have e2 : cjP (Finset.univ.val.map fun i => (l i, u i)) = Finset.univ.val.map fun i => (-l i, u i) := by
    simp [cjP, Multiset.map_map, Function.comp_def]
  rw [e2]
  exact has_of_wt hW'

theorem ex_rep (hfl : AutomorphicRepresentation.FormLink) (f : RamanujanSelberg.Form F) (hs : ArtinGalois.Aut.Sph f.φ) : ∃ π, RepOf f π := by
  obtain ⟨π, hc, hu, hsat⟩ := (hfl F).2 f
  exact ⟨π, hc, hu, hs.mono fun v ⟨a, ha⟩ => ⟨a, ha, hsat v a ha⟩⟩

theorem rep_ext {π π' : AutomorphicRepresentation.Rep F n} (hV : π.V = π'.V) (hW : π.W = π'.W) : π = π' := by
  cases π
  cases π'
  cases hV
  cases hW
  rfl

theorem rep_unique (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) {f : RamanujanSelberg.Form F} {π π' : AutomorphicRepresentation.Rep F f.n}
    (h : RepOf f π) (h' : RepOf f π') : π = π' := by
  obtain ⟨π₀, hc, hu, hsat⟩ := (hfl F).2 f
  have key : ∀ {ρ : AutomorphicRepresentation.Rep F f.n}, RepOf f ρ → ρ.V = π₀.V := fun {ρ} hρ =>
    hmo F f.n ρ π₀ hρ.1 hc (hρ.2.2.mono fun v ⟨a, ha, ha'⟩ => ⟨a, ha', hsat v a ha⟩)
  exact rep_ext ((key h).trans (key h').symm) (h.1.2.1.trans h'.1.2.1.symm)

theorem rec_conj (hw : AutomorphicRepresentation.WellDefined r) {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) {ψ : AutomorphicRepresentation.Fam F n} (hr : π.Rec r ψ)
    (τ : F →+* ℂ) (P : ComplexParameter₅) (hP : HasComplexParameter₂ (ψ.inf τ) P) :
    HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2)) := by
  obtain ⟨b', l', u', hW'⟩ := rec_wt (hr.2 ((starRingEnd ℂ).comp τ))
  have goal : Has (ψ.inf ((starRingEnd ℂ).comp τ)) (cjP P) := by
    by_cases ht : ArchimedeanWeilGroup.IsRealEmbedding τ
    · have e : (starRingEnd ℂ).comp τ = τ := ht
      rw [e]
      rcases ex_e τ with ⟨⟨E⟩⟩ | ⟨E, cE, hE⟩
      · obtain ⟨b, l, u, e', x, hd, -⟩ := recR_standard_module_data ((hr.2 τ).1 E)
        rw [has_unique (has_of_isC hP) (has_of_wt hd.2.1), show cjP (Finset.univ.val.map fun i => (l i, u i)) =
          Finset.univ.val.map fun i => (-l i, u i) by simp [cjP, Multiset.map_map, Function.comp_def]]
        exact has_neg hd.1 hd.2.1
      · exact absurd (RamanujanSelberg.AdelicModelIsomorphism.no_real_complex (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
          (isReal_mk_iff.2 ht)) E) id
    · obtain ⟨a', ha', hP'⟩ := exists_recAt_conjugate ht (hr.2 τ) (has_of_isC hP)
      let ψ' : AutomorphicRepresentation.Fam F n := ⟨ψ.fin, Function.update ψ.inf (ComplexEmbedding.conjugate τ) a'⟩
      have hr' : π.Rec r ψ' := by
        refine ⟨hr.1, fun t => ?_⟩
        by_cases e : t = ComplexEmbedding.conjugate τ
        · subst e
          show π.RecAt _ (Function.update ψ.inf _ a' _)
          rw [Function.update_self]
          exact ha'
        · show π.RecAt _ (Function.update ψ.inf _ a' _)
          rw [Function.update_of_ne e]
          exact hr.2 t
      obtain ⟨E⟩ := ((hw F n π hc).2.2 ψ' ψ hr' hr).2 (ComplexEmbedding.conjugate τ)
      refine has_equiv E ?_
      show Has (Function.update ψ.inf _ a' _) _
      rw [Function.update_self]
      exact hP'
  have := has_unique (has_of_wt hW') goal
  rw [show (P.map fun c => (-c.1, c.2)) = cjP P from rfl, ← this]
  exact isC_of_weights hW'

theorem ex_theta (hw : AutomorphicRepresentation.WellDefined r) (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {f : RamanujanSelberg.Form F} {π : AutomorphicRepresentation.Rep F f.n} (hπ : RepOf f π) :
    ∃ θ : ArtinGalois.Par.Fam F, OfForm r f θ := by
  obtain ⟨ψ, hr⟩ := (hw F f.n π hπ.1).2.1
  have hu : ∀ᶠ v in Filter.cofinite, (ψ.fin v).Unr :=
    ((hfl F).1 f.n π hπ.1 hπ.2.1).2.1.mono fun v hv => (hsat a ε r hL F f.n π ψ hr.1 v).1.2 hv
  obtain ⟨θ, h, hX⟩ := (hbr F).2.1 f.n ψ hu (fun τ => rec_wt (hr.2 τ)) (rec_conj hw hπ.1 hr) fun τ hτ => by
    obtain ⟨b, l, u, e, x, hd, -⟩ :=
      recR_standard_module_data ((hr.2 τ).1 (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (isReal_mk_iff.2 hτ)))
    exact ⟨_, isR_sum_pr_of_isRealStandardData hd⟩
  exact ⟨θ, h, π, ψ, hπ, hr, hX⟩

theorem theta_unique (hw : AutomorphicRepresentation.WellDefined r) (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison)
    {f : RamanujanSelberg.Form F} {θ θ' : ArtinGalois.Par.Fam F} (h1 : OfForm r f θ) (h2 : OfForm r f θ') : IsLocallyIsomorphicFamily θ θ' := by
  obtain ⟨h, π, ψ, hπ, hr, hX⟩ := h1
  obtain ⟨h', π', ψ', hπ', hr', hX'⟩ := h2
  obtain rfl := rep_unique hfl hmo hπ hπ'
  have key : ∀ {m : ℕ} (π : AutomorphicRepresentation.Rep F m) (h : m = θ.n) (h' : m = θ'.n) (ψ ψ' : AutomorphicRepresentation.Fam F m), π.Cuspidal →
      π.Rec r ψ → π.Rec r ψ' → IsSameParameterFamily θ (h ▸ ψ) → IsSameParameterFamily θ' (h' ▸ ψ') → IsLocallyIsomorphicFamily θ θ' := by
    intro m π h h' ψ ψ' hc hr hr' hX hX'
    subst h
    exact ((hbr F).2.2.1 θ θ' h' ψ ψ' hX hX').1.2 ((hw F θ.n π hc).2.2 ψ ψ' hr hr')
  exact key π h h' ψ ψ' hπ.1 hr hr' hX hX'

end ArtinGaloisProofs.e_comp
