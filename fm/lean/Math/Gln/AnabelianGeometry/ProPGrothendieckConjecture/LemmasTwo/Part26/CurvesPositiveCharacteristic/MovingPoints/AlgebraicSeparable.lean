import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.GaloisHullFunctionField

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries IntermediateField Matrix

theorem algebraicSeparable_of_curvePullback (hs : HS) (pb : CurvePullbackStatement) : AlgebraicAndSeparable := by
  intro p _ k _ _ _ Y d x hx g t K _hG hT _hK n L _ _ ψ so
  obtain ⟨inj, ⟨w, hw, hdet⟩, D, m, v, l, hD, hv, hvD, l0, e0, e1, rig⟩ := so
  obtain ⟨-, -, -, hH, hh⟩ := hs p k Y d x hx
  have hd := (hh t hT).1
  have es1 : Algebra.EssFiniteType k (RatFunc k) :=
    fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  have es2 : Algebra.EssFiniteType k Y.F := .comp k (RatFunc k) Y.F
  obtain ⟨B, hB⟩ := fg_top_iff.2 es2
  have himagesFinite : ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l).Finite :=
    (Set.finite_iUnion fun i => B.finite_toSet.image _).union (Set.finite_range l)
  have hψ : ∀ i a, ψ i a ∈ adjoin k ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l) := by
    intro i a
    have h1 : (adjoin k (B : Set Y.F)).map (ψ i) ≤ adjoin k ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l) := by
      rw [adjoin_map]
      exact adjoin.mono _ _ _ fun z hz => Or.inl (Set.mem_iUnion.2 ⟨i, hz⟩)
    exact h1 ⟨a, by rw [hB]; trivial, rfl⟩
  have hl : ∀ a, l a ∈ adjoin k ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l) :=
    fun a => subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)
  have ess : Algebra.EssFiniteType k (adjoin k ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l)) :=
    essFiniteType_iff.2 ⟨himagesFinite.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hmem : ∀ z ∈ (⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l, (∃ i a, z = ψ i a) ∨ ∃ a, z = l a := by
    rintro z (hz | ⟨a, rfl⟩)
    · obtain ⟨i, b, -, rfl⟩ := Set.mem_iUnion.1 hz
      exact Or.inl ⟨i, b, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  generalize hT' : adjoin k ((⋃ i, ψ i '' (B : Set Y.F)) ∪ Set.range l) = T' at hψ hl ess
  let φ : Option (Fin g) → Y.F →ₐ[k] T' := fun i => (ψ i).codRestrict T'.toSubalgebra (hψ i)
  letI : Algebra Y.F T' := (φ none).toRingHom.toAlgebra
  haveI : IsScalarTower k Y.F T' := IsScalarTower.of_algebraMap_eq fun c => ((φ none).commutes c).symm
  haveI : Algebra.EssFiniteType Y.F T' := Algebra.EssFiniteType.of_comp k Y.F T'
  have hder : ∀ δ : Derivation Y.F T' T', δ = 0 := by
    intro δ
    obtain ⟨h1, h2⟩ := derivation_kills_solution d x t ψ v l hd T' hψ hl (hH T').2 l0 e0 e1 (rig trivial) (δ.restrictScalars k)
      (fun a => δ.map_algebraMap a)
    have h3 : ∀ z (hz : z ∈ T'), δ ⟨z, hz⟩ = 0 := by
      intro z hz
      subst hT'
      induction hz using adjoin_induction with
      | mem z hz =>
        rcases hmem z hz with ⟨i, a, rfl⟩ | ⟨a, rfl⟩
        · exact h2 i a
        · exact h1 a
      | algebraMap c => exact (δ.restrictScalars k).map_algebraMap c
      | add a b ha hb ea eb =>
        show δ (⟨a, ha⟩ + ⟨b, hb⟩) = 0
        rw [map_add, ea, eb, add_zero]
      | inv a ha ea =>
        show δ (⟨a, ha⟩⁻¹) = 0
        rw [Derivation.leibniz_inv, ea, smul_zero]
      | mul a b ha hb ea eb =>
        show δ (⟨a, ha⟩ * ⟨b, hb⟩) = 0
        rw [Derivation.leibniz, ea, eb, smul_zero, smul_zero, add_zero]
    ext ⟨z, hz⟩
    exact congrArg Subtype.val (h3 z hz)
  haveI := formallyUnramified_of_derivation_eq_zero hder
  haveI : Algebra.IsSeparable Y.F T' := Algebra.FormallyUnramified.isSeparable Y.F T'
  haveI : Module.Finite Y.F T' := Algebra.FormallyUnramified.finite_of_free Y.F T'
  obtain ⟨E, _, _, j, fE, gE⟩ := exists_finite_galois_hull Y.F T'
  letI : Algebra k E := ((algebraMap Y.F E).comp (algebraMap k Y.F)).toAlgebra
  haveI : IsScalarTower k Y.F E := .of_algebraMap_eq fun _ => rfl
  have hco : ∀ i r, CoefficientAlongGraph t (ψ i) l v r = 0 →
      CoefficientAlongGraph t ((j.restrictScalars k).comp (φ i)) (fun a => j ⟨l a, hl a⟩) v r = 0 := by
    intro i r h
    have h1 : (∑ a, (⟨l a, hl a⟩ : T') * φ i (coeff r (t (v a)))) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact h
    have h2 := congrArg j h1
    rw [map_sum, map_zero] at h2
    simp only [map_mul] at h2
    exact h2
  refine exists_function_field_fa_of_hull pb Y E t K (fun i => (j.restrictScalars k).comp (φ i)) (fun a => j.commutes a)
    ⟨fun i i' h => inj (AlgHom.ext fun a => ?_), ⟨w, hw, ?_⟩, D, m, v, fun a => j ⟨l a, hl a⟩, hD, hv, hvD, ?_,
      hco none 0 e0, fun i r hr => hco (some i) r (e1 i r hr), fun h => h.elim⟩
  · have h1 := j.injective (AlgHom.congr_fun h a)
    exact congrArg Subtype.val h1
  · have h1 : (of fun i b => ((j.restrictScalars k).comp (φ (some i))) (w b)).det
        = j (of fun i b => φ (some i) (w b)).det := by
      rw [AlgHom.map_det]
      rfl
    have h2 : ((of fun i b => φ (some i) (w b)).det : T') ≠ 0 := by
      intro h
      apply hdet
      have h3 := congrArg T'.val h
      rw [AlgHom.map_det, map_zero] at h3
      exact h3
    rw [h1]
    exact (map_ne_zero j).2 h2
  · have h1 : (⟨l 0, hl 0⟩ : T') = 1 := Subtype.ext l0
    show j ⟨l 0, hl 0⟩ = 1
    rw [h1, map_one]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
