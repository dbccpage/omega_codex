import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.ConstantFieldExtension
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section
namespace PadicSections
namespace G

open B V IntermediateField

theorem normal_subgroup_containing_inertia_criterion (hC : ValuationRingConjugacy) (hI : UniquePoleValuationRing) (hR : RamificationFromInertia)
    (p : ℕ) (hp : p.Prime) (F : Type) [Field F] [Finite F] [CharP F p]
    (N : Subgroup (HE.GK (RatFunc F))) (hNn : N.Normal)
    (hIn : ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → g ∈ N)
    (hW : ∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) ∧
      ∀ g, IsWildInertia g w → g ∈ N)
    (g : HE.GK (RatFunc F)) (α : HE.Cl (RatFunc F)) (hαs : IsSeparable (RatFunc F) α)
    (hαN : ∀ h ∈ N, h α = α) (hgα : g α ≠ α)
    (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (hk : PadicSections.V.IsAlgebraicOverFiniteField k)
    (ι : RatFunc k →+* HE.Cl (RatFunc F)) (j : RatFunc F →+* RatFunc k)
    (hιj : ∀ r, ι (j r) = algebraMap (RatFunc F) (HE.Cl (RatFunc F)) r)
    (hιX : ι RatFunc.X = HE.ratFuncVariableInClosure (F := F)) (hfix : ∀ y, g (ι y) = ι y) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (F' : Type) (_ : Field F')
      (_ : Algebra k F') (_ : Algebra (RatFunc k) F') (_ : IsScalarTower k (RatFunc k) F')
      (_ : FiniteDimensional (RatFunc k) F') (_ : Algebra.IsSeparable (RatFunc k) F'),
      PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsTameAndUnramifiedOffInfinity p k F' ∧ 1 < Module.finrank (RatFunc k) F' := by
  letI iK : Algebra (RatFunc k) (HE.Cl (RatFunc F)) := ι.toAlgebra
  letI : Algebra k (HE.Cl (RatFunc F)) := (ι.comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) (HE.Cl (RatFunc F)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomp : (algebraMap (RatFunc k) (HE.Cl (RatFunc F))).comp j =
      algebraMap (RatFunc F) (HE.Cl (RatFunc F)) := RingHom.ext hιj
  have hev : ∀ (f : Polynomial (RatFunc F)) (x : HE.Cl (RatFunc F)),
      Polynomial.aeval x (f.map j) = Polynomial.aeval x f := fun f x => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
  let res : (HE.Cl (RatFunc F) ≃ₐ[RatFunc k] HE.Cl (RatFunc F)) → HE.GK (RatFunc F) := fun σ =>
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun r => by
      rw [← hιj]; exact σ.commutes _
  have hres : ∀ σ a, res σ a = σ a := fun _ _ => rfl
  have hαsep : IsSeparable (RatFunc k) α := by
    have hmap : ((minpoly (RatFunc F) α).map j).Separable := (show (minpoly (RatFunc F) α).Separable from hαs).map
    exact hmap.of_dvd (minpoly.dvd _ _ (by rw [hev, minpoly.aeval]))
  have hαint : IsIntegral (RatFunc k) α := hαsep.isIntegral
  set F' : IntermediateField (RatFunc k) (HE.Cl (RatFunc F)) :=
    IntermediateField.adjoin (RatFunc k) {α} with hF'
  letI : Algebra k F' := ((algebraMap (RatFunc k) F').comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F' (HE.Cl (RatFunc F)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc k) F' := adjoin.finiteDimensional hαint
  have : Algebra.IsSeparable (RatFunc k) F' :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).2 hαsep
  have : Algebra.IsAlgebraic (RatFunc k) (HE.Cl (RatFunc F)) := ⟨fun x => by
    have hx : IsIntegral (RatFunc F) x := Algebra.IsIntegral.isIntegral x
    refine ⟨(minpoly (RatFunc F) x).map j, ?_, by rw [hev, minpoly.aeval]⟩
    exact (Polynomial.map_ne_zero_iff j.injective).2 (minpoly.ne_zero hx)⟩
  have hfixF' : ∀ σ : HE.Cl (RatFunc F) ≃ₐ[RatFunc k] HE.Cl (RatFunc F), σ α = α →
      ∀ x : F', σ (algebraMap F' _ x) = algebraMap F' _ x := by
    intro σ hσ x
    have hx : (x : HE.Cl (RatFunc F)) ∈ Algebra.adjoin (RatFunc k) {α} := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hαint.isAlgebraic]; exact x.2
    have hle : Algebra.adjoin (RatFunc k) {α} ≤ AlgHom.equalizer σ.toAlgHom (AlgHom.id _ _) :=
      Algebra.adjoin_le (by simpa using hσ)
    exact hle hx
  refine ⟨k, inferInstance, inferInstance, inferInstance, F', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hk, ?_, ?_⟩
  · intro V'
    obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := k) (F := F') (F' := HE.Cl (RatFunc F)) V'
    have : Algebra.IsAlgebraic (RatFunc k) F' := Algebra.IsAlgebraic.of_finite _ _
    have hVtop : V'.1.comap (algebraMap (RatFunc k) F') ≠ ⊤ := fun h =>
      V'.2.2 (valuationSubring_eq_top_of_comap_eq_top₃ V'.1 h)
    let V : HPlace k (RatFunc k) := ⟨V'.1.comap (algebraMap (RatFunc k) F'), fun c => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact V'.2.1 c, hVtop⟩
    obtain ⟨e, hram, -, he1, he2⟩ := hR p hp k F' (HE.Cl (RatFunc F)) P.1 V' V hP rfl
    have hPtop : P.1 ≠ ⊤ := P.2.2
    have hXw : RatFunc.X ∈ V.1 ↔ HE.ratFuncVariableInClosure (F := F) ∈ P.1 := by
      show algebraMap (RatFunc k) F' RatFunc.X ∈ V'.1 ↔ _
      rw [← hP, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, ← hιX]
      rfl
    have hin : V.1.valuation RatFunc.X ≤ 1 →
        ∀ σ : HE.Cl (RatFunc F) ≃ₐ[RatFunc k] HE.Cl (RatFunc F),
        (∀ a, σ a ∈ P.1 ↔ a ∈ P.1) → (∀ a ∈ P.1, P.1.valuation (σ a - a) < 1) →
        ∀ x : F', σ (algebraMap F' _ x) = algebraMap F' _ x := by
      intro hX σ h1 h2
      apply hfixF'
      have hzz : ¬ 1 < P.1.valuation (HE.ratFuncVariableInClosure (F := F)) := by
        rw [not_lt, P.1.valuation_le_one_iff, ← hXw, ← V.1.valuation_le_one_iff]; exact hX
      exact hαN _ (hIn P.1 hPtop hzz (res σ) ⟨h1, h2⟩)
    refine ⟨V, e, hram, ?_, fun hX => he1 (hin hX)⟩
    by_cases hX : V.1.valuation RatFunc.X ≤ 1
    · rw [he1 (hin hX)]; exact hp.not_dvd_one
    · apply he2
      intro σ h1 h2 h3
      apply hfixF'
      obtain ⟨w₀, -, hw₀z, hw₀N⟩ := hW
      have hzz : 1 < P.1.valuation (HE.ratFuncVariableInClosure (F := F)) := by
        rw [← not_le, P.1.valuation_le_one_iff, ← hXw, ← V.1.valuation_le_one_iff]; exact hX
      have hcv : ∀ w : ValuationSubring (HE.Cl (RatFunc F)), 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
          1 < (w.comap (algebraMap (RatFunc F) (HE.Cl (RatFunc F)))).valuation RatFunc.X := by
        intro w hw
        rw [← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
          ← w.valuation_le_one_iff, not_le]
        exact hw
      obtain ⟨τ, hτ⟩ := hC _ P.1 w₀ (hI F _ _ (hcv _ hzz) (hcv _ hw₀z))
      have hwild : IsWildInertia (τ * res σ * τ⁻¹) w₀ :=
        isWildInertia_conj P.1 w₀ τ hτ _ ⟨⟨h1, h2⟩, h3⟩
      have hm : res σ ∈ N := by
        have := hNn.conj_mem _ (hw₀N _ hwild) τ⁻¹
        simpa [mul_assoc] using this
      exact hαN _ hm
  · have h1 : 0 < Module.finrank (RatFunc k) F' := Module.finrank_pos
    refine lt_of_le_of_ne h1 fun h => ?_
    have hbot : F' = ⊥ := finrank_eq_one_iff.1 h.symm
    have hα : α ∈ (⊥ : IntermediateField (RatFunc k) (HE.Cl (RatFunc F))) :=
      hbot ▸ mem_adjoin_simple_self _ α
    obtain ⟨y, hy⟩ := mem_bot.1 hα
    apply hgα
    rw [← hy]
    exact hfix y

theorem tameCoverFiniteReductionAlgebraic_of_inertia (hK : KrullClosedSubgroupSeparation) (hC : ValuationRingConjugacy) (hI : UniquePoleValuationRing)
    (hR : RamificationFromInertia) : TameCoverFiniteReductionAlgebraic := by
  intro p hp F _ _ _ N hN hNn hIn hW g hg hgN
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, hαs, hαN, hgα⟩ := hK _ N hN g hgN
  have : CharP (ConstantsAlgClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (ConstantsAlgClosure F)).injective p
  exact normal_subgroup_containing_inertia_criterion hC hI hR p hp F N hNn hIn hW g α hαs hαN hgα (ConstantsAlgClosure F)
    (constantsAlgClosure_isAlgebraicOverFiniteField p) ConstantRatFuncEmbedding RatFuncConstantExtension embedding_ratFuncConstantExtension_eq_algebraMap constantRatFuncEmbedding_X (constantRatFunc_fix p g hg)

end G
end PadicSections
