import Gln.Functoriality.Statements.RealGroups.StandardModules.SubmoduleValues
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
open Set Function Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanSimplicity
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
open AutomorphicRepComparison.InvariantPairing (IsCompactStable)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem compl (χ : Fin n → 𝕜 → ℂ) {R N : Submodule ℂ (GLFunction n 𝕜)} (le : R ≤ PrincipalSeriesSubmodule₂ χ) (hN : N ≤ R)
    (sR : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) R) (sN : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) N) :
    ∃ Q ≤ R, IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) Q ∧ (∀ f ∈ Q, f ∈ N → f = 0) ∧ ∀ f ∈ R, ∃ a ∈ N, f - a ∈ Q := by
  refine ⟨(R.comap (vl (gdP χ)) ⊓ (N.comap (vl (gdP χ)))ᗮ).map (vl _), ?_, ?_, ?_, fun f hf => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hu.1
  · rintro k hk _ ⟨u, hu, rfl⟩
    refine ⟨rK _ ⟨k, hk⟩ u, ⟨sR k hk _ hu.1, (Submodule.mem_orthogonal' _ _).2 fun v hv => ?_⟩, rfl⟩
    rw [rK_u]
    exact (Submodule.mem_orthogonal' _ _).1 hu.2 _ (sN _ (inv_mem hk) _ hv)
  · rintro _ ⟨u, hu, rfl⟩ h
    rw [inner_self_eq_zero (𝕜 := ℂ).1 ((Submodule.mem_orthogonal' _ _).1 hu.2 u h), map_zero]
  · let u : PrincipalSubmoduleCarrier (gdP χ) := ⟨f, le hf⟩
    obtain ⟨m, a, b, e⟩ := inner_sum' (rK _) (rK_u _) u (rK_fin _ u)
    obtain ⟨h, k1, k2⟩ := rzP χ N sN (innerₛₗ ℂ u) a (fun i f _ => ⟪b i, f⟫_ℂ) fun k f _ => e k f
    refine ⟨vl _ h, k1, u - h, ⟨sub_mem hf (hN k1), (Submodule.mem_orthogonal' _ _).2 fun v hv => ?_⟩, rfl⟩
    rw [inner_sub_left, ← k2 v hv]; exact sub_self _
theorem exists_finiteDimensional_of_compactType₂ (χ : Fin n → 𝕜 → ℂ) (T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)) (hT : FiniteDimensional ℂ T) :
    ∃ W : Submodule ℂ (GLFunction n 𝕜), FiniteDimensional ℂ W ∧
      ∀ φ ∈ PrincipalSeriesSubmodule₂ χ, (∀ a, (fun κ : UnitaryMaximalCompact 𝕜 (Fin n) => φ (a * κ.1)) ∈ T) → φ ∈ W := by
  let r : PrincipalSubmoduleCarrier (gdP χ) →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.funLeft ℂ ℂ (fun κ => 1 * κ.1) ∘ₗ vl _
  have ri : Injective r := (injective_iff_map_eq_zero _).2 fun f e => zero_K _ f fun k hk => by
    simpa using (show vl _ f (1 * k) = 0 from congrFun e ⟨k, hk⟩)
  have : FiniteDimensional ℂ (T.comap r) := Module.Finite.of_injective (r.restrict (p := T.comap r) (q := T) fun x h => h)
    fun a b e => Subtype.ext (ri (congrArg Subtype.val e))
  exact ⟨(T.comap r).map (vl _), inferInstance, fun φ hφ h => ⟨⟨φ, hφ⟩, h 1, rfl⟩⟩
theorem eq_zero_on_radical_of_invariant_form (χ : Fin n → 𝕜 → ℂ) {P R : Submodule ℂ (GLFunction n 𝕜)} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (gP : IsGK P) (lt : R < P) (gR : IsGK R)
    (mx : ∀ N < P, IsGK N → N ≤ R) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (β : GLFunction n 𝕜 →ₗ[ℂ] Y)
    (B : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ) (pos : ∀ b ∈ P, B (β b) (β b) = 0 → β b = 0)
    (iv : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ P, ∀ b ∈ P, B (β (rt k a)) (β (rt k b)) = B (β a) (β b))
    (lie : ∀ X, ∃ c : ℂ, ∀ a ∈ P, ∀ b ∈ P, B (β (lD X a)) (β b) + B (β a) (β (lD X b)) = c * B (β a) (β b)) :
    ∀ b ∈ R, β b = 0 := by
  have sP : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) P := fun k hk f hf => (gP f hf).2.2.1 k hk
  have sR : IsCompactStable (UnitaryMaximalCompact 𝕜 (Fin n)) R := fun k hk f hf => (gR f hf).2.2.1 k hk
  obtain ⟨Q, qR, sQ, q0, qs⟩ := compl χ (N := R ⊓ LinearMap.ker β) (lt.le.trans le) inf_le_left sR fun k hk f hf =>
    ⟨sR k hk f hf.1, pos _ (sP k hk f (lt.le hf.1)) (by
      rw [iv k hk f (lt.le hf.1) f (lt.le hf.1), show β f = 0 from hf.2, map_zero])⟩
  have qP := qR.trans lt.le
  let B' : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜 →ₗ⋆[ℂ] ℂ := ((B.comp β).compl₂ β).flip
  have eB (a b) : B' a b = B (β b) (β a) := rfl
  obtain ⟨T, hT⟩ := AutomorphicRepComparison.InvariantPairing.exists_linearMap_representing_pairing (UnitaryMaximalCompact 𝕜 (Fin n)) B' (F := Q) (V := P)
    (fun b hb z => q0 b hb ⟨qR hb, pos b (qP hb) z⟩) sQ sP (fun f hf => (gP f (qP hf)).2.1) (fun f hf => (gP f hf).2.1)
    (fun k hk a ha b hb => iv k hk b (qP hb) a (qP ha)) (fun k hk a ha b hb => iv k hk b (qP hb) a ha)
    fun T h => let ⟨W, a, b⟩ := exists_finiteDimensional_of_compactType₂ χ T h; ⟨W, a, fun φ hφ => b φ (le (qP hφ))⟩
  let W : Submodule ℂ (GLFunction n 𝕜) := P ⊓ ⨅ b ∈ R, LinearMap.ker (B (β b) ∘ₗ β)
  have mW (f) : f ∈ W ↔ f ∈ P ∧ ∀ b ∈ R, B (β b) (β f) = 0 := by simp [W]
  have gW : IsGK W := fun f hf => by
    obtain ⟨fP, o⟩ := (mW f).1 hf
    refine ⟨(gP f fP).1, (gP f fP).2.1, fun k hk => (mW _).2 ⟨sP k hk f fP, fun b hb => ?_⟩,
      fun X => (mW _).2 ⟨(gP f fP).2.2.2 X, fun b hb => ?_⟩⟩
    · have hb' := sR _ (inv_mem hk) b hb
      have := iv k hk _ (lt.le hb') f fP
      rw [AutomorphicRepComparison.InvariantPairing.rightTranslate_rightTranslate₉, mul_inv_cancel, AutomorphicRepComparison.InvariantPairing.rightTranslate_one₁₃] at this
      rw [this, o _ hb']
    · obtain ⟨c, hc⟩ := lie X
      have := hc b (lt.le hb) f fP
      rw [o b hb, o _ ((gR b hb).2.2.2 X), zero_add, mul_zero] at this
      exact this
  have eW : W = P := by
    by_contra ne
    have wR := mx W (lt_of_le_of_ne inf_le_left ne) gW
    refine lt.not_ge fun f hf => ?_
    obtain ⟨t1, t2⟩ := hT f hf
    have : f - T f ∈ W := (mW _).2 ⟨P.sub_mem hf (qP t1), fun b hb => by
      obtain ⟨a, ha, e⟩ := qs b hb
      have e1 := t2 _ e
      rw [eB, eB, map_sub, show β a = 0 from ha.2, sub_zero] at e1
      rw [map_sub, map_sub, e1, sub_self]⟩
    simpa using R.add_mem (wR this) (qR t1)
  exact fun b hb => pos b (lt.le hb) (((mW b).1 (eW ▸ lt.le hb)).2 b hb)
end InducedModule.ArchimedeanSimplicity
end
