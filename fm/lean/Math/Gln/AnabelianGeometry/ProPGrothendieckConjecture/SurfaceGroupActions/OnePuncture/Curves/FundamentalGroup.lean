import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantBaseChange

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open IntermediateField
section
variable {p : ℕ} {P : Set ℕ} {Q Q' k Ω : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] {𝓘 : Set (Set Q)} [Field k] [Field Ω] [Algebra k Ω]
def openNormalIndexPrimeFactorsInf (N : Type) [Field N] [Algebra N Ω] (A : Ω → Prop) (C : Set (ValuationSubring N)) (P : Set ℕ) : Subgroup (fixingSubgroup (Ω ≃ₐ[N] Ω) {x | A x}) :=
  sInf {U | U.Normal ∧ IsOpen (SetLike.coe U) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧
    ∀ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ x, A x → x ∈ V) → V.comap (algebraMap N Ω) ∉ C → ∀ s : fixingSubgroup (Ω ≃ₐ[N] Ω) {x | A x}, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}
variable (p P 𝓘) in
def isCurveGroupOver (N : Type) [Field N] [Algebra N Ω] (A : Ω → Prop) (C : Set (ValuationSubring N)) (T : (Ω → Ω) → (Q → Q) → Prop) : Prop :=
  ∃ h : fixingSubgroup (Ω ≃ₐ[N] Ω) {x | A x} →* Q, (Continuous h ∧ Function.Surjective h ∧ h.ker = openNormalIndexPrimeFactorsInf N A C P ∧ (∃ x y, x * y * x⁻¹ * y⁻¹ ∉ openNormalIndexPrimeFactorsInf N A C {p}) ∧
    𝓘 = {H | ∃ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ x, A x → x ∈ V) ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}}) ∧
    ∀ (s : Ω ≃ₐ[N] Ω) c, T s c → ∃ q, ∀ u v, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹
theorem conj_compatible_iff_isCurveGroupOver (M : IntermediateField k Ω) C T : (∃ h, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h ∧ ∀ (s : Ω ≃ₐ[M] Ω) c, T s c → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹) ↔
    ProPGrothendieck.Cv M C ∧ isCurveGroupOver p P 𝓘 M (IsAlgebraic k) C T :=
  ⟨fun ⟨h, a, b⟩ => ⟨a.1, h, a.2, b⟩, fun ⟨a, h, b, c⟩ => ⟨h, ⟨a, b⟩, c⟩⟩
theorem isCurveGroupOver_transport {N : Type} [Field N] [Algebra N Ω] {A C T T'} (φ : Q ≃* Q') (hφ : Continuous φ) (hT : ∀ (s : Ω → Ω) c, T' s c → T s (φ.symm ∘ c ∘ φ)) :
    isCurveGroupOver p P 𝓘 N A C T → isCurveGroupOver p P ((φ '' ·) '' 𝓘) N A C T' := by
  rintro ⟨h, ⟨hc, hs, hk, hy, rfl⟩, H⟩
  refine ⟨φ.toMonoidHom.comp h, ⟨hφ.comp hc, φ.surjective.comp hs, (MonoidHom.ker_comp_of_injective h _ φ.injective).trans hk, hy, Set.ext fun S => ⟨?_, ?_⟩⟩, fun s c a => ?_⟩
  · rintro ⟨_, ⟨V, v, rfl⟩, rfl⟩
    exact ⟨V, v, Set.image_image ..⟩
  · rintro ⟨V, v, rfl⟩
    exact ⟨_, ⟨V, v, rfl⟩, Set.image_image ..⟩
  obtain ⟨q, hq⟩ := H s _ (hT s c a)
  exact ⟨φ q, fun u v e => (congrArg φ (hq u v e)).trans (by simp)⟩
end
theorem puncturedFundamentalGroup_TC_holds : FibreTransport₂ := by
  rintro p P Q Q' k κ k' κ' _ _ _ _ _ _ _ _ _ _ φ f ι 𝓘 R R' hφ hι hR ⟨Ω, _, _, _, M, C, θ, H⟩
  obtain ⟨⟨⟨t, ht⟩, hd, hb, ha, hC⟩, H⟩ := (conj_compatible_iff_isCurveGroupOver M C fun s c => ∃ σ, (∀ y, θ (σ y) = s (θ y)) ∧ R σ c).1 (H.imp fun h a => ⟨a.1, fun s c ⟨σ, b, d⟩ => a.2 s σ c b d⟩)
  let _ : Algebra k k' := f.toRingHom.toAlgebra
  let _ : Algebra k' Ω := ((algebraMap k Ω).comp f.symm.toRingHom).toAlgebra
  have : IsScalarTower k k' Ω := IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap k Ω) (f.symm_apply_apply a).symm
  have : Algebra.IsAlgebraic k k' := ⟨fun a => f.apply_symm_apply a ▸ isAlgebraic_algebraMap (f.symm a)⟩
  have e : (IsAlgebraic k' : Ω → Prop) = IsAlgebraic k := funext fun x => propext (SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base x)
  let M' : IntermediateField k' Ω := M.toSubfield.toIntermediateField fun a => M.algebraMap_mem (f.symm a)
  have cv : ProPGrothendieck.Cv M' C := by
    refine ⟨⟨t, le_antisymm (adjoin_le_iff.2 fun y hy => show y ∈ M from ht ▸ subset_adjoin k _ hy) fun x hx => SurfaceActionWeightCriterion.mem_adjoin_baseChange_of_mem (k := k) ht x hx⟩, ?_, bot_unique fun x hx => ?_, ha, hC⟩
    · have := trdeg_add_eq k k' (A := M')
      rw [trdeg_eq_zero, zero_add] at this
      exact this.trans hd
    · have hx' : IsAlgebraic k' (x : Ω) := IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)
      obtain ⟨c, hc⟩ := mem_bot.1 (hb.le (mem_algebraicClosure_iff.2 ((IntermediateField.isAlgebraic_iff (K := k) (S := M) (x := ⟨x.1, x.2⟩)).2 ((SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base _).1 hx'))))
      exact mem_bot.2 ⟨f c, Subtype.ext ((IsScalarTower.algebraMap_apply k k' Ω c).symm.trans (congrArg Subtype.val hc))⟩
  have H' := isCurveGroupOver_transport (T' := fun s c => ∃ σ', (∀ y, θ (ι.symm (σ' y)) = s (θ (ι.symm y))) ∧ R' σ' c) φ hφ (fun s c ⟨σ', a, b⟩ =>
    ⟨{ (ι.trans σ'.toRingEquiv).trans ι.symm with commutes' := fun a => ι.symm_apply_eq.2 (show σ' (ι _) = _ by rw [hι, σ'.commutes]) },
      fun y => (a (ι y)).trans (by rw [ι.symm_apply_apply]), hR _ σ' c (fun y => ι.apply_symm_apply _) b⟩) H
  rw [← e] at H'
  obtain ⟨h, a, b⟩ := (conj_compatible_iff_isCurveGroupOver M' C _).2 ⟨cv, H'⟩
  exact ⟨Ω, _, _, inferInstance, M', C, { θ.toRingHom.comp ι.symm.toRingHom with
    commutes' := fun a => (congrArg θ (ι.symm_apply_eq.2 (by rw [hι, f.apply_symm_apply]))).trans (θ.commutes (f.symm a)) }, h, a, fun s σ c d e => b s c ⟨σ, d, e⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
