import Gln.AnabelianGeometry.TeichmullerForms.Prym.GenericThetaNull
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Conjugation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Siegel Embeddings

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (𝒳 : GenericCurve g P)

private theorem isOfFinOrder_stdChar (t : ℚ_[p]) : IsOfFinOrder (stdChar p t) := by
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const t).norm.eventually_le_const
    (show _ < (1 : ℝ) by simp)).exists
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, ?_⟩
  rwa [← AddChar.map_nsmul_eq_pow, stdChar_eq_one_iff, nsmul_eq_mul, Nat.cast_pow]

theorem countable_genericField : Countable 𝒳.K := by
  have := countable_qbar
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Qbar 𝒳.K
  refine Cardinal.mk_le_aleph0_iff.1 ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).trans
    (max_le (max_le Cardinal.mk_le_aleph0 ?_) le_rfl))
  rw [hs.cardinalMk_eq_trdeg, 𝒳.isGeneric.trdeg]
  exact Cardinal.natCast_le_aleph0

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem IsPrymNull.exists_eq_val {N : OpenNormalSubgroup P} {Λ : Subgroup (Deck N)} {h : ℕ} {η : 𝒳.K →+* ℂ}
    {C : GaloisCurve ℂ g (Deck N)} (hC : (𝒳.curve.level N).MapsTo η C)
    {ϑ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → ℂ} (hϑ : IsPrymNull C.F p Λ ϑ) {y₀} (h₀ : ϑ y₀ = 1) (y) :
    ∃ f, η (𝒳.val f) = ϑ y := by
  have := countable_genericField 𝒳
  have fixed (σ : ℂ ≃+* ℂ) (σ₀ : 𝒳.K ≃ₐ[Qbar] 𝒳.K) (hσ : ∀ c, σ (η c) = η (σ₀ c))
      (hF : ∀ f, σ₀ (𝒳.val f) = 𝒳.val f) : σ (ϑ y) = ϑ y := by
    obtain ⟨κ, hκ⟩ := hϑ.exists_conj_eq_smul hg hP 𝒳.curve η hC σ σ₀.toRingEquiv hσ
      (fun ζ r hζ => by
        obtain ⟨c, rfl⟩ := exists_eq_of_isOfFinOrder (η.comp (algebraMap Qbar 𝒳.K))
          (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos r, hζ⟩)
        simp [hσ])
      ((𝒳.induces_refl_iff hg hP σ₀).2 hF)
    obtain rfl : 1 = κ := by simpa [h₀] using congrFun hκ y₀
    simpa using congrFun hκ y
  obtain ⟨a, ha⟩ := exists_eq_of_fixed η fun σ hσ => fixed σ .refl hσ fun _ => rfl
  let _ := 𝒳.val.toRingHom.toAlgebra
  have : IsScalarTower Qbar 𝒳.F 𝒳.K := .of_algHom 𝒳.val
  have : CharZero 𝒳.F := 𝒳.val.toRingHom.charZero
  have : Algebra.IsAlgebraic 𝒳.F 𝒳.K := by
    let j : 𝒳.moduliField N →+* 𝒳.F := (IntermediateField.inclusion (le_iSup 𝒳.moduliField N)).toRingHom
    have := 𝒳.isAlgebraic_moduliField N hg
    exact .ringHom_of_comp_eq j (RingHom.id 𝒳.K) j.injective Function.surjective_id rfl
  have : IsAlgClosure 𝒳.F 𝒳.K := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := 𝒳.F) a).2 fun σ₀ => by
    obtain ⟨σ, hσ⟩ := HyperbolicCurveLGroup.Curves.exists_ringEquiv_extension η σ₀.toRingEquiv
    exact η.injective ((hσ a).symm.trans (ha ▸ fixed σ (σ₀.restrictScalars Qbar) hσ σ₀.commutes))
  exact ⟨f, ha⟩

theorem exists_isGenericNull : ∃ ψ : ℚ_[p] → Qbar, ∀ (N : OpenNormalSubgroup P) (Λ : Subgroup (Deck N)), Λ.Normal →
    ∃ (h : ℕ) (θ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → 𝒳.F), IsGenericNull 𝒳 Λ θ ∧ 1 ∈ Set.range θ ∧
      ∀ η : 𝒳.K →+* ℂ, IsThetaNull (fun t => η (algebraMap Qbar _ (ψ t))) fun y => η (𝒳.val (θ y)) := by
  have := countable_genericField 𝒳
  obtain ⟨η⟩ := nonempty_embedding 𝒳.K
  choose ψ hψ using fun t : ℚ_[p] => exists_eq_of_isOfFinOrder (η.comp (algebraMap Qbar 𝒳.K))
    (isOfFinOrder_stdChar t)
  refine ⟨ψ, fun N Λ _ => ?_⟩
  obtain ⟨C, hC⟩ := (𝒳.curve.level N).exists_mapsTo η hg
  obtain ⟨h, τ, hτ⟩ := exists_isPrymPeriod C.F Λ (show IsPGroup p (Deck N) from hP.1 N)
  have hm : τ ∈ upperHalfSpace _ := let ⟨_, _, _, h⟩ := hτ; h.mem
  obtain ⟨y₀, h₀⟩ := Function.ne_iff.1 (e8Theta_ne_zero (p := p) hm isUnit_one)
  have hϑ : IsPrymNull C.F p Λ fun y => (e8Theta τ 1 y₀)⁻¹ * e8Theta τ 1 y :=
    ⟨τ, 1, 1, _, hτ, by simp, inv_ne_zero h₀, rfl⟩
  choose θ hθ using hϑ.exists_eq_val 𝒳 hg hP hC (y₀ := y₀) (inv_mul_cancel₀ h₀)
  refine ⟨h, θ, fun η' C' hC' => ?_, ⟨y₀, 𝒳.val.injective (η.injective ?_)⟩, fun η' => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_conj η η' η.injective η'.injective
    obtain rfl : (σ : ℂ →+* ℂ).comp η = η' := RingHom.ext hσ
    simpa only [← hθ] using! hϑ.conj σ (hC.of_comp hC')
  · exact ((hθ y₀).trans (inv_mul_cancel₀ h₀)).trans (by simp)
  · obtain ⟨σ, hσ⟩ := exists_conj η η' η.injective η'.injective
    have := conjugation p _ σ _ _ ⟨_, _, hasPeriod_e8Theta (u := 1) (ν := 1) hm (by simp) (e8Theta τ 1 y₀)⁻¹⟩
    simpa only [← hθ, ← hψ, Function.comp_def, RingHom.comp_apply, hσ, Units.val_one, PadicInt.coe_one, one_mul]
      using this

end MainClauses.AnabelianReciprocity.Forms.Prym
