import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.TwistClassFiniteness
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RigidFormStatement

namespace PadicSections
namespace B

theorem unramifiedLimitRigidOfParts_holds : UnramifiedLimitRigidOfParts := by
  intro hLim hCls hHer hFrb p _ hp g hg k _ _ S hpS F _ _ x hx α hα Y pt hpt c hc hUnr hCont
    hSpec apply_eq_root_pow_mul
  have hP := hx.prop
  have := hP.grp
  have := hP.compact
  have := hP.t2
  have := hP.td
  let SS : ℕ → Subgroup F := BoundedIndexOpenNormalInf
  have hSSn : ∀ m, (SS m).Normal := boundedIndexOpenNormalInf_normal (F := F)
  have hSSo : ∀ m, IsOpen (SS m : Set F) := boundedIndexOpenNormalInf_open x hx.dense
  have hSSst : ∀ g' m, ∀ f ∈ SS m, α g' f ∈ SS m := fun g' m =>
    boundedIndexOpenNormalInf_stable m (α g') (hα g')
  have hSSb : ∀ U ∈ nhds (1 : F), ∃ m, (SS m : Set F) ⊆ U := boundedIndexOpenNormalInf_basis (F := F)
  have hbot : (⨅ m, SS m) = ⊥ := boundedIndexOpenNormalInf_bot (F := F)
  have hfin : ∀ m, {t : AbsGaloisGroup k → F ⧸ SS m | ∃ i, t = fun g => (c i g : F ⧸ SS m)}.Finite := by
    intro m
    have : Finite (F ⧸ SS m) := Subgroup.quotient_finite_of_isOpen _ (hSSo m)
    exact finite_cocycles_mod_subgroup (InertiaElementsOver₂ k {q | q ∉ S}) (fun B => hHer k S B) α c hc hUnr (SS m)
      (fun g' => hSSst g' m) (hCont (SS m) (hSSn m) (hSSo m))
  obtain ⟨c₀, hc₀, φ, hφ, hconvS⟩ :=
    hLim F SS boundedIndexOpenNormalInf_anti hSSn hSSo hbot (AbsGaloisGroup k) α hSSst c hc hfin
  have hconv : ∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U := by
    intro U _ hUo
    obtain ⟨m, hm⟩ := hSSb U (hUo.mem_nhds U.one_mem)
    obtain ⟨i₀, hi₀⟩ := hconvS m
    exact ⟨i₀, fun i hi γ => hm (hi₀ i hi γ)⟩
  have hc₀I : ∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, c₀ σ = 1 := by
    intro σ hσ
    have hmem : (c₀ σ)⁻¹ ∈ ⨅ m, SS m := by
      rw [Subgroup.mem_iInf]; intro m
      obtain ⟨i₀, hi₀⟩ := hconvS m
      have h := hi₀ i₀ le_rfl σ
      simp only [rel, (hUnr σ hσ).2, one_mul] at h
      exact h
    rw [hbot, Subgroup.mem_bot, inv_eq_one] at hmem
    exact hmem
  refine ⟨c₀, RebasedAction α c₀ hc₀, φ, hc₀, rebasedAction_isConjugatedByCocycle α c₀ hc₀, hφ, hconv,
    fun σ hσ => ⟨hc₀I σ hσ, ?_⟩, ?_⟩
  · ext f
    show c₀ σ * α σ f * (c₀ σ)⁻¹ = f
    rw [hc₀I σ hσ, (hUnr σ hσ).1]
    simp
  · intro hGC
    exact relative_cocycles_twist_class_main p (Fact.out : p.Prime).pos (InertiaElementsOver₂ k {q | q ∉ S})
      (fun σ => ∃ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q),
        S.sup id < q ∧ ActsAsResiduePower q j σ)
      (fun B => hHer k S B)
      (fun W U hUn hUo hUW g' hg' => by
        obtain ⟨q, hq, j, σ, hσW, hNq, hPw, τ, hτ, n, hn⟩ := hFrb k W U hUn hUo hUW g' hg' (S.sup id)
        exact ⟨σ, hσW, ⟨q, hq, j, hNq, hPw⟩, τ, hτ, n, hn⟩)
      α hα pt c hc hUnr hCont
      (fun σ hσ => by
        obtain ⟨q, hq, j, hNq, hPw⟩ := hσ
        refine hSpec q hq j σ (fun hqS => ?_) hPw
        exact absurd (Finset.le_sup (f := id) hqS) (not_le.mpr hNq))
      apply_eq_root_pow_mul SS hSSn hSSo hSSb hCls c₀ hc₀ φ hφ hconv hc₀I _ (rebasedAction_isConjugatedByCocycle α c₀ hc₀) hGC

theorem sectionsUnramifiedLimitOfParts_holds : SectionsUnramifiedLimitOfParts := by
  intro hT hLim hCls hHer hFrb p _ hp g hg k _ _ S hpS F _ _ x hx α hα Y pt hpt c hc hUnr hCont
    hSpec apply_eq_root_pow_mul
  have := hx.prop.grp
  obtain ⟨c₀, α', φ, h1, h2, h3, h4, h5, h6⟩ := unramifiedLimitRigidOfParts_holds hLim hCls hHer hFrb p hp g
    (by omega) k S hpS F x hx α hα Y pt hpt c hc hUnr hCont hSpec apply_eq_root_pow_mul
  refine ⟨c₀, α', φ, h1, h2, h3, h4, h5, fun hK => h6 ?_⟩
  refine pureGroupConclusion_of_pureGroupHypothesis hT p hp g hg F x hx _ α' (fun γ => ?_) hK
  have e : ⇑(α' γ) = fun f => c₀ γ * α γ f * (c₀ γ)⁻¹ := funext (h2 γ)
  rw [e]
  exact (continuous_const.mul (hα γ)).mul continuous_const

end B
end PadicSections
