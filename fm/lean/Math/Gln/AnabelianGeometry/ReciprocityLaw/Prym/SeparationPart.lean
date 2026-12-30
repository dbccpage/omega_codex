import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
open ProPGrothendieck.IR
open ProPGrothendieck.MotivicMarkedExtensions.T1 (pcS mem_zc_iff_continuous_cocycle cocycle_eq_zero_on_sInf_pcS)

variable {p : ℕ} {G V : Type} [Group G] [TopologicalSpace G] [Group V] [TopologicalSpace V]

variable (p) in
structure IsProQuotient (r : G →* V) : Prop where
  continuous : Continuous r
  surjective : Function.Surjective r
  ker : r.ker = sInf (pcS p G)

variable [Fact p.Prime]

theorem cocycle_conj {ψ : V →* ℂ_[p]} {c : V → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles ψ) (d x : V) :
    c (d * x * d⁻¹) = ψ d * c x + (1 - ψ x) * c d := by
  have hmul := (mem_zc_iff_continuous_cocycle.1 hc).2
  have := hmul (d * x * d⁻¹) d
  rw [inv_mul_cancel_right, hmul d x, map_mul, map_mul, mul_right_comm (ψ d), ← map_mul,
    mul_inv_cancel, map_one] at this
  linear_combination -this

theorem mem_coboundaries_iff {ψ : V →* ℂ_[p]} {c : V → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles ψ) {d : V} (hd : ψ d ≠ 1) :
    c ∈ TwistedCoboundaries ψ ↔ ∀ y, ψ y = 1 → c y = 0 := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun h => ⟨c d / (ψ d - 1), funext fun y => ?_⟩⟩
  · rintro ⟨a, rfl⟩ y hy
    simp [hy]
  have hone : ψ (d * y * d⁻¹ * y⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ψ d)]
    simp only [← map_mul, mul_inv_cancel, one_mul, map_one]
  have := (mem_zc_iff_continuous_cocycle.1 hc).2 (d * y * d⁻¹ * y⁻¹) y
  rw [inv_mul_cancel_right, h _ hone, hone, cocycle_conj hc] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 hd)]
  linear_combination -this

variable [IsTopologicalGroup G]

theorem exists_cocycle_of_mem_part {S : Subgroup G} {θ l : G → ℂ_[p]} (hθ : IsCharacter S θ) {d : S}
    (hd : θ d ≠ 1) (hl : l ∈ part θ) : ∃ c ∈ ContinuousTwistedCocycles hθ.toMonoidHom, ∀ x : S, θ x = 1 → c x = l x := by
  have hadd : IsAdditiveOn hθ.ker l := hl.2.1
  have hker (x : S) : (x * d * x⁻¹ * d⁻¹ : G) ∈ hθ.ker := by
    simp [hθ.map_mul_right _ (S.inv_mem d.2), hθ.map_conj x.2, hθ.map_inv, hθ.ne_zero d.2]
  simp only [Subgroup.coe_inv] at hker
  refine ⟨fun x => l (x * d * x.1⁻¹ * d.1⁻¹) / (1 - θ d),
    mem_zc_iff_continuous_cocycle.2 ⟨(hadd.continuousOn.comp_continuous (by fun_prop) hker).div_const _, fun x y => ?_⟩,
    fun x hx => (div_eq_iff (sub_ne_zero.2 hd.symm)).2 ?_⟩
  · rw [hθ.toMonoidHom_apply, mul_div_assoc', ← add_div, ← hl.2.2 _ _ (hθ.ne_zero x.2), add_comm,
      ← hadd.map_mul _ ((hθ.map_conj x.2 _).trans (hker y)) _ (hker x)]
    simp [mul_assoc]
  · rw [mul_assoc x.1, mul_assoc x.1, hadd.map_mul _ hx _ ((hθ.map_conj d.2 _).trans
      (hθ.ker.inv_mem hx)), hl.2.2 _ _ (hθ.ne_zero d.2), hadd.map_inv hx]
    ring

namespace IsProQuotient
variable [T2Space V]

theorem exists_cocycle [CompactSpace G] {r : G →* V} (hr : IsProQuotient p r) {ψ : V →* ℂ_[p]}
    (hψ : IsLocallyConstant (ψ.comp r)) {c : G → ℂ_[p]} (hc : c ∈ ContinuousTwistedCocycles (ψ.comp r)) :
    ∃ c' ∈ ContinuousTwistedCocycles ψ, c = c' ∘ r := by
  obtain ⟨hcont, hmul⟩ := mem_zc_iff_continuous_cocycle.1 hc
  have hzero := cocycle_eq_zero_on_sInf_pcS hψ (fun x hx => (congrArg ψ (hr.ker.ge hx)).trans ψ.map_one) hcont hmul
  obtain ⟨c', rfl⟩ := (Function.factorsThrough_iff (f := r) c).1 fun x y h => by
    rw [← mul_inv_cancel_left x y, hmul, hzero (x⁻¹ * y) (hr.ker.le (by simp [h])), mul_zero, add_zero]
  exact ⟨c', mem_zc_iff_continuous_cocycle.2 ⟨(hr.continuous.isClosedMap.isQuotientMap hr.continuous
    hr.surjective).continuous_iff.2 hcont, hr.surjective.forall₂.2 (by simpa using hmul)⟩, rfl⟩

variable {S : Subgroup G} [CompactSpace S] {r : S →* V} (hr : IsProQuotient p r) {θ : G → ℂ_[p]}
  {ψ : V →* ℂ_[p]}
include hr

theorem exists_equiv_part (hθ : IsCharacter S θ) (hψ : ∀ x, ψ (r x) = θ x) {d : V} (hd : ψ d ≠ 1) :
    ∃ Φ : TwistedFirstCohomology ψ ≃ₗ[ℂ_[p]] part θ, ∀ (c : ContinuousTwistedCocycles ψ) (x : S), θ x = 1 → (Φ (Submodule.Quotient.mk c)).1 x =
      c.1 (r x) := by
  classical
  let f (c : ContinuousTwistedCocycles ψ) (x : G) := if h : θ x = 1 then c.1 (r ⟨x, hθ.mem_of_eq_one h⟩) else 0
  have hf (c) (x : S) (hx : θ x = 1) : f c x = c.1 (r x) := by simp [f, hx]
  have hzero (c x) (hx : θ x ≠ 1) : f c x = 0 := by simp [f, hx]
  have hmem (c) : f c ∈ part θ := by
    obtain ⟨hcont, hmul⟩ := mem_zc_iff_continuous_cocycle.1 c.2
    refine ⟨hzero c, ⟨?_, fun x hx y hy => ?_⟩, fun d x hd => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hcont.comp (hr.continuous.comp (continuous_inclusion hθ.ker_le))).congr fun x =>
        (hf c ⟨x, hθ.ker_le x.2⟩ x.2).symm
    · lift x to S using hθ.mem_of_eq_one hx
      lift y to S using hθ.mem_of_eq_one hy
      rw [← S.coe_mul, hf c (x * y) (hθ.ker.mul_mem hx hy), hf c x hx, hf c y hy, map_mul, hmul, hψ,
        show θ x = 1 from hx, one_mul]
    · lift d to S using (hθ.ne_zero_iff d).1 hd
      by_cases hx : θ x = 1
      · lift x to S using hθ.mem_of_eq_one hx
        refine (hf c (d * x * d⁻¹) ((hθ.map_conj d.2 _).trans hx)).trans ?_
        simp [cocycle_conj c.2, hψ, hx, hf]
      · rw [hzero c x hx, mul_zero, hzero c _ (by rwa [hθ.map_conj d.2])]
  let F : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] part θ :=
    { toFun c := ⟨f c, hmem c⟩
      map_add' a b := by ext x; by_cases hx : θ x = 1 <;> simp [f, hx]
      map_smul' a b := by ext x; by_cases hx : θ x = 1 <;> simp [f, hx] }
  have hF (c l) : F c = l ↔ ∀ x : S, θ x = 1 → c.1 (r x) = l.1 x := by
    refine ⟨fun h x hx => h ▸ (hf c x hx).symm, fun h => Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : θ x = 1
    exacts [(hf c ⟨x, hθ.mem_of_eq_one hx⟩ hx).trans (h _ hx), (hzero c x hx).trans (l.2.1 x hx).symm]
  have hker : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) = LinearMap.ker F := Submodule.ext fun c =>
    (mem_coboundaries_iff c.2 hd).trans (by simp [hF, hr.surjective.forall, hψ])
  have hsurj : Function.Surjective F := fun l => by
    obtain ⟨d, rfl⟩ := hr.surjective d
    obtain ⟨c, hc, hcl⟩ := exists_cocycle_of_mem_part hθ (hψ d ▸ hd) l.2
    have hcomp : ψ.comp r = hθ.toMonoidHom := MonoidHom.ext hψ
    have hconst : IsLocallyConstant (ψ.comp r) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have : Continuous fun y : S => x.1⁻¹ * y := by fun_prop
      filter_upwards [(this.tendsto' x 1 (by simp)).eventually hθ.eventually_eq_one] with y hy
      rw [← mul_inv_cancel_left x y, map_mul, show ψ.comp r (x⁻¹ * y) = 1 from
        (hψ _).trans (hy (x⁻¹ * y).2), mul_one]
    obtain ⟨c', hc', rfl⟩ := hr.exists_cocycle hconst (hcomp ▸ hc)
    exact ⟨⟨c', hc'⟩, (hF _ _).2 hcl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective hsurj), hf⟩

theorem trace_eq_trace [S.Normal] (hθ : IsCharacter S θ) (hψ : ∀ x, ψ (r x) = θ x) {d : V}
    (hd : ψ d ≠ 1) {e : G} (he : conj e θ = θ) {k : V → V}
    (hk : ∀ x, r (MulAut.conjNormal e⁻¹ x) = k (r x)) {A : Module.End ℂ_[p] (TwistedFirstCohomology ψ)} (hA : IsActionOnCohomology ψ k A) :
    trace θ e = LinearMap.trace _ _ A := by
  obtain ⟨Φ, hΦ⟩ := hr.exists_equiv_part hθ hψ hd
  rw [trace_eq he, ← LinearMap.trace_conj' A Φ]
  refine congrArg _ (LinearMap.ext <| Φ.surjective.forall.2 <|
    (Submodule.Quotient.mk_surjective _).forall.2 fun c => ?_)
  obtain ⟨c', hc', hAc⟩ := hA c
  rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply, hAc]
  ext x
  by_cases hx : θ x = 1
  · lift x to S using hθ.mem_of_eq_one hx
    rw [hΦ c' x hx, hc', Function.comp_apply, ← hk,
      ← hΦ c _ (by simpa using (congrFun he x).trans hx)]
    simp
  · exact (conj_mem_part he _ (Φ _).2 |>.1 x hx).trans ((Φ _).2.1 x hx).symm

end IsProQuotient
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
