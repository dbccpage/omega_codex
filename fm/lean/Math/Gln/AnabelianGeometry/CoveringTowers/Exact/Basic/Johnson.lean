import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.CupPrimitive
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.MagnusKernel
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Translation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  {c c' : Φ.group} {s t : DualModule Φ} {h : derived Φ.kernel 1 → ZMod p}

theorem johnson_apply_of_act (hc : ∀ s : DualModule Φ, act c s = s) (hh : IsCupPrimitive s t h)
    (x : derived Φ.kernel 1) : johnson c s t x = h (MulAut.conjNormal c x) - h x := by
  have hc' (s : DualModule Φ) : act c⁻¹ s = s := s.stabilizer.inv_mem (hc s)
  choose P hP using exists_isCupPrimitive (Φ := Φ)
  have (s t : DualModule Φ) : ∃ u : DualModule Φ, ∀ h, IsCupPrimitive s t h → ∀ x,
      u x = h (MulAut.conjNormal c x) - h x := by
    have h₁ := (hP s t).act c⁻¹
    rw [hc', hc', inv_inv] at h₁
    obtain ⟨u, hu⟩ := h₁.exists_sub (hP s t)
    refine ⟨u, fun h hh x => ?_⟩
    obtain ⟨v, hv⟩ := (hP s t).exists_sub hh
    linear_combination hu x + v.act_eq_self_iff.1 (hc v) x - hv (MulAut.conjNormal c x) + hv x
  choose J hJ using this
  have hJP s t := hJ s t _ (hP s t)
  refine Classical.epsilon_spec
    (p := fun B : DualModule Φ →ₗ[ZMod p] Module.End (ZMod p) (DualModule Φ) =>
      ∀ s t h, IsCupPrimitive s t h → ∀ x, B s t x = h (MulAut.conjNormal c x) - h x)
    ⟨LinearMap.mk₂ _ J (fun s s' t => ?_) (fun a s t => ?_) (fun s t t' => ?_) (fun a s t => ?_), hJ⟩
    s t h hh x <;> refine Characters.ext fun x => ?_
  · rw [hJ _ _ _ ((hP s t).add_left (hP s' t)), Characters.add_apply, hJP, hJP]; ring
  · rw [hJ _ _ _ ((hP s t).smul_left a), Characters.smul_apply, hJP]; ring
  · rw [hJ _ _ _ ((hP s t).add_right (hP s t')), Characters.add_apply, hJP, hJP]; ring
  · rw [hJ _ _ _ ((hP s t).smul_right a), Characters.smul_apply, hJP]; ring

theorem johnson_mul_of_act (hc : ∀ s : DualModule Φ, act c s = s) (hc' : ∀ s : DualModule Φ, act c' s = s)
    (s : DualModule Φ) : johnson (c * c') s = johnson c s + johnson c' s := by
  refine LinearMap.ext fun t => Characters.ext fun x => ?_
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  rw [LinearMap.add_apply, Characters.add_apply, ← (johnson c s t).act_eq_self_iff.1 (hc' _),
    johnson_apply_of_act (fun s => s.stabilizer.mul_mem (hc s) (hc' s)) hh, johnson_apply_of_act hc hh,
    johnson_apply_of_act hc' hh, map_mul, MulAut.mul_apply, sub_add_sub_cancel]

theorem johnson_conj_of_act (hc : ∀ s : DualModule Φ, act c s = s) (e : Φ.group) (s t : DualModule Φ) :
    johnson (e * c * e⁻¹) (act e s) (act e t) = act e (johnson c s t) := by
  refine Characters.ext fun x => ?_
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  rw [johnson_apply_of_act (fun s => by simp [hc]) (hh.act e), act_apply, johnson_apply_of_act hc hh]
  simp

theorem johnson_inner (y : derived Φ.kernel 1) (s t : DualModule Φ) :
    johnson y.1 s t = s y • t - t y • s := by
  refine Characters.ext fun x => ?_
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  rw [johnson_apply_of_act (fun s => s.act_of_mem y.2) hh,
    show MulAut.conjNormal y.1 x = y * x * y⁻¹ from rfl, hh.map_conj]
  simp [mul_comm]

theorem johnson_of_mem_proPFrattini (hc : c ∈ proPFrattini p (derived Φ.kernel 1)) (s : DualModule Φ) :
    johnson c s = 0 := by
  have hU := isClosed_derived_kernel Φ 1
  have := (mem_proPFrattini_iff hU (x := ⟨c, proPFrattini_le hU hc⟩)).1 hc
  exact LinearMap.ext fun t => (johnson_inner ⟨c, proPFrattini_le hU hc⟩ s t).trans (by simp [this])

@[simp]
theorem johnson_one (s : DualModule Φ) : johnson (1 : Φ.group) s = 0 :=
  johnson_of_mem_proPFrattini (one_mem _) s

section MagnusKernel

variable (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1))

include hc

theorem johnson_apply (hh : IsCupPrimitive s t h) (x : derived Φ.kernel 1) :
    johnson c s t x = h (MulAut.conjNormal c x) - h x :=
  johnson_apply_of_act (act_of_mem_magnusKernel hc) hh x

theorem johnson_apply_eq (hh : IsCupPrimitive s t h) (x : derived Φ.kernel 1) :
    johnson c s t x = h (MulAut.conjNormal c x * x⁻¹) := by
  rw [johnson_apply hc hh, hh.map_mul_inv (s.act_eq_self_iff.1 (act_of_mem_magnusKernel hc s) x)]

theorem johnson_mul (hc' : c' ∈ magnusKernel Φ (derived Φ.kernel 1)) (s : DualModule Φ) :
    johnson (c * c') s = johnson c s + johnson c' s :=
  johnson_mul_of_act (act_of_mem_magnusKernel hc) (act_of_mem_magnusKernel hc') s

theorem johnson_inv (s : DualModule Φ) : johnson c⁻¹ s = -johnson c s :=
  eq_neg_of_add_eq_zero_left (by rw [← johnson_mul (inv_mem hc) hc, inv_mul_cancel, johnson_one])

theorem johnson_swap (s t : DualModule Φ) : johnson c t s = -johnson c s t := by
  refine Characters.ext fun x => ?_
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  rw [Characters.neg_apply, johnson_apply hc hh, johnson_apply hc hh.swap,
    s.act_eq_self_iff.1 (act_of_mem_magnusKernel hc s), t.act_eq_self_iff.1 (act_of_mem_magnusKernel hc t)]
  ring

theorem johnson_conj (e : Φ.group) (s t : DualModule Φ) :
    johnson (e * c * e⁻¹) (act e s) (act e t) = act e (johnson c s t) :=
  johnson_conj_of_act (act_of_mem_magnusKernel hc) e s t

theorem johnson_conj_eq (e : Φ.group) (s : DualModule Φ) :
    johnson (e * c * e⁻¹) (act e s) = act e * johnson c s * act e⁻¹ :=
  LinearMap.ext fun t => by simpa using johnson_conj hc e s (act e⁻¹ t)

theorem johnson_act {x : Φ.group} (hx : x ∈ Φ.kernel) (s t : DualModule Φ) :
    johnson c (act x s) (act x t) = act x (johnson c s t) := by
  have h := inv_mem (mem_magnusKernel.1 hc x hx)
  rw [← johnson_conj hc, show x * c * x⁻¹ = (c * x * c⁻¹ * x⁻¹)⁻¹ * c by group,
    johnson_mul (proPFrattini_le_magnusKernel h) hc, johnson_of_mem_proPFrattini h, zero_add]

theorem johnson_translation (x : Layer Φ.kernel) (s t : DualModule Φ) :
    johnson c (translation Φ x s) (translation Φ x t) = translation Φ x (johnson c s t) :=
  johnson_act hc (Quotient.out x : Φ.kernel).2 s t

theorem johnson_translation_left (x : Layer Φ.kernel) (s : DualModule Φ) :
    johnson c (translation Φ x s) = translation Φ x * johnson c s * translation Φ x⁻¹ :=
  LinearMap.ext fun t => by simpa using johnson_translation hc x s (translation Φ x⁻¹ t)

theorem johnson_commute_translation {x : Layer Φ.kernel} (hs : translation Φ x s = s) :
    Commute (johnson c s) (translation Φ x) :=
  LinearMap.ext fun t => by simpa [hs] using johnson_translation hc x s t

end MagnusKernel

theorem eventually_johnson_eq_zero (s t : DualModule Φ) :
    ∀ᶠ c in 𝓝 1, c ∈ magnusKernel Φ (derived Φ.kernel 1) → johnson c s t = 0 := by
  obtain ⟨h, hh⟩ := exists_isCupPrimitive s t
  exact hh.eventually_conj_eq.mono fun c h₁ hc => Characters.ext fun x =>
    (johnson_apply hc hh x).trans (sub_eq_zero.2 (h₁ x))

theorem exists_openNormal_johnson_eq_zero {S : Set (DualModule Φ)} (hS : S.Finite) :
    ∃ N : OpenNormalSubgroup Φ.group, ∀ c ∈ N, c ∈ magnusKernel Φ (derived Φ.kernel 1) →
      ∀ s ∈ S, ∀ t ∈ S, johnson c s t = 0 := by
  obtain ⟨N, hN⟩ := Profinite.exists_openNormal_subset
    (hS.eventually_all.2 fun s _ => hS.eventually_all.2 fun t _ => eventually_johnson_eq_zero s t)
  exact ⟨N, fun c h hc s hs t ht => hN h s hs t ht hc⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
