import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence

noncomputable section

namespace PadicSections
namespace G

section
variable {C : Type} [Field C]

private theorem valuation_lt_one_iff_mem_and_inv_notMem₁₀ {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x ≠ 0 → x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff _).1 h.le, fun _ hi => ?_⟩
    have h1 := (A.valuation_le_one_iff _).2 hi
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).2 (by simpa using h)
    exact absurd h1 (not_le.2 h2)
  · rintro ⟨_, h⟩
    have h1 : ¬ A.valuation x⁻¹ ≤ 1 := fun h' => h hx ((A.valuation_le_one_iff _).1 h')
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).1 (not_le.1 h1)
    simpa using h2

private theorem mem_act_iff_symm_mem (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (a : HE.Cl C) :
    a ∈ HE.act g u ↔ g.symm a ∈ u := by
  simp [HE.act, ValuationSubring.mem_comap]

private theorem valuation_act_lt_one_iff (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (x : HE.Cl C) :
    (HE.act g u).valuation x < 1 ↔ u.valuation (g.symm x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₁₀, valuation_lt_one_iff_mem_and_inv_notMem₁₀, mem_act_iff_symm_mem, mem_act_iff_symm_mem, map_inv₀]
  simp

private theorem galois_conj_apply (g x : HE.GK C) (a : HE.Cl C) :
    (g * x * g⁻¹) a = g (x (g.symm a)) := rfl

private theorem conj_stabilizes_act {g x : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (h : ∀ a, x a ∈ u ↔ a ∈ u) : ∀ a, (g * x * g⁻¹) a ∈ HE.act g u ↔ a ∈ HE.act g u := by
  intro a
  simp only [mem_act_iff_symm_mem, galois_conj_apply, AlgEquiv.symm_apply_apply]
  exact h _

private theorem inertAt_conj_act₂ {g x : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (h : HE.InertAt x u) : HE.InertAt (g * x * g⁻¹) (HE.act g u) := by
  refine ⟨conj_stabilizes_act h.1, fun a ha => ?_⟩
  rw [valuation_act_lt_one_iff]
  rw [mem_act_iff_symm_mem] at ha
  simpa [map_sub, galois_conj_apply] using h.2 _ ha

private theorem act_inv_act_valuationSubring (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) :
    HE.act g⁻¹ (HE.act g u) = u := by
  ext a
  rw [mem_act_iff_symm_mem, mem_act_iff_symm_mem, AlgEquiv.aut_inv, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

private theorem frobenius_conj_act₂ {p n : ℕ} {g x : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (h : HE.Fr p x u n) : HE.Fr p (g * x * g⁻¹) (HE.act g u) n := by
  refine ⟨h.1, conj_stabilizes_act h.2.1, fun a ha => ?_⟩
  rw [valuation_act_lt_one_iff]
  rw [mem_act_iff_symm_mem] at ha
  simpa [map_sub, map_pow, galois_conj_apply] using h.2.2 _ ha

private theorem proL_mul_mul_inv {r : ℕ} {g x : HE.GK C} (h : HE.IsProLElement r x) :
    HE.IsProLElement r (g * x * g⁻¹) := by
  intro N hN
  have hO : IsOpen (((N.comap (MulAut.conj g).toMonoidHom : Subgroup (HE.GK C))) : Set (HE.GK C)) := by
    rw [Subgroup.coe_comap]
    exact hN.preimage (by
      show Continuous fun y : HE.GK C => g * y * g⁻¹
      fun_prop)
  obtain ⟨a, ha⟩ := h _ hO
  refine ⟨a, ?_⟩
  rw [conj_pow]
  simpa [MulAut.conj_apply] using ha

private theorem conj_mem_closure_zpowers_conj (g : HE.GK C) {t z : HE.GK C}
    (hz : z ∈ closure (Subgroup.zpowers t : Set (HE.GK C))) :
    g * z * g⁻¹ ∈ closure (Subgroup.zpowers (g * t * g⁻¹) : Set (HE.GK C)) := by
  refine map_mem_closure (f := fun y : HE.GK C => g * y * g⁻¹) (by fun_prop) hz ?_
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact Subgroup.mem_zpowers_iff.2 ⟨k, conj_zpow⟩

end

theorem inertialPairEquivariant_holds : InertialPairEquivariant := by
  intro p _ K' _ th r s W hH g
  obtain ⟨ta, ph, n, hP, hI, hS, hne, hIW, hF, hW⟩ := hH
  refine ⟨g * ta * g⁻¹, g * ph * g⁻¹, n, proL_mul_mul_inv hP, inertAt_conj_act₂ hI, ?_, ?_, ?_,
    frobenius_conj_act₂ hF, ?_⟩
  · intro x hx hxP
    have hy : HE.InertAt (g⁻¹ * x * g⁻¹⁻¹) s := by
      have := inertAt_conj_act₂ (g := g⁻¹) hx
      rwa [act_inv_act_valuationSubring] at this
    obtain ⟨h, hh, hmem⟩ := hS _ hy (proL_mul_mul_inv hxP)
    refine ⟨g * h * g⁻¹, inertAt_conj_act₂ hh, ?_⟩
    have := conj_mem_closure_zpowers_conj g hmem
    convert this using 1
    group
  · rw [map_mul, map_mul, map_inv]
    intro h
    apply hne
    have := congrArg (fun y => (th g)⁻¹ * y * th g) h
    simpa [mul_assoc] using this
  · rw [map_mul, map_mul, map_inv]
    exact inertAt_conj_act₂ hIW
  · simp only [map_mul, map_inv]
    exact conj_stabilizes_act hW

end G
end PadicSections
