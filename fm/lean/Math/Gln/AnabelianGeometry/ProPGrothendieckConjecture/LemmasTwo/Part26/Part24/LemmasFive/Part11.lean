import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {U V H : Subgroup X.P} {l : ℕ}
theorem v2_nz (hl : l.Prime) (hi : H.relIndex U = l) (nr : ∀ u ∈ U, ∀ h ∈ H, u * h * u⁻¹ ∈ H) {s s' : X.P} (hs : s ∈ U) (ns : s ∉ H) (hs' : s' ∈ U) (ns' : s' ∉ H) {F : H → ℤ_[p]}
    (h : F ∈ NormZeroClasses X H s l) : F ∈ NormZeroClasses X H s' l := by
  obtain ⟨hF, hz⟩ := h
  obtain ⟨-, aF⟩ := mem_homClassModule_iff.1 hF
  refine ⟨hF, fun z hz' => ?_⟩
  have iF : ∀ a, F a⁻¹ = -F a := fun a => by
    have h1 : F 1 = 0 := by have := aF 1 1; rw [mul_one] at this; linear_combination -this
    have := aF a a⁻¹; rw [mul_inv_cancel, h1] at this; linear_combination -this
  have nK : (H.subgroupOf U).Normal := ⟨fun h hh u => nr u u.2 h hh⟩
  have : (H.subgroupOf U).FiniteIndex := ⟨by rw [show (H.subgroupOf U).index = l from hi]; exact hl.ne_zero⟩
  have := Fintype.ofFinite (U ⧸ H.subgroupOf U)
  let φ : U → ℤ_[p] := fun u => F ⟨u.1 * (z 0).1 * u.1⁻¹, nr u u.2 _ (z 0).2⟩
  have inv : ∀ u, ∀ h ∈ H.subgroupOf U, φ (u * h) = φ u := fun u h hh => by
    have e : (⟨(u * h).1 * (z 0).1 * (u * h).1⁻¹, nr _ (u * h).2 _ (z 0).2⟩ : H) = ⟨u.1 * h.1 * u.1⁻¹, nr u u.2 _ hh⟩ * ⟨u.1 * (z 0).1 * u.1⁻¹, nr u u.2 _ (z 0).2⟩ * ⟨u.1 * h.1 * u.1⁻¹, nr u u.2 _ hh⟩⁻¹ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
    show F _ = F _
    rw [e, aF, aF, iF]; ring
  have e1 : ∀ j, z j = ⟨s' ^ j * (z 0).1 * (s' ^ j)⁻¹, nr _ (U.pow_mem hs' j) _ (z 0).2⟩ := fun j => by
    induction j with
    | zero => exact Subtype.ext (by simp)
    | succ j ih => exact Subtype.ext (by
        rw [hz' j, ih]
        show s' * (s' ^ j * (z 0).1 * (s' ^ j)⁻¹) * s'⁻¹ = s' ^ (j + 1) * (z 0).1 * (s' ^ (j + 1))⁻¹
        rw [pow_succ']; group)
  let w : ℕ → H := fun j => ⟨s ^ j * (z 0).1 * (s ^ j)⁻¹, nr _ (U.pow_mem hs j) _ (z 0).2⟩
  have e2 := hz w fun j => by
    show s ^ (j + 1) * (z 0).1 * (s ^ (j + 1))⁻¹ = s * (s ^ j * (z 0).1 * (s ^ j)⁻¹) * s⁻¹
    rw [pow_succ']; group
  have k1 := v2_cs (H.subgroupOf U) hl hi (s := ⟨s, hs⟩) ns φ inv
  have k2 := v2_cs (H.subgroupOf U) hl hi (s := ⟨s', hs'⟩) ns' φ inv
  calc ∑ j ∈ Finset.range l, F (z j) = ∑ j ∈ Finset.range l, φ (⟨s', hs'⟩ ^ j) := Finset.sum_congr rfl fun j _ => by rw [e1 j]; rfl
    _ = ∑ j ∈ Finset.range l, φ (⟨s, hs⟩ ^ j) := k2.trans k1.symm
    _ = ∑ j ∈ Finset.range l, F (w j) := rfl
    _ = 0 := e2
def v2_N (H : Subgroup X.P) (s : X.P) (l : ℕ) : Submodule ℤ_[p] (H → ℤ_[p]) where
  carrier := NormZeroClasses X H s l
  zero_mem' := ⟨Submodule.zero_mem _, fun z _ => by simp⟩
  add_mem' := fun a b => ⟨Submodule.add_mem _ a.1 b.1, fun z hz => by simp only [Pi.add_apply, Finset.sum_add_distrib, a.2 z hz, b.2 z hz, add_zero]⟩
  smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, fun z hz => by simp only [Pi.smul_apply, ← Finset.smul_sum, a.2 z hz, smul_zero]⟩
abbrev v2_r (i : V ≤ H) : (H → ℤ_[p]) →ₗ[ℤ_[p]] V → ℤ_[p] := LinearMap.funLeft ℤ_[p] ℤ_[p] (Subgroup.inclusion i)
theorem v2_to (hl : l.Prime) (hi : H.relIndex U = l) (nr : ∀ u ∈ U, ∀ h ∈ H, u * h * u⁻¹ ∈ H) (i : V ≤ H) {s : X.P} (hs : s ∈ U) (ns : s ∉ H) : ClassSubmoduleOfSubgroups X U V l {H} = (v2_N X H s l).map (v2_r X i) := by
  have e : ClassesAlongLine X U V l H = ((v2_N X H s l).map (v2_r X i) : Set (V → ℤ_[p])) := Set.ext fun E =>
    ⟨fun ⟨_, F, a, b⟩ => ⟨F, a s hs ns, b.symm⟩, fun ⟨F, a, b⟩ => ⟨i, F, fun s' hs' ns' => v2_nz X hl hi nr hs ns hs' ns' a, b.symm⟩⟩
  rw [ClassSubmoduleOfSubgroups, Set.biUnion_singleton, e, Submodule.span_eq]
theorem homClass_eq_zero_of_restrict_eq_zero (l0 : l ≠ 0) (ex : ∀ h ∈ H, h ^ l ∈ V) (i : V ≤ H) {F : H → ℤ_[p]} (hF : F ∈ HomClassModule p) (h : v2_r X i F = 0) : F = 0 := by
  obtain ⟨-, aF⟩ := mem_homClassModule_iff.1 hF
  have pw : ∀ (d : H) (j : ℕ), F (d ^ j) = j * F d := fun d j => by
    induction j with
    | zero =>
      have := aF 1 1; rw [mul_one] at this
      simp only [pow_zero, Nat.cast_zero, zero_mul]; linear_combination -this
    | succ j ih => rw [pow_succ, aF, ih]; push_cast; ring
  funext d
  have h1 : F (d ^ l) = 0 := congrFun h ⟨d.1 ^ l, ex d d.2⟩
  rw [pw] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 l0)
theorem v2_fr (l0 : l ≠ 0) (ex : ∀ h ∈ H, h ^ l ∈ V) (i : V ≤ H) (N : Submodule ℤ_[p] (H → ℤ_[p])) (hN : N ≤ HomClassModule p) : finrank ℤ_[p] (N.map (v2_r X i)) = finrank ℤ_[p] N := by
  have ij : Function.Injective ((v2_r X i).domRestrict N) := (injective_iff_map_eq_zero _).2 fun F h => Subtype.ext (homClass_eq_zero_of_restrict_eq_zero X l0 ex i (hN F.2) h)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj ij]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
