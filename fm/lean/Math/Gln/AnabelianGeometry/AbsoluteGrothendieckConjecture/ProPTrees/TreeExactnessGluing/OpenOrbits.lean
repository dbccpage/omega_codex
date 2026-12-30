import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Defs

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
open MulAction
noncomputable section

section grp
variable {F : Type} [Group F]

open Classical in
def df_H (U S : Subgroup F) {n : ℕ} (h : F → ZMod n) (x : F) : ZMod n :=
  if hx : ∃ s ∈ S, x * s⁻¹ ∈ U then h hx.choose else 0

theorem df_H_eq (U S : Subgroup F) {n : ℕ} (h : F → ZMod n)
    (hh : ∀ x ∈ S, ∀ y ∈ S, h (x * y) = h x + h y) (hk : ∀ s ∈ S, s ∈ U → h s = 0) {x s : F}
    (hs : s ∈ S) (hxs : x * s⁻¹ ∈ U) : df_H U S h x = h s := by
  have hx : ∃ s ∈ S, x * s⁻¹ ∈ U := ⟨s, hs, hxs⟩
  rw [df_H, dif_pos hx]
  obtain ⟨hs1, hs2⟩ := hx.choose_spec
  have hm : hx.choose * s⁻¹ ∈ U := by
    have h1 := U.mul_mem (U.inv_mem hs2) hxs
    have e : (x * hx.choose⁻¹)⁻¹ * (x * s⁻¹) = hx.choose * s⁻¹ := by group
    rwa [e] at h1
  have hS : hx.choose * s⁻¹ ∈ S := S.mul_mem hs1 (S.inv_mem hs)
  have h2 := hh _ hS s hs
  rw [inv_mul_cancel_right, hk _ hS hm, zero_add] at h2
  exact h2

variable {V : Type} [MulAction F V]

theorem exists_stabilizer_mul_inv_mem (U : Subgroup F) {a : V} {x u : F} (hu : u ∈ U) (h : x • a = u • a) :
    ∃ s ∈ stabilizer F a, x * s⁻¹ ∈ U := by
  refine ⟨u⁻¹ * x, ?_, ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  · rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]; exact hu

theorem df_T_ex (U : Subgroup F) {R : ℕ} (r : Fin R → V)
    (hcov : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (huniq : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') :
    ∃ (ωf : V → Fin R) (T : V → F), (∀ (g : F) v, ωf (g • v) = ωf v) ∧ (∀ ω, ωf (r ω) = ω) ∧
      (∀ v, ∃ u ∈ U, T v • r (ωf v) = u • v) ∧ (∀ v, ∀ u ∈ U, T (u • v) = T v) ∧
      ∀ ω, T (r ω) = 1 := by
  classical
  choose ωf xf hxf using hcov
  have hω : ∀ (g : F) v, ωf (g • v) = ωf v := by
    intro g v
    apply huniq (ωf (g • v)) (ωf v) ((xf v)⁻¹ * g⁻¹ * xf (g • v))
    rw [mul_smul, mul_smul, hxf, inv_smul_smul, inv_smul_eq_iff]
    exact (hxf v).symm
  have hωr : ∀ ω, ωf (r ω) = ω := fun ω => huniq _ _ (xf (r ω)) (hxf (r ω))
  obtain ⟨rep, hrep, hrepU⟩ : ∃ rep : V → V, (∀ v, ∃ u ∈ U, rep v = u • v) ∧
      ∀ v, ∀ u ∈ U, rep (u • v) = rep v := by
    have hO : ∀ v, ∀ u ∈ U, {w : V | ∃ u' ∈ U, w = u' • u • v} = {w : V | ∃ u' ∈ U, w = u' • v} := by
      intro v u hu
      ext w
      constructor
      · rintro ⟨u', hu', hw⟩; exact ⟨u' * u, U.mul_mem hu' hu, by rw [hw, mul_smul]⟩
      · rintro ⟨u', hu', hw⟩
        exact ⟨u' * u⁻¹, U.mul_mem hu' (U.inv_mem hu), by rw [hw, mul_smul, inv_smul_smul]⟩
    refine ⟨fun v => @Classical.epsilon V ⟨v⟩ (· ∈ {w : V | ∃ u' ∈ U, w = u' • v}), fun v => ?_, ?_⟩
    · exact Classical.epsilon_spec (p := (· ∈ {w : V | ∃ u' ∈ U, w = u' • v}))
        ⟨v, 1, U.one_mem, (one_smul F v).symm⟩
    · intro v u hu
      show @Classical.epsilon V ⟨u • v⟩ (· ∈ {w : V | ∃ u' ∈ U, w = u' • u • v}) = _
      rw [hO v u hu]
  refine ⟨ωf, fun v => if ∃ u ∈ U, r (ωf v) = u • v then 1 else xf (rep v), hω, hωr, ?_, ?_, ?_⟩
  · intro v
    by_cases hc : ∃ u ∈ U, r (ωf v) = u • v
    · obtain ⟨u, hu, he⟩ := hc
      refine ⟨u, hu, ?_⟩
      show (if ∃ u ∈ U, r (ωf v) = u • v then 1 else xf (rep v)) • r (ωf v) = u • v
      rw [if_pos ⟨u, hu, he⟩, one_smul]; exact he
    · obtain ⟨u, hu, hw⟩ := hrep v
      refine ⟨u, hu, ?_⟩
      show (if ∃ u ∈ U, r (ωf v) = u • v then 1 else xf (rep v)) • r (ωf v) = u • v
      rw [if_neg hc]
      have e1 : ωf (rep v) = ωf v := by rw [hw, hω]
      calc xf (rep v) • r (ωf v) = xf (rep v) • r (ωf (rep v)) := by rw [e1]
        _ = rep v := hxf _
        _ = u • v := hw
  · intro v u hu
    show (if ∃ u' ∈ U, r (ωf (u • v)) = u' • u • v then 1 else xf (rep (u • v))) =
      (if ∃ u' ∈ U, r (ωf v) = u' • v then 1 else xf (rep v))
    have hc : (∃ u' ∈ U, r (ωf (u • v)) = u' • u • v) ↔ (∃ u' ∈ U, r (ωf v) = u' • v) := by
      rw [hω]
      constructor
      · rintro ⟨u', hu', he⟩; exact ⟨u' * u, U.mul_mem hu' hu, by rw [he, mul_smul]⟩
      · rintro ⟨u', hu', he⟩
        exact ⟨u' * u⁻¹, U.mul_mem hu' (U.inv_mem hu), by rw [he, mul_smul, inv_smul_smul]⟩
    by_cases h1 : ∃ u' ∈ U, r (ωf v) = u' • v
    · rw [if_pos (hc.2 h1), if_pos h1]
    · rw [if_neg (mt hc.1 h1), if_neg h1, hrepU v u hu]
  · intro ω
    show (if ∃ u ∈ U, r (ωf (r ω)) = u • r ω then 1 else xf (rep (r ω))) = 1
    rw [if_pos ⟨1, U.one_mem, by rw [one_smul, hωr]⟩]
end grp

section top
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {V : Type} [TopologicalSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]

theorem df_orb_open (U : Subgroup F) (hU : IsOpen (U : Set F)) {R : ℕ} (r : Fin R → V)
    (hcov : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (v : V) :
    IsOpen {w : V | ∃ u ∈ U, w = u • v} := by
  have hA : ∀ ω, IsOpen {x : F | x • r ω ∈ {w : V | ∃ u ∈ U, w = u • v}} := by
    intro ω
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨u, hu, hx⟩
    refine ⟨{y | y * x⁻¹ ∈ U}, ?_, hU.preimage (continuous_mul_const x⁻¹), ?_⟩
    · intro y hy
      refine ⟨y * x⁻¹ * u, U.mul_mem hy hu, ?_⟩
      rw [mul_smul, mul_smul, ← hx, inv_smul_smul]
    · show x * x⁻¹ ∈ U
      rw [mul_inv_cancel]; exact U.one_mem
  have hE : {w : V | ∃ u ∈ U, w = u • v}ᶜ =
      ⋃ ω, (fun x : F => x • r ω) '' {x : F | x • r ω ∈ {w : V | ∃ u ∈ U, w = u • v}}ᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨ω, x, hx⟩ := hcov w
      exact Set.mem_iUnion.2 ⟨ω, x, by rw [Set.mem_compl_iff, Set.mem_ofPred_eq, hx]; exact hw, hx⟩
    · intro hw
      obtain ⟨ω, x, hx, hxw⟩ := Set.mem_iUnion.1 hw
      rw [← hxw]; exact hx
  have hC : IsClosed {w : V | ∃ u ∈ U, w = u • v}ᶜ := by
    rw [hE]
    exact isClosed_iUnion_of_finite fun ω =>
      ((hA ω).isClosed_compl.isCompact.image (continuous_id.smul continuous_const)).isClosed
  exact isClosed_compl_iff.1 hC
end top
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
