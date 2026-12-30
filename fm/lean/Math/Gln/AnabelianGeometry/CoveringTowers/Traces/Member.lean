import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level
import Gln.AnabelianGeometry.CoveringTowers.Traces.Eigenspace

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Traces

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V W : Family p X.group} {N U U₀ : Subgroup X.group} {χ : U →* PadicAlgCl p}

omit [Fact p.Prime] in
theorem Traces.finiteIndex_subgroupOf (hN : IsOpenIn N X.kernel) (hU : U ≤ X.kernel) :
    (N.subgroupOf U).FiniteIndex :=
  ⟨mt (Subgroup.relIndex_eq_zero_of_le_right hU) (hN.relIndex_ne_zero X.isClosed_kernel)⟩

theorem Traces.le_map_ker_iff : N ≤ χ.ker.map U.subtype ↔ N ≤ U ∧ N.subgroupOf U ≤ χ.ker :=
  ⟨fun h => ⟨h.trans (Subgroup.map_subtype_le _), fun _ hx =>
    (Subgroup.mem_map_iff_mem U.subtype_injective).1 (h hx)⟩, fun h x hx => ⟨⟨x, h.1 hx⟩, h.2 hx, rfl⟩⟩

theorem Traces.exists_normal_le_ker (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) :
    ∃ N : Subgroup X.group, N.Normal ∧ IsOpenIn N X.kernel ∧ (N.subgroupOf U).FiniteIndex ∧ N ≤ U ∧
      N.subgroupOf U ≤ χ.ker :=
  have hN := ((IsOpenIn.map_subtype hχ).trans hU).normalCore
  ⟨_, inferInstance, hN, finiteIndex_subgroupOf hN hU.le, le_map_ker_iff.1 (Subgroup.normalCore_le _)⟩

theorem Agree.member_eq (h : Agree X V W) (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) :
    V.member χ = W.member χ := by
  rw [Family.member, h _ ((IsOpenIn.map_subtype hχ).trans hU).normalCore, Family.member]

namespace IsIntegralFamily

variable (hV : IsIntegralFamily ρ X V)
include hV

theorem isClassFunction [N.Normal] (hN : IsOpenIn N X.kernel) : IsClassFunction N (V N) := by
  obtain ⟨_, r, hr, h⟩ := hV.character N hN
  exact ⟨fun n hn x => by simp [h, hr n hn], fun a b => by simp only [h, map_mul, (r a).trace_mul_comm]⟩

theorem member_eq_eigenspaceTrace (hU : U ≤ X.kernel) {N : Subgroup X.group} [N.Normal]
    (hN : IsOpenIn N X.kernel) (hNχ : N ≤ χ.ker.map U.subtype) :
    V.member χ = eigenspaceTrace (V N) N χ := by
  obtain ⟨hU', hχ'⟩ := le_map_ker_iff.1 (χ.ker.map U.subtype).normalCore_le
  have hle := Subgroup.normal_le_normalCore.2 hNχ
  have hN' := hN.mono hle (hU'.trans hU)
  have := finiteIndex_subgroupOf hN hU
  have := finiteIndex_subgroupOf hN' hU
  have := finiteIndex_subgroupOf hN hN'.le
  have h := hV.invariants _ _ hN hle hN'.le
  rw [Family.member, h]
  exact funext ((hV.isClassFunction hN).eigenspaceTrace_invariants (le_map_ker_iff.1 hNχ).2 hle hU' hχ'
    (h ▸ hV.isClassFunction hN'))

theorem member_eq [N.Normal] (hU : U ≤ X.kernel) (hN : IsOpenIn N X.kernel) (hNU : N ≤ U)
    (hNχ : N.subgroupOf U ≤ χ.ker) : V.member χ = eigenspaceTrace (V N) N χ :=
  hV.member_eq_eigenspaceTrace hU hN (le_map_ker_iff.2 ⟨hNU, hNχ⟩)

theorem member_one [U.Normal] (hU : IsOpenIn U X.kernel) : V.member (1 : U →* PadicAlgCl p) = V U :=
  (hV.member_eq hU.le hU le_rfl (by simp)).trans (hV.invariants U U hU le_rfl hU.le).symm

theorem continuous_member (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) :
    Continuous (V.member χ) := by
  obtain ⟨N, _, hN, _, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  obtain ⟨_, r, -, h⟩ := hV.character N hN
  rw [hV.member_eq hU.le hN hNU hNχ, funext h]
  exact continuous_eigenspaceTrace r.continuous.matrix_trace

theorem member_mul_left (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) (x : U) (e : X.group) :
    V.member χ (x * e) = χ x * V.member χ e := by
  obtain ⟨N, _, hN, _, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  rw [hV.member_eq hU.le hN hNU hNχ, (hV.isClassFunction hN).eigenspaceTrace_mul_left hNχ]

theorem member_mul_right (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) (x : U) (e : X.group) :
    V.member χ (e * x) = χ x * V.member χ e := by
  obtain ⟨N, _, hN, _, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  rw [hV.member_eq hU.le hN hNU hNχ, (hV.isClassFunction hN).eigenspaceTrace_mul_right hNχ]

theorem member_conj (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) (a : X.group)
    (ha : ∀ x, x ∈ U ↔ a * x * a⁻¹ ∈ U₀) {χ₀ : U₀ →* PadicAlgCl p}
    (hχ₀ : ∀ x : U, χ₀ ⟨a * x * a⁻¹, (ha x).1 x.2⟩ = χ x) (e : X.group) :
    V.member χ₀ (a * e * a⁻¹) = V.member χ e := by
  obtain ⟨N, hn, hN, _, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  have hU₀ : U₀ ≤ X.kernel := (MulAut.conj a).surjective.forall.2 fun x hx =>
    Subgroup.Normal.conj_mem inferInstance x (hU.le ((ha x).2 hx)) a
  have hN₀ : N ≤ χ₀.ker.map U₀.subtype := fun x hx =>
    have hx' := hn.conj_mem' x hx a
    ⟨_, (hχ₀ ⟨_, hNU hx'⟩).trans (hNχ (x := ⟨_, hNU hx'⟩) hx'), by simp [mul_assoc]⟩
  have := finiteIndex_subgroupOf hN hU₀
  rw [hV.member_eq hU.le hN hNU hNχ, hV.member_eq_eigenspaceTrace hU₀ hN hN₀,
    (hV.isClassFunction hN).eigenspaceTrace_conj hNχ (le_map_ker_iff.1 hN₀).2 a ha hχ₀]

theorem member_eq_zero (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) {e : X.group}
    (he : e ∈ Subgroup.normalizer (U : Set X.group)) (heχ : e ∉ characterStabilizer χ) :
    V.member χ e = 0 := by
  by_contra h
  refine heχ (mem_characterStabilizer_iff.2 ⟨he, fun x => mul_right_cancel₀ h ?_⟩)
  rw [← hV.member_mul_left hU hχ, ← hV.member_mul_right hU hχ, inv_mul_cancel_right]

theorem member_apply_one (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) (hχ₁ : χ ≠ 1) :
    V.member χ 1 = (2 * g - 2) * U.relIndex X.kernel := by
  obtain ⟨N, _, hN, hi, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (show N.relIndex U ≠ 0 from hi.1)) ?_
  rw [hV.member_eq hU.le hN hNU hNχ,
    (hV.isClassFunction hN).eigenspaceTrace_one hNχ hNU hχ₁ fun x hx => (hV.deck N hN x (hU.le hx)).2,
    (hV.deck N hN 1 (one_mem _)).1 (one_mem _), ← Subgroup.relIndex_mul_relIndex N U _ hNU hU.le,
    Nat.cast_mul]
  ring

theorem exists_representation (hU : IsOpenIn U X.kernel) (hχ : IsOpen (χ.ker : Set U)) (hχ₁ : χ ≠ 1)
    {n : ℕ} (hn : n = (2 * g - 2) * U.relIndex X.kernel) :
    ∃ r : characterStabilizer χ →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p),
      (∀ x : U, r ⟨x, le_characterStabilizer χ x.2⟩ = χ x • 1) ∧
        ∀ e : characterStabilizer χ, V.member χ e = (r e).trace := by
  obtain ⟨N, _, hN, _, hNU, hNχ⟩ := exists_normal_le_ker hU hχ
  obtain ⟨_, r, hr, h⟩ := hV.character N hN
  obtain ⟨m, s, hs, ht⟩ := exists_eigenspace hNχ r hr
  rw [← funext h, ← hV.member_eq hU.le hN hNU hNχ] at ht
  have hm := (hV.member_apply_one hU hχ hχ₁).symm.trans (ht 1)
  rw [map_one, Matrix.trace_one, Fintype.card_fin, sub_mul, sub_eq_iff_eq_add] at hm
  obtain rfl : n = m := by
    rw [hn, Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add (mod_cast hm)
  exact ⟨s, hs, ht⟩

theorem member_comp_inclusion_eq_sum (hU : IsOpenIn U X.kernel) (h : U ≤ U₀) (hU₀ : U₀ ≤ X.kernel)
    {χ : U₀ →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set U₀)) {ι : Type*} {s : Finset ι}
    {ψ : ι → U₀ →* PadicAlgCl p} (hs : s.card = U.relIndex U₀)
    (hψ : ∀ i, U.subgroupOf U₀ ≤ (ψ i).ker) (h₀ : ∀ x : U₀, x.1 ∉ U → ∑ i ∈ s, ψ i x = 0) (e : X.group) :
    V.member (χ.comp (Subgroup.inclusion h)) e = ∑ i ∈ s, V.member (χ * ψ i) e := by
  obtain ⟨N, _, hN, _, hNU, hNχ⟩ := exists_normal_le_ker (χ := χ.comp (Subgroup.inclusion h)) hU
    (hχ.preimage (continuous_inclusion h))
  have := finiteIndex_subgroupOf hN hU₀
  have hNχ₀ : N.subgroupOf U₀ ≤ χ.ker := fun x hx => hNχ (x := ⟨x, hNU hx⟩) hx
  rw [hV.member_eq hU.le hN hNU hNχ,
    (hV.isClassFunction hN).eigenspaceTrace_comp_inclusion hNU h hNχ₀ hs hψ h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hV.member_eq hU₀ hN (hNU.trans h) fun x hx => ?_]
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, hNχ₀ hx, hψ i (hNU hx), one_mul]

theorem member_comp_inclusion_eq_finsum (hU : IsOpenIn U X.kernel) (h : U ≤ U₀) (hU₀ : U₀ ≤ X.kernel)
    (hab : ⁅U₀, U₀⁆ ≤ U) {χ : U₀ →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set U₀)) (e : X.group) :
    V.member (χ.comp (Subgroup.inclusion h)) e =
      ∑ᶠ ψ : {ψ : U₀ →* PadicAlgCl p // U.subgroupOf U₀ ≤ ψ.ker}, V.member (χ * ψ.1) e := by
  classical
  have hc : commutator U₀ ≤ U.subgroupOf U₀ :=
    Subgroup.commutator_le.2 fun x _ y _ => hab (Subgroup.commutator_mem_commutator x.2 y.2)
  have := Subgroup.Normal.of_commutator_le _ hc
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 hc
  have := finiteIndex_subgroupOf hU hU₀
  let _ : CommGroup (U₀ ⧸ U.subgroupOf U₀) := ⟨mul_comm'⟩
  have := @Fintype.ofFinite _ (Iwasawa.finite_characters p (U₀ ⧸ U.subgroupOf U₀))
  let j : (U₀ ⧸ U.subgroupOf U₀ →* PadicAlgCl p) ≃ {ψ : U₀ →* PadicAlgCl p // U.subgroupOf U₀ ≤ ψ.ker} :=
    ⟨fun ψ => ⟨ψ.comp (QuotientGroup.mk' _), fun x hx => by simp [(QuotientGroup.eq_one_iff x).2 hx]⟩,
      fun ψ => QuotientGroup.lift _ ψ.1 ψ.2, fun _ => QuotientGroup.monoidHom_ext _ rfl, fun _ => rfl⟩
  rw [← finsum_comp_equiv j, finsum_eq_sum_of_fintype]
  refine hV.member_comp_inclusion_eq_sum hU h hU₀ hχ
    (Fintype.card_eq_nat_card.trans (Iwasawa.card_characters p _)) (fun ψ => (j ψ).2) (fun x hx => ?_) e
  rw [← finsum_eq_sum_of_fintype]
  exact (Iwasawa.finsum_characters p (x : U₀ ⧸ U.subgroupOf U₀)).trans
    (ite_eq_right (mt (QuotientGroup.eq_one_iff x).1 hx))

theorem eq_of_member_eq (hW : IsIntegralFamily ρ X W)
    (h : ∀ χ : X.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set X.kernel) → χ ≠ 1 →
      ∀ e ∈ characterStabilizer χ, V.member χ e = W.member χ e)
    {N : Subgroup X.group} [N.Normal] (hN : IsOpenIn N X.kernel) (hab : derived X.kernel 1 ≤ N) :
    V N = W N := by
  ext e
  have hab' : ⁅X.kernel, X.kernel⁆ ≤ N := (Subgroup.le_topologicalClosure _).trans hab
  rw [← hV.member_one hN, ← hW.member_one hN, ← MonoidHom.one_comp (Subgroup.inclusion hN.le),
    hV.member_comp_inclusion_eq_finsum hN _ le_rfl hab' (by simp),
    hW.member_comp_inclusion_eq_finsum hN _ le_rfl hab' (by simp)]
  refine finsum_congr fun ⟨ψ, hψ⟩ => ?_
  have ho := Subgroup.isOpen_mono hψ hN.isOpen
  rw [show 1 * ψ = ψ from one_mul ψ]
  obtain rfl | hψ₁ := eq_or_ne ψ 1
  · rw [hV.member_one (.refl _), hW.member_one (.refl _), hV.base, hW.base]
  by_cases he : e ∈ characterStabilizer ψ
  · exact h ψ ho hψ₁ e he
  have hn : e ∈ Subgroup.normalizer (X.kernel : Set X.group) := X.kernel.normalizer_eq_top.ge trivial
  rw [hV.member_eq_zero (.refl _) ho hn he, hW.member_eq_zero (.refl _) ho hn he]

end IsIntegralFamily

end MainClauses.AnabelianReciprocity.Tower
