import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Classes
import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Stabilizer
import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Module Filter Characters

variable {p g : ℕ} [hp : Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Deep

theorem eventually_exists_le_pow (C : ℕ) : ∀ᶠ n in atTop, ∃ j, n ≤ p ^ j ∧ C * (j + 1) ≤ n := by
  filter_upwards [eventually_ge_atTop ((3 * C) ^ 2)] with n hn
  refine ⟨n.sqrt * 2, ?_, ?_⟩
  · rw [pow_mul]
    exact n.lt_succ_sqrt'.le.trans (Nat.pow_le_pow_left (Nat.lt_pow_self hp.1.one_lt) 2)
  · nlinarith [Nat.le_sqrt'.2 hn, n.sqrt_le, n.sqrt_le_self]

def stabilizer (δ : ℕ) (η : DualModule Φ) : Subgroup (Layer Φ.kernel) where
  carrier := {x | translation Φ x η - η ∈ classes Φ δ}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simpa [← Reduction.mk_of, mk_smul, DualModule.of_smul, translation_translation]
      using add_mem (smul_mem_socle (Reduction.of p x⁻¹) hy) hx
  inv_mem' {x} hx := by
    simpa [← Reduction.mk_of, mk_smul, DualModule.of_smul]
      using neg_mem (smul_mem_socle (Reduction.of p x) hx)

theorem mem_stabilizer {δ : ℕ} {η : DualModule Φ} {x : Layer Φ.kernel} :
    x ∈ stabilizer δ η ↔ translation Φ x η - η ∈ classes Φ δ := .rfl

theorem finrank_le_inf_fixedSpace {L : Subgroup Φ.group} (hL : IsOpenIn L Φ.kernel) {δ : ℕ}
    (B : Submodule (ZMod p) (DualModule Φ)) [FiniteDimensional (ZMod p) B]
    (hB : ∀ x ∈ L, ∀ η ∈ B, act x η - η ∈ classes Φ δ) : finrank (ZMod p) B ≤
      finrank (ZMod p) ↥(B ⊓ fixedSpace Φ L) + 2 * g * finrank (ZMod p) (classes Φ δ) := by
  obtain ⟨x, hx⟩ := exists_generators_modulo_derived (hL.isClosed (isClosed_derived_kernel Φ 0)) hL.le
  refine (finrank_le_add_card_mul (V' := B ⊓ fixedSpace Φ L) (classes Φ δ) (fun i => act (x i).1 - 1)
    (fun i => hB _ (x i).2) fun η hη h => ⟨hη, mem_fixedSpace.2 ?_⟩).trans_eq (by rw [Fintype.card_fin])
  exact hx (act.stabilizer η) ((isLocallyConstant_act η).isClosed_fiber η) (fun _ => act_of_mem η)
    fun i => sub_eq_zero.1 (h i)

theorem exists_subspace_isDeep (h : Setting ρ Φ) {e : Φ.group} (he : IsGeneral ρ (Φ.proj e))
    (S : Finset (DualModule Φ)) (m : ℕ) : ∃ L, ∃ B ≤ fixedSpace Φ L, m ≤ finrank (ZMod p) B ∧
      ∀ η ∈ B, act e η = η ∧ (η ≠ 0 → IsDeep Φ S L η) := by
  obtain ⟨δ, hδ⟩ := DualModule.exists_subset_filtration S.finite_toSet
  replace hδ : (S : Set (DualModule Φ)) ⊆ classes Φ δ := fun s hs => mem_classes.2 (hδ hs)
  obtain ⟨m', hm'⟩ := exists_gt (m + 2 * g * finrank (ZMod p) (classes Φ δ))
  obtain ⟨n, ⟨A, hAn, hdim, hA⟩, j, hnj, hjn⟩ := ((frequently_exists_fixed h he δ).and_eventually
    (eventually_exists_le_pow (p := p) ((2 * g + 1) * (p ^ (2 * g) + m')))).exists
  have hindex := index_range_pow p (Layer Φ.kernel)
  rw [rank_layer_kernel] at hindex
  obtain ⟨K, hK, B, hBA, hB, hstab⟩ := exists_stabilizer_eq hp.1 (by simpa using hindex 1)
    (pow_pos hp.1.pos (2 * g)) (stabilizer δ) (fun x => (classes Φ δ).comap (translation Φ x - 1))
    (fun _ _ => .rfl) m' _ _ ((hindex j).trans (pow_mul ..).symm) A
    (by rintro η hη _ ⟨x, rfl⟩; simp [mem_stabilizer, translation_pow_eq (socle_mono hnj (hAn hη))])
    (by rw [hdim]; refine le_trans ?_ hjn; rw [mul_right_comm]; gcongr ?_ * _; nlinarith)
  have hL := isOpenIn_preimage (Subgroup.isOpen_mono hK (isOpen_range_pow p _ j))
  have := Submodule.finiteDimensional_of_le (hBA.trans hAn)
  have hle := finrank_le_inf_fixedSpace hL (δ := δ) B <| by
    rintro _ ⟨x, hx, rfl⟩ η hη
    obtain rfl | h0 := eq_or_ne η 0
    · simp
    · simpa using (mem_stabilizer (x := Layer.mk _ x)).1 ((hstab η hη h0).ge hx)
  refine ⟨preimage K, B ⊓ _, inf_le_right, by omega, fun η hη => (hA η (hBA hη.1)).imp_right
    fun hann h0 => ⟨derived_le_preimage K, hL, hη.2, ?_, fun x hx hxη => ⟨⟨x, hx⟩, ?_, rfl⟩⟩⟩
  · exact DualModule.annihilator_le_iff.2 fun a ha s hs => hann h0 a ha s (hδ hs)
  · refine (hstab η hη.1 h0).le ((mem_stabilizer (x := Layer.mk _ _)).2 ?_)
    rw [translation_mk]
    exact Submodule.span_le.2 hδ hxη

end Deep

theorem deepStep (h : Setting ρ Φ) : DeepStep ρ Φ := by
  intro e he S m
  obtain ⟨L, A, hAL, hdim, hA⟩ := Deep.exists_subspace_isDeep h he S (m + 1 + ((2 * g) ^ 2 + 2 * g))
  obtain ⟨s, hs, h0⟩ := A.ne_bot_iff.1 (by rintro rfl; simp at hdim)
  have hL := (hA s hs).2 h0
  have hnorm : e ∈ Subgroup.normalizer (L : Set Φ.group) := Subgroup.mem_normalizer_iff.2 fun x => by
    rw [hL.mem_iff, hL.mem_iff]
    refine and_congr (by simp) ?_
    conv_rhs => rw [← (hA s hs).1, ← End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul]
    exact (act.apply_bijective e).1.eq_iff.symm
  obtain ⟨B, hBA, hB, η, hη⟩ :=
    exists_fixed_extension hL.derived_le hL.isOpenIn hnorm A hAL fun s hs => (hA s hs).1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (show m + 1 ≤ finrank (ZMod p) B by omega)
  let f := Fintype.linearCombination (ZMod p) v
  refine ⟨L, hL.derived_le, hnorm, η ∘ₗ B.subtype ∘ₗ f, fun a => (hη _ (f a).2).2, fun a ha => ?_⟩
  have : (f a).1 ≠ 0 :=
    Submodule.coe_eq_zero.not.2 ((map_ne_zero_iff f hv.fintypeLinearCombination_injective).2 ha)
  rw [show restrict _ ((η ∘ₗ B.subtype ∘ₗ f) a) = _ from (hη _ (f a).2).1]
  exact ⟨this, (hA _ (hBA (f a).2)).2 this⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
