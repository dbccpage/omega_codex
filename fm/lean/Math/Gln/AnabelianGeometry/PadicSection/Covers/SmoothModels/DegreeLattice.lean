import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
open IsLocalRing Module Submodule

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_generators {κ R ι : Type} [Field κ] [Field R] [Algebra κ R] [CharP R p] {r B : ℕ}
    (hκ : Nat.card κ = p ^ r) (φ : ι → R)
    (h : ∀ (n : ℕ) (f : Fin n → ι), LinearIndependent κ (φ ∘ f) → n ≤ B) :
    ∃ n ≤ r * B, ∃ f : Fin n → ι, ∀ i, ∃ c : Fin n → ℕ, ∑ j, c j • φ (f j) = φ i := by
  let := ZMod.algebra R p
  have : Finite κ := Nat.finite_of_card_ne_zero (hκ ▸ pow_ne_zero r hp.out.ne_zero)
  obtain ⟨J, a, -, hspan, hind⟩ := exists_linearIndependent' κ φ
  have hle {n} (e : Fin n ↪ J) : n ≤ B := h n (a ∘ e) (hind.comp e e.injective)
  have : Fintype J := fintypeOfNotInfinite fun _ =>
    B.not_succ_le_self (hle (Fin.valEmbedding.trans (Infinite.natEmbedding J)))
  let W := span κ (Set.range (φ ∘ a))
  let U := span (ZMod p) (Set.range φ)
  have : Module.Finite κ W := .span_of_finite κ (Set.finite_range _)
  have : Finite W := Module.finite_of_finite κ
  have hUW : U ≤ AddSubgroup.toZModSubmodule p W.toAddSubgroup :=
    span_le.2 fun x hx => hspan.ge (subset_span hx)
  have hinj : Function.Injective fun x : U => (⟨x, hUW x.2⟩ : W) := fun x y e =>
    Subtype.ext (Subtype.mk.inj e)
  have : Finite U := .of_injective _ hinj
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [natCard_eq_pow_finrank (K := ZMod p) (V := U), natCard_eq_pow_finrank (K := κ) (V := W), hκ,
    Nat.card_zmod, ← pow_mul, Nat.pow_le_pow_iff_right hp.out.one_lt, finrank_span_eq_card hind] at hcard
  obtain ⟨u, hu, hU, -⟩ := exists_fun_fin_finrank_span_eq (ZMod p) (Set.range φ)
  choose f hf using hu
  refine ⟨_, hcard.trans (Nat.mul_le_mul_left r (hle (Fintype.equivFin J).symm)), f, fun i => ?_⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (hU.ge (subset_span ⟨i, rfl⟩))
  refine ⟨fun j => (c j).val, (Finset.sum_congr rfl fun j _ => ?_).trans hc⟩
  rw [hf, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

theorem finrank_le_of_graded {F : Type} [Field F] [Algebra ℚ_[p] F] {v : ValuationSubring F}
    {abs : AbsoluteValue F ℝ} {π : F} {e B : ℕ} (hc : ∀ a : ℚ_[p], abs (algebraMap _ F a) = ‖a‖)
    (hv : ∀ a, a ∈ v ↔ abs a ≤ 1) (he : abs π ^ e = (p : ℝ)⁻¹)
    (hπ : ∀ a ≠ 0, ∃ m : ℤ, abs a = abs π ^ m) (V : Submodule ℚ_[p] F)
    (hV : ∀ j : ℕ, ∃ n ≤ B, ∃ f : Fin n → {a : v // π ^ j * a ∈ V}, ∀ a : {a : v // π ^ j * a ∈ V},
      ∃ c : Fin n → ℕ, ∑ i, c i • residue v (f i).1 = residue v a.1) : finrank ℚ_[p] V ≤ e * B := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  have he0 : e ≠ 0 := fun h => hp1.ne (by rw [← he, h, pow_zero])
  have h1 : abs π < 1 := (pow_lt_one_iff_of_nonneg (abs.nonneg _) he0).1 (he ▸ hp1)
  have h0 : 0 < abs π := abs.pos fun h => by simp [h, he0, eq_comm, hp.out.ne_zero] at he
  have small {a : v} (ha : residue v a = 0) : abs a ≤ abs π := by
    rcases eq_or_ne a.1 0 with h | h
    · simp [h]
    obtain ⟨m, hm⟩ := hπ a h
    rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, v.mem_nonunits_iff_or,
      or_iff_right h, hv, map_inv₀, not_le, one_lt_inv₀ (abs.pos h), hm,
      zpow_lt_one_iff_right_of_lt_one₀ h0 h1] at ha
    simpa [hm] using zpow_le_zpow_right_of_le_one₀ h0 h1.le (show 1 ≤ m from ha)
  choose n hn f hf using hV
  let b (x : Σ j : Fin e, Fin (n j)) : V := ⟨_, (f x.1 x.2).2⟩
  suffices span ℚ_[p] (Set.range b) = ⊤ from (finrank_le_of_span_eq_top this).trans
    (by simpa using Finset.sum_le_sum (s := Finset.univ) fun (j : Fin e) _ => hn j)
  let : NormedField F := abs.toNormedField
  let : NormedSpace ℚ_[p] F := ⟨fun c a => show abs _ ≤ _ * abs a by rw [Algebra.smul_def, map_mul, hc]⟩
  have : Module.Finite ℚ_[p] (span ℚ_[p] (Set.range b)) := .span_of_finite _ (Set.finite_range _)
  rw [eq_top_iff']
  by_contra! hne
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between h1
  obtain ⟨x, hx, hfar⟩ := riesz_lemma (span ℚ_[p] (Set.range b)).closed_of_finiteDimensional hne hρ1
  have hx0 : x.1 ≠ 0 := fun h => hx (coe_eq_zero.1 h ▸ zero_mem _)
  obtain ⟨m, hm⟩ := hπ x hx0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (m.emod_nonneg (Nat.cast_ne_zero.2 he0))
  have hje : j < e := by have := m.emod_lt_of_pos (b := e) (by omega); omega
  obtain ⟨c, hc0, hcx⟩ : ∃ c : ℚ_[p], c ≠ 0 ∧ abs (algebraMap _ F c * π ^ j) = abs x :=
    ⟨p ^ (m / e), zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero), by
      rw [map_mul, hc, norm_zpow, Padic.norm_p, ← he, map_pow, hm, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_add₀ h0.ne', ← hj, Int.mul_ediv_add_emod]⟩
  obtain ⟨a, ha⟩ : ∃ a : v, algebraMap _ F c * π ^ j * a = x :=
    ⟨⟨x / (algebraMap _ F c * π ^ j), by rw [hv, map_div₀, hcx]; exact div_self_le_one _⟩,
      mul_div_cancel₀ _ (abs.pos_iff.1 (hcx ▸ abs.pos hx0))⟩
  obtain ⟨d, hd⟩ := hf j ⟨a, (V.smul_mem_iff hc0).1 (by rw [Algebra.smul_def, ← mul_assoc, ha]; exact x.2)⟩
  have hy := small (a := a - ∑ i, d i • (f j i).1) (by simp only [map_sub, map_sum, map_nsmul, hd, sub_self])
  have hfar : ρ * abs x ≤ abs (x - c • ∑ i, d i • b ⟨⟨j, hje⟩, i⟩ : V) :=
    hfar _ (smul_mem _ _ (sum_mem fun i _ => nsmul_mem (subset_span (Set.mem_range_self _)) _))
  have hxy : (x - c • ∑ i, d i • b ⟨⟨j, hje⟩, i⟩ : V).1 =
      algebraMap _ F c * π ^ j * (a - ∑ i, d i • (f j i).1 : v) := by
    simp only [AddSubgroupClass.coe_sub, coe_smul, AddSubmonoidClass.coe_finsetSum,
      AddSubmonoidClass.coe_nsmul, ← ha, mul_sub, b, Algebra.smul_def c, Finset.mul_sum, mul_smul_comm,
      mul_assoc]
  rw [hxy, map_mul, hcx] at hfar
  nlinarith [abs.pos hx0]

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
