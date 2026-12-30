import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.WittCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace ResidueFieldEmbeddings

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[reducible] def alg (v : HPlace k F) : Algebra k (IsLocalRing.ResidueField v.1) :=
  RingHom.toAlgebra ((IsLocalRing.residue v.1).comp (ConstantsToValuationRing₂ v))

attribute [local instance] alg

theorem finrank_eq (v : HPlace k F) : Module.finrank k (IsLocalRing.ResidueField v.1) = v.deg :=
  (place_deg_eq_finrank_residueField v).symm

theorem resid_alg (v : HPlace k F) (a : k) :
    KummerReductionSourceData.resid v.1 (algebraMap k F a) = algebraMap k (IsLocalRing.ResidueField v.1) a := by
  unfold KummerReductionSourceData.resid
  rw [dif_pos (v.2.1 a)]
  rfl

theorem fin_dim [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) :
    Module.Finite k (IsLocalRing.ResidueField v.1) :=
  Module.finite_of_finrank_pos (by rw [finrank_eq]; omega)

theorem card_eq [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) :
    Nat.card (IsLocalRing.ResidueField v.1) = Nat.card k ^ v.deg := by
  have := fin_dim v hd
  rw [Module.natCard_eq_pow_finrank (K := k), finrank_eq]

theorem frob_iff [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) (m : ℕ) :
    (∀ y : IsLocalRing.ResidueField v.1, y ^ (Nat.card k ^ m) = y) ↔ v.deg ∣ m := by
  have := fin_dim v hd
  have : Finite (IsLocalRing.ResidueField v.1) := Module.finite_of_finite k
  have := Fintype.ofFinite k
  have := Fintype.ofFinite (IsLocalRing.ResidueField v.1)
  rw [Nat.card_eq_fintype_card (α := k)]
  constructor
  · intro h
    rw [← finrank_eq, ← FiniteField.orderOf_frobeniusAlgHom k (IsLocalRing.ResidueField v.1)]
    apply orderOf_dvd_of_pow_eq_one
    refine AlgHom.ext fun y => ?_
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply]
    exact h y
  · rintro ⟨M, rfl⟩ y
    have hc : Fintype.card (IsLocalRing.ResidueField v.1) = Fintype.card k ^ v.deg := by
      rw [Fintype.card_eq_nat_card, card_eq v hd, Fintype.card_eq_nat_card]
    rw [pow_mul, ← hc]
    exact FiniteField.pow_card_pow M y


def ResidueFieldEmbeddings₂ (v : HPlace k F) (m : ℕ) : Set (IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k) :=
  {φ | (∀ a : k, φ (KummerReductionSourceData.resid v.1 (algebraMap k F a)) = algebraMap k (AlgebraicClosure k) a) ∧
    ∀ y, φ y ^ (Nat.card k ^ m) = φ y}

theorem em_dvd [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) (m : ℕ)
    {φ : IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k} (h : φ ∈ ResidueFieldEmbeddings₂ v m) : v.deg ∣ m := by
  rw [← frob_iff v hd m]
  intro y
  apply φ.injective
  rw [map_pow]
  exact h.2 y

theorem em_eq [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) (m : ℕ) (hm : v.deg ∣ m) :
    ResidueFieldEmbeddings₂ v m = Set.range (fun φ : IsLocalRing.ResidueField v.1 →ₐ[k] AlgebraicClosure k =>
      (φ : IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k)) := by
  ext φ
  constructor
  · rintro ⟨h1, -⟩
    exact ⟨{ φ with commutes' := fun a => by rw [← resid_alg]; exact h1 a }, rfl⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨fun a => by rw [resid_alg]; exact ψ.commutes a, fun y => ?_⟩
    rw [← map_pow]
    congr 1
    exact (frob_iff v hd m).2 hm y

theorem em_finite_card [Finite k] (v : HPlace k F) (hd : 1 ≤ v.deg) (m : ℕ) :
    (ResidueFieldEmbeddings₂ v m).Finite ∧ (ResidueFieldEmbeddings₂ v m).ncard = if v.deg ∣ m then v.deg else 0 := by
  by_cases hm : v.deg ∣ m
  · rw [if_pos hm, em_eq v hd m hm]
    have := fin_dim v hd
    have hinj : Function.Injective (fun φ : IsLocalRing.ResidueField v.1 →ₐ[k] AlgebraicClosure k =>
        (φ : IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k)) :=
      fun a b hab => AlgHom.ext fun y => RingHom.congr_fun hab y
    refine ⟨Set.finite_range _, ?_⟩
    rw [Set.ncard_range_of_injective hinj, ← finrank_eq,
      ← AlgHom.card k (IsLocalRing.ResidueField v.1) (AlgebraicClosure k), Fintype.card_eq_nat_card]
  · rw [if_neg hm]
    have : ResidueFieldEmbeddings₂ v m = ∅ := Set.eq_empty_of_forall_notMem fun φ h => hm (em_dvd v hd m h)
    rw [this]
    exact ⟨Set.finite_empty, Set.ncard_empty _⟩

theorem geom_split (Q d M : ℕ) :
    ∑ i ∈ Finset.range (d * M), Q ^ i =
      (∑ i ∈ Finset.range d, Q ^ i) * ∑ j ∈ Finset.range M, Q ^ (d * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add, mul_comm]

theorem teichmuller_pow_of_pos {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (z : AlgebraicClosure k) (M : ℕ)
    (hM : 1 ≤ M) : om.om (z ^ M) = om.om z ^ M := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    · rw [pow_succ, om.mul, ih h, pow_succ]

theorem val [Finite k] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k p) (v : HPlace k F)
    (hd : 1 ≤ v.deg) (m : ℕ) (hm : 1 ≤ m) (b : F) {φ : IsLocalRing.ResidueField v.1 →+* AlgebraicClosure k}
    (h : φ ∈ ResidueFieldEmbeddings₂ v m) :
    om.om (φ (KummerReductionSourceData.resid v.1 b) ^ ((Nat.card k ^ m - 1) / (Nat.card k - 1))) =
      om.om (algebraMap k (AlgebraicClosure k) (Algebra.norm k (KummerReductionSourceData.resid v.1 b))) ^ (m / v.deg) := by
  obtain ⟨M, rfl⟩ := em_dvd v hd m h
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp at hm
    · exact h0
  haveI := fin_dim v hd
  haveI : Finite (IsLocalRing.ResidueField v.1) := Module.finite_of_finite k
  haveI := Fintype.ofFinite k
  have hQ : 2 ≤ Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [Nat.mul_div_cancel_left M (by omega), ← teichmuller_pow_of_pos om _ M hM]
  congr 1
  set r := KummerReductionSourceData.resid v.1 b
  set n := Algebra.norm k r
  have hn : algebraMap k (IsLocalRing.ResidueField v.1) n =
      r ^ (∑ i ∈ Finset.range v.deg, Nat.card k ^ i) := by
    rw [FiniteField.algebraMap_norm_eq_pow, card_eq v hd, Nat.geomSum_eq hQ]
  have hfix : ∀ t : ℕ, n ^ (Nat.card k ^ t) = n := fun t => by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_pow t n
  have key : r ^ (∑ i ∈ Finset.range (v.deg * M), Nat.card k ^ i) =
      algebraMap k (IsLocalRing.ResidueField v.1) n ^ M := by
    rw [geom_split, pow_mul, ← hn, ← Finset.prod_pow_eq_pow_sum,
      Finset.prod_congr rfl (g := fun _ => algebraMap k (IsLocalRing.ResidueField v.1) n)
        fun j _ => by rw [← map_pow, hfix], Finset.prod_const, Finset.card_range]
  rw [← Nat.geomSum_eq hQ, ← map_pow φ, key, map_pow φ]
  congr 1
  rw [← resid_alg]
  exact h.1 n

end ResidueFieldEmbeddings
end G
end PadicSections
