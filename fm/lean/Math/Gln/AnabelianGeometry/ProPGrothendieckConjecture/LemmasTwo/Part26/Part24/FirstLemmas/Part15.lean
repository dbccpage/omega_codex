import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
def smallElementsIdeal (na : IsNonarchimedean v) : Ideal (CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F)) where
  carrier := {a | v a.1 < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (na a.1 b.1) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    show v (c.1 * a.1) < 1
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2.2 (v.nonneg _) ha
theorem exists_mem_valuation_pow_sub_smul_lt (na : IsNonarchimedean v) {E : Type} [Field E] (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (p2 : p ≠ 2) (vp : v (p : F) < 1) {L : IntermediateField (Qb p) F} {r : F → E}
    (π : CurvesPositiveChar.absValueIntegerSubring v na L →+* E) (πs : Function.Surjective π) (πr : ∀ a, π a = r a.1) (πk : ∀ a, π a = 0 ↔ v a.1 < 1) (G : Set E) (S₀ S₁ S₂ : Set F) {κ : Qb p} (κ0 : κ ≠ 0) {a z j : ℕ} (ja : j ≤ a)
    (b0 : ∀ ξ ∈ S₀, v ξ ≤ ‖κ‖) (z0 : 0 ∈ S₀) (sub : ∀ ξ ∈ S₀, ∀ ξ' ∈ S₀, ξ - ξ' ∈ S₀) (xa : ∀ μ ∈ S₂, v μ ≤ ‖κ‖ ∧ ∃ μ' ∈ S₀, v (μ' - μ) < ‖κ‖)
    (mm : ∀ h ∈ L, v h ≤ 1 → r h ∈ G → ∃ μ ∈ S₂, v (μ ^ p ^ a - κ ^ p ^ a • h) < ‖κ‖ ^ p ^ a)
    (gm : ∀ n (ξ : Fin n → Fin (p ^ z) → F), (∀ i k, ξ i k ∈ S₀) → ∃ μ ∈ S₁, v μ ≤ ‖κ‖ ∧ v (μ ^ p ^ z - ∑ i, ∏ k, ξ i k) < ‖κ‖ ^ p ^ z)
    {h : F} (hL : h ∈ L) (h1 : v h ≤ 1) (sv : r h ^ p ^ (a - j + z) ∈ ProPGrothendieck.CurveTowers.W.productSumsSubgroup G (p ^ z)) : ∃ μ ∈ S₁, v (μ ^ p ^ j - κ ^ p ^ j • h) < ‖κ‖ ^ p ^ j := by
  classical
  let q := Ideal.Quotient.mk (smallElementsIdeal (p := p) na)
  have nt : Nontrivial (CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F) ⧸ smallElementsIdeal (p := p) na) := Ideal.Quotient.nontrivial_iff.2 fun e => by
    have : (1 : CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F)) ∈ smallElementsIdeal (p := p) na := e ▸ Submodule.mem_top
    exact absurd this (by show ¬ v 1 < 1; simp)
  have cp : CharP (CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F) ⧸ smallElementsIdeal (p := p) na) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast q]; exact Ideal.Quotient.eq_zero_iff_mem.2 (show v ((p : CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F)) : F) < 1 by simpa using vp))
  have qe : ∀ x y, q x = q y ↔ v (x.1 - y.1) < 1 := fun x y => Ideal.Quotient.eq
  let inc : CurvesPositiveChar.absValueIntegerSubring v na L →+* CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F) := Subring.inclusion fun a m => ⟨trivial, m.2⟩
  obtain ⟨θ, hθ⟩ := CurvesPositiveChar.exists_ringHom_lift_of_surjective_of_ker_le π πs (q.comp inc) fun a e => Ideal.Quotient.eq_zero_iff_mem.2 ((πk a).1 e)
  have vs : ∀ (c : Qb p) (x : F), v (c • x) = ‖c‖ * v x := fun c x => by rw [Algebra.smul_def, map_mul, vc]
  have kp : 0 < ‖κ‖ := norm_pos_iff.2 κ0
  have lift : ∀ ξ, v ξ ≤ ‖κ‖ → ∃ η : CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F), κ • η.1 = ξ := fun ξ l =>
    ⟨⟨κ⁻¹ • ξ, trivial, by rw [vs, norm_inv]; exact (inv_mul_le_iff₀ kp).2 (by simpa using l)⟩, smul_inv_smul₀ κ0 ξ⟩
  have mem : ∀ m ∈ G, ∃ η : CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F), κ • η.1 ∈ S₀ ∧ θ m = q η ^ p ^ a := by
    intro m hm
    obtain ⟨g, rfl⟩ := πs m
    obtain ⟨μ, μS, e⟩ := mm g.1 g.2.1 g.2.2 (πr g ▸ hm)
    obtain ⟨μ1, μ', μ'S, e'⟩ := xa μ μS
    obtain ⟨η, rfl⟩ := lift μ μ1
    obtain ⟨η', rfl⟩ := lift μ' (b0 _ μ'S)
    refine ⟨η', μ'S, ?_⟩
    have e1 : q η' = q η := (qe _ _).2 (by
      rw [← smul_sub, vs] at e'; exact lt_of_mul_lt_mul_left (by simpa using e') kp.le)
    rw [e1, hθ, ← map_pow]
    refine ((qe _ _).2 (show v (η.1 ^ p ^ a - g.1) < 1 from ?_)).symm
    rw [smul_pow, ← smul_sub, vs, norm_pow] at e
    exact lt_of_mul_lt_mul_left (by simpa using e) (by positivity)
  have oz : ∀ n : ℕ, Odd (p ^ n) := fun n => (hp.out.odd_of_ne_two p2).pow
  have cl : ∀ y ∈ ProPGrothendieck.CurveTowers.W.productSumsSubgroup G (p ^ z), ∃ (I : Type) (_ : Fintype I) (η : I → Fin (p ^ z) → CurvesPositiveChar.absValueIntegerSubring v na (⊤ : IntermediateField (Qb p) F)), (∀ i k, κ • (η i k).1 ∈ S₀) ∧ θ y = (∑ i, ∏ k, q (η i k)) ^ p ^ a := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      choose η g1 g2 using fun i => mem (m i) (hm i)
      exact ⟨Unit, inferInstance, fun _ => η, fun _ k => g1 k, by simp [map_prod, g2, Finset.prod_pow]⟩
    | zero => exact ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, by rw [map_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_pow (pow_pos hp.out.pos a).ne']⟩
    | add x y _ _ hx hy =>
      obtain ⟨I, _, η, g1, g2⟩ := hx
      obtain ⟨I', _, η', g1', g2'⟩ := hy
      exact ⟨I ⊕ I', inferInstance, Sum.elim η η', by rintro (i | i) k <;> simp [g1, g1'], by rw [map_add, g2, g2', Fintype.sum_sum_type, add_pow_char_pow]; rfl⟩
    | neg x _ hx =>
      obtain ⟨I, _, η, g1, g2⟩ := hx
      refine ⟨I, ‹_›, fun i k => -η i k, fun i k => ?_, ?_⟩
      · have := sub 0 z0 _ (g1 i k)
        simpa using this
      · simp only [map_neg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, (oz z).neg_one_pow, neg_one_mul, Finset.sum_neg_distrib, (oz a).neg_pow, g2]
  obtain ⟨I, _, η, g1, g2⟩ := cl _ sv
  obtain ⟨μ, μS, μ1, eμ⟩ := gm (Fintype.card I) (fun i k => κ • (η ((Fintype.equivFin I).symm i) k).1) fun i k => g1 _ k
  obtain ⟨ν, rfl⟩ := lift μ μ1
  refine ⟨_, μS, ?_⟩
  have e1 : q ν ^ p ^ z = ∑ i, ∏ k, q (η i k) := by
    simp only [← map_pow, ← map_prod, ← map_sum]
    refine (qe _ _).2 ?_
    rw [(Fintype.equivFin I).symm.sum_comp fun i => ∏ k, κ • (η i k).1] at eμ
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, mul_pow, ← mul_sub, map_mul, map_pow, vc] at eμ
    have := lt_of_mul_lt_mul_left (eμ.trans_eq (mul_one _).symm) (by positivity : (0 : ℝ) ≤ ‖κ‖ ^ p ^ z)
    simpa using this
  have hh : θ (r h) = q ⟨h, trivial, h1⟩ := by rw [← πr ⟨h, hL, h1⟩, hθ]; rfl
  have e2 : (q ν ^ p ^ j) ^ p ^ (a - j + z) = q ⟨h, trivial, h1⟩ ^ p ^ (a - j + z) := by
    rw [← hh, ← map_pow θ, g2, ← e1, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2; omega
  have e3 : (q ν ^ p ^ j - q ⟨h, trivial, h1⟩) ^ p ^ (a - j + z) = 0 := by rw [sub_pow_char_pow, e2, sub_self]
  rw [← map_pow, ← map_sub, ← map_pow] at e3
  have e4 : v ((ν.1 ^ p ^ j - h) ^ p ^ (a - j + z)) < 1 := Ideal.Quotient.eq_zero_iff_mem.1 e3
  rw [map_pow] at e4
  have e5 : v (ν.1 ^ p ^ j - h) < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (by simpa using e4)
  rw [smul_pow, ← smul_sub, vs, norm_pow]
  exact mul_lt_of_lt_one_right (by positivity) e5
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
