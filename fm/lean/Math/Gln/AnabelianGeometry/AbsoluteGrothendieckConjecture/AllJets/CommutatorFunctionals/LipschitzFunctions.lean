import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Functionals

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
set_option linter.unusedSectionVars false

variable (p V) in
def levelCosetRep (k : ℕ) (w : V) : V := (Quotient.mk (QuotientGroup.rightRel ((st_M p V k).subgroupOf V)) w).out

theorem levelCosetRep_mul_left {k : ℕ} {m : V} (hm : (m : F) ∈ st_M p V k) (w : V) : levelCosetRep p V k (m * w) = levelCosetRep p V k w := by
  unfold levelCosetRep
  congr 1
  refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
  rw [Subgroup.mem_subgroupOf]
  simpa using hm

variable (p V) in
def levelPart₂ (k : ℕ) (w : V) : V := w * (levelCosetRep p V k w)⁻¹

theorem levelPart_mem (k : ℕ) (w : V) : (levelPart₂ p V k w : F) ∈ st_M p V k :=
  Subgroup.mem_subgroupOf.1 (QuotientGroup.rightRel_apply.1
    (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel ((st_M p V k).subgroupOf V)) w))))

theorem levelPart_mul_left {k : ℕ} (m : V) (hm : (m : F) ∈ st_M p V k) (w : V) : levelPart₂ p V k (m * w) = m * levelPart₂ p V k w := by
  rw [levelPart₂, levelCosetRep_mul_left hm, mul_assoc]; rfl

theorem levelPart_mul_levelCosetRep (k : ℕ) (w : V) : levelPart₂ p V k w * levelCosetRep p V k w = w := inv_mul_cancel_right _ _

def IsLevelInvariant (k : ℕ) (c : V → ℂ_[p]) : Prop := ∀ m : V, (m : F) ∈ st_M p V k → ∀ w : V, c (m * w) = c w

theorem isLevelInvariant_comp_levelCosetRep (k : ℕ) (P : V → ℂ_[p]) : IsLevelInvariant k fun w => P (levelCosetRep p V k w) := fun _ hm w => by
  simp only [levelCosetRep_mul_left hm]

theorem mul_comp_mem_piecewisePolynomials {k : ℕ} {D : Set (ℕ × ℕ)} (hD : IsLowerSet D) {c h : V → ℂ_[p]} (hc : IsLevelInvariant k c) (hh : h ∈ BidegreeSpan p ρ V D)
    (u : V → V) (hu : ∀ m : V, (m : F) ∈ st_M p V k → ∀ w, u (m * w) = m * u w) :
    (c * fun w => h (u w)) ∈ piecewisePolynomials ρ V k D := fun y =>
  ⟨c y • fun v => h (v * u y), Submodule.smul_mem _ _ (translate_mem_bidegreeSpan_of_isLowerSet p ρ V D hD hh _), fun m hm => by
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hc m hm, hu m hm]⟩

theorem mul_comp_sub_mul_mem_piecewisePolynomials {k a b : ℕ} {c h : V → ℂ_[p]} (hc : IsLevelInvariant k c) (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b))
    (u : V → V) (hu : ∀ m : V, (m : F) ∈ st_M p V k → ∀ w, u (m * w) = m * u w) :
    (c * fun w => h (u w)) - c * h ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow a b) := fun y => by
  have e : ∀ z : V, (fun v => h (v * z) - h v) ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow a b) := fun z =>
    bidegreeSpan_mono p ρ V (by
      rintro d ⟨d2, h2, hlt⟩
      obtain ⟨a1, a2⟩ := Prod.le_def.1 hlt.le
      have a3 : ¬ (d2.1 ≤ d.1 ∧ d2.2 ≤ d.2) := fun a => hlt.not_ge (Prod.le_def.2 a)
      have := h2.1; have := h2.2
      exact ⟨by omega, by omega⟩) (difference_mem_bidegreeSpan_lt p ρ V _ hh z)
  refine ⟨_, Submodule.smul_mem _ (c y) (Submodule.sub_mem _ (e (u y)) (e y)), fun m hm => ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc m hm, hu m hm]
  ring

variable (p) in
def invPrimePow (k : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ k

theorem one_lt_prime_cast_real₃ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem invPrimePow_nonneg (k : ℕ) : 0 ≤ invPrimePow p k := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) k
theorem invPrimePow_antitone {k n : ℕ} (h : k ≤ n) : invPrimePow p n ≤ invPrimePow p k :=
  pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg p)) (inv_le_one_of_one_le₀ one_lt_prime_cast_real₃.le) h
theorem tendsto_invPrimePow_zero : Tendsto (invPrimePow p) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (Nat.cast_nonneg p)) (inv_lt_one_of_one_lt₀ one_lt_prime_cast_real₃)
theorem pow_mul_invPrimePow_pow (a k : ℕ) : (p : ℝ) ^ (a * k) * invPrimePow p k ^ a = 1 := by
  rw [invPrimePow, ← pow_mul, mul_comm k, ← mul_pow, mul_inv_cancel₀ (zero_lt_one.trans one_lt_prime_cast_real₃).ne', one_pow]

variable (p V) in
def boundedLipschitzAlgebra : Subalgebra ℂ_[p] (V → ℂ_[p]) where
  carrier := {P | ∃ C : ℝ, 0 ≤ C ∧ (∀ w, ‖P w‖ ≤ C) ∧
    ∀ (k : ℕ) (m : V), (m : F) ∈ st_M p V k → ∀ w, ‖P (m * w) - P w‖ ≤ C * invPrimePow p k}
  add_mem' := fun {P Q} ⟨C, h0, h1, h2⟩ ⟨C2, g0, g1, g2⟩ => ⟨C + C2, add_nonneg h0 g0,
    fun w => (norm_add_le _ _).trans (add_le_add (h1 w) (g1 w)), fun k m hm w => by
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h2 k m hm w) (g2 k m hm w))⟩
  mul_mem' := fun {P Q} ⟨C, h0, h1, h2⟩ ⟨C2, g0, g1, g2⟩ => ⟨2 * (C * C2), by positivity,
    fun w => by
      rw [Pi.mul_apply, norm_mul]
      have := mul_le_mul (h1 w) (g1 w) (norm_nonneg _) h0
      have := mul_nonneg h0 g0
      linarith, fun k m hm w => by
      rw [show (P * Q) (m * w) - (P * Q) w = P (m * w) * (Q (m * w) - Q w) + (P (m * w) - P w) * Q w by
        simp only [Pi.mul_apply]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a1 := mul_le_mul (h1 (m * w)) (g2 k m hm w) (norm_nonneg _) h0
      have a2 := mul_le_mul (h2 k m hm w) (g1 w) (norm_nonneg _) (mul_nonneg h0 (invPrimePow_nonneg k))
      linarith⟩
  algebraMap_mem' := fun c => ⟨‖c‖, norm_nonneg _, fun _ => le_rfl, fun k m _ w => by
    rw [show (algebraMap ℂ_[p] (V → ℂ_[p]) c) (m * w) - (algebraMap ℂ_[p] (V → ℂ_[p]) c) w = 0 from sub_self c, norm_zero]
    exact mul_nonneg (norm_nonneg _) (invPrimePow_nonneg k)⟩

theorem exists_norm_hom_le_mul_invPrimePow (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), (v : F) ∈ st_M p V k → ‖φ v‖ ≤ C * invPrimePow p k := by
  obtain ⟨C, h0, h1⟩ := FirstOrderJetsCompleteCurves.InductionSteps.st_small p H0 F ρ hC V hV φ h.1 h.2
  refine ⟨C, h0, fun k v hv => ?_⟩
  rw [invPrimePow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg p)]
  exact h1 k v hv.2

theorem hom_mem_boundedLipschitzAlgebra (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) {φ : V → ℂ_[p]} (h : φ ∈ HomsKillingCusps p V) : φ ∈ boundedLipschitzAlgebra p V := by
  obtain ⟨C, h0, h1⟩ := exists_norm_hom_le_mul_invPrimePow hC hV h
  refine ⟨C, h0, fun w => ?_, fun k m hm w => ?_⟩
  · simpa [invPrimePow] using h1 0 w ⟨w.2, fun l _ _ => by simp⟩
  · rw [h.1.2, add_sub_cancel_right]; exact h1 k m hm

theorem rightTranslationEnd_mem_boundedLipschitzAlgebra {P : V → ℂ_[p]} (h : P ∈ boundedLipschitzAlgebra p V) (g : V) : rightTranslationEnd g P ∈ boundedLipschitzAlgebra p V := by
  obtain ⟨C, h0, h1, h2⟩ := h
  exact ⟨C, h0, fun w => h1 _, fun k m hm w => by
    have := h2 k m hm (w * g)
    rwa [← mul_assoc] at this⟩

theorem exists_norm_monomial_le_on_level (hC : Ctx p ρ) (hV : IsOpen (V : Set F)) {d : ℕ × ℕ} {m : V → ℂ_[p]} (h : m ∈ Mon p ρ V d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), (v : F) ∈ st_M p V k → ‖m v‖ ≤ C * invPrimePow p k ^ (d.1 + d.2) := by
  have key : ∀ l : List (V → ℂ_[p]), (∀ φ ∈ l, φ ∈ HomsKillingCusps p V) → ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (v : F) ∈ st_M p V k → ‖l.prod v‖ ≤ C * invPrimePow p k ^ l.length := by
    intro l hl
    induction l with
    | nil => exact ⟨1, zero_le_one, fun k v _ => by simp⟩
    | cons φ l ih =>
      obtain ⟨C, h0, h1⟩ := exists_norm_hom_le_mul_invPrimePow hC hV (hl φ (by simp))
      obtain ⟨C2, g0, g1⟩ := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
      refine ⟨C * C2, mul_nonneg h0 g0, fun k v hv => ?_⟩
      rw [List.prod_cons, Pi.mul_apply, norm_mul, List.length_cons]
      exact (mul_le_mul (h1 k v hv) (g1 k v hv) (norm_nonneg _) (mul_nonneg h0 (invPrimePow_nonneg k))).trans_eq (by ring)
  obtain ⟨l0, l1, e0, e1, h0, h1, rfl⟩ := h
  have := key (l0 ++ l1) fun φ hφ => (List.mem_append.1 hφ).elim (fun a => mem_hm_of_mem_hw p ρ (h0 φ a)) fun a => mem_hm_of_mem_hw p ρ (h1 φ a)
  rwa [List.prod_append, List.length_append, e0, e1] at this

theorem exists_monomial_eq_prod_homs {d : ℕ × ℕ} {m : V → ℂ_[p]} (h : m ∈ Mon p ρ V d) : ∃ y : Fin d.1 ⊕ Fin d.2 → V → ℂ_[p],
    m = ∏ i, y i ∧ (∀ i, y i ∈ HomsKillingCusps p V) ∧ ∀ S : Finset (Fin d.1 ⊕ Fin d.2),
      ∃ e : ℕ × ℕ, e.1 + e.2 = S.card ∧ e.2 ≤ d.2 ∧ ∏ i ∈ S, y i ∈ Mon p ρ V e := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨l0, l1, e0, e1, h0, h1, rfl⟩ := h
  simp only at e0 e1
  subst e0 e1
  refine ⟨Sum.elim (fun i => l0[i.1]) fun i => l1[i.1], by simp [Fintype.prod_sum_type], ?_, fun S =>
    ⟨(S.toLeft.card, S.toRight.card), Finset.card_toLeft_add_card_toRight, by simpa using S.toRight.card_le_univ,
      S.toLeft.toList.map fun i => l0[i.1], S.toRight.toList.map fun i => l1[i.1], by simp, by simp, ?_, ?_, ?_⟩⟩
  · rintro (i | i)
    · exact mem_hm_of_mem_hw p ρ (h0 _ (List.getElem_mem _))
    · exact mem_hm_of_mem_hw p ρ (h1 _ (List.getElem_mem _))
  · intro φ hφ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact h0 _ (List.getElem_mem _)
  · intro φ hφ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact h1 _ (List.getElem_mem _)
  · rw [Finset.prod_map_toList, Finset.prod_map_toList, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    rfl
end
end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
