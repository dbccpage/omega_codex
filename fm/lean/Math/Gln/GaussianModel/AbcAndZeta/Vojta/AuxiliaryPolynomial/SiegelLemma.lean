import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Level
import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.GibbsWeight
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {σ K : Type*} [Field K] {ω : σ → ℕ} {β : ℝ}

namespace JetCount

variable [Fintype σ]

variable (ω β) in
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ :=
  ∑' a : B, ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a.1 v)

variable (ω β) in
theorem exists_expectedCard_eq_mul :
    ∃ C, ∀ B, expectedCard ω β B = C * ∑' a : B, ofReal (Real.exp (-β)) ^ a.1.weight ω := by
  have ratio_eq (v) : ofReal (Real.exp (-(ω v * β))) = ofReal (Real.exp (-β)) ^ ω v := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_neg]
  have weight_eq (a : σ →₀ ℕ) : ∑ v with ω v ≠ 0, a v * ω v = a.weight ω := by
    simp +contextual [Finset.sum_filter_of_ne, Finsupp.weight_eq_sum]
  refine ⟨∏ v with ω v ≠ 0, (1 - ofReal (Real.exp (-β)) ^ ω v), fun B ↦ ?_⟩
  simp only [expectedCard, geometricProb, ratio_eq, Finset.prod_mul_distrib, ← pow_mul',
    Finset.prod_pow_eq_pow_sum, weight_eq, ENNReal.tsum_mul_left]

variable {Q Q' : MvPolynomial σ K → Prop} {c c' : ℝ≥0∞}

variable (ω β) in
def ExpectedConditionCountLECost (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (B : κ → Set (σ →₀ ℕ)),
    (∀ k s, weightLE K ω s ∈ (L k).invtSubmodule) ∧ ∑' k, expectedCard ω β (B k) ≤ c ∧
    ∀ P, (∀ k, ∀ a ∈ (L k P).support, a ∉ B k) → Q P

theorem cost_few_conditions_support_notMem (B : Set (σ →₀ ℕ)) :
    ExpectedConditionCountLECost ω β (fun P : MvPolynomial σ K ↦ ∀ a ∈ P.support, a ∉ B) (expectedCard ω β B) :=
  ⟨Unit, fun _ ↦ 1, fun _ ↦ B, fun _ _ _ ↦ id, by simp, fun _ h ↦ h ()⟩

namespace ExpectedConditionCountLECost

theorem mono (h : ExpectedConditionCountLECost ω β Q c) (imp : ∀ P, Q P → Q' P) (le : c ≤ c') : ExpectedConditionCountLECost ω β Q' c' :=
  have ⟨κ, L, B, keeps, cost, ensures⟩ := h
  ⟨κ, L, B, keeps, cost.trans le, fun P hP ↦ imp P (ensures P hP)⟩

theorem comp (h : ExpectedConditionCountLECost ω β Q c) {Φ : Module.End K (MvPolynomial σ K)}
    (hΦ : ∀ s, weightLE K ω s ∈ Φ.invtSubmodule) : ExpectedConditionCountLECost ω β (fun P ↦ Q (Φ P)) c :=
  have ⟨κ, L, B, keeps, cost, ensures⟩ := h
  ⟨κ, fun k ↦ L k ∘ₗ Φ, B, fun k s ↦ Module.End.invtSubmodule.comp _ (keeps k s) (hΦ s), cost,
    fun P ↦ ensures (Φ P)⟩

protected theorem «forall» {κ : Type} {Q : κ → MvPolynomial σ K → Prop} {c : κ → ℝ≥0∞}
    (h : ∀ k, ExpectedConditionCountLECost ω β (Q k) (c k)) : ExpectedConditionCountLECost ω β (fun P ↦ ∀ k, Q k P) (∑' k, c k) := by
  choose κ' L B keeps cost ensures using h
  exact ⟨Σ k, κ' k, fun k ↦ L k.1 k.2, fun k ↦ B k.1 k.2, fun k ↦ keeps k.1 k.2,
    (ENNReal.tsum_sigma' _).trans_le (ENNReal.tsum_le_tsum cost),
    fun P hP k ↦ ensures k P fun k' ↦ hP ⟨k, k'⟩⟩

protected theorem and (h : ExpectedConditionCountLECost ω β Q c) (h' : ExpectedConditionCountLECost ω β Q' c') :
    ExpectedConditionCountLECost ω β (fun P ↦ Q P ∧ Q' P) (c + c') :=
  (ExpectedConditionCountLECost.forall (Q := ![Q, Q']) (c := ![c, c']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).mono
    (fun _ ↦ Fin.forall_fin_two.1) (by simp)

end ExpectedConditionCountLECost

variable {A : Type*} {y : ℝ≥0∞}

theorem tsum_pow_eq_tsum_mul_encard (hy : y < 1) (σ : A → ℕ) :
    ∑' a, y ^ σ a = ∑' s : ℕ, (1 - y) * y ^ s * {a | σ a ≤ s}.encard :=
  calc _ = ∑' (a) (s), if σ a ≤ s then (1 - y) * y ^ s else 0 := by
        simp only [ENNReal.tsum_ite_le_one_sub_mul_pow hy]
    _ = ∑' (s) (a), if σ a ≤ s then (1 - y) * y ^ s else 0 := ENNReal.tsum_comm
    _ = _ := tsum_congr fun s ↦ by
        rw [mul_comm _ (ENat.toENNReal _), ← ENNReal.tsum_set_const, tsum_subtype _ fun _ ↦ _]
        simp [Set.indicator_apply]

theorem ExpectedConditionCountLECost.exists_ne_zero_of_lt_expectedCard (h : ExpectedConditionCountLECost ω β Q c) (hβ : 0 < β)
    {S : Set (σ →₀ ℕ)} (lt : c < expectedCard ω β S) : ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ Q P := by
  obtain ⟨κ, L, B, keeps, cost, ensures⟩ := h
  obtain ⟨s, fewer⟩ :
      ∃ s, {b : Σ k, B k | b.2.1.weight ω ≤ s}.encard < {a : S | a.1.weight ω ≤ s}.encard := by
    contrapose! lt with encard_le
    obtain ⟨C, size_eq⟩ := exists_expectedCard_eq_mul ω β
    have hy : ofReal (Real.exp (-β)) < 1 := by simpa
    calc expectedCard ω β S ≤ C * ∑' b : Σ k, B k, ofReal (Real.exp (-β)) ^ b.2.1.weight ω := by
          rw [size_eq, tsum_pow_eq_tsum_mul_encard hy, tsum_pow_eq_tsum_mul_encard hy]
          gcongr with s
          exact encard_le s
      _ ≤ c := by simpa only [size_eq, ENNReal.tsum_mul_left, ENNReal.tsum_sigma'] using cost
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt
    (fun ⟨⟨k, a⟩, _⟩ ↦ lcoeff K a.1 ∘ₗ L k)
      (fewer.trans_eq (Subtype.val_injective.encard_image _).symm)
  have low : P ∈ weightLE K ω s := restrictSupport_mono K (by simp) mem
  have avoids (k) (a) (ha : a ∈ (L k P).support) : a ∉ B k := fun bad ↦
    mem_support_iff.1 ha (solves ⟨⟨k, a, bad⟩, show a.weight ω ≤ s from keeps k s low ha⟩)
  exact ⟨P, restrictSupport_mono K (by simp) mem, ne_zero, ensures P avoids⟩

variable {p m : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

theorem expectedCard_forall (R : ι → ℕ → ℕ → Prop) :
    expectedCard (levelWeight p fun _ ↦ m + 1) β {a | ∀ l, R l (a ⟨l, 0⟩) (multidegree p a l)} =
      ∏ l, gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard := by
  classical
  obtain ⟨E, E_zero, E_succ⟩ : ∃ E : (ι → ℕ × (Fin m → ℕ)) ≃ (WittIndex (fun _ : ι ↦ m + 1) →₀ ℕ),
      (∀ x l, E x ⟨l, 0⟩ = (x l).1) ∧ ∀ x l (j : Fin m), E x ⟨l, j.succ⟩ = (x l).2 j :=
    ⟨(Equiv.piCongrRight fun _ ↦ Fin.consEquiv _).trans
      ((Equiv.piCurry fun _ _ ↦ ℕ).symm.trans Finsupp.equivFunOnFinite.symm),
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have degree_eq (x l) : multidegree p (E x) l = (x l).1 + higherWeight p (x l).2 := by
    simp [multidegree_apply, Fin.sum_univ_succ, E_zero, E_succ, higherWeight, mul_comm]
  let prob (a : WittIndex (fun _ : ι ↦ m + 1) →₀ ℕ) :=
    ∏ v with levelWeight p _ v ≠ 0, geometricProb (levelWeight p _ v * β) (a v)
  have prob_eq (x) : prob (E x) = ∏ l, gibbsProb p β (x l).2 := by
    simp [prob, Finset.prod_filter, Fintype.prod_sigma, Fin.prod_univ_succ, levelWeight, E_succ,
      NeZero.ne p, gibbsProb, levelRate, mul_assoc, mul_comm β]
  let w (l : ι) (y : ℕ × (Fin m → ℕ)) :=
    if R l y.1 (y.1 + higherWeight p y.2) then gibbsProb p β y.2 else 0
  have mean_eq (l : ι) : (gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard) = ∑' y, w l y := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun α ↦ ?_
    rw [mul_comm, ← ENNReal.tsum_set_const]
    exact tsum_subtype _ fun _ ↦ _
  calc _ = ∑' x : ι → ℕ × (Fin m → ℕ), ∏ l, w l (x l) := by
        rw [expectedCard, tsum_subtype _ prob, ← E.tsum_eq]
        simp [Set.indicator, E_zero, prob_eq, degree_eq, w, Finset.prod_ite_zero]
    _ = _ := by simp only [ENNReal.tsum_pi_prod, mean_eq]

theorem expectedCard_multidegree_lt (c : ι → ℕ) :
    expectedCard (levelWeight p fun _ ↦ m + 1) β {a | ∀ l, multidegree p a l < c l} =
      ∏ l, gibbsMean p m β fun n ↦ (c l - n : ℕ) := by
  rw [expectedCard_forall fun l _ d ↦ d < c l]
  congr! with l _ n
  simpa [Set.Iio, Nat.lt_sub_iff_add_lt] using
    congrArg ENat.toENNReal (Set.encard_coe_eq_coe_finsetCard (.range (c l - n)))

end JetCount
