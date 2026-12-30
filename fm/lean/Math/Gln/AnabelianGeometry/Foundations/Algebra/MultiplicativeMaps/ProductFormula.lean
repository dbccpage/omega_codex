import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.Reduction
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem productFormulaMod_laL {d : AutomorphicLevelData l ka K} (h : d.IsAdmissibleAutomorphicLevelData) : LaL d.S d.la := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem productFormulaMod_base {d : AutomorphicLevelData l ka K} (h : d.IsAdmissibleAutomorphicLevelData) : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem residueReduction_prod {v : Valuation (PadicAlgCl l) NNReal} {ι : Type} (T : Finset ι)
    (f : ι → PadicAlgCl l) (hf : ∀ i ∈ T, v (f i) ≤ 1) :
    residueReduction v (∏ i ∈ T, f i) = ∏ i ∈ T, residueReduction v (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [residueReduction_one]
  | insert a T ha ih =>
    have hT : v (∏ i ∈ T, f i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' (fun i hi => hf i (by simp [hi]))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residueReduction_mul (hf a (by simp)) hT,
      ih (fun i hi => hf i (by simp [hi]))]

theorem principalDivisor_apply_eq_zero_of_valuation_eq_one (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {s : K} (hs : s ≠ 0) {x : B.HPlace ka K}
    (hv : x.1.valuation s = 1) : FunctionFieldLFunctionRoots.dvF ka s x = 0 := by
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 s hs
  rw [FunctionFieldLFunctionRoots.dvF_eq_of_isDivOf_of_baseP hb hD]
  obtain ⟨t, ht⟩ := hb.1 x
  have e := hD x t ht
  rw [hv, ← zpow_zero (x.1.valuation t)] at e
  exact (zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x ht)) (ne_of_lt ht.1) e).symm

theorem residueReduction_eq_prod_reducedPlaceCoefficient (d : AutomorphicLevelData l ka K) (hla : LaL d.S d.la) (hI : FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD)
    (hC : FunctionFieldLFunctionRoots.A5Cong d.toAD) (T : Finset (B.HPlace ka K)) :
    ∀ E : B.HDiv ka K, 0 ≤ E → E.support ⊆ T →
      residueReduction d.v (d.la E) = ∏ x ∈ T, reducedPlaceCoefficient d x ^ (E x).toNat := by
  induction T using Finset.induction_on with
  | empty =>
    intro E _ hs
    have : E = 0 := by
      ext y; by_contra hy; exact absurd (hs (Finsupp.mem_support_iff.2 hy)) (by simp)
    subst this; rw [hla.1, residueReduction_one]; simp
  | insert x T hx ih =>
    intro E hE hs
    have hsplit : E = E.erase x + Finsupp.single x (E x) := (Finsupp.erase_add_single x E).symm
    have hdis : Disjoint (E.erase x).support (Finsupp.single x (E x)).support := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      rw [Finsupp.support_erase] at hw
      have := Finsupp.support_single_subset hw'
      rw [Finset.mem_singleton] at this
      exact (Finset.mem_erase.1 hw).1 this
    have hm := hla.2.1 _ _ hdis
    rw [← hsplit] at hm
    have hEx : 0 ≤ E x := by have := Finsupp.le_def.1 hE x; simpa using this
    have hE' : 0 ≤ E.erase x := by
      rw [Finsupp.le_def]; intro w; rw [Finsupp.erase_apply]
      split_ifs
      · simp
      · exact Finsupp.le_def.1 hE w
    have hsg : 0 ≤ Finsupp.single x (E x) := Finsupp.single_nonneg.2 hEx
    have hs' : (E.erase x).support ⊆ T := by
      intro y hy
      rw [Finsupp.support_erase, Finset.mem_erase] at hy
      have := hs hy.2
      rw [Finset.mem_insert] at this
      exact this.resolve_left hy.1
    rw [hm, residueReduction_mul (hI _ hE') (hI _ hsg), ih _ hE' hs', Finset.prod_insert hx]
    have hT : ∏ y ∈ T, reducedPlaceCoefficient d y ^ ((E.erase x) y).toNat =
        ∏ y ∈ T, reducedPlaceCoefficient d y ^ (E y).toNat :=
      Finset.prod_congr rfl fun y hy => by
        have hyx : y ≠ x := fun h => hx (by rw [← h]; exact hy)
        rw [Finsupp.erase_ne hyx]
    have h1 : (0 : B.HDiv ka K) ≤ Finsupp.single x 1 := Finsupp.single_nonneg.2 zero_le_one
    have hxx : residueReduction d.v (d.la (Finsupp.single x (E x))) = reducedPlaceCoefficient d x ^ (E x).toNat := by
      have hc := hC x (E x).toNat
      rw [Int.toNat_of_nonneg hEx] at hc
      unfold reducedPlaceCoefficient
      rw [← residueReduction_pow (hI _ h1), residueReduction_eq_iff (hI _ hsg)
        (by rw [map_pow]; exact pow_le_one₀ zero_le (hI _ h1))]
      exact hc
    rw [hT, hxx, mul_comm]

theorem reducedCharacter_eq_prod_of_support_subset (d : AutomorphicLevelData l ka K) {s : K} (hs : s ≠ 0) (T : Finset (B.HPlace ka K))
    (hT : insert d.x0 (FunctionFieldLFunctionRoots.dvF ka s).support ⊆ T) :
    reducedCharacter d s = ∏ x ∈ T, reducedPlaceCoefficient d x ^ (FunctionFieldLFunctionRoots.dvF ka s x) := by
  unfold reducedCharacter; rw [if_neg hs]
  apply Finset.prod_subset hT
  intro x _ hx
  have : FunctionFieldLFunctionRoots.dvF ka s x = 0 := by
    by_contra h; exact hx (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 h))
  rw [this, zpow_zero]

theorem character_mul_pow_eq_residueReduction_la (d : AutomorphicLevelData l ka K) (H : OrdinaryLevelHypotheses d) {M : ℕ} {s : K}
    (hsM : s ∈ B.LSp (Finsupp.single d.x0 (M : ℤ))) (hs : s ≠ 0) :
    reducedCharacter d s * reducedPlaceCoefficient d d.x0 ^ M =
      residueReduction d.v (d.la (FunctionFieldLFunctionRoots.dvF ka s + Finsupp.single d.x0 (M : ℤ))) := by
  obtain ⟨hok, -, -, hI, hC, -, h0⟩ := H
  have hb := productFormulaMod_base hok
  have hla := productFormulaMod_laL hok
  obtain ⟨-, hE⟩ := FunctionFieldLFunctionRoots.isDivOf_dvF_and_nonneg_of_mem_LSp hb hsM hs
  set E := FunctionFieldLFunctionRoots.dvF ka s + Finsupp.single d.x0 (M : ℤ) with hEdef
  set T := insert d.x0 (FunctionFieldLFunctionRoots.dvF ka s).support with hTdef
  have hET : E.support ⊆ T := by
    intro y hy
    rw [Finsupp.mem_support_iff] at hy
    by_cases hy0 : y = d.x0
    · rw [hy0]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem; rw [Finsupp.mem_support_iff]
      intro h; apply hy
      rw [hEdef, Finsupp.add_apply, h, Finsupp.single_apply, if_neg (Ne.symm hy0)]; simp
  rw [residueReduction_eq_prod_reducedPlaceCoefficient d hla hI hC T E hE hET, reducedCharacter_eq_prod_of_support_subset d hs T le_rfl]
  have hx0T : d.x0 ∈ T := Finset.mem_insert_self _ _
  rw [← Finset.mul_prod_erase T _ hx0T, ← Finset.mul_prod_erase T _ hx0T]
  have hr0 : reducedPlaceCoefficient d d.x0 ≠ 0 := residueReduction_ne_zero h0
  have hrest : ∏ x ∈ T.erase d.x0, reducedPlaceCoefficient d x ^ (FunctionFieldLFunctionRoots.dvF ka s x) =
      ∏ x ∈ T.erase d.x0, reducedPlaceCoefficient d x ^ (E x).toNat := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne := Finset.ne_of_mem_erase hx
    have hEx : E x = FunctionFieldLFunctionRoots.dvF ka s x := by
      rw [hEdef, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne), add_zero]
    have h0x : 0 ≤ E x := by have := Finsupp.le_def.1 hE x; simpa using this
    rw [← hEx, ← zpow_natCast, Int.toNat_of_nonneg h0x]
  have hE0 : E d.x0 = FunctionFieldLFunctionRoots.dvF ka s d.x0 + M := by
    rw [hEdef, Finsupp.add_apply, Finsupp.single_eq_same]
  have h0x0 : 0 ≤ E d.x0 := by have := Finsupp.le_def.1 hE d.x0; simpa using this
  rw [hrest, ← zpow_natCast (reducedPlaceCoefficient d d.x0) (E d.x0).toNat, Int.toNat_of_nonneg h0x0, hE0,
    zpow_add₀ hr0, zpow_natCast]
  ring

theorem reducedCharacterNeZero_holds : ReducedCharacterNeZero := by
  intro l _ ka K _ _ _ d H s hs _hO hunit
  have hb := productFormulaMod_base H.1
  have h0 := H.2.2.2.2.2.2
  unfold reducedCharacter; rw [if_neg hs]
  rw [Finset.prod_ne_zero_iff]
  intro x _
  by_cases hr : reducedPlaceCoefficient d x = 0
  · have hx : x ≠ d.x0 := by intro h; rw [h] at hr; exact residueReduction_ne_zero h0 hr
    have : FunctionFieldLFunctionRoots.dvF ka s x = 0 := principalDivisor_apply_eq_zero_of_valuation_eq_one hb hs (hunit x hx hr)
    rw [this, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ hr

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
