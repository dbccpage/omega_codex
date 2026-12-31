import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.RootExponents
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.ProductOfLinearFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RootStatement

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

theorem exists_compatible_root_kummer_ratio_eq (hr : TameCoverOfLine.RootsMemTameExtension) {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F]
    [CharP F p] {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {K' : Type} [Field K'] [Algebra F K']
    (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (j : Cl (RatFunc F) → Cl K') (hj : ConstIso p j)
    {K'' : IntermediateField K' (Cl K')} {X : Src K''} (hX : SrcAx p X) (hk : KummerClassPullback th j K'' X)
    (n : ℕ) (hn : 1 ≤ n) (a : Fin 3 → ZMod (qq X ^ n - 1)) :
    ∃ yF : MaximalSolvablePrimeToPExtension₂ p c, (yF : Cl (RatFunc F)) ^ (qq X ^ n - 1) =
        algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c fun w => (a w).val) ∧
      ∃ yU : Cl K', yU ^ (qq X ^ n - 1) = algebraMap K'' (Cl K') (ba X n a) ∧
        ∀ g ∈ K''.fixingSubgroup, j ((th g yF : Cl (RatFunc F)) / yF) = g yU / yU := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hfin, hch, -, -, -, -, -, -, hhX, hcw, -, -⟩ := hX
  haveI := hfin
  haveI := hch
  obtain ⟨f, hf1, hqf⟩ := ConstantsRootsOfUnity.card_eq (p := p) X.k hp
  have hq : qq X = p ^ f := hqf
  have hNp : ¬ p ∣ qq X ^ n - 1 := by rw [hq]; exact ConstantsRootsOfUnity.not_dvd_pow_sub_one hp hf1 hn
  have hN : 1 ≤ qq X ^ n - 1 := by
    rcases Nat.eq_zero_or_pos (qq X ^ n - 1) with h | h
    · rw [h] at hNp; exact absurd (dvd_zero p) hNp
    · exact h
  have hy : ∀ w : Fin 3, ∃ y : Cl (RatFunc F), y ^ (qq X ^ n - 1) = fF c w :=
    fun w => IsAlgClosed.exists_pow_nat_eq _ (by omega)
  choose y hyN using hy
  have hyM : ∀ w, y w ∈ MaximalSolvablePrimeToPExtension₂ p c := fun w => hr p hp F c hc0 hc1 _ hN hNp w (y w) (hyN w)
  let ym : Fin 3 → MaximalSolvablePrimeToPExtension₂ p c := fun w => ⟨y w, hyM w⟩
  obtain ⟨-, -, -, hkum⟩ := hk
  have hy' : ∀ w : Fin 3, ∃ y' : Cl K', y' ^ (qq X ^ n - 1) =
      (((algebraMap X.k K'' (X.cw w) * (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) : K'') : Cl K') :=
    fun w => IsAlgClosed.exists_pow_nat_eq _ (by omega)
  choose y' hy'N using hy'
  have hze := fun w => hkum n hn w (ym w) (hyN w) (y' w) (hy'N w)
  choose ze hzeN hzeg using hze
  obtain ⟨T, hT0, hTe⟩ := prod_generator_pow_eq_ba_mul_pow X n a hN (fun i => (hhX i).1)
  let P : Cl K' := ∏ w, (ze w * y' w) ^ (a w).val
  refine ⟨∏ w, ym w ^ (a w).val, ?_, P / (T : Cl K'), ?_, ?_⟩
  · rw [algebraMap_fz_eq_prod_fF_pow]
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, hyN w]
  · have hT : ((T : K'') : Cl K') ≠ 0 := by simpa using hT0
    rw [div_pow, ← Finset.prod_pow]
    have hz : ∀ w, (ze w * y' w) ^ (qq X ^ n - 1) =
        K''.val (algebraMap X.k K'' (X.cw w) *
          (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
          ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) := by
      intro w; rw [mul_pow, hzeN w, one_mul, hy'N w]; rfl
    have e1 : ∏ w, ((ze w * y' w) ^ (a w).val) ^ (qq X ^ n - 1) =
        K''.val (∏ w, (algebraMap X.k K'' (X.cw w) *
          (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
          ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) ^ (a w).val) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [map_pow, ← hz w, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [e1, hTe, map_mul, map_pow]
    have eT : K''.val T = (T : Cl K') := rfl
    rw [eT, mul_div_assoc, div_self (pow_ne_zero _ hT), mul_one]
    rfl
  · intro g hg
    have hT : ((T : K'') : Cl K') ≠ 0 := by simpa using hT0
    have hfr : ∀ w, ∃ r : RatFunc F, fF c w = algebraMap (RatFunc F) (Cl (RatFunc F)) r := by
      intro w
      fin_cases w
      · exact ⟨RatFunc.X, rfl⟩
      · exact ⟨RatFunc.X - 1, by simp [fF, ratFuncVariableInClosure]⟩
      · refine ⟨RatFunc.X - RatFunc.C c, ?_⟩
        simp [fF, ratFuncVariableInClosure, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    have hthN : ∀ w, ((th g (ym w) : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ^ (qq X ^ n - 1) = fF c w := by
      intro w
      obtain ⟨r, hr'⟩ := hfr w
      have e : ym w ^ (qq X ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r :=
        Subtype.ext (by simpa [ym, hr'] using hyN w)
      have := congrArg (MaximalSolvablePrimeToPExtension₂ p c).val (congrArg (th g) e)
      rw [map_pow, map_pow, AlgEquiv.commutes, AlgHom.commutes] at this
      rw [← hr'] at this
      exact this
    let ρ : Fin 3 → Cl (RatFunc F) := fun w => (th g (ym w) : Cl (RatFunc F)) / y w
    have hρ : ∀ w, ρ w ∈ kSet (K := RatFunc F) p := by
      intro w
      refine ConstantsRootsOfUnity.kSet_of_pow_one hp hNp ?_
      simp only [ρ, div_pow, hthN w]
      rw [← hyN w]
      exact div_self (pow_ne_zero _ (fun h0 => fF_ne_zero c w (by rw [← hyN w, h0, zero_pow (by omega)])))
    have hq1 : ((th g (∏ w, ym w ^ (a w).val) : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) /
        ((∏ w, ym w ^ (a w).val : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = ∏ w, ρ w ^ (a w).val := by
      simp only [map_prod, map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ρ, div_pow]
      rw [Finset.prod_div_distrib]
    have hjprod : ∀ s : Finset (Fin 3), j (∏ w ∈ s, ρ w ^ (a w).val) = ∏ w ∈ s, j (ρ w) ^ (a w).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hj.2.1
      | insert w s hws ih =>
        rw [Finset.prod_insert hws, Finset.prod_insert hws]
        have hm : ∏ w ∈ s, ρ w ^ (a w).val ∈ kSet (K := RatFunc F) p :=
          Finset.prod_induction _ (· ∈ kSet (K := RatFunc F) p) (fun _ _ => ConstantsRootsOfUnity.kSet_mul)
            (ConstantsRootsOfUnity.kSet_one p) fun w _ => ConstantsRootsOfUnity.kSet_pow (hρ w) _
        rw [(hj.2.2 _ (ConstantsRootsOfUnity.kSet_pow (hρ w) _) _ hm).2, ConstantsRootsOfUnity.constIso_pow hj (hρ w), ih]
    rw [hq1, hjprod]
    have hg' : ∀ w, j (ρ w) = g (ze w * y' w) / (ze w * y' w) := fun w => hzeg w g hg
    simp only [hg']
    have hgT : g ((T : K'') : Cl K') = (T : Cl K') :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ T.2
    rw [map_div₀, hgT, div_div_div_cancel_right₀ hT]
    simp only [P, map_prod, map_pow, div_pow]
    rw [Finset.prod_div_distrib]

end LFunctionModPrime
end G
end PadicSections
