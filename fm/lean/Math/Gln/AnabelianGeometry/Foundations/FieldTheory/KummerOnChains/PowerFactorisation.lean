import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PrimePowerStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR Polynomial

def ChainFixedElementIsRational : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ f : MarkedLineTower l a, (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) f = f) →
    ∃ P Q : k[X], aeval z Q ≠ 0 ∧ (f : AlgebraicClosure (RatFunc k)) = aeval z P / aeval z Q

def RootMultiplicityDivisibleOffBranchSet : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ z S, Chain l a z S → ∀ b N : ℕ, 1 ≤ b → N = l ^ b → ∀ y : MarkedLineTower l a, y ≠ 0 →
    (∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (y ^ N) = y ^ N) → ∀ P Q : k[X], P ≠ 0 → Q ≠ 0 →
    (y : AlgebraicClosure (RatFunc k)) ^ N * aeval z Q = aeval z P →
    ∀ c : k, some c ∉ S → (N : ℤ) ∣ (P.rootMultiplicity c : ℤ) - (Q.rootMultiplicity c : ℤ)

namespace FixedPowerFactorisation

theorem fac {k A : Type} [Field k] [IsAlgClosed k] [Field A] [Algebra k A] (z : A) (P : k[X])
    (T : Finset k) (hT : ∀ b ∈ P.roots, b ∈ T) :
    aeval z P = algebraMap k A P.leadingCoeff * ∏ b ∈ T, (z - algebraMap k A b) ^ (P.rootMultiplicity b) := by
  classical
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (IsAlgClosed.card_roots_eq_natDegree (k := k))]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 1
  rw [Finset.prod_multiset_map_count]
  rw [Finset.prod_subset (fun b hb => hT b (Multiset.mem_toFinset.mp hb))]
  · apply Finset.prod_congr rfl
    intro b _
    simp [count_roots]
  · intro b _ hb
    rw [Multiset.mem_toFinset] at hb
    rw [Multiset.count_eq_zero.mpr hb, pow_zero]

end FixedPowerFactorisation

open FixedPowerFactorisation

theorem fixedPowerFactorisationPrimePow_of (hR : ChainFixedElementIsRational) (hU : RootMultiplicityDivisibleOffBranchSet) (hCi : NormalisedChainInTower) : FixedPowerFactorisationPrimePow := by
  classical
  intro k _ l n a hk hl hl0 hn ha z S hz b N hb hN y hy0 hyfix
  have hN0 : N ≠ 0 := by rw [hN]; exact pow_ne_zero _ hl.ne_zero
  obtain ⟨hzM, -, -, -, htz, -, -⟩ := hCi k l n a hk hl hl0 hn ha z S hz
  have hzc : ∀ c : k, z - algebraMap k (AlgebraicClosure (RatFunc k)) c ≠ 0 := by
    intro c hc
    have hzc' : z = algebraMap k _ c := sub_eq_zero.mp hc
    have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ≤
        (algebraMap k (AlgebraicClosure (RatFunc k))).fieldRange := by
      rw [Subfield.closure_le]
      rintro x (⟨c', rfl⟩ | hx)
      · exact ⟨c', rfl⟩
      · rw [Set.mem_singleton_iff.mp hx, hzc']; exact ⟨c, rfl⟩
    obtain ⟨c1, hc1⟩ := hle htz
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))] at hc1
    have := congrArg RatFunc.intDegree ((algebraMap (RatFunc k) _).injective hc1)
    rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact absurd this (by decide)
  obtain ⟨P, Q, hQz, hf⟩ := hR k l n a hk hl hl0 hn ha z S hz (y ^ N) hyfix
  have hyN : ((y ^ N : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = (y : AlgebraicClosure (RatFunc k)) ^ N := rfl
  have hy0' : (y : AlgebraicClosure (RatFunc k)) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hQ0 : Q ≠ 0 := fun h => hQz (by rw [h, map_zero])
  have hPQ : (y : AlgebraicClosure (RatFunc k)) ^ N * aeval z Q = aeval z P := by
    rw [← hyN, hf, div_mul_cancel₀ _ hQz]
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at hPQ
    exact mul_ne_zero (pow_ne_zero _ hy0') hQz hPQ
  have hdiv := hU k l n a hk hl hl0 hn ha z S hz b N hb hN y hy0 hyfix P Q hP0 hQ0 hPQ
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0
  set T : Finset k := P.roots.toFinset ∪ Q.roots.toFinset with hT
  set e : k → ℤ := fun c => (P.rootMultiplicity c : ℤ) - (Q.rootMultiplicity c : ℤ) with he_def
  set q : k → ℤ := fun c => e c / N with hq_def
  set r : k → ℕ := fun c => (e c % N).toNat with hr_def
  have hr : ∀ c, (r c : ℤ) = e c % N := fun c => Int.toNat_of_nonneg (Int.emod_nonneg _ hNz)
  have he : ∀ c, e c = N * q c + r c := fun c => by
    rw [hr]
    first
      | (rw [Int.emod_def]; ring)
      | exact (Int.ediv_add_emod (e c) N).symm
      | exact (Int.mul_ediv_add_emod (e c) N).symm
      | omega
  have hrlt : ∀ c, r c < N := fun c => by
    have h1 := Int.emod_lt_of_pos (e c) (by omega : (0 : ℤ) < N)
    have h2 := hr c
    omega
  have hr0 : ∀ c, some c ∉ S → r c = 0 := fun c hc => by
    have h1 : e c % N = 0 := Int.emod_eq_zero_of_dvd (hdiv c hc)
    have h2 := hr c
    omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (P.leadingCoeff / Q.leadingCoeff) (Nat.pos_of_ne_zero hN0)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hγ
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hP0) (leadingCoeff_ne_zero.mpr hQ0) hγ.symm
  set zM : MarkedLineTower l a := ⟨z, hzM⟩ with hzM_def
  have hzMc : ∀ c, zM - cM l a c ≠ 0 := by
    intro c h
    have h' := congrArg (MarkedLineTower l a).val h
    rw [map_sub, map_zero] at h'
    change z - ((cM l a c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = 0 at h'
    rw [cM_coe] at h'
    exact hzc c h'
  set g : MarkedLineTower l a := cM l a γ * ∏ c ∈ T, (zM - cM l a c) ^ (q c) with hg_def
  have hgv : (g : AlgebraicClosure (RatFunc k)) =
      algebraMap k _ γ * ∏ c ∈ T, (z - algebraMap k _ c) ^ (q c) := by
    change (MarkedLineTower l a).val g = _
    rw [hg_def, map_mul, map_prod]
    congr 1
  refine ⟨g, T.filter (fun c => some c ∈ S), r, ?_, ?_, ?_, hrlt, ?_⟩
  · intro h
    have h' := congrArg Subtype.val h
    rw [hgv] at h'
    change _ = (0 : AlgebraicClosure (RatFunc k)) at h'
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact hγ0 ((map_eq_zero_iff _ (algebraMap k _).injective).mp h1)
    · obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.mp h1
      exact zpow_ne_zero (q c) (hzc c) hc
  · intro σ
    have hσz : (σ : MarkedLineGaloisGroup l a) zM = zM := (mem_fx_iff₃ (σ : MarkedLineGaloisGroup l a) zM).mp σ.2
    rw [hg_def, map_mul, cM_fix, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    rw [map_zpow₀, map_sub, hσz, cM_fix]
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · have hZ : ∀ c, z - algebraMap k (AlgebraicClosure (RatFunc k)) c ≠ 0 := hzc
    have hfP := fac z P T (fun c hc => Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hc))
    have hfQ := fac z Q T (fun c hc => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hc))
    have hS : ∏ c ∈ T.filter (fun c => some c ∈ S),
        (z - algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) ^ (r c) =
        ∏ c ∈ T, (z - algebraMap k (AlgebraicClosure (RatFunc k)) c) ^ (r c) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro c _
      rw [← IsScalarTower.algebraMap_apply]
      split_ifs with h
      · rfl
      · rw [hr0 c h, pow_zero]
    have hL : algebraMap k (AlgebraicClosure (RatFunc k)) (P.leadingCoeff / Q.leadingCoeff) *
        ∏ c ∈ T, (z - algebraMap k _ c) ^ (e c) =
        (algebraMap k _ P.leadingCoeff * ∏ c ∈ T, (z - algebraMap k _ c) ^ (P.rootMultiplicity c)) /
        (algebraMap k _ Q.leadingCoeff * ∏ c ∈ T, (z - algebraMap k _ c) ^ (Q.rootMultiplicity c)) := by
      rw [map_div₀, Finset.prod_congr rfl (fun c _ => zpow_sub₀ (hZ c) _ _), Finset.prod_div_distrib,
        mul_div_mul_comm]
      simp only [zpow_natCast]
    have hR : (algebraMap k (AlgebraicClosure (RatFunc k)) γ * ∏ c ∈ T, (z - algebraMap k _ c) ^ (q c)) ^ N *
        ∏ c ∈ T, (z - algebraMap k _ c) ^ (r c) =
        algebraMap k _ (P.leadingCoeff / Q.leadingCoeff) * ∏ c ∈ T, (z - algebraMap k _ c) ^ (e c) := by
      rw [mul_pow, ← map_pow, hγ, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro c _
      rw [he c, zpow_add₀ (hZ c), mul_comm (N : ℤ), zpow_mul, zpow_natCast, zpow_natCast]
    rw [← hyN, hf, hfP, hfQ, hS, hgv, hR, hL]

end G
end PadicSections
