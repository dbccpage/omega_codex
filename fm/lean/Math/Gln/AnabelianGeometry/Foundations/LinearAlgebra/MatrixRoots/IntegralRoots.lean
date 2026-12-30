import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.MatrixRoots
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.ConstantRankPowers
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyRootNorm

open Polynomial

theorem norm_root_le_one {K : Type} [NormedField K] [IsUltrametricDist K] {f : K[X]}
    (hm : f.Monic) (hc : ∀ i, ‖f.coeff i‖ ≤ 1) {x : K} (hx : f.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hx
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · rw [hd] at hx
    simp at hx
  · have hb : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i‖ ≤ ‖x‖ ^ (f.natDegree - 1) := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ f.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
      calc ‖f.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
            mul_le_mul_of_nonneg_right (hc i) (by positivity)
        _ ≤ ‖x‖ ^ (f.natDegree - 1) := by rw [one_mul]; exact pow_le_pow_right₀ h.le hi'
    have hxd : x ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree, f.coeff i * x ^ i := by
      linear_combination hx
    have h2 : ‖x‖ ^ f.natDegree ≤ ‖x‖ ^ (f.natDegree - 1) := by
      rw [← norm_pow, hxd, norm_neg]; exact hb
    have h3 : ‖x‖ ^ (f.natDegree - 1) < ‖x‖ ^ f.natDegree := pow_lt_pow_right₀ h (by omega)
    linarith

def intSub (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem coeff_charpoly_norm_le {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, ‖B i j‖ ≤ 1) (k : ℕ) :
    ‖B.charpoly.coeff k‖ ≤ 1 := by
  let B' : Matrix (Fin n) (Fin n) (intSub K) := fun i j => ⟨B i j, hB i j⟩
  have hB' : B = B'.map (intSub K).subtype := by ext i j; rfl
  rw [hB', Matrix.charpoly_map, coeff_map]
  exact (B'.charpoly.coeff k).2

theorem exists_fin_of_card {α : Type} (s : Multiset α) (k : ℕ) (hk : Multiset.card s = k) :
    ∃ f : Fin k → α, (Finset.univ : Finset (Fin k)).val.map f = s := by
  subst hk
  refine ⟨fun i => s.toList[i.1]'(by simp), ?_⟩
  rw [Fin.univ_val_map]
  have h : List.ofFn (fun i : Fin (Multiset.card s) => s.toList[i.1]'(by simp)) = s.toList := by
    apply List.ext_getElem <;> simp
  rw [h, Multiset.coe_toList]

end CharpolyRootNorm

namespace WordOperatorStatements

open Polynomial CharpolyRootNorm CharpolyPowerTrace

theorem hMatRoots_holds : HMatRoots := by
  intro p _ n rh B γ hB hrk hγ
  obtain ⟨g, hg, hg0⟩ := PadicSections.G.RankAndEquidistribution.e2_holds (PadicAlgCl p) n B rh hrk
  have hrhn : rh ≤ n := by
    have h1 := hrk 1 le_rfl
    rw [pow_one] at h1
    rw [← h1]
    exact Matrix.rank_le_width B
  have hXne : (X ^ (n - rh) : (PadicAlgCl p)[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hmon : g.Monic := by
    have h1 := B.charpoly_monic
    rw [hg] at h1
    exact (monic_X_pow _).of_mul_monic_left h1
  have hg_ne : g ≠ 0 := hmon.ne_zero
  have hdeg : g.natDegree = rh := by
    have h1 := B.charpoly_natDegree_eq_dim
    rw [hg, natDegree_mul hXne hg_ne, natDegree_X_pow, Fintype.card_fin] at h1
    omega
  have hgs : Splits g := IsAlgClosed.splits g
  have hcard : Multiset.card g.roots = rh := (splits_iff_card_roots.1 hgs).trans hdeg
  obtain ⟨b, hb⟩ := exists_fin_of_card g.roots rh hcard
  have hmemb : ∀ i, b i ∈ g.roots := fun i => by
    rw [← hb]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hroot : ∀ i, B.charpoly.eval (b i) = 0 := fun i => by
    have h1 := ((mem_roots hg_ne).1 (hmemb i)).eq_zero
    rw [hg, eval_mul, h1, mul_zero]
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i =>
    norm_root_le_one B.charpoly_monic (coeff_charpoly_norm_le B hB) (hroot i)
  refine ⟨b, hb1, ?_, ?_⟩
  · intro i
    have hc : B.charpoly.coeff (n - rh) = g.coeff 0 := by
      rw [hg, coeff_X_pow_mul']; simp
    have hprod : ‖g.coeff 0‖ = ∏ j, ‖b j‖ := by
      rw [hgs.coeff_zero_eq_prod_roots_of_monic hmon, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, ← hb, ← Finset.prod_eq_multiset_prod, norm_prod]
    calc γ ≤ ‖B.charpoly.coeff (n - rh)‖ := hγ
      _ = ∏ j, ‖b j‖ := by rw [hc, hprod]
      _ ≤ ‖b i‖ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hb1 j))
  · intro m hm
    rw [trace_pow_eq B m hm, hg, roots_mul (mul_ne_zero hXne hg_ne), roots_X_pow,
      Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.map_singleton, Multiset.sum_singleton, zero_pow (by omega), nsmul_zero, zero_add,
      ← hb, Multiset.map_map]
    unfold NewtonIdentityPowerSums.ps
    rw [Finset.sum_eq_multiset_sum]
    rfl

end WordOperatorStatements
end G
end PadicSections
