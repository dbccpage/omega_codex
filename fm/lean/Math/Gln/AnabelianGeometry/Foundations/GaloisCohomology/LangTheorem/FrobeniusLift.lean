import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.Statements

noncomputable section
open Polynomial

namespace PadicSections
namespace G
namespace LangConstantAutomorphismLift

variable {L C : Type} [Field L] [Field C] [Algebra L C] (p : ℕ) [Fact p.Prime] [CharP C p]

theorem coeff_fix [IsAlgClosed C] (N : ℕ) (Q : C[X]) (hm : Q.Monic)
    (hr : ∀ r ∈ Q.roots, r ^ p ^ N = r) (i : ℕ) : Q.coeff i ^ p ^ N = Q.coeff i := by
  have hQ := (IsAlgClosed.splits Q).eq_prod_roots_of_monic hm
  have hmap : Q.map (iterateFrobenius C p N) = Q := by
    rw [hQ, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr'
    simp [iterateFrobenius_def, hr r hr']
  have := congrArg (fun P => P.coeff i) hmap
  simpa only [coeff_map, iterateFrobenius_def] using this

theorem aeval_minpoly_map_eq_zero [IsAlgClosed C] (χ : C →+* C) (N : ℕ)
    (hχ : ∀ c : L, (algebraMap L C c) ^ p ^ N = algebraMap L C c →
      χ (algebraMap L C c) = algebraMap L C c)
    (z : C) (hz : z ^ p ^ N = z) (hi : IsIntegral L z) :
    aeval (χ z) (minpoly L z) = 0 := by
  have hdvd : minpoly L z ∣ (X ^ p ^ N - X : L[X]) := minpoly.dvd L z (by simp [hz])
  have hroots : ∀ r ∈ ((minpoly L z).map (algebraMap L C)).roots, r ^ p ^ N = r := by
    intro r hr
    have h0 : aeval r (minpoly L z) = 0 := by
      rw [mem_roots (map_monic_ne_zero (minpoly.monic hi)), IsRoot, eval_map_algebraMap] at hr
      exact hr
    obtain ⟨q, hq⟩ := hdvd
    have : aeval r (X ^ p ^ N - X : L[X]) = 0 := by rw [hq, map_mul, h0, zero_mul]
    simpa [sub_eq_zero] using this
  have hfix : ((minpoly L z).map (algebraMap L C)).map χ = (minpoly L z).map (algebraMap L C) := by
    ext i
    rw [coeff_map, coeff_map]
    apply hχ
    have := coeff_fix p N _ ((minpoly.monic hi).map (algebraMap L C)) hroots i
    rwa [coeff_map] at this
  rw [aeval_def, ← eval_map, ← hfix, eval_map, eval₂_hom, eval_map_algebraMap, minpoly.aeval,
    map_zero]

end LangConstantAutomorphismLift
end G
end PadicSections

namespace PadicSections
namespace G
namespace LangConstantAutomorphismLift

variable {L C : Type} [Field L] [Field C] [Algebra L C] (p : ℕ) [Fact p.Prime] [CharP C p]

omit [CharP C p] in
theorem gen_exists (N : ℕ) (hN : 1 ≤ N) : ∃ z : C, z ^ p ^ N = z ∧
    ∀ y : C, y ^ p ^ N = y → y = 0 ∨ ∃ k : ℤ, y = z ^ k := by
  have hp1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p ^ N := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have : NeZero (p ^ N - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity (p ^ N - 1) C)
  refine ⟨((g : Cˣ) : C), ?_, ?_⟩
  · have hg1 : ((g : Cˣ) : C) ^ (p ^ N - 1) = 1 := by
      have := g.2
      rw [mem_rootsOfUnity] at this
      have := congrArg Units.val this
      simpa using this
    calc ((g : Cˣ) : C) ^ p ^ N = ((g : Cˣ) : C) ^ (p ^ N - 1 + 1) := by rw [Nat.sub_add_cancel hp1]
      _ = _ := by rw [pow_succ, hg1, one_mul]
  · intro y hy
    by_cases h0 : y = 0
    · exact Or.inl h0
    right
    have hy1 : y ^ (p ^ N - 1) = 1 := by
      have : y ^ (p ^ N - 1) * y = 1 * y := by
        rw [← pow_succ, Nat.sub_add_cancel hp1, hy, one_mul]
      exact mul_right_cancel₀ h0 this
    let u : rootsOfUnity (p ^ N - 1) C := ⟨Units.mk0 y h0, by
      rw [mem_rootsOfUnity]; ext; simp [hy1]⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
    refine ⟨k, ?_⟩
    have := congrArg (fun v : rootsOfUnity (p ^ N - 1) C => ((v : Cˣ) : C)) hk
    simp only [u, Units.val_mk0] at this
    rw [← this]
    simp

theorem hom_exists [IsAlgClosed C] [Algebra.IsAlgebraic L C] (χ : C →+* C) (N : ℕ) (hN : 1 ≤ N)
    (hχ : ∀ c : L, (algebraMap L C c) ^ p ^ N = algebraMap L C c →
      χ (algebraMap L C c) = algebraMap L C c) :
    ∃ z : C, z ^ p ^ N = z ∧ ∃ f : IntermediateField.adjoin L {z} →ₐ[L] C,
      ∀ y : C, y ^ p ^ N = y → ∃ hy : y ∈ IntermediateField.adjoin L {z}, f ⟨y, hy⟩ = χ y := by
  obtain ⟨z, hz, hgen⟩ := gen_exists (C := C) p N hN
  have hi : IsIntegral L z := Algebra.IsIntegral.isIntegral z
  refine ⟨z, hz, (IntermediateField.algHomAdjoinIntegralEquiv L hi).symm ⟨χ z, ?_⟩, ?_⟩
  · rw [mem_aroots]; exact ⟨minpoly.ne_zero hi, aeval_minpoly_map_eq_zero p χ N hχ z hz hi⟩
  · intro y hy
    rcases hgen y hy with rfl | ⟨k, rfl⟩
    · refine ⟨zero_mem _, ?_⟩
      have e0 : (⟨0, zero_mem _⟩ : IntermediateField.adjoin L {z}) = 0 := rfl
      rw [e0, map_zero, map_zero]
    · refine ⟨zpow_mem (IntermediateField.mem_adjoin_simple_self L z) k, ?_⟩
      have e : (⟨z ^ k, zpow_mem (IntermediateField.mem_adjoin_simple_self L z) k⟩ :
          IntermediateField.adjoin L {z}) = (IntermediateField.AdjoinSimple.gen L z) ^ k :=
        Subtype.ext (by
          rw [show ((IntermediateField.AdjoinSimple.gen L z ^ k : IntermediateField.adjoin L {z}) : C) =
            (IntermediateField.adjoin L {z}).val (IntermediateField.AdjoinSimple.gen L z ^ k) from rfl,
            map_zpow₀]
          rfl)
      rw [e, map_zpow₀, IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen, map_zpow₀]

end LangConstantAutomorphismLift
end G
end PadicSections

namespace PadicSections
namespace G
namespace LangConstantAutomorphismLift

variable {L C : Type} [Field L] [Field C] [Algebra L C] (p : ℕ) [Fact p.Prime] [CharP C p]

omit [Fact p.Prime] [CharP C p] in
theorem iter_pow {y : C} {a : ℕ} (h : y ^ p ^ a = y) : ∀ k : ℕ, y ^ p ^ (a * k) = y
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, iter_pow h k, h]

theorem lift_all [IsAlgClosed C] [Algebra.IsAlgebraic L C] (χ : C →+* C)
    (hχ : ∀ c : L, (∃ n, 1 ≤ n ∧ (algebraMap L C c) ^ p ^ n = algebraMap L C c) →
      χ (algebraMap L C c) = algebraMap L C c) :
    ∃ ψ : C →ₐ[L] C, ∀ y : C, (∃ n, 1 ≤ n ∧ y ^ p ^ n = y) → ψ y = χ y := by
  have hN : ∀ n : ℕ, 1 ≤ (n + 1).factorial := fun n => Nat.factorial_pos _
  choose z hz f hf using fun n : ℕ => hom_exists (L := L) p χ (n + 1).factorial (hN n)
      (fun c hc => hχ c ⟨_, hN n, hc⟩)
  let ℓ : ℕ → IntermediateField.Lifts L C C := fun n => ⟨IntermediateField.adjoin L {z n}, f n⟩
  have hmono : Monotone ℓ := by
    intro m n hmn
    obtain ⟨k, hk⟩ : (m + 1).factorial ∣ (n + 1).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hzm : (z m) ^ p ^ (n + 1).factorial = z m := by rw [hk]; exact iter_pow p (hz m) k
    obtain ⟨hmem, hval⟩ := hf n (z m) hzm
    refine ⟨IntermediateField.adjoin_simple_le_iff.2 hmem, fun x => ?_⟩
    have e : (f n).comp (IntermediateField.inclusion
        (IntermediateField.adjoin_simple_le_iff.2 hmem)) = f m := by
      apply IntermediateField.adjoin_algHom_ext
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      obtain ⟨h2, h3⟩ := hf m (z m) (hz m)
      show (f n) ⟨z m, hmem⟩ = (f m) ⟨z m, _⟩
      rw [hval]
      exact h3.symm
    exact DFunLike.congr_fun e x
  have hc : IsChain (· ≤ ·) (Set.range ℓ) := hmono.isChain_range
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (F := L) (E := C) (K := C)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (IntermediateField.Lifts.union _ hc).emb
  refine ⟨φ, fun y ⟨a, ha, hy⟩ => ?_⟩
  have hyN : y ^ p ^ ((a - 1) + 1).factorial = y := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial ha (le_refl a)
    rw [Nat.sub_add_cancel ha, hk]; exact iter_pow p hy k
  obtain ⟨hmem, hval⟩ := hf (a - 1) y hyN
  obtain ⟨hcar, hemb⟩ := IntermediateField.Lifts.le_union _ hc ⟨a - 1, rfl⟩
  have h1 := hemb ⟨y, hmem⟩
  have e := DFunLike.congr_fun hφ (IntermediateField.inclusion hcar ⟨y, hmem⟩)
  simp only [AlgHom.comp_apply] at e
  rw [← hval]
  exact e.trans h1

end LangConstantAutomorphismLift
end G
end PadicSections

namespace PadicSections
namespace G

theorem exists_lift_of_frobenius_power_on_constants : FrobeniusPowerExtends₂ := by
  intro p _ F K' _ _ _ _ _ _ S h e hyp
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  let L := IntermediateField.adjoin K' (S : Set (HE.Cl K'))
  have : Algebra.IsAlgebraic L (HE.Cl K') := Algebra.IsAlgebraic.tower_top (K := K') L
  let χ : HE.Cl K' →+* HE.Cl K' :=
    (h.symm : HE.Cl K' →+* HE.Cl K').comp (iterateFrobenius (HE.Cl K') p e)
  have hχ : ∀ c : L, (∃ n, 1 ≤ n ∧ (algebraMap L (HE.Cl K') c) ^ p ^ n = algebraMap L (HE.Cl K') c) →
      χ (algebraMap L (HE.Cl K') c) = algebraMap L (HE.Cl K') c := by
    intro c hc
    have hk : (c : HE.Cl K') ∈ HE.kSet (K := K') p := hc
    have := hyp (c : HE.Cl K') hk c.2
    show h.symm ((iterateFrobenius (HE.Cl K') p e) (c : HE.Cl K')) = (c : HE.Cl K')
    rw [iterateFrobenius_def, ← this, AlgEquiv.symm_apply_apply]
  obtain ⟨ψ, hψ⟩ := LangConstantAutomorphismLift.lift_all (L := L) (C := HE.Cl K') p χ hχ
  let ψK : HE.Cl K' →ₐ[K'] HE.Cl K' := ψ.restrictScalars K'
  have hbij : Function.Bijective ψK := Algebra.IsAlgebraic.algHom_bijective ψK
  refine ⟨(AlgEquiv.ofBijective ψK hbij).trans h, ?_, ?_⟩
  · intro x hx
    have hxL : x ∈ L := IntermediateField.subset_adjoin K' _ (by exact_mod_cast hx)
    have h1 : ψ x = x := ψ.commutes (⟨x, hxL⟩ : L)
    show h (ψ x) = h x
    rw [h1]
  · intro y hy
    have h1 : ψ y = χ y := hψ y hy
    show h (ψ y) = y ^ p ^ e
    rw [h1]
    show h (h.symm ((iterateFrobenius (HE.Cl K') p e) y)) = _
    rw [AlgEquiv.apply_symm_apply, iterateFrobenius_def]

end G
end PadicSections
