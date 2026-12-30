import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeRelations
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.LowDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {R : Type} [CommRing R]

theorem heckeRecurrence_zero (a b : R) : hR a b 0 = 1 := rfl
theorem heckeRecurrence_one (a b : R) : hR a b 1 = a := rfl
theorem heckeRecurrence_add_two (a b : R) (n : ℕ) : hR a b (n + 2) = a * hR a b (n + 1) - b * hR a b n := rfl

theorem heckeRecurrence_succ_mul_succ (a b : R) (m : ℕ) : ∀ n, hR a b (m + 1) * hR a b (n + 1) = hR a b (m + n + 2) + b * hR a b m * hR a b n := by
  induction m with
  | zero =>
    intro n
    rw [show 0 + n + 2 = n + 2 by omega, heckeRecurrence_add_two, heckeRecurrence_zero, show (0 : ℕ) + 1 = 1 from rfl, heckeRecurrence_one]
    ring
  | succ m ih =>
    intro n
    rcases n with _ | n
    · show hR a b (m + 2) * hR a b 1 = hR a b (m + 3) + b * hR a b (m + 1) * hR a b 0
      have e : hR a b (m + 3) = a * hR a b (m + 2) - b * hR a b (m + 1) := heckeRecurrence_add_two a b (m + 1)
      rw [e, heckeRecurrence_zero, heckeRecurrence_one]
      ring
    · rw [show m + 1 + (n + 1) + 2 = m + n + 4 by omega]
      show hR a b (m + 2) * hR a b (n + 2) = hR a b (m + n + 4) + b * hR a b (m + 1) * hR a b (n + 1)
      have i1 : hR a b (m + 1) * hR a b (n + 2) = hR a b (m + n + 3) + b * hR a b m * hR a b (n + 1) := by
        have := ih (n + 1); rwa [show m + (n + 1) + 2 = m + n + 3 by omega] at this
      have i2 : hR a b (m + 1) * hR a b (n + 1) = hR a b (m + n + 2) + b * hR a b m * hR a b n := ih n
      have e1 : hR a b (m + 2) = a * hR a b (m + 1) - b * hR a b m := heckeRecurrence_add_two a b m
      have e2 : hR a b (m + n + 4) = a * hR a b (m + n + 3) - b * hR a b (m + n + 2) := heckeRecurrence_add_two a b (m + n + 2)
      have e3 : hR a b (n + 2) = a * hR a b (n + 1) - b * hR a b n := heckeRecurrence_add_two a b n
      linear_combination hR a b (n + 2) * e1 + a * i1 - b * hR a b m * e3 - e2 - b * i2
theorem heckeRecurrence_mul_eq_sum (a b : R) (m : ℕ) : ∀ n, hR a b m * hR a b n =
    ∑ k ∈ Finset.range (min m n + 1), b ^ k * hR a b (m + n - 2 * k) := by
  induction m with
  | zero => intro n; simp [heckeRecurrence_zero]
  | succ m ih =>
    intro n
    rcases n with _ | n
    · simp [heckeRecurrence_zero]
    · rw [heckeRecurrence_succ_mul_succ, mul_assoc, ih n, Finset.mul_sum, show min (m + 1) (n + 1) = min m n + 1 by omega]
      conv_rhs => rw [Finset.sum_range_succ']
      have hs : ∑ k ∈ Finset.range (min m n + 1), b * (b ^ k * hR a b (m + n - 2 * k)) =
          ∑ k ∈ Finset.range (min m n + 1), b ^ (k + 1) * hR a b (m + 1 + (n + 1) - 2 * (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [show m + 1 + (n + 1) - 2 * (k + 1) = m + n - 2 * k by omega, pow_succ]
          ring
      rw [hs, show m + 1 + (n + 1) - 2 * 0 = m + n + 2 by omega, pow_zero, one_mul, add_comm]
end

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]

theorem deg_single_eq_mul_deg (x : B.HPlace ka K) (k : ℤ) : B.HDiv.deg (Finsupp.single x k : B.HDiv ka K) = k * x.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem heckeEigenvalue_mul_eq_sum (t : B.HPlace ka K → R) (S : Finset (B.HPlace ka K)) : ∀ E F : B.HDiv ka K, 0 ≤ E → 0 ≤ F →
    E.support ⊆ S → F.support ⊆ S →
    laW (1 : R) t E * laW 1 t F = ∑ A ∈ (Finset.Icc 0 E).filter (· ≤ F),
      (Nat.card ka : R) ^ A.deg.toNat * laW 1 t (E + F - 2 • A) := by
  induction S using Finset.induction_on with
  | empty =>
    intro E F _ _ hE hF
    have e1 : E = 0 := Finsupp.support_eq_empty.1 (Finset.subset_empty.1 hE)
    have e2 : F = 0 := Finsupp.support_eq_empty.1 (Finset.subset_empty.1 hF)
    subst e1; subst e2
    have : (Finset.Icc (0 : B.HDiv ka K) 0).filter (· ≤ 0) = {0} := by
      ext A; simp [Finset.mem_Icc, le_antisymm_iff, and_comm]
    rw [this, Finset.sum_singleton, laW_zero]
    simp [B.HDiv.deg, laW_zero]
  | insert x S hx ih =>
    intro E F hE hF hES hFS
    set E₁ := E.erase x with hE₁
    set F₁ := F.erase x with hF₁
    have hEx : 0 ≤ E x := by simpa using Finsupp.le_def.1 hE x
    have hFx : 0 ≤ F x := by simpa using Finsupp.le_def.1 hF x
    set m := (E x).toNat with hm
    set n := (F x).toNat with hn
    have hEm : E x = (m : ℤ) := (Int.toNat_of_nonneg hEx).symm
    have hFn : F x = (n : ℤ) := (Int.toNat_of_nonneg hFx).symm
    have hE1 : 0 ≤ E₁ := Finsupp.le_def.2 fun w => by
      rw [hE₁, Finsupp.erase_apply]; split_ifs
      · simp
      · simpa using Finsupp.le_def.1 hE w
    have hF1 : 0 ≤ F₁ := Finsupp.le_def.2 fun w => by
      rw [hF₁, Finsupp.erase_apply]; split_ifs
      · simp
      · simpa using Finsupp.le_def.1 hF w
    have hE1S : E₁.support ⊆ S := fun w hw => by
      rw [hE₁, Finsupp.support_erase, Finset.mem_erase] at hw
      exact (Finset.mem_insert.1 (hES hw.2)).resolve_left hw.1
    have hF1S : F₁.support ⊆ S := fun w hw => by
      rw [hF₁, Finsupp.support_erase, Finset.mem_erase] at hw
      exact (Finset.mem_insert.1 (hFS hw.2)).resolve_left hw.1
    have hEsplit : E = E₁ + Finsupp.single x (m : ℤ) := by rw [hE₁, ← hEm, Finsupp.erase_add_single]
    have hFsplit : F = F₁ + Finsupp.single x (n : ℤ) := by rw [hF₁, ← hFn, Finsupp.erase_add_single]
    have hdisj : ∀ (G : B.HDiv ka K) (k : ℤ), G x = 0 → Disjoint G.support (Finsupp.single x k).support := by
      intro G k hG
      refine Finset.disjoint_left.2 fun w hw hw' => ?_
      have : w = x := by
        by_contra hne
        rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg (Ne.symm hne)] at hw'
        exact hw' rfl
      subst this
      exact (Finsupp.mem_support_iff.1 hw) hG
    have hE1x : E₁ x = 0 := by rw [hE₁, Finsupp.erase_same]
    have hF1x : F₁ x = 0 := by rw [hF₁, Finsupp.erase_same]
    set a0 : R := (1 : R) ^ x.deg * t x with ha0
    set b0 : R := ((Nat.card ka ^ x.deg : ℕ) : R) with hb0
    have hLE : laW (1 : R) t E = laW 1 t E₁ * hR a0 b0 m := by
      rw [hEsplit, laW_add_of_disjoint _ _ _ _ (hdisj E₁ _ hE1x), laW_single_natCast]
    have hLF : laW (1 : R) t F = laW 1 t F₁ * hR a0 b0 n := by
      rw [hFsplit, laW_add_of_disjoint _ _ _ _ (hdisj F₁ _ hF1x), laW_single_natCast]
    have hlhs : laW (1 : R) t E * laW 1 t F = (laW 1 t E₁ * laW 1 t F₁) * (hR a0 b0 m * hR a0 b0 n) := by
      rw [hLE, hLF]; ring
    rw [hlhs, ih E₁ F₁ hE1 hF1 hE1S hF1S, heckeRecurrence_mul_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmemT : ∀ (G H A : B.HDiv ka K), A ∈ (Finset.Icc 0 G).filter (· ≤ H) ↔ 0 ≤ A ∧ A ≤ G ∧ A ≤ H := by
      intro G H A; simp [Finset.mem_filter, Finset.mem_Icc, and_assoc]
    have hA1x : ∀ A₁ : B.HDiv ka K, 0 ≤ A₁ → A₁ ≤ E₁ → A₁ x = 0 := fun A₁ h0 h1 => by
      have a1 := Finsupp.le_def.1 h0 x
      have a2 := Finsupp.le_def.1 h1 x
      rw [hE1x] at a2
      simp only [Finsupp.coe_zero, Pi.zero_apply] at a1
      omega
    refine Finset.sum_nbij' (fun p => p.1 + Finsupp.single x (p.2 : ℤ)) (fun A => (A.erase x, (A x).toNat))
      (fun p hp => ?_) (fun A hA => ?_) (fun p hp => ?_) (fun A hA => ?_) (fun p hp => ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      obtain ⟨h0, h1, h2⟩ := (hmemT _ _ _).1 hp1
      have hk := Finset.mem_range.1 hp2
      have hx0 := hA1x _ h0 h1
      refine (hmemT _ _ _).2 ⟨Finsupp.le_def.2 fun w => ?_, Finsupp.le_def.2 fun w => ?_, Finsupp.le_def.2 fun w => ?_⟩
      · by_cases hw : w = x
        · subst hw; simp [hx0]
        · have := Finsupp.le_def.1 h0 w
          simp only [Finsupp.coe_zero, Pi.zero_apply] at this
          simp [Finsupp.single_apply, Ne.symm hw, this]
      · by_cases hw : w = x
        · subst hw; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hx0, hEm]; omega
        · have := Finsupp.le_def.1 h1 w
          rw [hE₁, Finsupp.erase_ne hw] at this
          simp [Finsupp.single_apply, Ne.symm hw, this]
      · by_cases hw : w = x
        · subst hw; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hx0, hFn]; omega
        · have := Finsupp.le_def.1 h2 w
          rw [hF₁, Finsupp.erase_ne hw] at this
          simp [Finsupp.single_apply, Ne.symm hw, this]
    · obtain ⟨h0, h1, h2⟩ := (hmemT _ _ _).1 hA
      refine Finset.mem_product.2 ⟨(hmemT _ _ _).2 ⟨Finsupp.le_def.2 fun w => ?_, Finsupp.le_def.2 fun w => ?_,
        Finsupp.le_def.2 fun w => ?_⟩, Finset.mem_range.2 ?_⟩
      · rw [Finsupp.erase_apply]; split_ifs
        · simp
        · simpa using Finsupp.le_def.1 h0 w
      · rw [Finsupp.erase_apply, hE₁, Finsupp.erase_apply]; split_ifs
        · exact le_rfl
        · exact Finsupp.le_def.1 h1 w
      · rw [Finsupp.erase_apply, hF₁, Finsupp.erase_apply]; split_ifs
        · exact le_rfl
        · exact Finsupp.le_def.1 h2 w
      · have a0 := Finsupp.le_def.1 h0 x
        have a1 := Finsupp.le_def.1 h1 x
        have a2 := Finsupp.le_def.1 h2 x
        simp only [Finsupp.coe_zero, Pi.zero_apply] at a0
        rw [hEm] at a1
        rw [hFn] at a2
        omega
    · obtain ⟨hp1, -⟩ := Finset.mem_product.1 hp
      obtain ⟨h0, h1, -⟩ := (hmemT _ _ _).1 hp1
      have hx0 := hA1x _ h0 h1
      refine Prod.ext ?_ ?_
      · ext w
        by_cases hw : w = x
        · subst hw; simp [hx0]
        · simp [Finsupp.erase_ne hw, Finsupp.single_apply, Ne.symm hw]
      · simp [hx0]
    · obtain ⟨h0, -, -⟩ := (hmemT _ _ _).1 hA
      have a0 : 0 ≤ A x := by simpa using Finsupp.le_def.1 h0 x
      show A.erase x + Finsupp.single x ((A x).toNat : ℤ) = A
      rw [Int.toNat_of_nonneg a0, Finsupp.erase_add_single]
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      obtain ⟨h0, h1, h2⟩ := (hmemT _ _ _).1 hp1
      have hk := Finset.mem_range.1 hp2
      have hx0 := hA1x _ h0 h1
      obtain ⟨A₁, k⟩ := p
      simp only at hx0 h0 hk ⊢
      have hdeg : (A₁ + Finsupp.single x (k : ℤ)).deg.toNat = A₁.deg.toNat + k * x.deg := by
        rw [hDiv_deg_add₂, deg_single_eq_mul_deg]
        have := deg_nonneg_of_effective₃ h0
        omega
      have hsum : E + F - 2 • (A₁ + Finsupp.single x (k : ℤ)) =
          (E₁ + F₁ - 2 • A₁) + Finsupp.single x ((m + n - 2 * k : ℕ) : ℤ) := by
        ext w
        by_cases hw : w = x
        · subst hw
          simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, hx0, hE1x,
            hF1x, hEm, hFn, smul_eq_mul]
          have : 2 * k ≤ m + n := by omega
          push_cast [Nat.cast_sub this]
          ring
        · simp [Finsupp.single_apply, Ne.symm hw, hE₁, hF₁, Finsupp.erase_ne hw]
      have hz : (E₁ + F₁ - 2 • A₁) x = 0 := by
        simp [hE1x, hF1x, hx0]
      rw [hdeg, hsum, laW_add_of_disjoint _ _ _ _ (hdisj _ _ hz), laW_single_natCast, hb0, pow_add, Nat.cast_pow, pow_mul]
      ring
end

theorem heckeEigenvalueRelations_holds : HeckeEigenvalueRelations := fun ka K _ _ _ R _ t E F hE hF => by
  rw [heckeEigenvalue_mul_eq_sum t (E.support ∪ F.support) E F hE hF Finset.subset_union_left Finset.subset_union_right]
  exact (finsum_cond_eq_sum_of_iff_mem _ _ (fun A => by simp [Finset.mem_filter, Finset.mem_Icc, and_assoc]) _).symm

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
