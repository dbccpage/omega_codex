import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionSubmodule

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaNilpotence

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule

def A7P : Prop :=
  ∀ X : FrobeniusLevelData, ∀ hX : X.IsFrobeniusLevelData, ∀ n0 x0, X.Good n0 x0 → ∀ (La : Finset X.A) (S : X.A) (hC : IsIntegralLiftChoice X La S),
    ∀ D : Polynomial X.Wk, X.NzP D → ∀ (a : X.A) (M : ℕ),
      ∃ N, M ≤ N ∧ a - S ^ N * a ∈ TT hX n0 x0 D hC

def A8P : Prop :=
  ∀ X : FrobeniusLevelData, ∀ hX : X.IsFrobeniusLevelData, ∀ n0 x0, X.Good n0 x0 → ∀ (La : Finset X.A) (S : X.A) (hC : IsIntegralLiftChoice X La S),
    ∀ D : Polynomial X.Wk, X.NzP D → ∀ a ∈ TT hX n0 x0 D hC,
      ∃ (j : ℕ) (o : X.A) (c : X.A), o ∈ ThetaIterateSpan X n0 x0 D La ∧
        (X.ThetaOperator₂ n0 x0 (x0 X.ist))^[j] a = o + X.pk • c

variable {X : FrobeniusLevelData}

theorem Th_mem_Om_of_ch (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
    {S : X.A} (hC : IsIntegralLiftChoice X La S) (i : ℕ) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) :
    X.ThetaOperator₂ n0 x0 i a ∈ ThetaIterateSpan X n0 x0 D La := by
  rw [Th_i, H_index_eq_y_pow_mul hX, ← pow_mul]
  exact Th_zero_mem_Om hX n0 x0 D La (y_pow_mul_mem_Om hX n0 x0 D hC _ ha)

theorem theta_iterate_eq_linear_pow (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i N : ℕ) (a : X.A) :
    (X.ThetaOperator₂ n0 x0 i)^[N] a = ((ThL hX n0 x0 i) ^ N) a := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]; rfl

theorem nil_of (h7 : A7P) (h8 : A8P) : NilOf := by
  intro X hX n0 x0 hG La S hC D hD a ha
  set T := ThL hX n0 x0 (x0 X.ist) with hT
  have hiter : ∀ N z, (X.ThetaOperator₂ n0 x0 (x0 X.ist))^[N] z = (T ^ N) z := fun N z => theta_iterate_eq_linear_pow hX _ _ _ N z
  have OmT : ∀ N, ∀ z ∈ ThetaIterateSpan X n0 x0 D La, (T ^ N) z ∈ ThetaIterateSpan X n0 x0 D La := by
    intro N; induction N with
    | zero => intro z hz; simpa using hz
    | succ N ih => intro z hz; rw [pow_succ', Module.End.mul_apply]; exact Th_mem_Om_of_ch hX n0 x0 D hC _ (ih z hz)
  have TTT : ∀ N, ∀ z ∈ TT hX n0 x0 D hC, (T ^ N) z ∈ TT hX n0 x0 D hC := by
    intro N; induction N with
    | zero => intro z hz; simpa using hz
    | succ N ih => intro z hz; rw [pow_succ', Module.End.mul_apply]; exact TT_Th hX n0 x0 D hC _ (ih z hz)
  have key : ∀ k : ℕ, ∀ b ∈ TT hX n0 x0 D hC, (∃ c, b = X.pk ^ (X.κ - k) • c) →
      ∃ N, (T ^ N) b ∈ ThetaIterateSpan X n0 x0 D La := by
    intro k
    induction k with
    | zero =>
      rintro b - ⟨c, rfl⟩
      refine ⟨0, ?_⟩
      rw [Nat.sub_zero, PAdicIdealPowers.pk_pow_kappa_eq_zero hX, zero_smul, map_zero]; exact zero_mem _
    | succ k ih =>
      rintro b hb ⟨c, rfl⟩
      by_cases hk : X.κ ≤ k
      · exact ih _ hb ⟨c, by rw [show X.κ - (k + 1) = X.κ - k by omega]⟩
      set i := X.κ - (k + 1) with hi
      obtain ⟨j, hj⟩ := hb
      obtain ⟨N, hNj, hN⟩ := h7 X hX n0 x0 hG La S hC D hD c j
      obtain ⟨j', o, c', ho, hj'⟩ := h8 X hX n0 x0 hG La S hC D hD _ hN
      rw [hiter] at hj'
      have hSN : S ^ N * (X.pk ^ i • c) ∈ ThetaIterateSpan X n0 x0 D La := by
        rw [show N = (N - j) + j by omega, pow_add, mul_assoc]
        exact S_pow_mul_mem_Om hX n0 x0 D hC _ hj
      have eb : X.pk ^ i • c = X.pk ^ i • (c - S ^ N * c) + S ^ N * (X.pk ^ i • c) := by
        rw [smul_sub, mul_smul_comm]; abel
      have e2 : (T ^ j') (X.pk ^ i • c) =
          (X.pk ^ i • o + (T ^ j') (S ^ N * (X.pk ^ i • c))) + X.pk ^ (X.κ - k) • c' := by
        conv_lhs => rw [eb]
        rw [map_add, map_smul, hj', smul_add, smul_smul, ← pow_succ,
          show i + 1 = X.κ - k by omega]
        abel
      have hO : X.pk ^ i • o + (T ^ j') (S ^ N * (X.pk ^ i • c)) ∈ ThetaIterateSpan X n0 x0 D La :=
        add_mem (Submodule.smul_mem _ _ ho) (OmT j' _ hSN)
      have hrest : X.pk ^ (X.κ - k) • c' ∈ TT hX n0 x0 D hC := by
        have : X.pk ^ (X.κ - k) • c' = (T ^ j') (X.pk ^ i • c) -
            (X.pk ^ i • o + (T ^ j') (S ^ N * (X.pk ^ i • c))) := by rw [e2]; abel
        rw [this]
        exact sub_mem (TTT j' _ ⟨j, hj⟩) (mem_TT_of_mem_Om hX n0 x0 D hC hO)
      obtain ⟨N', hN'⟩ := ih _ hrest ⟨c', rfl⟩
      refine ⟨N' + j', ?_⟩
      rw [pow_add, Module.End.mul_apply, e2, map_add]
      exact add_mem (OmT N' _ hO) hN'
  obtain ⟨N, hN⟩ := key X.κ a ha ⟨a, by simp⟩
  exact ⟨N, by rw [hiter]; exact hN⟩

end ThetaNilpotence
end Hzk
end G
end PadicSections
