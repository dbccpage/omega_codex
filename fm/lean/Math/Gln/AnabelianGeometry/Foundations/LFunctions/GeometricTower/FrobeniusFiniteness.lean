import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

theorem constantsGaloisStable₂_holds : ConstantsGaloisStable₂ := by
  intro p K _ σ x hx
  have hs : ∀ y ∈ HE.kSet (K := K) p, σ y ∈ HE.kSet (K := K) p := by
    rintro y ⟨n, hn, hy⟩
    exact ⟨n, hn, by rw [← map_pow, hy]⟩
  have h : kk p K ≤ (kk p K).comap (σ : HE.Cl K →+* HE.Cl K) :=
    Subfield.closure_le.2 (fun y hy => Subfield.subset_closure (hs y hy))
  exact h hx

theorem constantExtensionGaloisStable_holds : ConstantExtensionGaloisStable := by
  intro p K _ σ x hx
  have h1 : (LL p K).map (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ LL p K := by
    show (IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K))).map
      (σ : HE.Cl K →ₐ[K] HE.Cl K) ≤ _
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact IntermediateField.subset_adjoin K _ (constantsGaloisStable₂_holds p K σ y hy)
  exact h1 ⟨x, hx, rfl⟩

private theorem galois_pow_apply_eq_self_of_fixed {K : Type} [Field K] (τ : HE.GK K) (x : HE.Cl K) (h : τ x = x) (k : ℕ) :
    (τ ^ k) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

private theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₁₀ {F : Type} [Field F] (y : F) (p n : ℕ) (hy : y ^ (p ^ n) = y) (k : ℕ) :
    y ^ (p ^ (n * k)) = y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]

theorem frobeniusLiftFiniteOrbits_holds : FrobeniusLiftFiniteOrbits := by
  intro p ka K _ _ _ _ _ hp σ hσ
  have := Fintype.ofFinite ka
  obtain ⟨d, -, hd⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (d : ℕ) := by rw [Nat.card_eq_fintype_card, hd]
  have hit : ∀ y ∈ kk p K, ∀ m : ℕ, (σ ^ m) y = y ^ (Nat.card ka ^ m) := by
    intro y hy m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hσ _ (pow_mem hy _), ← pow_mul, ← pow_succ]
  let F : Subfield (HE.Cl K) :=
    { carrier := {x | ∃ M : ℕ, 1 ≤ M ∧ (σ ^ M) x = x}
      zero_mem' := ⟨1, le_rfl, map_zero _⟩
      one_mem' := ⟨1, le_rfl, map_one _⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        have hx' : (σ ^ (a * b)) x = x := by rw [pow_mul]; exact galois_pow_apply_eq_self_of_fixed _ _ hx b
        have hy' : (σ ^ (a * b)) y = y := by rw [mul_comm, pow_mul]; exact galois_pow_apply_eq_self_of_fixed _ _ hy a
        rw [map_add, hx', hy']
      mul_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        have hx' : (σ ^ (a * b)) x = x := by rw [pow_mul]; exact galois_pow_apply_eq_self_of_fixed _ _ hx b
        have hy' : (σ ^ (a * b)) y = y := by rw [mul_comm, pow_mul]; exact galois_pow_apply_eq_self_of_fixed _ _ hy a
        rw [map_mul, hx', hy']
      neg_mem' := by
        rintro x ⟨a, ha, hx⟩
        exact ⟨a, ha, by rw [map_neg, hx]⟩
      inv_mem' := by
        rintro x ⟨a, ha, hx⟩
        exact ⟨a, ha, by rw [map_inv₀, hx]⟩ }
  have hkF : kk p K ≤ F := by
    refine Subfield.closure_le.2 ?_
    rintro y ⟨n, hn, hy⟩
    refine ⟨n, hn, ?_⟩
    rw [hit y (Subfield.subset_closure ⟨n, hn, hy⟩), hq, ← pow_mul, mul_comm]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₁₀ y p n hy d
  let F' : IntermediateField K (HE.Cl K) :=
    F.toIntermediateField (fun r => ⟨1, le_rfl, by simp⟩)
  have hLF : LL p K ≤ F' := by
    show IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K)) ≤ F'
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact hkF hy
  intro x hx
  exact hLF hx

end FrobeniusTowerRestriction
end G
end PadicSections
