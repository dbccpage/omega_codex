import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.EtaleFibreStatements
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.TeichmullerIndependence
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.RootOfUnityRing
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.QuotientRingAnnihilators

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittLocalRing

open KummerReductionSourceData Hzk

variable {p : ℕ} [Fact p.Prime]

theorem pow_pow_eq_self_of_pow_eq_self₉ {K : Type} [Monoid K] (x : K) (Q : ℕ) (h : x ^ Q = x) (t : ℕ) :
    x ^ (Q ^ t) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, h]

theorem wf_le_wf_pow (k : Type) [Field k] (om : TeichmullerMapData k p) (Q t : ℕ) :
    TeichmullerWittSubring k om Q ≤ TeichmullerWittSubring k om (Q ^ t) := by
  unfold TeichmullerWittSubring
  rw [Subring.closure_le]
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact Subring.subset_closure (Or.inl hx)
  · exact Subring.subset_closure (Or.inr ⟨y, pow_pow_eq_self_of_pow_eq_self₉ y Q hy t, rfl⟩)

theorem wf_le_wf_one (k : Type) [Field k] (om : TeichmullerMapData k p) (Q : ℕ) :
    TeichmullerWittSubring k om Q ≤ TeichmullerWittSubring k om 1 := by
  unfold TeichmullerWittSubring
  rw [Subring.closure_le]
  rintro x (hx | ⟨y, -, rfl⟩)
  · exact Subring.subset_closure (Or.inl hx)
  · exact Subring.subset_closure (Or.inr ⟨y, pow_one y, rfl⟩)

theorem exists_pow_prime_pow_pow_eq_self (k : Type) [Field k] (om : TeichmullerMapData k p) (n : ℕ)
    (a : AlgebraicClosure k) : ∃ m, 1 ≤ m ∧ a ^ ((p ^ n) ^ m) = a := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨1, le_refl _, zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
  obtain ⟨n', hn', h⟩ := om.root a ha
  have h1 : a ^ (p ^ n' - 1) = 1 :=
    teichmullerMap_injective om (by rw [teichmullerMap_map_pow₂, h, teichmuller_om_one])
  have hp1 : 1 ≤ p ^ n' := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : a ^ (p ^ n') = a := by
    rw [show p ^ n' = p ^ n' - 1 + 1 by omega, pow_succ, h1, one_mul]
  refine ⟨n', hn', ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_pow_eq_self_of_pow_eq_self₉ a _ h2 n

theorem exists_mem_wf_prime_pow_pow (k : Type) [Field k] (om : TeichmullerMapData k p) (n : ℕ) (Q : ℕ)
    (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om Q) : ∃ m, 1 ≤ m ∧ x ∈ TeichmullerWittSubring k om ((p ^ n) ^ m) := by
  have two : ∀ x y : PadicAlgCl p, (∃ m, 1 ≤ m ∧ x ∈ TeichmullerWittSubring k om ((p ^ n) ^ m)) →
      (∃ m, 1 ≤ m ∧ y ∈ TeichmullerWittSubring k om ((p ^ n) ^ m)) →
      ∃ m, 1 ≤ m ∧ x ∈ TeichmullerWittSubring k om ((p ^ n) ^ m) ∧ y ∈ TeichmullerWittSubring k om ((p ^ n) ^ m) := by
    rintro x y ⟨m1, h1, hx⟩ ⟨m2, h2, hy⟩
    refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
    · rw [pow_mul]; exact wf_le_wf_pow k om _ m2 hx
    · rw [mul_comm, pow_mul]; exact wf_le_wf_pow k om _ m1 hy
  unfold TeichmullerWittSubring at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | ⟨y, -, rfl⟩
    · exact ⟨1, le_refl _, Subring.subset_closure (Or.inl ⟨a, Set.mem_univ _, rfl⟩)⟩
    · obtain ⟨m, hm, h⟩ := exists_pow_prime_pow_pow_eq_self k om n y
      exact ⟨m, hm, Subring.subset_closure (Or.inr ⟨y, h, rfl⟩)⟩
  | zero => exact ⟨1, le_refl _, zero_mem _⟩
  | one => exact ⟨1, le_refl _, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx', hy'⟩ := two x y hx hy
    exact ⟨m, hm, add_mem hx' hy'⟩
  | neg x _ hx =>
    obtain ⟨m, hm, h⟩ := hx
    exact ⟨m, hm, neg_mem h⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hx', hy'⟩ := two x y hx hy
    exact ⟨m, hm, mul_mem hx' hy'⟩

theorem wf_eq_padicIntAdjoin_of_isPrimitiveRoot (k : Type) [Field k] (om : TeichmullerMapData k p) (Q : ℕ) (hq : 2 ≤ Q)
    {θ : AlgebraicClosure k} (hθ : IsPrimitiveRoot θ (Q - 1)) :
    TeichmullerWittSubring k om Q = PadicIntAdjoin (om.om θ) := by
  apply le_antisymm
  · unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Subring.subset_closure (Or.inl hx)
    · by_cases y0 : y = 0
      · subst y0; rw [om.zero]; exact zero_mem _
      have hy' : y ^ Q = y := hy
      have h1 : y ^ (Q - 1) = 1 := by
        apply mul_right_cancel₀ y0
        rw [← pow_succ, show Q - 1 + 1 = Q by omega, hy', one_mul]
      have : NeZero (Q - 1) := ⟨by omega⟩
      obtain ⟨i, -, hi⟩ := hθ.eq_pow_of_pow_eq_one h1
      rw [← hi, teichmullerMap_map_pow₂]
      exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))) _
  · show Subring.closure _ ≤ _
    unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact Subring.subset_closure (Or.inl hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine Subring.subset_closure (Or.inr ⟨θ, ?_, rfl⟩)
      show θ ^ Q = θ
      rw [show Q = Q - 1 + 1 by omega, pow_succ, hθ.pow_eq_one, one_mul]

theorem exists_isPrimitiveRoot_prime_pow_sub_one (k : Type) [Field k] [CharP k p] (N : ℕ) (hN : 1 ≤ N) :
    ∃ θ : AlgebraicClosure k, IsPrimitiveRoot θ (p ^ N - 1) := by
  have hp1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have : NeZero ((p ^ N - 1 : ℕ) : k) := ⟨by
    rw [Nat.cast_sub hp1, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), Nat.cast_one,
      zero_sub]
    exact neg_ne_zero.mpr one_ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem two_le_prime_pow_of_one_le (N : ℕ) (hN : 1 ≤ N) : 2 ≤ p ^ N :=
  le_trans (Fact.out : p.Prime).two_le (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hN)

theorem wf_prime_pow_isUnit_or_prime_dvd (k : Type) [Field k] [CharP k p] (om : TeichmullerMapData k p) (N : ℕ) (hN : 1 ≤ N) :
    ¬ IsUnit (p : TeichmullerWittSubring k om (p ^ N)) ∧
      ∀ x : TeichmullerWittSubring k om (p ^ N), IsUnit x ∨ (p : TeichmullerWittSubring k om (p ^ N)) ∣ x := by
  obtain ⟨θ, hθ⟩ := exists_isPrimitiveRoot_prime_pow_sub_one (p := p) k N hN
  have hq := two_le_prime_pow_of_one_le (p := p) N hN
  have hζ : (om.om θ) ^ (p ^ N - 1) = 1 := (isPrimitiveRoot_teichmullerMap om hθ).pow_eq_one
  have key : ∀ Wt : Subring (PadicAlgCl p), Wt = PadicIntAdjoin (om.om θ) →
      ¬ IsUnit (p : Wt) ∧ ∀ x : Wt, IsUnit x ∨ (p : Wt) ∣ x := by
    rintro Wt rfl
    exact ⟨not_isUnit_prime_padicIntAdjoin _ _ (by omega) hζ, padicIntAdjoin_isUnit_or_prime_dvd _ N hN hζ⟩
  exact key _ (wf_eq_padicIntAdjoin_of_isPrimitiveRoot k om _ hq hθ)

end TruncatedWittLocalRing
end G
end PadicSections
