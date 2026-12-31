import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Components
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime]

theorem quad_roots (K : ArtinSoluble.L.PField p) (hK : K = IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1})
    {s₁ : Γ p} (hs : s₁ ∉ K.fixingSubgroup) : Quad K s₁ := by
  subst hK
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  obtain ⟨n, hn⟩ : ∃ n, p ^ 2 = n + 1 := ⟨p ^ 2 - 1, by omega⟩
  have h2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
  have : NeZero n := ⟨by omega⟩
  have en : p ^ 2 - 1 = n := by omega
  obtain ⟨ξ, hξ, horb, -⟩ := ArtinSoluble.P.exists_root_orbit p (n := n)
    ((Nat.coprime_pow_right_iff (by omega : 0 < 2) _ _).1 (by simp [hn]))
  simp only [en] at hs ⊢
  set S := {x : PadicAlgCl p | x ^ n = 1}
  have hper : ∀ x ∈ S, ∀ k : ℕ, x ^ p ^ (2 * k) = x := fun x hx k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hn, pow_succ, hx, one_mul]
  have act : ∀ s : Γ p, (∀ x ∈ S, s x = x) ∨ ∀ x ∈ S, s x = x ^ p := by
    intro s
    obtain ⟨k, hk⟩ := horb s
    have hx : ∀ x ∈ S, s x = x ^ p ^ k := fun x hx => by
      obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hx
      rw [map_pow, hk, pow_right_comm]
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact .inl fun x h => (hx x h).trans (hper x h l)
    · exact .inr fun x h => by rw [hx x h, pow_succ, pow_mul, hper x h l]
  have ext : ∀ s t : Γ p, (∀ x ∈ S, s x = t x) → ∀ z ∈ IntermediateField.adjoin ℚ_[p] S, s z = t z := fun s t h z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap x => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | inv x _ a => rw [map_inv₀, map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
  have fix : ∀ s : Γ p, (∀ x ∈ S, s x = x) → s ∈ (IntermediateField.adjoin ℚ_[p] S).fixingSubgroup := fun s h =>
    (mem_fix _).2 fun z hz => ext s 1 h z hz
  have frob : ∀ s : Γ p, s ∉ (IntermediateField.adjoin ℚ_[p] S).fixingSubgroup → ∀ x ∈ S, s x = x ^ p := fun s h =>
    (act s).resolve_left fun k => h (fix s k)
  refine ⟨?_, ?_, fun s h => ext s s₁ fun x hx => (frob s h x hx).trans (frob s₁ hs x hx).symm, ?_⟩
  · have hfin : S.Finite := (Polynomial.nthRootsFinset n (1 : PadicAlgCl p)).finite_toSet.subset fun x hx =>
      (Polynomial.mem_nthRootsFinset (NeZero.pos n) (1 : PadicAlgCl p)).2 hx
    have : Finite S := hfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  · by_contra h
    push Not at h
    exact hs ((mem_fix _).2 h)
  · intro s z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      refine IntermediateField.subset_adjoin _ _ ?_
      show s x ^ n = 1
      rw [← map_pow, show x ^ n = 1 from hx, map_one]
    | algebraMap x => rw [AlgEquiv.commutes]; exact IntermediateField.algebraMap_mem _ x
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | inv x _ a => rw [map_inv₀]; exact inv_mem a
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

end ArtinAllFieldsProofs.LatticeModification
