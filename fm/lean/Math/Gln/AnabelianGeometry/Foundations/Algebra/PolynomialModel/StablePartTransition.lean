import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.StablePartBijective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_mul_eq_twoAdicTraceWeights_mul (X : Model W p Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W p κ) (X.A κ)) :
    u.foldl (fun B d => X.T d κ * B) B = X.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    simp only [List.foldl_cons, Model.ModelWordOperator]
    rw [ih, ih (X.T d κ * 1), mul_one, mul_assoc]

theorem twoAdicTraceWeights_cons (X : Model W p Sg) (κ : ℕ) (d : Sg) (u : List Sg) :
    X.ModelWordOperator κ (d :: u) = X.ModelWordOperator κ u * X.T d κ := by
  rw [Model.ModelWordOperator, List.foldl_cons, foldl_mul_eq_twoAdicTraceWeights_mul, mul_one]

theorem psi_wordOperator_comm (X : Model W p Sg)
    (h5 : ∀ d κ (x : X.A (κ + 1)), X.ps κ (X.T d (κ + 1) x) = X.T d κ (X.ps κ x))
    (κ : ℕ) (u : List Sg) (x : X.A (κ + 1)) : X.ps κ (X.ModelWordOperator (κ + 1) u x) = X.ModelWordOperator κ u (X.ps κ x) := by
  induction u generalizing x with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih => rw [twoAdicTraceWeights_cons, twoAdicTraceWeights_cons, Module.End.mul_apply, Module.End.mul_apply, ih, h5]

theorem psi_wordOperator_pow_comm (X : Model W p Sg)
    (h5 : ∀ d κ (x : X.A (κ + 1)), X.ps κ (X.T d (κ + 1) x) = X.T d κ (X.ps κ x))
    (κ : ℕ) (u : List Sg) (m : ℕ) (x : X.A (κ + 1)) :
    X.ps κ ((X.ModelWordOperator (κ + 1) u ^ m) x) = (X.ModelWordOperator κ u ^ m) (X.ps κ x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ (X.ModelWordOperator (κ + 1) u) m, pow_succ (X.ModelWordOperator κ u) m, Module.End.mul_apply, Module.End.mul_apply, ih, psi_wordOperator_comm X h5]

theorem Tw_mem_L_of_T_mem_L (X : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ X.L κ, X.T d κ x ∈ X.L κ) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ X.L κ, X.ModelWordOperator κ u x ∈ X.L κ := by
  induction u with
  | nil => intro x hx; simpa [Model.ModelWordOperator] using hx
  | cons d u ih => intro x hx; rw [twoAdicTraceWeights_cons, Module.End.mul_apply]; exact ih _ (hT d κ x hx)


theorem transition_on_stable_part (X : Model W p Sg)
    (hfin : ∀ κ, Finite (X.L κ))
    (hT : ∀ d κ, ∀ x ∈ X.L κ, X.T d κ x ∈ X.L κ)
    (hC : ∀ κ, ∃ C : Submodule (PowerQuotientRing W p κ) (X.A κ), IsCompl (X.L κ) C)
    (hmap : ∀ κ, ∀ x ∈ X.L (κ + 1), X.ps κ x ∈ X.L κ)
    (hsurj : ∀ κ, ∀ y ∈ X.L κ, ∃ x ∈ X.L (κ + 1), X.ps κ x = y)
    (h4 : ∀ κ (c : PowerQuotientRing W p (κ + 1)) (x : X.A (κ + 1)), X.ps κ (c • x) = red W p κ c • X.ps κ x)
    (h5 : ∀ d κ (x : X.A (κ + 1)), X.ps κ (X.T d (κ + 1) x) = X.T d κ (X.ps κ x))
    (hkey : ∀ d κ, ∀ x ∈ X.L (κ + 1), X.ps κ x = 0 → ∃ w : X.A (κ + 1),
      X.T d (κ + 1) x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • w) :
    ∀ κ (u : List Sg), u ≠ [] →
    Set.MapsTo (X.ps κ) (StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) : Set (X.A (κ + 1)))
      (StabOn (X.ModelWordOperator κ u) (X.L κ) : Set (X.A κ)) ∧
    Set.SurjOn (X.ps κ) (StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) : Set (X.A (κ + 1)))
      (StabOn (X.ModelWordOperator κ u) (X.L κ) : Set (X.A κ)) ∧
    ∀ x ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)), X.ps κ x = 0 ↔
      ∃ y ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)),
        x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • y := by
  intro κ u hu
  have := hfin κ
  have := hfin (κ + 1)
  have hT1 := Tw_mem_L_of_T_mem_L X hT (κ + 1) u
  have hT0 := Tw_mem_L_of_T_mem_L X hT κ u
  obtain ⟨a, ha⟩ := exists_stabOn_eq_map_pow (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) hT1
  obtain ⟨b, hb⟩ := exists_stabOn_eq_map_pow (X.ModelWordOperator κ u) (X.L κ) hT0
  have hS1 := ha (max a b) (le_max_left _ _)
  have hS0 := hb (max a b) (le_max_right _ _)
  set N := max a b
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, hS1] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [SetLike.mem_coe, hS0]
    exact ⟨X.ps κ y, hmap κ y hy, (psi_wordOperator_pow_comm X h5 κ u N y).symm⟩
  · intro y hy
    rw [SetLike.mem_coe, hS0] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hsurj κ z hz
    refine ⟨(X.ModelWordOperator (κ + 1) u ^ N) x', ?_, psi_wordOperator_pow_comm X h5 κ u N x'⟩
    rw [SetLike.mem_coe, hS1]; exact ⟨x', hx', rfl⟩
  · intro x hx
    set π : PowerQuotientRing W p (κ + 1) := Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ)
    constructor
    · intro h0
      obtain ⟨d, u', rfl⟩ : ∃ d u', u = d :: u' := by
        cases u with
        | nil => exact absurd rfl hu
        | cons d u' => exact ⟨d, u', rfl⟩
      have hxL := stabOn_le₂ _ _ hx
      obtain ⟨w, hw⟩ := hkey d κ x hxL h0
      have hTx : X.ModelWordOperator (κ + 1) (d :: u') x = π • X.ModelWordOperator (κ + 1) u' w := by
        rw [twoAdicTraceWeights_cons, Module.End.mul_apply, hw, map_smul]
      have hTxL := hT1 x hxL
      obtain ⟨C, hCc⟩ := hC (κ + 1)
      have hv : X.ModelWordOperator (κ + 1) u' w ∈ X.L (κ + 1) ⊔ C := by rw [hCc.sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
      have hzL : π • z ∈ X.L (κ + 1) := by
        have : π • z = X.ModelWordOperator (κ + 1) (d :: u') x - π • y := by rw [hTx, ← hyz, smul_add]; abel
        rw [this]; exact Submodule.sub_mem _ hTxL (Submodule.smul_mem _ _ hy)
      have hz0 : π • z = 0 := Submodule.disjoint_def.mp hCc.disjoint _ hzL (Submodule.smul_mem _ _ hz)
      have hTx2 : X.ModelWordOperator (κ + 1) (d :: u') x = π • y := by rw [hTx, ← hyz, smul_add, hz0, add_zero]
      set T1 := X.ModelWordOperator (κ + 1) (d :: u')
      have hbij := (bijOn_stabOn T1 (X.L (κ + 1)) hT1).iterate (N + 1)
      have hmem : (T1 ^ N) y ∈ StabOn T1 (X.L (κ + 1)) := by rw [hS1]; exact ⟨y, hy, rfl⟩
      obtain ⟨y0, hy0S, hy0⟩ := hbij.surjOn hmem
      refine ⟨y0, hy0S, ?_⟩
      apply hbij.injOn hx (Submodule.smul_mem _ π hy0S)
      rw [← Module.End.coe_pow] at hy0
      rw [← Module.End.coe_pow, map_smul, hy0, pow_succ T1 N, Module.End.mul_apply, hTx2, map_smul]
    · rintro ⟨y, hy, rfl⟩
      rw [h4]
      have : red W p κ π = 0 := by
        simp only [π, red, Ideal.Quotient.factor_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [this, zero_smul]

end Hzk
end G
end PadicSections
