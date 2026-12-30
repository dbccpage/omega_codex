import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section

open Finset

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (x : Module.End ℤ_[p] (Fin n → ℤ_[p]))

theorem apply_eq_self_of_mem_ker_sub_one {y : Fin n → ℤ_[p]} (hy : y ∈ LinearMap.ker (x - 1)) : x y = y := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy
  exact hy

theorem pow_apply_eq_self_of_mem_ker_sub_one {y : Fin n → ℤ_[p]} (hy : y ∈ LinearMap.ker (x - 1)) (i : ℕ) :
    (x ^ i) y = y := by
  induction i with
  | zero => rw [pow_zero, Module.End.one_apply]
  | succ i ih => rw [pow_succ, Module.End.mul_apply, apply_eq_self_of_mem_ker_sub_one x hy, ih]

theorem geom_sum_apply_of_mem_ker_sub_one {y : Fin n → ℤ_[p]} (hy : y ∈ LinearMap.ker (x - 1)) :
    (∑ i ∈ range p, x ^ i) y = (p : ℤ_[p]) • y := by
  rw [LinearMap.sum_apply]
  simp only [pow_apply_eq_self_of_mem_ker_sub_one x hy, sum_const, card_range]
  rw [Nat.cast_smul_eq_nsmul]

theorem sum_pow_apply_mem_ker_sub_one (hx : x ^ p = 1) (a : Fin n → ℤ_[p]) :
    (∑ i ∈ range p, x ^ i) a ∈ LinearMap.ker (x - 1) := by
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, mul_geom_sum, hx, sub_self,
    LinearMap.zero_apply]

theorem bilinForm_pow_invariant (ω : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p]))
    (hω : ∀ a b, ω (x a) (x b) = ω a b) (i : ℕ) (a b : Fin n → ℤ_[p]) :
    ω ((x ^ i) a) ((x ^ i) b) = ω a b := by
  induction i with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ i ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hω, ih]

theorem bilinForm_geom_sum_self_adjoint (hx : x ^ p = 1) (ω : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p]))
    (hω : ∀ a b, ω (x a) (x b) = ω a b) (a b : Fin n → ℤ_[p]) :
    ω ((∑ i ∈ range p, x ^ i) a) b = ω a ((∑ i ∈ range p, x ^ i) b) := by
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  have key : ∀ i ∈ range p, ω ((x ^ i) a) b = ω a ((x ^ (p - i)) b) := by
    intro i hi
    rw [mem_range] at hi
    have h1 : (x ^ i) ((x ^ (p - i)) b) = b := by
      rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hi.le, hx,
        Module.End.one_apply]
    calc ω ((x ^ i) a) b = ω ((x ^ i) a) ((x ^ i) ((x ^ (p - i)) b)) := by rw [h1]
      _ = ω a ((x ^ (p - i)) b) := bilinForm_pow_invariant x ω hω i _ _
  have h1 := sum_range_succ' (fun j => ω a ((x ^ j) b)) p
  have h2 := sum_range_succ (fun j => ω a ((x ^ j) b)) p
  simp only [pow_zero, hx] at h1 h2
  calc ∑ i ∈ range p, ω ((x ^ i) a) b = ∑ i ∈ range p, ω a ((x ^ (p - i)) b) :=
        sum_congr rfl key
    _ = ∑ j ∈ range p, ω a ((x ^ (p - (p - 1 - j))) b) :=
        (sum_range_reflect (fun i => ω a ((x ^ (p - i)) b)) p).symm
    _ = ∑ j ∈ range p, ω a ((x ^ (j + 1)) b) := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [mem_range] at hj
        rw [show p - (p - 1 - j) = j + 1 by omega]
    _ = ∑ j ∈ range p, ω a ((x ^ j) b) := add_right_cancel (h1.symm.trans h2)

theorem geom_sum_apply_eq_prime_smul_of_isUnit (hx : x ^ p = 1) (ω : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p]))
    (hω : ∀ a b, ω (x a) (x b) = ω a b) (δ : ℤ_[p])
    (ω' : LinearMap.BilinForm ℤ_[p] (LinearMap.ker (x - 1))) (hω' : Function.Bijective ω')
    (hres : ∀ a b : LinearMap.ker (x - 1),
      ω (a : Fin n → ℤ_[p]) (b : Fin n → ℤ_[p]) = δ * ω' a b)
    (hδ : IsUnit δ) (a : Fin n → ℤ_[p]) :
    ∃ b, (∑ i ∈ range p, x ^ i) a = (p : ℤ_[p]) • b := by
  set y : LinearMap.ker (x - 1) := ⟨(∑ i ∈ range p, x ^ i) a, sum_pow_apply_mem_ker_sub_one x hx a⟩ with hy
  obtain ⟨c, hc⟩ := hω'.2 (((hδ.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (ω a).comp (LinearMap.ker (x - 1)).subtype)
  refine ⟨c, ?_⟩
  have hyc : y = (p : ℤ_[p]) • c := by
    apply hω'.1
    refine LinearMap.ext fun b => ?_
    rw [map_smul, LinearMap.smul_apply, hc]
    have h1 : ω ((∑ i ∈ range p, x ^ i) a) b = δ * ω' y b := hres y b
    rw [bilinForm_geom_sum_self_adjoint x hx ω hω, geom_sum_apply_of_mem_ker_sub_one x b.2, map_smul, smul_eq_mul] at h1
    have e : ω' y b = ((hδ.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (δ * ω' y b) := by
      rw [← mul_assoc, hδ.val_inv_mul, one_mul]
    rw [e, ← h1]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]
    ring
  have := congrArg Subtype.val hyc
  simpa [hy] using this

theorem exists_extend_of_ker_sub_one (φ : LinearMap.ker (x - 1) →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ ψ : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ b : LinearMap.ker (x - 1), ψ b = φ b := by
  have : Module.IsTorsionFree ℤ_[p] ((Fin n → ℤ_[p]) ⧸ LinearMap.ker (x - 1)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero (fun r m h => ?_)
    induction m using Submodule.Quotient.induction_on with
    | H l =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker,
        map_smul, smul_eq_zero] at h
      rcases h with h | h
      · exact Or.inl h
      · right
        rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
        exact h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.ker (x - 1)).mkQ
    LinearMap.id (LinearMap.ker (x - 1)).mkQ_surjective
  have hmem : ∀ l, l - s ((LinearMap.ker (x - 1)).mkQ l) ∈ LinearMap.ker (x - 1) := by
    intro l
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have := LinearMap.congr_fun hs ((LinearMap.ker (x - 1)).mkQ l)
    rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at this
    rw [this, Submodule.mkQ_apply, sub_self]
  let r : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] LinearMap.ker (x - 1) :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ (LinearMap.ker (x - 1)).mkQ) hmem
  refine ⟨φ ∘ₗ r, fun b => ?_⟩
  have hrb : r b = b := by
    apply Subtype.ext
    have h0 : (LinearMap.ker (x - 1)).mkQ (b : Fin n → ℤ_[p]) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact b.2
    simp [r, h0]
  rw [LinearMap.comp_apply, hrb]

theorem div_case (hx : x ^ p = 1) (ω : LinearMap.BilinForm ℤ_[p] (Fin n → ℤ_[p]))
    (hωb : Function.Bijective ω) (hω : ∀ a b, ω (x a) (x b) = ω a b) (δ : ℤ_[p])
    (ω' : LinearMap.BilinForm ℤ_[p] (LinearMap.ker (x - 1)))
    (hres : ∀ a b : LinearMap.ker (x - 1),
      ω (a : Fin n → ℤ_[p]) (b : Fin n → ℤ_[p]) = δ * ω' a b)
    (hδ : (p : ℤ_[p]) ∣ δ) (y : Fin n → ℤ_[p]) (hy : y ∈ LinearMap.ker (x - 1)) :
    ∃ y', (∑ i ∈ range p, x ^ i) y' = y := by
  obtain ⟨e, he⟩ := hδ
  obtain ⟨ψ, hψ⟩ := exists_extend_of_ker_sub_one x (e • ω' ⟨y, hy⟩)
  obtain ⟨y', hy'⟩ := hωb.2 ψ
  refine ⟨y', hωb.1 (LinearMap.ext fun l => ?_)⟩
  have hNl := sum_pow_apply_mem_ker_sub_one x hx l
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : ω y ((∑ i ∈ range p, x ^ i) l) = (p : ℤ_[p]) * ω y l := by
    rw [← bilinForm_geom_sum_self_adjoint x hx ω hω, geom_sum_apply_of_mem_ker_sub_one x hy, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 := hres ⟨y, hy⟩ ⟨_, hNl⟩
  have h3 := hψ ⟨_, hNl⟩
  simp only [LinearMap.smul_apply, smul_eq_mul] at h2 h3
  rw [bilinForm_geom_sum_self_adjoint x hx ω hω, hy', h3]
  apply mul_left_cancel₀ hp0
  rw [← h1, h2, he]
  ring

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
