import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.AlternatingRigidity
namespace ArtinSoluble.KernelRigid
open AltRigid
variable {ι Δ k R : Type*} [Group Δ] [Fintype Δ] [Field k] [CommRing R] [Algebra k R]

def block (η : Δ → R) (G : ι × Δ → ι × Δ → k) (q r : ι) : R := ∑ h, G (q, 1) (r, h) • η h

def shift (σ : Δ) (δ : Bool → ℤˣ) : Δ := if δ true = δ false then 1 else σ

structure IsKernel (ok : Finset ι → Prop) (G : ι × Δ → ι × Δ → k) : Prop where
  inv : ∀ Q, ok Q → ∀ q ∈ Q, ∀ r ∈ Q, ∀ a g h, G (q, a * g) (r, a * h) = G (q, g) (r, h)
  skew : ∀ Q, ok Q → ∀ q ∈ Q, ∀ r ∈ Q, ∀ g h, G (r, h⁻¹) (q, g⁻¹) = -G (q, g) (r, h)

lemma IsKernel.block_alt {ok : Finset ι → Prop} {G : ι × Δ → ι × Δ → k} (hG : IsKernel ok G) (η : Δ → R) :
    ∀ Q, ok Q → ∀ q ∈ Q, ∀ r ∈ Q, block η G r q = -block η G q r := by
  intro Q hQ q hq r hr
  simp only [block, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← hG.skew Q hQ q hq r hr, ← hG.inv Q hQ r hr q hq h⁻¹ 1 h]; simp

lemma map_block {R' : Type*} [CommRing R'] [Algebra k R'] (π : R →ₐ[k] R') (η : Δ → R) (G : ι × Δ → ι × Δ → k) (q r : ι) :
    π (block η G q r) = block (fun h => π (η h)) G q r := by simp [block]

theorem eq_of_blocks (σ : Δ) (hσ : σ * σ = 1) (η : Bool → Δ →* R)
    (hη : ∀ b, η b σ = if b then -1 else 1) (inj : ∀ a : Δ → k, (∀ b, ∑ h, a h • η b h = 0) → a = 0)
    (pw : Δ ≃ Δ) (A B : Δ → k) (δ δ' : Bool → ℤˣ)
    (H : ∀ b, ∑ h, A h • η b h = (δ b : ℤ) * (δ' b : ℤ) * ∑ h, B h • η b (pw h)) (h : Δ) :
    B h = (δ false : ℤ) * (δ' false : ℤ) * A (pw h * (shift σ δ * shift σ δ')) := by
  have hs : ∀ b (δ : Bool → ℤˣ), η b (shift σ δ)⁻¹ = (δ false : ℤ) * (δ b : ℤ) := by
    intro b δ
    have : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
    rcases Int.units_eq_one_or (δ true) with h1 | h1 <;> rcases Int.units_eq_one_or (δ false) with h2 | h2 <;>
      cases b <;> simp [shift, h1, h2, hη, this]
  have := congrFun (inj (fun h => B (pw.symm h) - (δ false : ℤ) * (δ' false : ℤ) * A (h * (shift σ δ * shift σ δ'))) fun b => by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    conv_lhs => rw [← pw.sum_comp]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (shift σ δ * shift σ δ')⁻¹)]
    simp only [Equiv.symm_apply_apply, Equiv.coe_mulRight, inv_mul_cancel_right]
    simp only [mul_smul, ← Finset.smul_sum, map_mul, ← smul_mul_assoc (A _), ← Finset.sum_mul, H, mul_inv_rev, hs]
    rcases Int.units_eq_one_or (δ b) with h1 | h1 <;> rcases Int.units_eq_one_or (δ false) with h2 | h2 <;>
    rcases Int.units_eq_one_or (δ' b) with h3 | h3 <;> rcases Int.units_eq_one_or (δ' false) with h4 | h4 <;>
    simp [h1, h2, h3, h4]) (pw h)
  simpa [sub_eq_zero] using this

theorem isNilpotent_sub_aug {Υ : Type*} [CommGroup Υ] {p : ℕ} [Fact p.Prime] [CharP k p] (hΥ : IsPGroup p Υ)
    (x : MonoidAlgebra k Υ) : IsNilpotent (x - algebraMap k _ (MonoidAlgebra.lift k k Υ 1 x)) := by
  have : CharP (MonoidAlgebra k Υ) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨n, hn⟩ := hΥ g
    refine ⟨p ^ n, ?_⟩
    rw [sub_pow_char_pow, ← map_pow, hn, MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, map_one, one_pow, sub_self]
  | add x y hx hy =>
    convert (Commute.all _ _).isNilpotent_add hx hy using 1
    simp only [map_add]; ring
  | smul r x hx =>
    convert hx.smul r using 1
    rw [map_smul, smul_sub, smul_eq_mul, map_mul, ← Algebra.smul_def]

theorem isUnit_of_aug {Υ : Type*} [CommGroup Υ] {p : ℕ} [Fact p.Prime] [CharP k p] (hΥ : IsPGroup p Υ)
    (x : MonoidAlgebra k Υ) (hx : MonoidAlgebra.lift k k Υ 1 x ≠ 0) : IsUnit x := by
  have := (isNilpotent_sub_aug hΥ x).isUnit_add_right_of_commute (hx.isUnit.map (algebraMap k _)) (Commute.all _ _)
  rwa [sub_add_cancel] at this

end ArtinSoluble.KernelRigid
