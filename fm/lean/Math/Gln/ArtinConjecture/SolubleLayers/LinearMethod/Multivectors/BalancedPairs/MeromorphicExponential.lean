import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateBall
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Chars Chars.Tate
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]

theorem eq_one_of_mero {X : Set (Chars G ℂ_[p])} (hX : GermDense X) {φ : Chars G ℂ_[p] → ℂ_[p]} (ne : ∀ χ, φ χ ≠ 0)
    (mul : ∀ χ ∈ X, ∀ ψ ∈ X, χ * ψ ∈ X ∧ φ (χ * ψ) = φ χ * φ ψ) (fin : ∀ χ ∈ X, ∀ ξ, IsOfFinOrder ξ → χ * ξ ∈ X ∧ φ (χ * ξ) = φ χ)
    (mero : ∀ r < 1, ∀ χ₀ ∈ X, χ₀ ∈ ball ℂ_[p] .univ r → ∃ f g : Chars G ℂ_[p] → ℂ_[p], Approx (ball ℂ_[p] .univ r) f ∧
      Approx (ball ℂ_[p] .univ r) g ∧ g χ₀ ≠ 0 ∧ ∀ χ ∈ X, χ ∈ ball ℂ_[p] .univ r → f χ = g χ * φ χ) : ∀ χ ∈ X, φ χ = 1 := by
  obtain ⟨F, hol, e⟩ := glue (p := p) (f := φ) hX fun r hr => by
    have one : (1 : Chars G ℂ_[p]) ∈ ball ℂ_[p] .univ r := one_mem_ball hr.pos.le
    have af : Affinoid (ball ℂ_[p] (.univ : Set G) r) := affinoid_ball (p := p) hr.lt
    obtain ⟨χ₀, x0, b0⟩ : ∃ χ ∈ X, χ ∈ ball ℂ_[p] .univ r := by
      by_contra! h
      exact one_ne_zero ((Approx.const (1 : ℂ_[p])).eq_zero (p := p) hr.pos hX one (fun η a b => (h η a b).elim) 1 one)
    obtain ⟨f, g, hf, hg, g0, e⟩ := mero r hr.lt χ₀ x0 b0
    let I : Ideal (tateAlg (ball ℂ_[p] (.univ : Set G) r)) :=
      { carrier := {a | ∃ b, ∀ χ, χ.1 ∈ X → pt χ b = pt χ a * φ χ}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨b, h⟩ ⟨c, k⟩ => ⟨b + c, fun χ m => by rw [map_add, map_add, h χ m, k χ m, add_mul]⟩
        smul_mem' := fun c _ ⟨b, h⟩ => ⟨c * b, fun χ m => by rw [smul_eq_mul, map_mul, map_mul, h χ m, mul_assoc]⟩ }
    obtain ⟨n, b, h⟩ := (good (p := p) G ℂ_[p] r).mem_radical (I := I) (f := 1) fun z k => g0.elim <|
      hg.eq_zero (p := p) hr.pos hX z.2 (fun η x m => by
        have t {f : Chars G ℂ_[p] → ℂ_[p]} (h : Approx (ball ℂ_[p] .univ r) f) : Approx (ball ℂ_[p] .univ r) fun χ => f (η * χ) :=
          h.affine af η (.id G) fun _ => mul_mem_ball hr.lt m
        rw [mul_comm]
        refine (mul_eq_zero_iff_right (ne η)).1 (k (res ((t hg).mul af (.const (φ η)))) ⟨res (t hf), fun χ y => ?_⟩)
        rw [pt_res, pt_res, e _ (mul η x _ y).1 (mul_mem_ball hr.lt m χ.2), (mul η x _ y).2, mul_assoc]) _ b0
    obtain ⟨q, hq, rfl⟩ := exists_res af b
    exact ⟨q, hq, fun χ m x => by simpa using h ⟨χ, m⟩ x⟩
  let d : G →ₜ* G := .id G * .id G
  have hd (χ : Chars G ℂ_[p]) : χ.comp d = χ * χ := DFunLike.ext _ _ fun g => map_mul χ g g
  have two := ((hol.comp d).sub (hol.mul hol)).eq_zero (p := p) hX 1 fun χ m => by
    rw [one_mul, hd, e _ (mul χ m χ m).1, (mul χ m χ m).2, e χ m, sub_self]
  simp only [hd, sub_eq_zero] at two
  have bdd (χ) : ‖F χ‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨r, -, r1, m⟩ := exists_ball (p := p) χ
    obtain ⟨B, h⟩ := hol.bdd (affinoid_ball (p := p) r1)
    obtain ⟨n, k⟩ := pow_unbounded_of_one_lt B l
    have (n : ℕ) : F (χ ^ 2 ^ n) = F χ ^ 2 ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, pow_mul, sq, sq, two, ih]
    refine (h _ (pow_mem_ball r1 m (2 ^ n))).not_gt (k.trans_le ?_)
    rw [this, norm_pow]; exact pow_le_pow_right₀ l.le Nat.lt_two_pow_self.le
  intro χ m
  have := BDense.finOrder (p := p) _ ((hol.translate χ).sub (.const (F χ))) ⟨_, fun _ => norm_sub_le_of_le (bdd _) (bdd _)⟩
    (fun ξ f => by rw [e _ (fin χ m ξ f).1, (fin χ m ξ f).2, e χ m, sub_self]) χ
  rwa [two, e χ m, sub_eq_zero, mul_eq_left₀ (ne χ)] at this

end ArtinSoluble.L.Multivectors.BalancedPairs
