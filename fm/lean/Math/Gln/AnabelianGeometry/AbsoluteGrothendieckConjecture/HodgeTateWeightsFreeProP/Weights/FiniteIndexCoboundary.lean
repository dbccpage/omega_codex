import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Alg

variable {G : Type*} [Group G] (N : Subgroup G)

theorem eq_of_quotient_mk_eq_of_mul_invariant {M : Type*} (h : G → M) (hinv : ∀ g, ∀ n ∈ N, h (g * n) = h g)
    {a b : G} (hab : (a : G ⧸ N) = b) : h a = h b := by
  have hm : a⁻¹ * b ∈ N := QuotientGroup.eq.mp hab
  have hb : b = a * (a⁻¹ * b) := by group
  rw [hb, hinv a _ hm]

theorem sum_mul_out [Fintype (G ⧸ N)] {M : Type*} [AddCommMonoid M] (h : G → M)
    (hinv : ∀ g, ∀ n ∈ N, h (g * n) = h g) (a : G) :
    ∑ q : G ⧸ N, h (a * q.out) = ∑ q : G ⧸ N, h q.out := by
  have h1 : ∀ q : G ⧸ N, h (a * q.out) = h (a • q).out := by
    intro q
    apply eq_of_quotient_mk_eq_of_mul_invariant N h hinv
    rw [QuotientGroup.out_eq']
    calc ((a * q.out : G) : G ⧸ N) = a • ((q.out : G) : G ⧸ N) := rfl
      _ = a • q := by rw [QuotientGroup.out_eq']
  rw [Finset.sum_congr rfl (fun q _ => h1 q)]
  exact Fintype.sum_equiv (MulAction.toPerm a) _ _ (fun q => rfl)

theorem crossedHom_coboundary_of_vanish_finiteIndex [Fintype (G ⧸ N)] (ψ : G →* ℂ_[p]ˣ) (φ : G → ℂ_[p])
    (hφ : ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w) (h0 : ∀ n ∈ N, φ n = 0) :
    ∃ c : ℂ_[p], ∀ v, φ v = c * ((ψ v : ℂ_[p]) - 1) := by
  have hinv : ∀ g, ∀ n ∈ N, φ (g * n) = φ g := by
    intro g n hn
    rw [hφ, h0 n hn, mul_zero, add_zero]
  have hcard : ((Fintype.card (G ⧸ N) : ℕ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨-(∑ q : G ⧸ N, φ q.out) / (Fintype.card (G ⧸ N) : ℂ_[p]), fun v => ?_⟩
  have hs := sum_mul_out N φ hinv v
  simp only [hφ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
    nsmul_eq_mul] at hs
  field_simp
  linear_combination hs

end Alg

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
