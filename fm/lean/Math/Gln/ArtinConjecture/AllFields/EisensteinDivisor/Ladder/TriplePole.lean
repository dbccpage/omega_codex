import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TriplePole.Main
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev DualNumber
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {x : Pt O (S.Tor (n + 1)) R} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}

theorem triple_pole (hθ : Reduces θ) (le : S.DeepLE T) (hx : S.Over 𝔰 x) (hγ : Axis T γ) (hΞ : Reduces Ξ) [IsLocalRing R] [IsNoetherianRing R]
    [IsArtinianRing R] (p2 : p ≠ 2) {d} (hd : ∀ a ∈ maximalIdeal R, a * d = 0) (h : AgreeMod T θ Ξ x d)
    {γ' : F.G → ℤ_[p]} (hγ' : γ' ∈ T.homs ℤ_[p])
    (quiet : ∀ j, ¬ p ∣ j → ∀ f, IsTestFn T f → (∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) → mass T γ j f θ x = mass T γ j f Ξ x)
    [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R') (hy : y.fst = x.map g)
    (ht : tors O _ ≤ RingHom.ker y.snd) (i : Fin (n + 1)) (others : ∀ k ≠ i, IsUnit ((y.pull (mulTw le.le k)).zp T.zeta))
    (h1 : IsUnit ((y.pull (mulTw le.le i)).zp (T.zetaMul fun g => γ g)))
    (h2 : IsUnit ((y.pull (mulTw le.le i)).zp (T.zetaMul γ'))) : Associated (θ.val T y) (Ξ.val T y) := by
  obtain ⟨a, ea⟩ := TriplePole.dvd_val hθ le hx hγ hΞ p2 hd h hγ' quiet g y hy ht i others h1 h2
  obtain ⟨b, eb⟩ := TriplePole.dvd_val hΞ le hx hγ hθ p2 hd (fun g y a b c d => (h g y a b c d).symm) hγ' (fun j a f b c => (quiet j a f b c).symm) g y hy ht i others h1 h2
  obtain u | u := isUnit_or_isUnit_one_sub_self (b * a)
  · exact ⟨(isUnit_of_mul_isUnit_left u).unit, eb.symm⟩
  · rw [eb, show θ.val T y = 0 from u.mul_left_eq_zero.1 (by linear_combination ea + a * eb), zero_mul]

end ArtinAllFields.EisensteinLadder
