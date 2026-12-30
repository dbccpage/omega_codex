import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : Type} [CommRing k]

structure IsJet (v : S.primes) (m : (F.G → ZMod p) → k) : Prop where
  zero : m 1 = 0
  one : ∀ η ∈ S.homs (ZMod p), m η = 0
  two : m (F.σ * F.σ) = 0
  indep : ∃ (a : S.U₀) (τ : Fin 3 → S.U₀), (∀ i, S.proj v (τ i) = 1) ∧
    (Matrix.of fun i l => m (S.kummerClass (τ i) * ![F.σ, S.kummerClass a, F.σ * F.σ] l)).det ≠ 0
  hilbert : ∀ (h : ℕ) (η : Fin h → S.U₀) (u : Fin h → S.U) (g : Fin h → Dec v.1), (∀ i, S.part {v} (u i) = S.loc v.1.place (g i)) →
    (∀ a ∈ S.U₀, ∀ x ∈ Dec v.1, S.kummerClass a x = ∑ i, S.kummerClass a (g i) * S.kummerClass (η i) x) → ∃ τ : Fin 3 → S.U₀, (∀ i, S.proj v (τ i) = 1) ∧
      ∑ i, m (S.kummerClass (τ 0) * S.kummerClass (η i)) *
        (m (S.kummerClass (τ 1) * F.σ) * m (S.kummerClass (τ 2) * S.kummerClass (u i)) - m (S.kummerClass (τ 2) * F.σ) * m (S.kummerClass (τ 1) * S.kummerClass (u i))) ≠ 0

end ArtinAllFields.EisensteinContinuation₃.WildCollision
