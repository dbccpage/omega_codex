import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble Gal RankInduction₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O R : Type} [CommRing O] [CommRing R] {F : Fld E} {n : ℕ} (S : F.Lev)

structure WeakLink (𝔭 : Ideal S.Λ) : Prop where
  zeta_mem : S.zeta ∈ 𝔭
  zeta'_mem : S.zeta' ∈ 𝔭
  smooth : ∀ a b : S.Λ, (∀ η ∈ S.homs ℤ_[p], a * S.zetaMul η + b * S.zetaMul (F.dε * η) ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭

structure ChainAt (L : Ideal S.Λ → Prop) (𝔷 : Ideal (𝒰 O F n)) : Prop where
  prime : 𝔷.IsPrime
  sol : sols O n S ≤ 𝔷
  w : (uS O F n).w ∈ 𝔷
  t : ∀ j, (uS O F n).t j ∈ 𝔷
  chr : ∀ v g i, ((uS O F n).c v g).y i i - (uS O F n).δ v g i ∈ 𝔷
  chain : ∃ x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) (𝒰 O F n ⧸ 𝔷), (∀ g i, x.chr (S.glob i (S.toCl g)) = Ideal.Quotient.mk 𝔷 (((uS O F n).x g).y i i)) ∧
    S.eis ℤ_[p] _ ≤ RingHom.ker x ∧ ∀ i k : Fin (n + 1), (i.1 + 1 = k.1 → L (S.ratios (RingHom.ker x) i k)) ∧ (i.1 + 1 < k.1 → S.zeta ∉ S.ratios (RingHom.ker x) i k)

structure IsCross (P : RankInduction₂.Loc F n R) (v : WildPrime F) (j : Fin n) : Prop where
  char : (p : R) = 0
  w : P.w = 0
  t : P.t = 0
  chr : ∀ u g i, (P.c u g).y i i = P.δ u g i
  tors : ∀ (u : WildPrime F) (g : Dec u.1), ↑g ∈ Tors u.1 → P.c u g = 1
  off : ∀ u i k, i < k → ¬ (u = v ∧ i = j.castSucc ∧ k = j.succ) → (∀ g, (P.c u g).y i k = 0 ∧ (P.c u g).y k i = 0) ∧ ∃ g, P.δ u g i ≠ P.δ u g k
  eq : ∀ g, P.δ v g j.castSucc = P.δ v g j.succ
  entry : ∃ ν : Dec v.1 → ZMod p, (∃ g : Dec v.1, F.ε g = 1 ∧ ν g ≠ 0) ∧ ∃ β ≠ 0, ∃ γ ≠ 0, ∀ g,
    (P.c v g).y j.castSucc j.succ = β * P.δ v g j.succ * (ν g).val ∧ (P.c v g).y j.succ j.castSucc = γ * P.δ v g j.succ * (ν g).val

variable (O F n) in
def toRep : Ser O (F.G × ElementCoordinate n) →ₐ[O] 𝒰 O F n := Ser.ev O fun a => Ser.X O (.x a.1 a.2)

end ArtinAllFields.EF.Sh.AutomorphicLocus
