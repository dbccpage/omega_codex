import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.SelmerMatrixCoefficients
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}

theorem exists_weier {B : Type} [CommRing B] [CA.IsCNL B] {ρ : MatRep F.G (Fin (n + 1)) B} (hρ : ρ.IsRep B S.set)
    (triv : ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal B) {c : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hc : S.IsAxis c)
    {τ : MatRep F.G (Fin (n + 1)) (Iwasawa B (Multiplicative ℤ_[p]))} (hτ : ∀ g i k, τ g i k = Iwasawa.of B (c (S.toCl g)) * algebraMap B _ (ρ g i k)) :
    ∃ W : Polynomial B, W.Monic ∧ W.map (residue B) = (Polynomial.X - 1) ^ W.natDegree ∧
      τ.selmerDetIdeal (Iwasawa B (Multiplicative ℤ_[p])) S.set (S.set \ E.P) = Ideal.span {Polynomial.aeval (Iwasawa.of B (Multiplicative.ofAdd (1 : ℤ_[p]))) W} ∧
      ∀ j k : ℕ, ∃ t ∈ AddSubgroup.closure (Set.range fun g => (ρ g).trace), psum j W - t ∈ maximalIdeal B ^ k := PowerSumResidues.main hρ triv hc hτ

end ArtinAllFields.EisensteinLadder.PowerSumMasses
