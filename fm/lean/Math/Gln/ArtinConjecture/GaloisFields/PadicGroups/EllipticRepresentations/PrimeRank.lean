import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticPrimeRank
open LocalCorrespondence LocalCorrespondence.LF
def E2p : Prop := ∀ (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec), IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : Irr x n), n.Prime →
  Ell e σ → ∃ (y : LocalCorrespondence.LF) (j : Ext x y) (χ : WD y 1) (ϖ : x.Kˣ), j.deg = n ∧ RamanujanSelberg.Unif x.v ϖ ∧
    (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') ∧
    WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (r x n σ) ∧
    (∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, Congr y ϖ' e (a y w : y.K) → deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, Congr y ϖ' (e - 1) (a y w : y.K) ∧ deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, Congr y ϖ' (e - 1) (a y w : y.K) ∧ deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧ χ.ρ w ≠ χ.ρ w')
end ArtinGalois.EllipticPrimeRank
