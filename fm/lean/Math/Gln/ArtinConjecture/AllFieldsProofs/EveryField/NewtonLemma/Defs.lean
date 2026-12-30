import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.HochschildObstruction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
open ArtinAllFields.Gal.Framed (IsLocallyConstantOfLevel Sm₂)
open ArtinSoluble.DiscreteCohomology (SmoothOn)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

def MatrixCongruent (I : Ideal R) (a b : Mat n R) : Prop := ∀ i k, a i k - b i k ∈ I
def MIn (I : Ideal R) (a : Mat n R) : Prop := ∀ i k, a i k ∈ I

structure IsSolMod (S : F.Lev) (I : Ideal R) (P : Sol F n R) : Prop where
  cont : IsCont R P.x
  mul : ∀ g h, MatrixCongruent I (P.x (g * h)) (P.x g * P.x h)
  res : ∀ g, IsResiduallyTrivial (P.x g)
  comp : ∀ v, IsLift (P.c v)
  unr : ∀ g ∈ inertiaOff F.G S.set, MatrixCongruent I (P.x g) 1
  chart : ∀ v : TamePrime F, MatrixCongruent I (P.x (tau v.1)) (1 + ∑ i, P.η v i • (P.x (frob v.1) - 1) ^ i.1)
  η_res : ∀ v i, ¬ IsUnit (P.η v i)
  η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → P.η v = 0
  j_res : ∀ v, IsResiduallyTrivial (P.j v)
  frame : ∀ (v : WildPrime F) (g : Dec v.1), MatrixCongruent I (P.x g * P.j v) (P.j v * P.c v g)

structure SolCong (I : Ideal R) (P Q : Sol F n R) : Prop where
  x : ∀ g, MatrixCongruent I (P.x g) (Q.x g)
  η : ∀ v i, P.η v i - Q.η v i ∈ I
  j : ∀ v, MatrixCongruent I (P.j v) (Q.j v)
  c : P.c = Q.c

def red (I : Ideal R) (a : Mat n R) : Mat n (R ⧸ I) := a.map (Ideal.Quotient.mk I)

structure IsObstructionModIdeal (S T : F.Lev) (𝔟 J : Ideal R) (ρ : F.G → Mat n R) (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R)
    (e : ↥(T.primes \ S.primes) → Mat n R) : Prop where
  sm : ∀ N : ℕ, Sm₂ T.set fun g h => red (J ⊔ Ring.jacobson R ^ N) (f g h)
  auxiliary_property₂ : ∀ (v : S.primes) (N : ℕ), SmoothOn v.1.place.D fun g => red (J ⊔ Ring.jacobson R ^ N) (u v g)
  entriesMemIdeal₅ : ∀ g h, MIn 𝔟 (f g h)
  entries_mem_ideal : ∀ v g, MIn 𝔟 (u v g)
  e_mem_ideal : ∀ w, MIn 𝔟 (e w)
  mul : ∀ g h l, MatrixCongruent J (f (g * h) l + f g h * ρ l) (ρ g * f h l + f g (h * l))
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, MatrixCongruent J (f g h) (ρ g * u v h - u v (g * h) + u v g * ρ h)
  chart : ∀ w : ↥(T.primes \ S.primes),
    MatrixCongruent J (f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1)) (e w * ρ (frob w.1) - ρ (frob w.1) * e w)
  traceMemIdeal : ∀ g h, (f g h * ρ (g * h)⁻¹).trace ∈ J
  tru : ∀ v : S.primes, ∀ g ∈ Dec v.1, (u v g * ρ g⁻¹).trace ∈ J

def KilledM (S T : F.Lev) (𝔟 J : Ideal R) (ρ : F.G → Mat n R) (κ : R) (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R)
    (e : ↥(T.primes \ S.primes) → Mat n R) : Prop :=
  ∃ k : F.G → Mat n R, (∀ N : ℕ, IsLocallyConstantOfLevel T.set fun g => red (J ⊔ Ring.jacobson R ^ N) (k g)) ∧ (∀ g, MIn 𝔟 (k g)) ∧ (∀ g h, MatrixCongruent J (κ • f g h) (ρ g * k h - k (g * h) + k g * ρ h)) ∧
    (∀ v : S.primes, ∃ m, MIn 𝔟 m ∧ ∀ g ∈ Dec v.1, MatrixCongruent J (κ • u v g) (k g + (ρ g * m - m * ρ g))) ∧
    ∀ w : ↥(T.primes \ S.primes), ∃ η : Fin (n + 1) → R, (∀ a, η a ∈ 𝔟) ∧
      MatrixCongruent J (κ • e w) (k (tau w.1) + ∑ a, η a • (ρ (frob w.1) - 1) ^ a.1)

def KillsObstructionsModIdeal (S T : F.Lev) (𝔟 J : Ideal R) (ρ : F.G → Mat n R) (κ : R) : Prop :=
  ∀ f u e, IsObstructionModIdeal S T 𝔟 J ρ f u e → KilledM S T 𝔟 J ρ κ f u e

end ArtinAllFieldsProofs.NewtonLifting
