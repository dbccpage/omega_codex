import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ)

structure IsGround : Prop where
  a : C.a = 1
  base : ArtinGalois.FieldTowers.BaseField' k
  abelian : IsAbelianGalois ℚ k
  coprime : ¬ p ∣ Module.finrank ℚ k
  le : ∀ g ∈ LimitField.ofField p k, g ∈ C.B.LimitFieldOfE ∧ g ∈ C.B.E₀ ∧ C.sgn g = 1
  real : C.sgn (complexConjugation p) = 1
  places : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g = 1 → ∃ s, C.B.dec₀ s * g ∈ LimitField.ofField p k
  loc : ∀ g s, C.B.dec g s ∈ LimitField.ofField p k ↔ s (C.B.j C.B.root) = C.B.j C.B.root ∧ (p : ℤ_[p]) ∣ epsL s - 1
  unit : ∃ (a : 𝓞 k) (j : ℕ), (a : k) * IsCMField.complexConj k a = (p : k) ^ (2 * j + 1)

def at' {n : ℕ} (r : DworkFamily.St.Rep p n) (g : 𝔾 p) : PadicHodge.LRep p n := fun s => r (toAbsoluteGalois p (C.B.dec g s))

structure Eligible (r : DworkFamily.St.Rep p C.N) : Prop where
  rep : DworkFamily.St.IsRep k r
  unr : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → RegularReciprocity.St.UnrAt k P r
  dual : Conj (fun g : k.fixingSubgroup => (r (Qb.conj * g * Qb.conj)).val) fun g => (r g.1⁻¹).val.transpose
  res : ∀ g ∈ LimitField.ofField p k, (p : ℤ_[p]) ∣ eps p g - 1 → ∀ i j, ‖((r (toAbsoluteGalois p g)).val - 1) i j‖ < 1
  irr : Submodule.span (PadicAlgCl p) (Set.range fun g : k.fixingSubgroup => (r g).val) = ⊤
  ord : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → ∃ T : (C.B.fld (.ofField p k) g).fixingSubgroup → Gal.Mat (2 * C.b) (PadicAlgCl p),
    Conj (fun s => (at' C r g s.1).val) T ∧ (∀ s i j, j < i → T s i j = 0) ∧ ∀ s, HasDeg s.1 0 → ∀ i, T s i i = toQ (epsL s.1) ^ C.h i
  deep : ∃ g ∈ C.B.LimitFieldOfE, C.Moves g ∧ ∃ 𝒦, IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ KPlain 𝒦 ∧ Unbroken C w 𝒦 (at' C r g)

def Matched {n : ℕ} (ι : PadicAlgCl p ≃+* ℂ) (K : DworkFamily.St.Fld) [NumberField K] (r : DworkFamily.St.Rep p n) : Prop :=
  ∃ S : RamanujanSelberg.RealIsobaricSum K, ∀ (P : Ideal AlgebraicIntegers₃) (v : RamanujanSelberg.Pl K), P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → v.asIdeal = P.under (𝓞 K) → ArtinGalois.Aut.Matches ι S r P v

def Pure {n : ℕ} (ι : PadicAlgCl p ≃+* ℂ) (K : DworkFamily.St.Fld) (r : DworkFamily.St.Rep p n) : Prop :=
  ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → ∀ g, DworkFamily.St.IsFrob K P g → ∀ a ∈ (r g).val.charpoly.roots, ‖ι a‖ = 1

def Count (ι : PadicAlgCl p ≃+* ℂ) : Prop := ∃ Tw : ArtinGalois.FieldTowers.Tower2 k, Tw.N = C.N ∧ C.κ ≤ Tw.Gap + 1 ∧ ∃ δ > (0 : ℝ), ∀ᶠ e in Filter.atTop,
  (Tw.Floor e).Finite ∧ δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤ {t ∈ Tw.Floor e | ∃ r, Eligible C k w r ∧ Pure ι k r ∧
    ∀ (K : DworkFamily.St.Fld) [NumberField K] (h : k ≤ K), Matched ι K r → ArtinGalois.FieldTowers.WeakBCDat h t}.ncard

end ArtinAllFields.EF.EveryFieldAutomorphy
