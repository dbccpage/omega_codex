import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.LargeScalars

set_option autoImplicit false

open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGalois.JG

structure At where
  B : ArtinGalois.Fam.Base
  Δ : Data B
  hF : FamilyTheorems
  c : ArtinGalois.Fam.Coef B
  large : Δ.Large c
  S : NewtonLiftingData B.p
  x₀ : S.B.R →ₐ[OE S.E] OE S.E
  x₁ : S.B.R →ₐ[OE S.E] OE S.E
  r₀ : Rep B.p (OE S.E)
  r₁ : Rep B.p (OE S.E)
  hcS : c.Ep ≤ S.E
  hAt : ArtinGalois.BMid.AtData Δ.d10 S x₀ x₁ r₀ r₁
  Q : ℕ → FrobeniusTameData Δ.d11.gs
  hQP : ∀ m g, (Q m).P g = Δ.d11.q g m
  auxDataAdmissible : ∀ m, (Q m).Ok B.p m Δ.d9.F
  Gr : Ground Δ c
  hGr : Gr.D.F = Δ.d9.F
  hK : Gr.D.K = Δ.d9.K
  Bz : ArtinSoluble.Z.Base B.p
  M : Gr.Model Bz
  hecke : ArtinSoluble.R.Hecke M.Y
  hasRho : ArtinSoluble.R.HasRho M.Y
  fixed : ArtinSoluble.R.FixedPrimes M.Y
  crys : ∀ P, ArtinGalois.Data.Over B.p P → M.Crystalline P

structure GermData (U : At) where
  g : U.Gr.fam.TT →+* ArtinGalois.Fam.Germ U.Gr.D U.c
  toGerm : ∃ x, U.Gr.fam.LiesOverAnchor x ∧ ArtinGalois.Fam.ToGerm x g
  j : ArtinGalois.Fam.Germ U.Gr.D U.c →+* MvPowerSeries U.Δ.d11.gs U.S.E
  hLocal : IsLocalHom j
  scal : ∀ a : U.c.Ep, j (MvPowerSeries.C a) = MvPowerSeries.C (IntermediateField.inclusion U.hcS a)
  diamondCondition : ∀ (q : U.Δ.d11.gs) (v : ℕ → ArtinSoluble.QPlace), (∀ n, (v n).ideal = (U.Q n).P q) →
    j (g (U.M.e (U.M.Y.δ ⟨ArtinSoluble.Place.ofSeq U.B.p v, ArtinSoluble.ofSeq U.B.p fun n => (U.Q n).τ q,
      ArtinSoluble.ofSeq U.B.p fun n => (U.Q n).φ q⟩))) = 1 + MvPowerSeries.X q

def GermOf (U : At) (V : GermData U) : Germ U.S.E U.Δ.d11.gs where
  O := MvPowerSeries U.Δ.d11.gs U.S.E
  e := AlgEquiv.refl
  δ i := 1 + MvPowerSeries.X i
  hδ _ := rfl
  H P := if h : ∃ w : RamanujanSelberg.Pl U.Gr.D.K, w.asIdeal = P.under (𝓞 U.Gr.D.K) then
    ((U.Gr.fam.FamilyHeckePolynomial fun _ => h.choose).map (V.j.comp V.g)).reverse else 0

def IsRhoOf (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) : Prop :=
  letI : Algebra U.M.Y.𝕋 A := (π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))).toAlgebra
  ∃ ρY, ArtinSoluble.R.IsRho U.M.Y ρY ∧ ∃ r : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) A,
    ρY.map (algebraMap U.M.Y.𝕋 A) = .of (r.res U.M.S.K_le_kF) ∧ r.IsRep U.M.Y.𝕋 U.M.S.pR ∧
    (∃ (κ : Type) (_ : Field κ) (πκ : A →+* κ) (jκ : U.M.Y.O →+* κ), Function.Surjective πκ ∧ Function.Injective jκ ∧
      πκ.comp (algebraMap U.M.Y.𝕋 A) = jκ.comp U.M.Y.origin ∧ r.map πκ = U.M.Y.seed.map jκ) ∧
    ∃ P : GL (Fin U.B.p) A, ∀ s (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF),
      (ρ s).val = P.val * Matrix.of (fun a b : Fin U.B.p => r ⟨_, h⟩ (a : ℕ) (b : ℕ)) * (P⁻¹).val

def Jets (U : At) (V : GermData U) (C : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra U.S.E A],
    ((GermOf U V).O →ₐ[U.S.E] A) → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra U.S.E A], Jet U.S.E A → ∀ π : (GermOf U V).O →ₐ[U.S.E] A,
    Function.Surjective π → C A π

def ImpAt_G : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : Data B) (c : ArtinGalois.Fam.Coef B), FamilyTheorems → Δ.Large c →
  ∃ Gr : Ground Δ c, Gr.D.F = Δ.d9.F ∧ Gr.D.K = Δ.d9.K

def ImpAt_F1 : Prop := ∀ U : At, Nonempty (GermData U)

def ImpAt_R1 : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π =>
  ∃ ρ, IsRhoOf U V π ρ ∧ IsIntegralSeedLift U.S A U.Q U.r₀ (fun i => π ((GermOf U V).δ i)) ρ

def InertiaProjectorForm (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) : Prop :=
  ∀ i, ∃ e, IsProj (ρ fun n => (U.Q n).φ i) e ∧ (ρ fun n => (U.Q n).τ i).val = 1 + (π ((GermOf U V).δ i) - 1) • e

def ImpAt_ex : Prop := ∀ (U : At) (V : GermData U), Jets U V fun _ _ _ _ π => ∃ ρ, IsRhoOf U V π ρ

def ImpAt_R2 : Prop := ∀ (U : At) (V : GermData U), Jets U V fun _ _ _ _ π => ∀ ρ, IsRhoOf U V π ρ → InertiaProjectorForm U V π ρ

def ImpAt_lattice : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ → InertiaProjectorForm U V π ρ →
  ∃ ρ', IsRhoOf U V π ρ' ∧ IsIntegralSeedLift U.S A U.Q U.r₀ (fun i => π ((GermOf U V).δ i)) ρ'

def JetLiftAssembly : Prop := ImpAt_ex → ImpAt_R2 → ImpAt_lattice → ImpAt_R1

def ImpAt_pol : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∃ X : GL (Fin U.B.p) A, ∀ g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F),
    ρ ((fun _ => c') * g * fun _ => c') = X * inverseTranspose₆ (ρ g) * X⁻¹

def JetFrobeniusPolynomialsAgree : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  ∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (U.B.p : Zb) ∉ P →
    DworkFamily.St.qN (U.Δ.d9.K ⊔ U.Δ.d6.Mt) P = DworkFamily.St.qN U.Δ.d9.K P ^ f → ∀ φ, IsFrob U.Δ.d9.K P φ →
    ∃ Hf : A[X], IsRootPowerPolynomial f (((GermOf U V).H P).map π.toRingHom) Hf ∧ IsRootPowerPolynomial f (ρ fun _ => φ⁻¹).val.charpoly Hf

def ImpAt_D : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π => ∀ ρ, IsRhoOf U V π ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (U.B.p : Zb) ∈ P → CrysAAt U.S.E A U.Δ.d9.K P fun g => ρ fun _ => g

def ImpAt_F2 : Prop := ∀ (U : At) (V : GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)],
  U.Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 U.Δ.d1.L → ImpF2 U.Δ.d8 U.Δ.d9 U.S.E (GermOf U V) K0

def ImpAt_asm : Prop := ImpAt_G → ImpAt_F1 → ImpAt_R1 → ImpAt_pol → JetFrobeniusPolynomialsAgree → ImpAt_D → ImpAt_F2 → ArtinGalois.LargeScalars.ImpAt

end ArtinGalois.JG
