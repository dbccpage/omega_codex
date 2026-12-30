import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.SatoTate.Basic

set_option autoImplicit false

noncomputable section

open scoped NumberField Real Pointwise
open IsDedekindDomain NumberField Filter Topology DworkFamily.St

namespace ArtinAllFieldsProofs.SatoTateObjects

open ArtinAllFieldsProofs.ST
open scoped Classical

def actTors {K : Fld} (E : WeierstrassCurve K) (M : ℕ) (g : Gal K) : geometricTorsion E M →+ geometricTorsion E M where
  toFun P := ⟨act E g P, by
    have h := P.2
    simp only [geometricTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at h ⊢
    rw [← map_nsmul, h, map_zero]⟩
  map_zero' := by ext; simp
  map_add' P Q := by ext; simp

def matOf {K : Fld} (E : WeierstrassCurve K) (M : ℕ) (g : Gal K) (e : geometricTorsion E M ≃+ (Fin 2 → ZMod M)) :
    Matrix (Fin 2) (Fin 2) (ZMod M) :=
  LinearMap.toMatrix' ((e.toAddMonoidHom.comp ((actTors E M g).comp e.symm.toAddMonoidHom)).toZModLinearMap M)

def SerreOpenImage : Prop :=
  ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ¬ HasCMOver E Qb →
    ∃ N : ℕ, 0 < N ∧ ∀ τ : Tors E ≃+ Tors E, (∀ P : Tors E, N • (P : Pts E) = 0 → τ P = P) →
      ∃ g : Gal K, ∀ P : Tors E, act E g (P : Pts E) = ((τ P : Tors E) : Pts E)

def TorsStruct : Prop :=
  ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (M : ℕ), 0 < M →
    Nonempty (geometricTorsion E M ≃+ (Fin 2 → ZMod M))

def FrobTors : Prop :=
  ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (M : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) (P : Ideal Zb), 0 < M → P.IsMaximal → P.under (𝓞 K) = v.asIdeal →
    GoodAt E v → (M : 𝓞 K) ∉ v.asIdeal →
    (∀ (g : AbsGaloisRat) (hg : g ∈ Ine P ⊓ Gal K), ∀ Q ∈ geometricTorsion E M, act E ⟨g, (Subgroup.mem_inf.1 hg).2⟩ Q = Q) ∧
    ∀ (g : AbsGaloisRat) (hg : g ∈ Gal K), IsFrob K P g → ∀ e : geometricTorsion E M ≃+ (Fin 2 → ZMod M),
      (matOf E M ⟨g, hg⟩ e).trace = (frobTrace E v : ZMod M) ∧
      (matOf E M ⟨g, hg⟩ e).det = (normPlace v : ZMod M)

def OrdFilt : Prop :=
  ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (P : Ideal Zb), p.Prime → P.IsMaximal → P.under (𝓞 K) = v.asIdeal → (p : 𝓞 K) ∈ v.asIdeal →
    GoodAt E v → ¬ (p : ℤ) ∣ frobTrace E v → ∀ k : ℕ, 1 ≤ k →
    ∃ C : AddSubgroup (Pts E), C ≤ geometricTorsion E (p ^ k) ∧ IsAddCyclic C ∧ Nat.card C = p ^ k ∧
      (∀ (g : AbsGaloisRat) (hg : g ∈ DecompositionGroupAt P ⊓ Gal K), C.map (act E ⟨g, (Subgroup.mem_inf.1 hg).2⟩) = C) ∧
      (∀ (g : AbsGaloisRat) (hg : g ∈ Ine P ⊓ Gal K) (d : ℕ), (∀ ζ : Qb, ζ ^ (p ^ k) = 1 → g ζ = ζ ^ d) →
        ∀ Q ∈ C, act E ⟨g, (Subgroup.mem_inf.1 hg).2⟩ Q = d • Q) ∧
      ∀ (g : AbsGaloisRat) (hg : g ∈ Ine P ⊓ Gal K), ∀ Q ∈ geometricTorsion E (p ^ k),
        act E ⟨g, (Subgroup.mem_inf.1 hg).2⟩ Q - Q ∈ C

def WeilDet : Prop :=
  ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (M : ℕ) (g : AbsGaloisRat) (hg : g ∈ Gal K),
    0 < M → ∀ (e : geometricTorsion E M ≃+ (Fin 2 → ZMod M)) (ζ : Qb), ζ ^ M = 1 →
      g ζ = ζ ^ (matOf E M ⟨g, hg⟩ e).det.val

def HasseBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)), GoodAt E v → ((frobTrace E v : ℝ)) ^ 2 ≤ 4 * (normPlace v : ℝ)

end ArtinAllFieldsProofs.SatoTateObjects
