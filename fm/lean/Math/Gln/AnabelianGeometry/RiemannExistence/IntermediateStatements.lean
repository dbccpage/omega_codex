import Gln.AnabelianGeometry.RiemannExistence.LocalPresentationStatement
import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.FiniteCover
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Gluing

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

def CHART : Prop := ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] (x : Pts A),
    ∃ g : A, (show A →ₐ[ℂ] ℂ from x) g ≠ 0 ∧ ∃ (n : ℕ) (h : MvPolynomial (Fin n) ℂ) (P : Polynomial (MvPolynomial (Fin n) ℂ)),
      h ≠ 0 ∧ P.Monic ∧ IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) P.discr) ∧
      Nonempty (Localization.Away g ≃ₐ[ℂ] AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h))))

def RiemannExistenceDef1 : Prop := ∀ {R A : Type} [CommRing R] [CommRing A] (f : R →+* A), f.Etale → f.Finite → ∀ g : R,
  (Localization.awayMap f g).Etale ∧ (Localization.awayMap f g).Finite

def RiemannExistenceDef3 : Prop := ∀ {A A' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [Algebra A A']
  [IsScalarTower ℂ A A'] (g : A) [IsLocalization.Away g A'],
  ∃ e : Pts A' ≃ₜ {φ : Pts A // φ.hom g ≠ 0}, ∀ ψ, (e ψ : Pts A) = Pts.res ψ

def RiemannExistenceDef2 : Prop := ∀ {R : Type} [CommRing R] (P : Polynomial R), P.Monic → IsUnit P.discr →
  Algebra.Etale R (AdjoinRoot P) ∧ Module.Finite R (AdjoinRoot P)

def RiemannExistenceDef4 : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), Algebra.Smooth ℂ (Localization.Away h)

def B1 : Prop := ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)), IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
    ∀ x : Pts A, ∃ g : A, x.hom g ≠ 0 ∧ LocalRiemannExistence p g

def B1Of : Prop := CHART → LOC → RiemannExistenceConverse → FiniteEtaleDef2 → TOW → PrimitiveElementAway → BR → FiniteEtaleDef1 → A4P → A7P → F1r → CoprimePairSeparatesFibres →
  RiemannExistenceDef1 → RiemannExistenceDef3 → RiemannExistenceDef2 → RiemannExistenceDef4 → B1

def B2Of : Prop := RiemannExistenceAffine → RiemannExistenceConverse → FiniteEtaleDef3 → RiemannExistenceInverse

theorem riemannExistence_lemma2 (H : B1) : RiemannExistenceAffine := by
  intro A _ _ _ Y _ p hp hfin
  obtain ⟨s, hs, hloc⟩ := finite_span (A := A) (fun g => LocalRiemannExistence p g) (fun x => H p hp hfin x)
  exact glue_a9 p hp hfin s hs hloc

theorem riemannExistence_lemma1 (H1 : B1) (Hc : RiemannExistenceConverse) (H2 : B2Of) (Hi : FiniteEtaleDef3) : RiemannExistenceTheorem :=
  ⟨riemannExistence_lemma2 H1, Hc, H2 (riemannExistence_lemma2 H1) Hc Hi⟩

end NonPolarizableAndCovers

end
