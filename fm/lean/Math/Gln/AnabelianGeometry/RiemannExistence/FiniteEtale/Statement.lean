import Gln.AnabelianGeometry.RiemannExistence.LocalRiemannExistence
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing

noncomputable section

namespace NonPolarizableAndCovers

def REp {A : Type} [CommRing A] [Algebra ℂ A] {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)) : Prop :=
  (toIntFun p).Etale ∧ (toIntFun p).Finite ∧ IsHomeomorph (ev p)

def LOC : Prop := ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (g : A)
  (A' : Type) [CommRing A'] [Algebra ℂ A'] [Algebra A A'] [IsScalarTower ℂ A A'] [IsLocalization.Away g A']
  {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (p : C(Y, Pts A)) (p' : C(Y', Pts A')) (j : Y' → Y),
  Topology.IsEmbedding j → Set.range j = {y | (p y).hom g ≠ 0} → (∀ y', p (j y') = Pts.res (p' y')) →
  (REp p' ↔ LocalRiemannExistence p g)

def FiniteEtaleDef2 : Prop := ∀ {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [Algebra R A]
  [IsScalarTower ℂ R A] [Algebra.FiniteType ℂ R], Algebra.Etale R A → Module.Finite R A →
  ∀ {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)), IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
  IsCoveringMap (fun y => (Pts.res (p y) : Pts R)) ∧ ∀ x : Pts R, Finite ((fun y => (Pts.res (p y) : Pts R)) ⁻¹' {x})

def TOW : Prop := ∀ {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [Algebra R A]
  [IsScalarTower ℂ R A] [Algebra.Smooth ℂ R], Algebra.Etale R A → Module.Finite R A →
  ∀ {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)), IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
  REp (⟨fun y => (Pts.res (p y) : Pts R), Pts.continuous_res.comp p.continuous⟩ : C(Y, Pts R)) → REp p

def PRIM : Prop := ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)), IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
  ∀ b ∈ IntFun p, (∀ y y' : Y, p y = p y' → b y = b y' → y = y') → REp p

def FiniteEtaleDef3 : Prop := ∀ {A B C : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [CommRing C] [Algebra ℂ C] [Algebra A C] [IsScalarTower ℂ A C] [Algebra B C] [IsScalarTower A B C] [IsScalarTower ℂ B C],
  Algebra.Etale A B → Module.Finite A B → Algebra.Etale A C → Module.Finite A C →
  Function.Bijective (Pts.res : Pts C → Pts B) → Function.Bijective (algebraMap B C)

def BR : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 →
  ∃ e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h, ∀ (φ : Pts (Localization.Away h)) (i : Fin n),
    (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (MvPolynomial.X i))

def FiniteEtaleDef1 : Prop := ∀ {n : ℕ} (h : MvPolynomial (Fin n) ℂ), h ≠ 0 →
  ∀ (e : Pts (Localization.Away h) ≃ₜ NonvanishingLocus₃ h), (∀ (φ : Pts (Localization.Away h)) (i : Fin n),
    (e φ : Fin n → ℂ) i = φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (MvPolynomial.X i))) →
  ∀ {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts (Localization.Away h))) (f : C(Y, ℂ)),
    f ∈ IntFun p ↔ (f : Y → ℂ) ∈ IntegralContinuousFunctions h (fun y => e (p y))

end NonPolarizableAndCovers

end
