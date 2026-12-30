import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation
open DworkFamily.St (Ql)

def MonicPolynomialLimit : Prop := WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (b : FiniteOrderDiamondBase D c)
  (a : ℕ → Polynomial (WeightIwasawaAlgebra D b.c')) (m : ℕ), (∀ᶠ n in NatHyperfilter₂, (a n).Monic ∧ (a n).natDegree = m) →
  ∃ P : Polynomial (WeightIwasawaAlgebra D b.c'), P.Monic ∧ P.natDegree = m ∧ ∀ i, IsIwasawaUltralimit B.p (fun n => (a n).coeff i) (P.coeff i)

def QCont : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A),
  𝓕.IsGoodComponent Z → ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ (a : ℕ → WeightIwasawaAlgebra D b.c') (a0 : WeightIwasawaAlgebra D b.c'), IsIwasawaUltralimit B.p a a0 →
    Tendsto (fun n => y (Z.bB (a n))) NatHyperfilter₂ (𝓝 (y (Z.bB a0)))

def QRoots : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → Polynomial (Ql p)) (Q0 : Polynomial (Ql p)) (r : ℕ → Ql p)
  (r0 : Ql p), Q0.Monic →
  (∀ᶠ n in NatHyperfilter₂, (Q n).Monic ∧ (Q n).natDegree = Q0.natDegree ∧ (Q n).rootMultiplicity (r n) = 1) →
  (∀ i, Tendsto (fun n => (Q n).coeff i) NatHyperfilter₂ (𝓝 (Q0.coeff i))) → Tendsto r NatHyperfilter₂ (𝓝 r0) →
  (∀ ρ : ℕ → Ql p, (∀ᶠ n in NatHyperfilter₂, (Q n).IsRoot (ρ n)) → Tendsto ρ NatHyperfilter₂ (𝓝 r0) → ∀ᶠ n in NatHyperfilter₂, ρ n = r n) →
  (derivative Q0).eval r0 ≠ 0

def SeparatingElementExists₃ : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∃ (s : bT D c) (r : ℕ → Ql B.p),
      Tendsto r NatHyperfilter₂ (𝓝 (y (Z.bT (𝓕.π s)))) ∧
      (∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
        ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map (y.comp Z.bB)).rootMultiplicity (r n) = 1) ∧
      (∀ ρ : ℕ → Ql B.p,
        (∀ᶠ n in NatHyperfilter₂, ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map (y.comp Z.bB)).IsRoot (ρ n)) →
        Tendsto ρ NatHyperfilter₂ (𝓝 (y (Z.bT (𝓕.π s)))) → ∀ᶠ n in NatHyperfilter₂, ρ n = r n) ∧
      ∀ y' : bT D c →+* Ql B.p, 𝔊.occ _ y' →
        (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
        y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)

def N_join : Prop := SeparatingElementExists₃ → ArtinGalois.Fam.HidaExistenceSeparation.SeparatingElementExists₄
end ArtinGalois.Fam.PointSeparation
