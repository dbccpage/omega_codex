import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.CyclicDescentLevel
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def DescentToralEverywhere₂ : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  (∀ w, Toral w φ) ∧ (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑S \ D.P) w → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
    ∀ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V → ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ),
      Valued.v (x : (LocalCorrespondence.lf w).K) = 1 → ChV ar (U i) x z → B.iC.symm z ^ f = 1)

def DescentFixedVectorLevel : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  (∀ w, Toral w φ) → (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑S \ D.P) w → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
    ∀ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V → ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ),
      Valued.v (x : (LocalCorrespondence.lf w).K) = 1 → ChV ar (U i) x z → B.iC.symm z ^ f = 1) →
  ∃ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), nn ≤ D.nn ∧ (D.lev S h hq nn hnn).SatisfiesStandingConditions ∧
    (∀ v ∈ S, (B.p : 𝓞 D.F) ∉ v.asIdeal → nn ≤ v.asIdeal) ∧ HasLevelFixedVector (D.lev S h hq nn hnn) φ

def QNonAb : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  NonAb B φ

def CyclicDescentOldPoint : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' →
  (∀ w, Toral w φ) → (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑S \ D.P) w → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
    ∀ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V → ∀ (i : Fin D.N) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ),
      Valued.v (x : (LocalCorrespondence.lf w).K) = 1 → ChV ar (U i) x z → B.iC.symm z ^ f = 1) →
  ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥), nn ≤ D.nn → (D.lev S h hq nn hnn).SatisfiesStandingConditions → HasLevelFixedVector (D.lev S h hq nn hnn) φ →
  ∃ χ : Arith (D.lev S h hq nn hnn), IsOld χ φ ∧ IsOfFinOrder χ.μ ∧ χ.δ = 1 ∧ ContainsEigenvalues c χ φ



def N_join : Prop := DescentFixedVectorLevel → CyclicDescentOldPoint → ArtinGalois.Fam.CyclicDescentUnramified.DescentAnchorLevel
end ArtinGalois.Fam.CyclicDescentLevel
