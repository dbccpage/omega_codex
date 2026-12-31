import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.CyclicDescentOldform
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

def atP {B : Base} {D : Datum B} (μ : WeightGroup D →* (Ql B.p)ˣ) (v : D.P) : (v.1.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ :=
  μ.comp ((QuotientGroup.mk' (CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ))).comp
    (MonoidHom.mulSingle (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))

def OrdinarityDescends : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → (∀ w, Toral w φ) →
  ∃ μ : WeightGroup D →* (Ql B.p)ˣ, IsOfFinOrder μ ∧ (∀ x, ∃ x' : WeightGroup D', μ x = χ'.μ x') ∧
    ∀ (v : D.P) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w v.1 → Ord (basic D) v.1 (atP μ v) w φ

def BlocksDescend : Prop := ∀ [CanP], Hyp → ForallCyclicExtensionSetting fun B D D' c _ _ f Y _ _ _ a _ _ 𝓕' t0 => Y.Spl → (∃ k, f = B.p ^ k) →
  ∀ (g : 𝓕'.TT ≃+* 𝓕'.TT) (Q : Ideal 𝓕'.TT), Y.IsGam 𝓕' g → Y.IsBaseChangedComponent 𝓕' Q → Q ≤ a.PP.comap t0 → (∀ u, g u - u ∈ Q) →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S),
  (∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) →
  (∀ z : Ql B.p, z ^ f = 1 → z ∈ Oof B c.Ep) →
  ∀ (χ' : Arith D') (x' : 𝓕'.TT →+* Ql B.p) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), Anchor χ' φ' → 𝓕'.Appr χ' x' (fun _ => φ') →
  Q ≤ RingHom.ker x' → (∀ u, x' u ∈ Oof B c.Ep) →
  (∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a →
    (hp B a).coeff i ∈ Oof B c.Ep) →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ → IsCuspidalBaseChange₃ φ φ' → (∀ w, Toral w φ) →
  ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥)
    (χ : Arith (D.lev S h hq nn hnn)), χ.δ = 1 →
    ∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), n ≠ 0 → PlaceLiesAbove w (D.q i n) → Blk χ i n w φ

def N_join : Prop := OrdinarityDescends → BlocksDescend → ArtinGalois.Fam.CyclicDescentLevel.CyclicDescentOldPoint
end ArtinGalois.Fam.CyclicDescentOldform
