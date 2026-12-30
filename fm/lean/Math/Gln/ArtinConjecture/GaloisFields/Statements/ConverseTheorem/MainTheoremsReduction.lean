import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.ConverseMainTheoremsReduction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)
def LocalTwistFactorExchange : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (τ : RamanujanSelberg.Form F) (φ : Fam F) (S : Finset (RamanujanSelberg.Pl F))
  (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (m c : ℕ), OfForm r τ φ → S.Nonempty → (∀ v ∉ S, (φ.fin v).Unr) →
  ∃ (τ' η : RamanujanSelberg.Form F) (φ' : Fam F), η.n = 1 ∧ Sph η.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum τ') (cuspFormDatum τ * cuspFormDatum η) ∧ OfForm r τ' φ' ∧
    ∀ (A : RamanujanSelberg.RealIsobaricSum F) (X θ ζ ζ' : Fam F), IsSum A → OfSum r A X → Par.Near X θ → Small θ → HasAutomorphicDeterminant r θ → Functional ε r θ →
      θ.n ≤ m → (∀ v ∈ S, CondLe ε (D v) (θ.fin v) c) → IsTensorFamily₃ φ' θ ζ → IsTensorFamily₃ φ' X ζ' →
      (Nice ε ζ' → Nice ε ζ) ∧ (∀ v ∈ S, (ζ.fin v).inv = ⊥) ∧
      ∀ i (t : ℝ), ¬ EqAtAlmostAllPlaces (cuspFormDatum (A.f i)) fun v m => star (cuspFormDatum τ' v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I * m)
def UTw {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) : Prop := ∃ z : ℂ, WD.IsSum (fun _ : Unit => V) (fun _ => z) U
def ConverseTheoremLocalTwists : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (n : ℕ) (S : Finset (RamanujanSelberg.Pl F)), 1 ≤ n → S.Nonempty →
  ∃ V : ∀ v : RamanujanSelberg.Pl F, WD (lf v) n, (∀ v ∈ S, (V v).Irr) ∧ ∀ (φ : Fam F) (a : Dat F), φ.n = n + 1 → Small φ → HasAutomorphicDeterminant r φ →
    HasDat φ a → (∀ (σ : RamanujanSelberg.Form F) (ψ η : Fam F), σ.n = n → OfForm r σ ψ → (∀ v ∈ S, UTw (V v) (ψ.fin v)) → IsTensorFamily₃ φ ψ η →
      Nice ε η ∧ ∀ v ∈ S, (η.fin v).inv = ⊥) →
    ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces a (isobaricSumDatum T)
def Bdd {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : Prop := ∃ C : ℝ, ∀ w i j, ‖V.ρ w i j‖ ≤ C
def RamanujanRealPlaceRational : Prop := AllL fun _ _ r => ∀ (f : RamanujanSelberg.Form ℚ) (φ : Fam ℚ), OfForm r f φ → (∃ v, Bdd (φ.fin v)) →
  ∀ w hw, ∀ c ∈ φ.re w hw, c.2 = 0
def L1c : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsGalois F K → ∀ (σ : RamanujanSelberg.Form K) (A : RamanujanSelberg.RealIsobaricSum F) (ψ : Fam K)
  (X : Fam F) (v : RamanujanSelberg.Pl F), WeakInd σ A → OfForm r σ ψ → OfSum r A X →
  (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → Bdd (ψ.fin w)) → Bdd (X.fin v)
def CondInd2 : Prop := AllL fun _ ε _ => AllExt fun F K _ _ _ _ _ => ∀ (n : ℕ) (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) n) (v : RamanujanSelberg.Pl F)
  (D : LocalCorrespondence.Ms (lf v)), ∃ c : ℕ, ∀ (ψ : Fam K) (θ : Fam F), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → UTw (V w) (ψ.fin w)) →
    Ind ψ θ → CondLe ε D (θ.fin v) c
def InducibleGaloisBaseChange : Prop := ∀ (K : Fld) [NumberField K], Top.GalQ K → Inducible K → HasWeakBaseChangeFromRat K
def GaloisInducibilityHypothesis : Prop := (∀ (K : Fld) [NumberField K], Top.GalQ K → Inducible K) ∧
  ∀ (K : Fld) [NumberField K], Layer K → ∀ χ : RamanujanSelberg.Form K, Sph χ.φ → χ.n = 1 → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd χ S
def StrongArtinBaseChangeGalois : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), Top.GalQ F → Top.GalQ K →
  (∀ d, StrongArtinUpToDimension F d) ∧ letI := Top.alg h
    (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S) ∧ ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S
end ArtinGalois.ConverseMainTheoremsReduction
