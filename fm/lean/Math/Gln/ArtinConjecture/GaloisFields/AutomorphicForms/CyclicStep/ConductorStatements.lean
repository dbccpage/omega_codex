import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepConductor
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepCond2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open ArtinGalois.StepConductorPieces (pv)

def Alone {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K) : Prop :=
  ∀ w' : RamanujanSelberg.Pl K, w'.under (𝓞 F) = w.under (𝓞 F) → w' = w

def PrimeDegreePlaceDichotomy : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsGalois F K → (Module.finrank F K).Prime → ∀ w : RamanujanSelberg.Pl K,
  (Alone (F := F) w ∧ w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K) ∨
  (w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1)

def SplitB : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.StepConductorPieces.ConductorInduction → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime → ∀ (n : ℕ) (w : RamanujanSelberg.Pl K),
  w.asIdeal.ramificationIdx (𝓞 F) = 1 → w.asIdeal.inertiaDeg (𝓞 F) = 1 → ∃ C : ℕ,
  ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
    EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = n →
    ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))).natAbs ≤ C

def InducedBaseChangeMatchesTwistSum : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Main → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime → ∀ w : RamanujanSelberg.Pl K, Alone (F := F) w →
  ∃ (χ : Fin (Module.finrank F K) → WD (lf (pv (F := F) w)) 1) (e : LocalCorrespondence.Ext (lf (pv (F := F) w)) (lf w)), e.Over ∧
  ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
    EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X →
    ∃ (hX : X.n = φ.n) (N : ℕ) (_ : N = Module.finrank F K * φ.n) (Θ Θ' Ψ Ψ' : WD (lf (pv (F := F) w)) N)
      (d : Fin (Module.finrank F K) → ℕ) (_ : ∀ j, d j = φ.n * 1) (U : ∀ j, WD (lf (pv (F := F) w)) (d j))
      (D : LocalCorrespondence.Ms (lf (pv (F := F) w))) (Φ : (lf (pv (F := F) w)).W),
      WD.IsInd (ι := Unit) (fun _ => e) (fun _ => (hX ▸ X.fin w : WD (lf w) φ.n)) Θ ∧
      (∀ j, (φ.fin (pv (F := F) w)).IsTensorProductWD (χ j) (U j)) ∧ WD.IsSum U 0 Ψ ∧ Θ.IsDual Θ' ∧ Ψ.IsDual Ψ' ∧
      LocalCorrespondence.LF.deg Φ = -1 ∧ (∀ m : ℤ, (∀ y : (lf (pv (F := F) w)).K, ‖y‖ ≤ ((lf (pv (F := F) w)).q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, Θ.eps ε Φ D.ψ s * Θ.WeilDeligneLFactorInv Φ s * Ψ'.WeilDeligneLFactorInv Φ (1 - s) = Ψ.eps ε Φ D.ψ s * Ψ.WeilDeligneLFactorInv Φ s * Θ'.WeilDeligneLFactorInv Φ (1 - s)

theorem conductorExponent_cast₂ (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {m m' : ℕ} (h : m = m') (V : WD x m) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (h ▸ V : WD x m') = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  subst h; rfl

theorem isTen_cast {x : LocalCorrespondence.LF} {n m l l' : ℕ} (h : l = l') (V : WD x n) (V' : WD x m) (U : WD x l) :
    V.IsTensorProductWD V' U → V.IsTensorProductWD V' (h ▸ U : WD x l') := by
  subst h; exact id

theorem nab (t : ℤ) (c : ℕ) : t.natAbs ≤ c ↔ |t| ≤ (c : ℤ) := by
  rw [← Int.natCast_natAbs]; exact_mod_cast Iff.rfl

theorem div_bound (f : ℕ) (hf : 1 ≤ f) (t : ℤ) (c : ℕ) (h : |(f : ℤ) * t| ≤ c) : |t| ≤ c := by
  rw [abs_mul] at h
  have : |t| ≤ |(f : ℤ)| * |t| := le_mul_of_one_le_left (abs_nonneg _) (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hf)
  exact this.trans h

end ArtinGaloisProofs.stepCond2
