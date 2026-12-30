import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k]

def conjOf (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Pl k := if h : ∃ w', UnitaryTraceFormula.IsConjugatePlace w w' then h.choose else w
def Chosen (w : RamanujanSelberg.Pl k) : Prop := ¬ WellOrderingRel (conjOf w) w

variable (k) in
def places : ArtinGalois.AW.Places where
  V := {w : RamanujanSelberg.Pl k // Chosen w}
  q := fun v => Ideal.absNorm v.1.asIdeal
  split := fun v => conjOf v.1 ≠ v.1

def wOf (p : (places k).P) : RamanujanSelberg.Pl k := if p.1.2.1 then conjOf p.1.1.1 else p.1.1.1

variable (k) in
abbrev NormalizedSphericalForm : Type := {f : RamanujanSelberg.Form k // ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f}

instance near : Setoid (NormalizedSphericalForm k) where
  r f g := ArtinGalois.Pair.Near f.1 g.1
  iseqv := ⟨fun _ => Filter.Eventually.of_forall fun _ _ _ => rfl,
    fun h => h.mono fun _ hv m hm => (hv m hm).symm,
    fun h₁ h₂ => (h₁.and h₂).mono fun _ hv m hm => (hv.1 m hm).trans (hv.2 m hm)⟩

variable (k) in
abbrev Form : Type := Quotient (near (k := k))

def roots (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) : Multiset ℂ :=
  if h : ∃ a, RamanujanSelberg.Sat w f.φ a then h.choose else
  if h' : ∃ (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) f.n) (Φ : (LocalCorrespondence.lf w).W), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ V) ∧
      ∀ x ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin x ∈ V.inertiaInvariantsKerMonodromy then
    (LinearMap.charpoly ((h'.choose.ρ h'.choose_spec.choose).mulVecLin.restrict
      h'.choose_spec.choose_spec.2.2)).roots
  else 0

def normalizedPowerSumDatum (f : RamanujanSelberg.Form k) (p : (places k).P) : ℂ :=
  ((roots f (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum /
    (Real.sqrt (ArtinGalois.AW.Places.deg p * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ ArtinGalois.AW.Places.deg p) : ℂ)

def conjugateDualForm (π : Form k) : Form k :=
  if h : ∃ g : NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (conjOf w) m) then ⟦h.choose⟧ else π

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def base (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) : ArtinGalois.AW.Base where
  toPlaces := places k
  Form := Form k
  rank := fun π => π.out.1.n
  cond := fun π => ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  star := conjugateDualForm
  dat := fun π => normalizedPowerSumDatum π.out.1
  φ := fun p => if wOf p ∈ T.Sig then 0 else
    T.φd (wOf p) (ArtinGalois.AW.Places.deg p) /
      (Real.sqrt (ArtinGalois.AW.Places.deg p * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ ArtinGalois.AW.Places.deg p) : ℂ)
  d := T.d
  C₀ := T.d * Module.finrank ℚ k

def Export : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K), BaseField' k → H' k k' L K (hS.le1.trans hS.le2) →
    ∀ T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS, (base T).OftenGood
end ArtinGalois.PW
