import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.BaseField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW

variable {k : Fld} [NumberField k] [IsCMField k]

def HasCentralCharacter₂ (f : RamanujanSelberg.Form k) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) : Prop := ∀ z g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g) = ω z * f.φ g

def SameFam (Tw : Tower2 k) (e : ℕ) (t t' : Tw.Dat) : Prop :=
  ∃ (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N), Tw.Member e t f ∧ Tw.Member e t' f' ∧
    (∃ ω, HasCentralCharacter₂ f ω ∧ HasCentralCharacter₂ f' ω) ∧
    ∀ w ∈ Tw.S, ∃ σ σ', ArtinGalois.Aut.Loc w f.φ σ ∧ ArtinGalois.Aut.Loc w f'.φ σ' ∧
      LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

def Fam (Tw : Tower2 k) : Type :=
  Σ e : ℕ, {F : Set Tw.Dat // ∃ t ∈ Tw.Floor e, F = {t' ∈ Tw.Floor e | SameFam Tw e t t'}}

def Mem (Tw : Tower2 k) (i : Fam Tw) : Type := {t : Tw.Dat // t ∈ i.2.1 ∧ i.2.1.Finite}

instance (Tw : Tower2 k) (i : Fam Tw) : Finite (Mem Tw i) := by
  by_cases h : i.2.1.Finite
  · haveI := h.to_subtype
    exact Finite.of_injective (fun t : Mem Tw i => (⟨t.1, t.2.1⟩ : i.2.1)) fun a b hab =>
      Subtype.ext (by simpa using congrArg Subtype.val hab)
  · haveI : IsEmpty (Mem Tw i) := ⟨fun t => h t.2.2⟩
    infer_instance

def satAt (Tw : Tower2 k) (t : Tw.Dat) (w : RamanujanSelberg.Pl k) : Multiset ℂ := if h : w ∉ Tw.S then t ⟨w, h⟩ else 0

def mkG (n : ℕ) (sp : Prop) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) : grp n sp :=
  if h : ∃ hU : M ∈ OddUnitaryGroup n, (⟨M, hU⟩ : OddUnitaryGroup n) ∈ grp n sp then ⟨⟨M, h.choose⟩, h.choose_spec⟩ else 1

def zeta (Tw : Tower2 k) (i : Fam Tw) (v : (places k).V) : Circle :=
  if h : ∃ z : Circle, ∀ t ∈ i.2.1, (satAt Tw t v.1).prod = (z : ℂ) ^ Tw.N then h.choose else 1

def pointAt (Tw : Tower2 k) (n : ℕ) (i : Fam Tw) (t : Tw.Dat) (v : (places k).V) : grp n ((places k).split v) :=
  if (places k).split v then
    mkG n _ (Matrix.diagonal fun a => ((zeta Tw i v : ℂ))⁻¹ * ((satAt Tw t v.1).toList.getD a.val 1))
  else
    if h : ∃ l : Fin n → ℂ, satAt Tw t v.1 = {1} + ∑ j, {l j, (l j)⁻¹} then
      mkG n _ (Matrix.diagonal fun a => if h0 : a.val = 0 then 1 else
        if hb : a.val ≤ n then h.choose ⟨a.val - 1, by omega⟩ else
          (h.choose ⟨2 * n - a.val, by have := a.isLt; omega⟩)⁻¹)
    else 1

def DDc (B : Base) (S : Finset B.V) (π π' : B.Form) (z : ℂ) : ℂ :=
  let x₀ : ℝ := -2 / ((max (B.rank π) (B.rank π') : ℝ) ^ 2 + 1)
  if h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      G z = (if π = π' then z / (z + 1) else 1) *
        Places.D (Places.sh (Places.off S (B.dat π)) z) (Places.st (Places.off S (B.dat π'))) then h.choose z else 0

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def PlacesOfRealSubfield (Tw : Tower2 k) : Finset (places k).V := Tw.S.subtype Chosen

def ContinuedTwistedLFunction (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (t : Tw.Dat) (u : ℂ) : ℂ :=
  if h : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u : ℂ, 1 < u.re → G u = ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u then h.choose u else 0

def world (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (ω : Fam Tw → (base T).Form → ℂ → ℂ) (mass : ∀ i, Mem Tw i → ℝ) : TowerWithFamilies (base T) where
  n := n
  S := PlacesOfRealSubfield Tw
  hμ := fun v => if h : ∃ μ : MeasureTheory.Measure (grp n ((places k).split v)),
    MeasureTheory.IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0
  DD := DDc (base T) (PlacesOfRealSubfield Tw)
  Fam := Fam Tw
  T := fun i => Tw.T i.1
  ζ := zeta Tw
  Ω := fun _ => Unit
  mΩ := fun _ => ⊤
  μΩ := fun _ => MeasureTheory.Measure.dirac ()
  Bern := fun _ _ => ⊤
  Mem := Mem Tw
  fin := fun _ => Fintype.ofFinite _
  ev := fun i t => ((), fun v => pointAt Tw n i t.1 v)
  mass := mass
  ω := ω
  Γ := fun _ _ _ m _ => if (m : ℕ) = 1 then 1 else 0
  good := fun i => {t | ArtinGalois.TwistedNonvanishingTowers₂.Good Tw.toTower T.Sig T.φd gc i.1 t.1}
  L := fun _ t => ContinuedTwistedLFunction T Tw t.1

def PrimeRankTowerEstimates : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K), BaseField' k → H' k k' L K (hS.le1.trans hS.le2) → ∀ T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS,
  ∀ A₀ : ℕ, ∃ c : Consts, A₀ ≤ c.A ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants), N₀ ≤ 2 * n + 1 ∧
    Tw.N = 2 * n + 1 ∧ gc.C₀ = T.d * Module.finrank ℚ k ∧ gc.d = T.d ∧
    ∃ (ω : Fam Tw → (base T).Form → ℂ → ℂ) (mass : ∀ i, Mem Tw i → ℝ),
      let W := world T Tw n gc ω mass
      W.Ax c ∧ W.Often
end ArtinGalois.PW
