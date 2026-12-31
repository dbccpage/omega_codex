import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.LocalGammaFactor
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.NormPowerCharacters
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD lf)
open Matrix

section part3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

theorem sat_eq {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main)
    {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (φ : Fam F) (hf : OfForm r f φ) (v : RamanujanSelberg.Pl F)
    (b : Multiset ℂ) (hb : RamanujanSelberg.Sat v f.φ b) : sat f.φ v = b := by
  have hNP := (hB.nearPar a ε r hL F f φ hf).2.1
  obtain ⟨Φ, hΦ⟩ := (hM.llc.2.1.1 (lf v)).2.2
  have hex : ∃ a, RamanujanSelberg.Sat v f.φ a := ⟨b, hb⟩
  unfold sat
  rw [dif_pos hex, ← (hNP v b hb).2 Φ hΦ, ← (hNP v _ hex.choose_spec).2 Φ hΦ]

theorem fam_part3 {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main)
    (hB : ArtinGalois.BaseChangeIntermediate.Base) (hO : ArtinGalois.E.Ops) (hAbs : ArtinGalois.IdeleNormCharacters.NormPowerCharacterExists) (hR1 : ArtinGalois.EL.R1)
    {F : Type} [Field F] [NumberField F] (v0 : RamanujanSelberg.Pl F) (τ' : RamanujanSelberg.Form F) (hτ'S : Sph τ'.φ) (φ' : Fam F)
    (hτ' : OfForm r τ' φ') (A : RamanujanSelberg.RealIsobaricSum F) (X : Fam F) (hA : IsSum A) (hAX : OfSum r A X) (ζ' : Fam F)
    (hζ' : IsTensorFamily₃ X φ' ζ') (hinv : (ζ'.fin v0).inv = ⊥) :
    ∀ (i : Fin A.r) (t : ℝ), ¬ EqAtAlmostAllPlaces (cuspFormDatum (A.f i)) fun v m => star (cuspFormDatum τ' v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * Complex.I * m) := by
  intro i t hAE
  have hOE := hO.1 a ε r hL F F
  obtain ⟨τd, hτdS, -, hτdAE⟩ := (hB.tw F).2.1 τ' hτ'S
  obtain ⟨φ'd, hφ'd⟩ := (hOE.1 φ' φ').2.1
  have hτd : OfForm r τd φ'd := (hM.compTw a ε r hL F τ' τd φ' φ'd hτ' hτdS).1 hφ'd hτdAE
  obtain ⟨χt, hχt1, hχtS, hχt⟩ := hAbs F t
  have hsingle : ∀ i, Sph ((single χt).f i).φ := fun _ => hχtS
  obtain ⟨ct, hct0⟩ := ((hM.comp a ε r hL F (single χt) hsingle).1)
  have hct : OfForm r χt ct := (hOE.2.2.2.2.2 χt ct).mp hct0
  obtain ⟨ψt, hψt⟩ := (hOE.1 φ'd ct).1
  have hdatχ : ∀ v m, cuspFormDatum χt v m = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * Complex.I * m) := by
    intro v m
    unfold cuspFormDatum
    rw [sat_eq hL hB hM χt ct hct v _ (hχt v).1]
    simp only [ps, Multiset.map_singleton, Multiset.sum_singleton]
    rw [show (t : ℂ) * Complex.I * m = m * (t * Complex.I) by ring, Complex.cpow_nat_mul]
  have hAE' : EqAtAlmostAllPlaces (cuspFormDatum (A.f i)) (cuspFormDatum τd * cuspFormDatum χt) := by
    filter_upwards [hAE, hτdAE] with v h1 h2
    intro m hm
    rw [h1 m hm, Pi.mul_apply, Pi.mul_apply, h2 m hm, hdatχ]
    rfl
  have hψ : OfForm r (A.f i) ψt :=
    (hM.compTw a ε r hL F τd (A.f i) φ'd ψt hτd (hA.2 i)).2 χt ct hχt1 hct hψt hAE'
  obtain ⟨θs, hθs, hsum, -, -⟩ := hAX
  have hsi : ∀ j, Sph ((single (A.f i)).f j).φ := fun _ => hA.2 i
  have hcomp := (hM.comp a ε r hL F (single (A.f i)) hsi).2 (θs i) ((hOE.2.2.2.2.2 _ _).mpr (hθs i))
  obtain ⟨-, hnn, hiso⟩ := hcomp.2.2.2 ψt ((hOE.2.2.2.2.2 _ _).mpr hψ)
  obtain ⟨ei, hei⟩ := iso_cast_eqv hnn _ _ (hiso v0)
  obtain ⟨J, hJ, hXJ⟩ := isSum_inj (hsum v0)
  have hXJ' : ∀ w, (X.fin v0).ρ w * J i = J i * ((θs i).fin v0).ρ w := by
    intro w; rw [(hXJ i).2 w, hA.1 i]; simp [nrm_zero']
  have hφ1 : χt.φ 1 ≠ 0 := by
    intro h0
    have := (hχt v0).2 1
    unfold ArtinGalois.EL.loc at this
    rw [h0, div_zero] at this
    simp at this
  obtain ⟨hct1, χ0, -, -, hχ0, hch⟩ := eta_char hL hM hR1 χt hχt1 ct hct hφ1 v0
  have hctriv : ∀ w, LocalCorrespondence.LF.deg w = 0 → ch (weilDeligneCast hct1 (ct.fin v0)) w = 1 := by
    intro w hw
    rw [hch, hχ0, (hχt v0).2, (hL.1 (lf v0)).2.1 w, hw, zpow_zero]; simp
  obtain ⟨hφ'n, hφ'dv, -⟩ := hφ'd
  let Pd := weilDeligneCast hφ'n.symm (φ'd.fin v0)
  have hPd : (φ'.fin v0).IsDual Pd := dual_cast hφ'n _ _ (hφ'dv v0)
  have hψv : Pd.IsTensorProductWD (weilDeligneCast hct1 (ct.fin v0)) (ψt.fin v0) :=
    isTen_cast_l hφ'n.symm _ _ _ (isTen_cast_r hct1 _ _ _ (hψt.1 v0))
  have hk : 0 < φ'.n := by obtain ⟨h, -⟩ := hτ'; rw [← h]; exact τ'.pos
  exact no_dual_member (φ'.fin v0) Pd hPd _ hctriv hk (ψt.fin v0) hψv ((θs i).fin v0) ei hei (X.fin v0) (J i) (hJ i)
    hXJ' (ζ'.fin v0) (hζ'.1 v0) hinv
end part3
