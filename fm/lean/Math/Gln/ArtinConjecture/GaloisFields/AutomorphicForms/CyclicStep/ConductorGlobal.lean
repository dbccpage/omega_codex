import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.ConductorStatements
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepCond2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open ArtinGalois.StepConductorPieces (pv)

theorem isTen_mid {x : LocalCorrespondence.LF} {n m m' l : ℕ} (h : m = m') (V : WD x n) (V' : WD x m) (U : WD x l) :
    V.IsTensorProductWD V' U → V.IsTensorProductWD (h ▸ V' : WD x m') U := by
  subst h; exact id

theorem isInd_out {x y : LocalCorrespondence.LF} {m p p' : ℕ} (h : p = p') (e : LocalCorrespondence.Ext x y) (V : WD y m) (U : WD x p) :
    WD.IsInd (ι := Unit) (fun _ => e) (fun _ => V) U → WD.IsInd (ι := Unit) (fun _ => e) (fun _ => V) (h ▸ U : WD x p') := by
  subst h; exact id

theorem isInd_in {x y : LocalCorrespondence.LF} {m m' p : ℕ} (h : m = m') (e : LocalCorrespondence.Ext x y) (V : WD y m) (U : WD x p) :
    WD.IsInd (ι := Unit) (fun _ => e) (fun _ => V) U → WD.IsInd (ι := Unit) (fun _ => e) (fun _ => (h ▸ V : WD y m')) U := by
  subst h; exact id

def uniquePlaceFiberEquivUnit {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K)
    (hal : Alone (F := F) w) : Unit ≃ {w' : RamanujanSelberg.Pl K // w'.under (𝓞 F) = w.under (𝓞 F)} where
  toFun _ := ⟨w, rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ⟨w', hw'⟩
    exact Subtype.ext (hal w' hw').symm

set_option maxHeartbeats 800000 in
theorem inducedBaseChangeMatchesTwistSum_of (hNT : ArtinGalois.StepConductorPieces.TwistedIsobaricSumNear) (hEA : ArtinGalois.StepConductorPieces.InductionSumFamilyLocalMatch) : InducedBaseChangeMatchesTwistSum := by
  intro hM a ε r hL F K _ _ _ _ _ hTC hGal hP w hal
  obtain ⟨η, c, hc, hNT'⟩ := hNT hM a ε r hL F K hTC hGal hP
  obtain ⟨e, heO⟩ := (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc F K w).1
  refine ⟨fun j => ((hc j).2.2.2 ▸ (c j).fin (pv (F := F) w) : WD _ 1), e, heO, ?_⟩
  intro A A' φ X hA hA' hAE hφ hX
  obtain ⟨B, Φ, θ, ζ, hB, hBΦ, hInd, hSmallSpreadSmallDefect, hXn, hTen, hSum⟩ := hNT' A A' φ X hA hA' hAE hφ hX
  obtain ⟨h, Θ', Ψ', D, Φ₀, hd1, hd2, hΦ₀, hD, hid⟩ :=
    hEA hM a ε r hL F K A' X θ B Φ hA' hX hInd hB hBΦ hSmallSpreadSmallDefect (pv (F := F) w)
  have hζ : ∀ j, (ζ j).n = φ.n * 1 := fun j => by
    have := ((hTen j).1 (pv (F := F) w)).1
    rw [this, (hc j).2.2.2]
  have hΦn : Φ.n = Module.finrank F K * φ.n := by
    rw [(hSum (pv (F := F) w)).1]
    simp only [hζ, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hI1 := hInd.1 (pv (F := F) w) Unit (uniquePlaceFiberEquivUnit w hal) (fun _ => e) (fun _ => heO)
  have hI1' : WD.IsInd (ι := Unit) (fun _ => e) (fun _ => X.fin w) (θ.fin (pv (F := F) w)) := hI1
  have hI2 := isInd_in hXn e _ _ (isInd_out h e _ _ hI1')
  have hT2 : ∀ j, (φ.fin (pv (F := F) w)).IsTensorProductWD ((hc j).2.2.2 ▸ (c j).fin (pv (F := F) w) : WD _ 1)
      ((ζ j).fin (pv (F := F) w)) := fun j => isTen_mid (hc j).2.2.2 _ _ _ ((hTen j).1 (pv (F := F) w))
  exact ⟨hXn, Φ.n, hΦn, _, Θ', _, Ψ', fun j => (ζ j).n, hζ, fun j => (ζ j).fin (pv (F := F) w), D, Φ₀, hI2, hT2,
    hSum _, hd1, hd2, hΦ₀, hD, hid⟩

end ArtinGaloisProofs.stepCond2
