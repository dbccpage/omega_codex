import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.EpsilonInductivity
set_option autoImplicit false
set_option maxHeartbeats 400000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem G_low (hLLC : LocalCorrespondence.LLC) (hC : WeilDeligneDictionary.Conductors) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) :
    ∃ L : ℕ, ∀ (n : ℕ) (V : WD x n) (g : ℤ), HasEpsilonExponent₃ ε x D V.tr g → -((n * L : ℕ) : ℤ) ≤ g := by
  obtain ⟨d, hd⟩ := hC.2.1 x D
  refine ⟨d.natAbs + 1, fun n V g h => ?_⟩
  obtain ⟨f, d', hd', he, -⟩ := cond_form hLLC hC hL D hd V h
  have h1 : -((n : ℤ) * |d|) ≤ n * d := by
    nlinarith [neg_abs_le d, (by positivity : (0 : ℤ) ≤ n)]
  have h2 : (d'.natAbs : ℤ) ≤ n := by exact_mod_cast hd'
  have h3 : d' ≤ d'.natAbs := Int.le_natAbs
  have h5 : (0 : ℤ) ≤ f := by positivity
  push_cast
  nlinarith

theorem G_up (hLLC : LocalCorrespondence.LLC) (hC : WeilDeligneDictionary.Conductors) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n c : ℕ}
    (V : WD x n) (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) {g : ℤ} (h : HasEpsilonExponent₃ ε x D V.tr g) : g ≤ c + n := by
  obtain ⟨d, hd⟩ := hC.2.1 x D
  obtain ⟨f, d', hd', he, key⟩ := cond_form hLLC hC hL D hd V h
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨b, f', hf', e'⟩ := hV Φ hΦ
  have := key Φ hΦ b f' e'
  have h2 : (d'.natAbs : ℤ) ≤ n := by exact_mod_cast hd'
  have h3 : -d' ≤ d'.natAbs := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
  have h4 := (abs_le.mp hf').2
  linarith

theorem fam_tr (hLLC : LocalCorrespondence.LLC) (hA : WDa) (hB : WDb) (hC : WDc) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n m p q : ℕ}
    (oE : WD y 1) (hoE : oE.tr = 1) (I : WD x n) (hI : WD.IsInd (fun _ : Unit => e) (fun _ => oE) I)
    (U : WD x m) (T : WD x p) (hT : T.tr = I.tr * U.tr) (RU : WD y m) (hRU : WD.IsRes e U RU) {k : ℕ}
    (μ : Fin k → WD y 1) (hμ : RU.tr = ∑ i, (μ i).tr) (F : WD x q)
    (hF : WD.IsInd (fun _ : Fin k => e) μ F) : F.tr = T.tr := by
  refine (hA x).2.2.2.2 q p F T fun l X _ => ?_
  obtain ⟨RX, hRX⟩ := exists_of_oneClass ((WeilDeligneDictionary.ops x).2.2.2.2.2.1 y e l X)
  rw [proj hLLC hA hB hC e oE hoE I hI U T hT X RU hRU RX hRX,
    (hC x k q (fun _ => y) (fun _ => e) 1 μ F hF).1 l X (fun _ => RX) fun _ => hRX]
  have := (hA y).2.2.2.1 k 1 l (fun _ => 1) (fun _ => m) μ (fun _ => RU) RX (by simp [hμ])
  simpa using this

end ArtinGaloisProofs.BoundedConductorFiniteness₂
