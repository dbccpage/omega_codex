import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.ArchimedeanSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicAdmissibilityWeights
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut
open LocalCorrespondence (lf)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sum_right {x : LocalCorrespondence.LF} {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : Fin k → ℂ}
    {U U' : LocalCorrespondence.WD x n} (hU : U.Iso U') (h : LocalCorrespondence.WD.IsSum V s U) : LocalCorrespondence.WD.IsSum V s U' := by
  obtain ⟨X, h1, h2⟩ := hU
  obtain ⟨hn, j, hj, hw⟩ := h
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.map_iSup, hj, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit)
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, (hw i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, (hw i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem sum_cast {x : LocalCorrespondence.LF} {k m : ℕ} {d d' : Fin k → ℕ} (hd : ∀ i, d i = d' i) (hn : n = m)
    {V : ∀ i, LocalCorrespondence.WD x (d i)} {V' : ∀ i, LocalCorrespondence.WD x (d' i)} {U : LocalCorrespondence.WD x n} {U' : LocalCorrespondence.WD x m} {s : Fin k → ℂ}
    (hV : ∀ i, (V' i).Iso (hd i ▸ V i)) (hU : U'.Iso (hn ▸ U)) (h : LocalCorrespondence.WD.IsSum V s U) :
    LocalCorrespondence.WD.IsSum V' s U' := by
  subst hn
  obtain rfl : d = d' := funext hd
  exact sum_right (ArtinGaloisProofs.e_comp.iso_symm hU) (ArtinGaloisProofs.e_comp.sum_iso hV h)

theorem rec_any (hLLC : LocalCorrespondence.LLC) {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hL' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {π : AutomorphicRepresentation.Rep F n} {φ : AutomorphicRepresentation.Fam F n} (h : π.Rec r φ) : π.Rec r' φ := by
  refine ⟨fun v => ?_, h.2⟩
  obtain ⟨σ, h1, h2⟩ := h.1 v
  exact ⟨σ, h1, ArtinGaloisProofs.e_comp.iso_trans (hLLC.2.2.2.2.2.1 a' ε' r' a ε r hL' hL _ n σ) h2⟩

theorem ofForm_any (hLLC : LocalCorrespondence.LLC) {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hL' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : OfForm r' f φ := by
  obtain ⟨e, π, ψ, hπ, hr, hX⟩ := h
  exact ⟨e, π, ψ, hπ, rec_any hLLC hL hL' hr, hX⟩

theorem unitary_of {π : AutomorphicRepresentation.Rep F n} (h : π.HasCentralExponent₃ 0) : π.Unitary := fun z => by
  obtain ⟨c, hc, hc'⟩ := h z
  exact ⟨c, by simpa using hc, hc'⟩

theorem expo_zero_of_unitary {π : AutomorphicRepresentation.Rep F n} (h : π.Unitary) : π.HasCentralExponent₃ 0 := fun z => by
  obtain ⟨c, hc, hc'⟩ := h z
  exact ⟨c, by simpa using hc, hc'⟩

theorem ae_roots (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {π : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) (hu : π.Unitary) {φ : AutomorphicRepresentation.Fam F n} (hr : π.RecFin r φ) :
    ∀ᶠ v in cofinite, (φ.fin v).Unr :=
  ((hfl F).1 n π hc hu).2.1.mono fun v hv => (hsat a ε r hL F n π φ hr v).1.2 hv

theorem sum_of (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hE : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink) (hLLC : LocalCorrespondence.LLC)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (ψ : AutomorphicRepresentation.Fam F n)
    (hA : AutomorphicRepresentation.Automorphic r (fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) ψ {0}) :
    ∃ (S : RamanujanSelberg.RealIsobaricSum F) (θ : Fam F) (h : n = θ.n), IsSameParameterFamily θ (h ▸ ψ) ∧ S.Unitary ∧ S.rank = n ∧
      (∀ (a' : LocalCorrespondence.ArtinMapFamily) (ε' : LocalCorrespondence.EpsilonFactorFunction) (r' : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a' ε' r' → OfSum r' S θ) ∧
      (∀ᶠ v in cofinite, (ψ.fin v).Unr) ∧
      ∀ᶠ v in cofinite, ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → S.HasIsobaricSatakeParameters v ((ψ.fin v).ρ Φ).charpoly.roots := by
  obtain ⟨k, m, σ, x, hn, P, ⟨⟨φ, hcr, hsum, heq⟩, hx⟩, hx0, -, -, hPR⟩ := hA
  subst hn
  have hx0' : ∀ i, x i = 0 := fun i => by simpa using hx0 i
  have hu : ∀ i, (σ i).Unitary := fun i => unitary_of (hx0' i ▸ hx i)
  choose hcusp hall g hgV hg0 hgs using fun i => ((hfl F).1 (m i) (σ i) (hcr i).1 (hu i))
  let f : Fin k → RamanujanSelberg.Form F := fun i => ⟨m i, (hcr i).1.1, g i, hcusp i (g i) (hgV i) (hg0 i)⟩
  have hrep : ∀ i, RepOf (f i) (σ i) := fun i =>
    ⟨(hcr i).1, hu i, (hall i).mono fun v ⟨b, hb⟩ => ⟨b, hgs i v b hb, hb⟩⟩
  have hunr : ∀ᶠ v in cofinite, ∀ i, ((φ i).fin v).Unr :=
    eventually_all.2 fun i => ae_roots hfl hsat hL (hcr i).1 (hu i) (hcr i).2.1
  have hcc : ∀ i, HasConjugateParameters₂ (φ i) := fun i => hasConjugateParameters_of_cuspidal L2 hL (σ i) (hcr i).1 (φ i) (hcr i).2
  have hun : ∀ᶠ v in cofinite, (ψ.fin v).Unr := hunr.mono fun v hv => ArtinGaloisProofs.e_comp.sum_unr (hsum v) hv
  choose θi hh hXi using fun i => mkFam hE (φ i) (σ i) (hcr i).2.2 (ae_roots hfl hsat hL (hcr i).1 (hu i) (hcr i).2.1) (hcc i)
  obtain ⟨θ, h, hX⟩ := mkFam hE ψ P hPR.2 hun (cc_sum ψ P hPR.2 φ σ (fun i => (hcr i).2.2) heq hcc)
  let S : RamanujanSelberg.RealIsobaricSum F := ⟨k, f, fun _ => 0⟩
  refine ⟨S, θ, h, hX, fun i => rfl, rfl, fun a' ε' r' hL' => ⟨θi, fun i => ?_, fun v => ?_, ?_⟩, hun, ?_⟩
  · exact ofForm_any hLLC hL hL' ⟨hh i, σ i, φ i, hrep i, (hcr i).2, hXi i⟩
  · have e : (fun i => ((S.x i : ℝ) : ℂ)) = (0 : Fin k → ℂ) := funext fun i => Complex.ofReal_zero
    rw [e]
    exact sum_cast hh h (fun i => family_finite_iso (hh i) (hXi i) v) (family_finite_iso h hX v) (hsum v)
  · obtain ⟨h1, h2⟩ := inf_sum ψ φ θ θi h hh hX hXi heq
    refine ⟨fun w hw => (h1 w hw).trans ?_, fun w hw => (h2 w hw).trans ?_⟩ <;>
      exact Finset.sum_congr rfl fun i _ => by simp [S]
  · filter_upwards [hunr, eventually_all.2 hall] with v hv hb Φ hΦ
    refine ⟨fun i => (((φ i).fin v).ρ Φ).charpoly.roots, fun i => ?_, ?_⟩
    · obtain ⟨b, hb⟩ := hb i
      have := (hsat a ε r hL F (m i) (σ i) (φ i) (hcr i).2.1 v).2 b hb Φ hΦ
      show RamanujanSelberg.Sat v (g i) (((φ i).fin v).ρ Φ).charpoly.roots
      rw [this]
      exact hgs i v b hb
    · rw [roots_sum (fun i => (φ i).fin v) (ψ.fin v) (hsum v) hv Φ]
      exact Finset.sum_congr rfl fun i _ => by simp [S]

end ArtinGaloisProofs.CyclicAdmissibilityWeights
