import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e51
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL ArtinGalois.AbelianUnramifiedComparison ArtinGalois.FamilyRanksAndTraces
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

theorem deg_over (hDeg : Deg) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over ∧
      e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
      (lf w).q = (lf v).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  subst hv
  obtain ⟨⟨e, he⟩, h2⟩ := hDeg F K w
  exact ⟨e, he, h2 e he⟩

theorem mult_res_two {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃ w, e.Im w' w) {a c d : ℕ} (hac : a = c) (had : a = d)
    (V : WD x a) (R : WD y c) (R' : WD y d) (h1 : WD.IsRes e (hac ▸ V : WD x c) R)
    (h2 : WD.IsRes e (had ▸ V : WD x d) R') (μ : y.W →* ℂˣ) : mult R μ = mult R' μ :=
  mult_res_cast e hs rfl hac had V V R R' 1 (fun w => by simp) h1 h2 μ

theorem local_iso_induced_on_weilGroup (hM : Main) (hB : Base) (hO : Ops) (hWDa : WDa) (hWDe : WDe) (hDeg : Deg) (hFl : PrescribedLocalFields) (hC : ComparisonOverAbelianTotallyReal)
    (hR : Ranks) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (K : Fld) [NumberField K]
    (l : RamanujanSelberg.Pl ℚ) (σ : RamanujanSelberg.Form K) (P : RamanujanSelberg.RealIsobaricSum ℚ) (φ : Fam K) (φ₀ X₀ : Fam ℚ) (hTow : HasTowerBaseChanges σ)
    (hl : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = l → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Abel (φ.fin w))
    (hσ : OfForm r σ φ) (hWI : WeakInd σ P) (hInd : Ind φ φ₀) (hX₀ : OfSum r P X₀) :
    ∃ h : X₀.n = φ₀.n, ∃ M : GL (Fin φ₀.n) ℂ,
      ∀ w, (φ₀.fin l).ρ w * M.val = M.val * (h ▸ X₀.fin l : WD (lf l) φ₀.n).ρ w := by
  have hPs : IsSum P := (hB.dict ℚ K).2.2.1 σ P hWI
  have hC0 := (hM.comp a ε r hL ℚ P hPs.2).2 X₀ hX₀
  have hn : X₀.n = φ₀.n := by
    rw [hC0.1, hWI.2.2.1, hR.1 ℚ K φ φ₀ hInd, ← hσ.1, mul_comm]
  have hs : ∀ {y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext (lf l) y) (w' : y.W), ∃ w, e.Im w' w :=
    fun e w' => (hM.llc.2.1.2.1 _ _ e w').exists
  haveI := finite_over (K := K) l
  set ι := {w : RamanujanSelberg.Pl K // w.under (𝓞 ℚ) = l}
  let eqv : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  have hex : ∀ i, ∃ e : LocalCorrespondence.Ext (lf l) (lf (eqv i).1), e.Over ∧
      e.deg = (eqv i).1.asIdeal.ramificationIdx (𝓞 ℚ) * (eqv i).1.asIdeal.inertiaDeg (𝓞 ℚ) ∧
      (lf (eqv i).1).q = (lf l).q ^ (eqv i).1.asIdeal.inertiaDeg (𝓞 ℚ) :=
    fun i => deg_over hDeg (eqv i).1 l (eqv i).2
  choose e he using hex
  have hII : WD.IsInd e (fun i => φ.fin (eqv i).1) (φ₀.fin l) := hInd.1 l (Fin (Nat.card ι)) eqv e fun i => (he i).1
  have hAU : ∀ i, Abel (φ.fin (eqv i).1) ∧ Unram (e i) := by
    intro i
    refine ⟨(hl _ (eqv i).2).2, ?_⟩
    unfold Unram
    rw [(he i).2.1, (hl _ (eqv i).2).1, one_mul, (he i).2.2]
  have htr : (φ₀.fin l).tr = (hn ▸ X₀.fin l : WD (lf l) φ₀.n).tr := by
    refine hWDe (lf l) φ₀.n (φ₀.fin l) (hn ▸ X₀.fin l) (Nat.card ι) (fun i => lf (eqv i).1) e φ.n
      (fun i => φ.fin (eqv i).1) hII hAU fun f hf => ?_
    obtain ⟨C, hCnf, hTR, hAb, hCl⟩ := hFl.1 l f hf
    obtain ⟨c, hc⟩ := exists_over (K := C) l
    obtain ⟨e', he'O, he'd, he'q⟩ := deg_over hDeg c l hc
    have hdeg : e'.deg = f := by rw [he'd, (hCl c hc).1, (hCl c hc).2, one_mul]
    refine ⟨lf c, e', ?_, hdeg, fun R R' hRR hRR' μ hμ => ?_⟩
    · unfold Unram; rw [hdeg, he'q, (hCl c hc).2]
    obtain ⟨φC, hφC⟩ := ((hO.1 a ε r hL ℚ C).1 φ₀ φ₀).2.2.2.2
    obtain ⟨XC, hXC⟩ := ((hO.1 a ε r hL ℚ C).1 X₀ X₀).2.2.2.2
    have hmain := hC a ε r hL K C hTR hAb l σ P φ φ₀ X₀ φC XC hTow (fun w hw => (hl w hw).2) hσ hWI hInd hX₀
      hφC hXC c hc μ hμ
    subst hc
    obtain ⟨hnφ, hφf, -⟩ := hφC
    obtain ⟨hnX, hXf, -⟩ := hXC
    rw [mult_res_two e' (hs e') rfl hnφ (φ₀.fin _) R (φC.fin c) hRR (hφf c e' he'O), ← hmain,
      mult_res_two e' (hs e') hn hnX (X₀.fin _) R' (XC.fin c) hRR' (hXf c e' he'O)]
  obtain ⟨h, g, hg⟩ := (hWDa (lf l)).1 φ₀.n φ₀.n (φ₀.fin l) (hn ▸ X₀.fin l) htr
  exact ⟨hn, g, hg⟩

theorem induction_local_global_of_local_facts (hWDa : WDa) (hWDe : WDe) (hDeg : Deg) (hFl : PrescribedLocalFields) (hC : ComparisonOverAbelianTotallyReal) (hR : Ranks) : ArtinGalois.LocalConstantInductionReductions.InductionLemmaOfLocalConstants := by
  intro _ hM hB hO _ hFG hFS h22 hIC _
  intro a ε r hL K E _ _ hE l σ P PE φ φ₀ φ₁ X hTow hl hσ hWI hPE hAE hInd hRes hX u hu μ hμ
  have hPs : IsSum P := (hB.dict ℚ K).2.2.1 σ P hWI
  obtain ⟨X₀, hX₀⟩ := (hM.comp a ε r hL ℚ P hPs.2).1
  have hiso := local_iso_induced_on_weilGroup hM hB hO hWDa hWDe hDeg hFl hC hR hL K l σ P φ φ₀ X₀ hTow hl hσ hWI hInd hX₀
  exact mult_eq_at_places_above_of_induced_iso hM hB hO hFG hFS h22 hIC hL E hE l P PE φ₀ X₀ φ₁ X hPs hX₀ hPE hAE hRes hX hiso u hu μ hμ
end ArtinGaloisProofs.e_e51
