import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.GenericLocalFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.ArchimedeanFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.ArchimedeanBlockData
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.TateProduct
import Gln.Functoriality.Statements.AutomorphicForms.SolubleTransfers.Part01
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

def IsNiceTwist (C0 : ℂ) {k : Fld} [NumberField k] (U : Finset (AutomorphicTensorProduct.Pl k)) (η : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  ∃ E Ed Λ : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly E ∧ RankinSelbergTheory.Poly Ed ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 3 ≤ s.re → HasProd (fun v => (CompletedLFunctionTheory.LF η v s)⁻¹) (E s) ∧
      HasProd (fun v => (CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η) v s)⁻¹) (Ed s)) ∧
    (∀ u ∈ U, ∀ a ∈ η.fin u, ¬ IsUnramifiedIrreducible a.1.1) ∧ (∀ᶠ v in cofinite, ∀ s, CompletedLFunctionTheory.eF 1 η v s = 1) ∧
    (∀ s, E s = Λ s * CompletedLFunctionTheory.LI η s) ∧
    ∀ s, E s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) = C0 * CompletedLFunctionTheory.eI 1 η s * CompletedLFunctionTheory.LI η s * (∏ᶠ v, CompletedLFunctionTheory.eF 1 η v s) * Ed (1 - s)

theorem convK (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pq : CyclicBaseChange.C.SmallParametersDetermined) (hcps : CyclicBaseChange.C.ConverseTheoremEntire) (hAB : ArchimedeanTwistBlockData) {k : Fld} [NumberField k] {n : ℕ} (hn : 2 ≤ n)
    (U : Finset (AutomorphicTensorProduct.Pl k)) (hU : U.Nonempty) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (φ : TotallyRealAndCMFunctoriality.Fam k)
    (hsm : ∀ v, LocalLanglandsCorrespondence.SmP (φ.fin v) ∧ parameterDim (φ.fin v) = n + 1) (hun : ∀ᶠ v in cofinite, Unr (φ.fin v))
    (ω : Hecke k) (hω : UH ω) (hω' : ArchimedeanWhittakerTheory.UHe ω)
    (hcc : ∀ v D, IsLocalDatumOfParameter (ptV k v) (ψv v) (φ.fin v) D → (D.map R).sum = φ.fin v → ccM (D.bind supp) = lch ω v)
    (e : RP k → Fin (n + 1) → ℕ) (l : CP k → Fin (n + 1) → ℤ) (kk : RP k → Fin (n + 1) → ℕ) (c : ArchimedeanWhittakerTheory.Par k (n + 1))
    (hbk : ArchimedeanWhittakerTheory.R.IsDiscreteSeriesBlockData kk) (hpar : CyclicBaseChange.C.BlockParityCondition e kk)
    (hc : ∀ i, (∀ w, |((ArchimedeanWhittakerTheory.R.cn kk c).1 w i).re| < 1 / 2) ∧ ∀ w, |(c.2 w i).re| < 1 / 2)
    (hcZ : ∀ z : IdeleGroup₃ k, (ω.χ (z.1, 1) : ℂ) = ArchimedeanWhittakerTheory.R.cZ e l (ArchimedeanWhittakerTheory.R.bp kk c) z)
    (hre : ∀ w, φ.re w = CyclicBaseChange.C.blockRealParameter (e w) (kk w) (c.1 w)) (hco : ∀ w, φ.co w = CyclicBaseChange.C.prC (l w) (c.2 w))
    (C0 : ℂ) (hC0 : C0 ≠ 0)
    (hnice : ∀ (ρ : Cusp k (Fin n)) (lam : AutomorphicTensorProduct.Pl k → ℂ), TotallyRealFunctoriality.TwS U t ρ lam → IsNiceTwist C0 U (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ)) :
    ∃ (A : AutomorphicTensorProduct.Isob k) (D : ∀ v, Multiset (Cl (ptV k v))), AutomorphicTensorProduct.rank A = n + 1 ∧
      (∀ v, IsLocalDatumOfParameter _ (ψv v) (φ.fin v) (D v) ∧ ((D v).map R).sum = φ.fin v) ∧
      ∀ v ∉ U, isobaricSupport A v = (D v).bind supp ∧ (UnrS (D v) → SphI A v) := by
  have hn0 : 0 < n := by omega
  obtain ⟨𝒲, fam, H⟩ := hAB k n e l kk c ω hn0 hω' hbk hpar hc hcZ
  have exD : ∀ v, ∃ D, IsLocalDatumOfParameter (ptV k v) (ψv v) (φ.fin v) D ∧ (D.map R).sum = φ.fin v :=
    fun v => exists_isD_sum_eq Z (φ.fin v) (SolubleTowers.Cv.ParameterFamilies.gp v) (hsm v).1
  choose D hDD hs using exD
  let φD : CD U (n + 1) := SolubleTowers.Cv.ParameterFamilies.parameterFamilyDatum U (fun v => (hsm v).2) hun hDD
  have hM : ∀ u : AutomorphicTensorProduct.Pl k, ∃ (C : ℂ) (f : ℤ), C ≠ 0 ∧ ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → (t u).In ρ l →
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV k u) _ ρ) (φ.fin u)) s = C * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f :=
    fun u => mono_at Z u (φ.fin u) (t u) hn0
  choose C f hC hmon using hM
  have pc : ∀ v : AutomorphicTensorProduct.Pl k, CompletedLFunctionTheory.scaledAddChar 1 v = ψv v := fun v => by
    simp [CompletedLFunctionTheory.scaledAddChar, ψv]
  have nice : CyclicBaseChange.C.NiceX t φD 𝒲 3 := by
    refine ⟨C0 * ∏ u ∈ U, C u, f, mul_ne_zero hC0 (Finset.prod_ne_zero_iff.2 fun u _ => hC u), fun ρ lam hTw => ?_⟩
    obtain ⟨E, Ed, Λ, dE, dEd, pE, pEd, dΛ, hpr, hnu, hε1, hEΛ, hFE⟩ := hnice ρ lam hTw
    obtain ⟨e', l', k', c', a, a', bk', par', -, hpR, hpC, hTg, hX, hI, hord⟩ := H ρ hTw.1
    set η := CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ with hη
    have G := fun v => BaseChangeAndInduction.Main.glob k n ρ v hn0
    have hLF : ∀ v s, CompletedLFunctionTheory.LF η v s = ParameterLFactorInv (tenP (rec' (ptV k v) _ (ρ.loc v)) (φ.fin v)) s := fun v s => rfl
    have hLFd : ∀ v s, CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η) v s = ParameterLFactorInv (dualP (tenP (rec' (ptV k v) _ (ρ.loc v)) (φ.fin v))) s :=
      fun v s => rfl
    have heF : ∀ v s, CompletedLFunctionTheory.eF 1 η v s = epsPsi _ (ψv v) (tenP (rec' (ptV k v) _ (ρ.loc v)) (φ.fin v)) s := fun v s => by
      simp only [CompletedLFunctionTheory.eF, pc]; rfl
    refine ⟨a, a', E, Ed, hX, hI, ?_, dE, pE, dEd, pEd, fun P Pd ε hl => ⟨fun s hs2 => ?_, ?_⟩⟩
    ·
      intro s h1 h2
      rw [hord s, ← LI_tenF_eq_iLP pq ρ φ e l kk c hre hco]
      have e1 : E = Λ * CompletedLFunctionTheory.LI η := funext hEΛ
      rw [e1, analyticOrderAt_mul (dΛ.analyticAt s) ((differentiable_LI η).analyticAt s)]
      exact le_add_self
    ·
      have LL := fun v (hv : v ∉ U) => loc_gen Z (SolubleTowers.Cv.ParameterFamilies.gp v) (hDD v) (hs v) (ρ.loc v) hn0 (G v).1 (G v).2.1
        (P v) (Pd v) (ε v) (hl v hv) s
      have one : ∀ u ∈ U, CompletedLFunctionTheory.LF η u s = 1 ∧ CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η) u s = 1 := fun u hu =>
        L_one (hnu u hu) s
      refine ⟨?_, ?_⟩
      · have := SolubleTowers.Cv.ParameterFamilies.sub_hp (a := fun v => (CompletedLFunctionTheory.LF η v s)⁻¹) (U := U) (fun u hu => by show (CompletedLFunctionTheory.LF η u s)⁻¹ = 1; rw [(one u hu).1, inv_one]) (hpr s hs2).1
        refine this.congr_fun ?_
        intro v; rw [hLF]; exact congrArg (·⁻¹) (LL v.1 v.2).1
      · have := SolubleTowers.Cv.ParameterFamilies.sub_hp (a := fun v => (CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η) v s)⁻¹) (U := U)
          (fun u hu => by show (CompletedLFunctionTheory.LF (CompletedLFunctionTheory.dualF η) u s)⁻¹ = 1; rw [(one u hu).2, inv_one]) (hpr s hs2).2
        refine this.congr_fun ?_
        intro v; rw [hLFd]; exact congrArg (·⁻¹) (LL v.1 v.2).2.1
    ·
      have hfin := Filter.eventually_cofinite.1 hε1
      set B : Finset (AutomorphicTensorProduct.Pl k) := U ∪ hfin.toFinset with hBd
      have hB : ∀ v ∉ B, ∀ s, CompletedLFunctionTheory.eF 1 η v s = 1 := fun v hv => by
        by_contra h
        exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
      have hUB : U ⊆ B := Finset.subset_union_left
      have hUe : ∀ u ∈ U, ∀ s, CompletedLFunctionTheory.eF 1 η u s = C u * (lam u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u := fun u hu s => by
        rw [heF]; exact hmon u (ρ.loc u) (lam u) (G u).1 (hTw.2 u hu) s
      have hOe : ∀ s, ∀ v : {v // v ∉ U}, ((φD.D v.1).map fun a => ε v.1 a s).prod = CompletedLFunctionTheory.eF 1 η v.1 s := fun s v => by
        rw [heF]
        exact (loc_gen Z (SolubleTowers.Cv.ParameterFamilies.gp v.1) (hDD v.1) (hs v.1) (ρ.loc v.1) hn0 (G v.1).1 (G v.1).2.1 (P v.1) (Pd v.1)
          (ε v.1) (hl v.1 v.2) s).2.2
      have a'0 : a' ≠ 0 := fun h => hI.2.2.2 0 (by simp) (by rw [h]; rfl)
      have nzb := TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hI.2.1 a'0
      have dL : Differentiable ℂ fun s => CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) :=
        (differentiable_LI _).comp ((differentiable_const _).sub differentiable_id)
      have L0 : (fun s => CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s)) ≠ 0 := fun h => LI_ne_zero (CompletedLFunctionTheory.dualF η) (funext fun z => by
        have := congrFun h (1 - z); simpa using this)
      have nzL := TotallyRealFunctoriality.InductionCentralCharacter.nz_ev dL L0
      filter_upwards [hTg, archId ρ φ e l kk c e' l' k' c' hbk hpar bk' par' hre hco hpR hpC, nzb, nzL] with s h1 h2 h3 h4
      have fe := hFE s
      have spl := SolubleTowers.Cv.ParameterFamilies.fin_split (fun v => CompletedLFunctionTheory.eF 1 η v s) B U hUB (fun v hv => hB v hv s)
      have eQ : (∏ᶠ v : {v // v ∉ U}, ((φD.D v.1).map fun a => ε v.1 a s).prod) = ∏ v ∈ B \ U, CompletedLFunctionTheory.eF 1 η v s := by
        rw [← spl.1]; exact finprod_congr fun v => hOe s v
      have eU : (∏ u ∈ U, CompletedLFunctionTheory.eF 1 η u s) = (∏ u ∈ U, C u) * ∏ u ∈ U, (lam u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun u hu => hUe u hu s
      have fe' : E s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) = C0 * CompletedLFunctionTheory.eI 1 η s * CompletedLFunctionTheory.LI η s *
          (((∏ u ∈ U, C u) * ∏ u ∈ U, (lam u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) * ∏ v ∈ B \ U, CompletedLFunctionTheory.eF 1 η v s) * Ed (1 - s) := by
        rw [fe, spl.2, eU]
      have key : CompletedLFunctionTheory.eI 1 η s * CompletedLFunctionTheory.LI η s * a' s = a s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) := by
        have e2 : CompletedLFunctionTheory.eI 1 η s * CompletedLFunctionTheory.LI η s / CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η) (1 - s) = a s / a' s := h2.trans h1.symm
        field_simp at e2
        linear_combination e2
      show E s * a' s = ((C0 * ∏ u ∈ U, C u) * ∏ u ∈ U, (lam u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) * a s *
        (∏ᶠ v : {v // v ∉ U}, ((φD.D v.1).map fun a => ε v.1 a s).prod) * Ed (1 - s)
      rw [eQ]
      apply mul_right_cancel₀ h4
      linear_combination a' s * fe' + C0 * (((∏ u ∈ U, C u) * ∏ u ∈ U, (lam u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) *
        ∏ v ∈ B \ U, CompletedLFunctionTheory.eF 1 η v s) * Ed (1 - s) * key
  obtain ⟨A, hrk, hA⟩ := hcps k n U t φD ω 𝒲 3 hn hU hω
    (fun v _ => ⟨(hDD v).2.2.1, hcc v (D v) (hDD v) (hs v)⟩) fam nice
  exact ⟨A, D, hrk, fun v => ⟨hDD v, hs v⟩, hA⟩

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
