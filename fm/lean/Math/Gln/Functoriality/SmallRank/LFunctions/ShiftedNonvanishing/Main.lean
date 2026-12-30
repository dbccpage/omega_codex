import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.TrivialDatum
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Main
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.FactorsAtCentre
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Conditional
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.LocalData
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.FromReference
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.ReferenceTheorem
import Gln.Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.PermutingSatakeParameters
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.ConvergenceNonvanishing
import Gln.Functoriality.SmallRank.LFunctions.SplitPlaceEntireness.Main
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ShiftedNonvanishingConditional
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
open UnitaryConverseTheorem UnitaryConverseTheorem.UnitaryConverseAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem shifted_nonvanishing_step (hPk : AveragingDataFromIdentity) (hU : UnitaryLift.Unr E) {ℒ : UnitaryLift.LT E n} (hn : 1 ≤ n) (φ : Datum σ0.S n 0)
    (pk : UnitaryLift.LocalPack m σ0 φ) {χ : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v)}
    (h2 : ∀ v ∉ pk.T, (∀ j, ‖χ v j‖ = 1) ∧
      pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹)
    {s0 ς κ' : ℝ} (hς : 2 ≤ ς) (hs0 : 0 < s0) (hs1 : s0 < 1 / 2)
    (hκ' : 0 ≤ κ') {g : ℂ → ℂ} {kk : Pl E → ℤ} (hAB : SectionSeriesIdentity pk ℒ g kk κ' ς)
    (hOrd : ∀ k : RealSubfieldPlacesOutside σ0.S → ℕ, (∀ v, (k v : ℕ∞) = analyticOrderAt (pk.p v) s0) →
      ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, Ord d g kk s0 (∑ v ∈ pk.T, k v + 1))
    (hN : ∀ 𝒢 : SemilocalUnitaryGroup σ0.S n, CjS σ0.S → ∀ (P : LocalFunctionSpaces σ0.S n) (Q L : ℂ → ℂ) (s0 : ℝ), LocFam P → 0 ≤ s0 →
      s0 < 1 / 2 → Differentiable ℂ Q → Q s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
      DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
      (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
      (s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
      IsEmpty (KernelIdentityFamily P 𝒢 0 (0 + n ^ 2) ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s))) : False := by
  have lp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  choose k r hk dr r0 er using fun v => TemperedForms.fac' (lp v).1 (pk.hp v).2.1 (s0 : ℂ)
  obtain ⟨hLF, hCj, 𝒢, ⟨pkk⟩⟩ := hPk E n κ κ' 0 ς s0 (∑ v ∈ pk.T, k v + 1) ψ m σ0 ℒ φ pk g kk hn hU le_rfl
    (by linarith) hκ' (by rw [abs_of_pos hs0]; linarith) hAB (hOrd k fun v => hk v)
  exact core hU φ pk h2 (by linarith) k r dr r0 er (fun h => (hs0.ne' h).elim)
    (fun Q L => hN 𝒢 hCj (φ.P ψ) Q L s0 hLF hs0.le hs1) ⟨pkk⟩
end UnitaryWhittaker.ShiftedNonvanishingConditional
namespace UnitaryWhittaker
open UnitaryConverseTheorem UnitaryConverseTheorem.UnitaryConverseAssembly ShiftedNonvanishingConditional
theorem lemma58S (h31 : UnitaryZetaEquation) (hPa : TPackS) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hNv : NonvanishingFromIdentity) : Lemma58S := by
  intro n d n0 hn
  obtain ⟨ςN, hςN⟩ := hNv n d 0 (0 + n ^ 2) hn le_rfl (by positivity)
  obtain ⟨ςS, hςS⟩ := h36 n d n0 0 hn le_rfl
  obtain ⟨κN, hκN⟩ := hςN (max (max ςN ςS) 2) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςN ςS) 2) ((le_max_right _ _).trans (le_max_left _ _)) (max κN 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL hI hL2 φ g kk s0 hNice h0 h1 => ?_⟩
  by_contra hcon
  push Not at hcon
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨pk, ⟨χ, hχ⟩, hP2⟩ := hPa E n κ ψ m σ0 ℒ φ s0 hn hU hI hL hL2 e31 h0 h1
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL φ g kk hNice pk
  refine shifted_nonvanishing_step hPk hU hn φ pk (fun v hv => ⟨(hχ v hv).2.2.2.1, (hχ v hv).2.2.2.2⟩) (s0 := s0) (le_max_right _ _)
    h0 h1 (le_max_right _ _) hAB ?_ (fun 𝒢 => hκN (max κN 0) (le_max_left _ _) E σ0.S 𝒢 hd)
  intro k hk ξ hξ
  obtain ⟨dd, hdd⟩ := hP2 ξ hξ
  refine ⟨dd, fun σ 𝒲 z L hT hFE W R hWR => ?_⟩
  have hL0 := hcon σ 𝒲 z L hT hFE
  have o1 : 1 ≤ analyticOrderAt L (1 / 2 + (s0 : ℂ)) := by
    rw [Order.one_le_iff_ne_zero]
    exact (hFE.1.analyticAt _).analyticOrderAt_ne_zero.2 hL0
  have o2 : ∀ v ∈ pk.T, (k v : ℕ∞) ≤ analyticOrderAt (R v) (s0 : ℂ) := fun v hv => by
    rw [hk v]
    exact hdd σ 𝒲 z hT v hv (W v) (hWR v).1 (R v) (hWR v).2.1 (hWR v).2.2
  push_cast
  rw [add_comm (analyticOrderAt L _)]
  exact add_le_add (Finset.sum_le_sum o2) o1
end UnitaryWhittaker
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open AdelicSymplecticBasics (Pl)
open UnitaryLift (V cP orb Split)
theorem infSplit (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] : InfSplit k := by
  classical
  intro hf
  refine AutomorphicTensorProduct.split_infinite k ((hf.biUnion fun v _ => (v.1 : Finset (Pl k)).finite_toSet).subset fun w hw => ?_)
  have hw' : cP w ≠ w := fun e => hw ((UnitaryLift.PsiA.conjPlace_eq_conjPlace k w).trans e)
  refine Set.mem_biUnion (x := orb w) (fun u => ?_) (by simp [orb])
  have hu := u.2
  simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h
  · rw [h]; exact hw'
  · rw [h]; exact fun e => hw' ((AutomorphyLiftingStatement.cPl_cPl w).symm.trans e).symm
end UnitaryWhittaker
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.ShiftedNonvanishingConditional
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData UnitaryConverseTheorem.N UnitaryConverseTheorem.N.B
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem nbS (I : AutomorphicTensorProduct.In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (T : AutomorphicTensorProduct.Types k (2 * n + 1))
    (Y : Isob k) (l : ArithProgressionWeights k) (χ : Hecke k) (ζ : SymplecticTransfer.Pf k T.S → Fin n → ℂ) (φ : AutomorphicTensorProduct.Datum T.S n 0) (n1 : 1 ≤ n)
    (uY : AutomorphicTensorProduct.Unit Y) (rY : rank Y ≤ n) (fχ : Fin0 χ) (sY : ∀ v ∉ T.S, SphI Y v) (ζ0 : ∀ v i, (ζ v i).re = 0)
    (hsat : ∀ v, satI Y v.1 + Multiset.replicate (n - rank Y) 1 = ms fun i => (SymplecticTransfer.qv v.1 : ℂ) ^ (-ζ v i))
    (hφ : IsUnitaryCharacterDatum φ (cz χ ζ)) : Nice T l φ ∧ ∀ (s : ℂ) τ z, TwZ T l τ z → (∀ g L, φ.IsFunctionalEquationContinuation τ g L → L s ≠ 0) →
      ∀ ρ ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ (ρ.f.tw χ) P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f s ≠ 0 := by
  have uχ : UH χ := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order fχ
  set o : CF k := cf (Hecke.one k).cusp one_pos with ho
  have uo : o.f.Unitary := AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one
  set Ys : Isob k := Y + Multiset.replicate (n - rank Y) o with hYs
  have uYs : AutomorphicTensorProduct.Unit Ys := fun ρ m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact uY ρ m
    · rw [Multiset.eq_of_mem_replicate m]; exact uo
  have rYs : ∀ ρ ∈ Ys, ρ.rk ≤ n := fun ρ m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem CF.rk m)).trans rY
    · rw [Multiset.eq_of_mem_replicate m]; exact n1
  have uX : AutomorphicTensorProduct.Unit (twI χ Ys) := fun π m => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary ρ.f χ uχ (uYs ρ hρ)
  have hr : ∀ π ∈ twI χ Ys, π.rk ≤ n := fun π m => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact rYs ρ hρ
  have hc : ∀ v i, Continuous (cz χ ζ v i) ∧ ∀ u, ‖(cz χ ζ v i u : ℂ)‖ = 1 := fun v i =>
    ⟨cont_mul (nu_cont _) (BaseChangeAndInduction.continuous_heckeChar_localChar χ v.1), fun u => by
      show ‖((nu _ (ζ v i) u : ℂˣ) : ℂ) * ((lch χ v.1 u : ℂˣ) : ℂ)‖ = 1
      rw [norm_mul, nu_norm (ζ0 v i), BaseChangeAndInduction.norm_localCharacter_eq_one uχ, one_mul]⟩
  have ho1 : ∀ v, supp (localComponentClass o.f v) = {BaseChangeAndInduction.ch 1} := fun v => by
    show supp (localComponentClass (Hecke.one k).cusp v) = _
    have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
    rw [AutomorphicTensorProduct.InducedTypeExistence.localComponentClass_hecke, l1, (cuspidal_charClass continuous_const).supp]
  have hS : ∀ v : SymplecticTransfer.Pf k T.S, isobaricSupport (twI χ Ys) v.1 = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (cz χ ζ v i) := fun v => by
    rw [support_twist_isobaric I, hYs, sup_add Y _ o v.1 _ (ho1 v.1), sup_eq I (sY v.1 v.2) _ _ (hsat v), Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, twist_charClass, cz]
    exact congrArg BaseChangeAndInduction.ch (MonoidHom.ext fun u => mul_comm _ _)
  obtain ⟨g, κ, H⟩ := UnitaryConverseTheorem.N.B.core I hA hC T l _ uX hr hφ hc hS
  refine ⟨⟨g, κ, fun τ z hz => let ⟨f, h, _⟩ := H τ z hz; ⟨_, h⟩⟩, fun s τ z hz hL ρ hρ P Pd ε f J df lf => ?_⟩
  obtain ⟨f₀, hfe, hf⟩ := H τ z hz
  have e0 := hL _ _ hfe
  have m : cf (ρ.f.tw χ) ρ.2 ∈ twI χ Ys := Multiset.mem_map.2 ⟨ρ, Multiset.mem_add.2 (.inl hρ), rfl⟩
  have nz : f₀ (cf (ρ.f.tw χ) ρ.2) s ≠ 0 := fun e => e0 (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, m, e⟩))
  obtain ⟨P₀, Pd₀, ε₀, J₀, df₀, lf₀⟩ := hf _ m
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have eP : P₀ = P := funext fun v => by
    have d₀ := gammaData_localComponentClass I τ (ρ.f.tw χ) N0 ρ.2 (J₀ v)
    have d := gammaData_localComponentClass I τ (ρ.f.tw χ) N0 ρ.2 (J v)
    rw [← AutomorphicTensorProduct.TensorLocalData.lp_eq (standardAddChar_good v) d₀, AutomorphicTensorProduct.TensorLocalData.lp_eq (standardAddChar_good v) d]
  subst eP
  have d1 : Differentiable ℂ (1 : ℂ → ℂ) := differentiable_const (1 : ℂ)
  have := AutomorphicTensorProduct.Ar.completedLFunction_cross_mul_eq d1 d1 df df₀ lf lf₀ s
  simp only [Pi.one_apply, mul_one] at this
  rwa [this]

theorem exZeta (I : AutomorphicTensorProduct.In) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} (Y : Isob k)
    (hr : rank Y ≤ n) (hs : ∀ v ∉ S, SphI Y v ∧ ∀ α ∈ satI Y v, ‖α‖ = 1) (v : SymplecticTransfer.Pf k S) :
    ∃ ζ : Fin n → ℂ, (∀ i, (ζ i).re = 0) ∧
      satI Y v.1 + Multiset.replicate (n - rank Y) 1 = ms fun i => (SymplecticTransfer.qv v.1 : ℂ) ^ (-ζ i) := by
  set M := satI Y v.1 + Multiset.replicate (n - rank Y) 1
  have c : M.card = n := by simp only [M, Multiset.card_add, card_isobaricSatake_of_spherical I (hs v.1 v.2).1, Multiset.card_replicate]; omega
  have u : ∀ a ∈ M, ‖a‖ = 1 := fun a h => by
    rcases Multiset.mem_add.1 h with h | h
    exacts [(hs v.1 v.2).2 a h, by rw [Multiset.eq_of_mem_replicate h, norm_one]]
  obtain ⟨α, e⟩ : ∃ α : Fin n → ℂ, M = ms α := by
    obtain ⟨l, hl⟩ := Quot.exists_rep M
    have : l.length = n := by rw [← c, ← hl]; rfl
    subst this
    exact ⟨l.get, by rw [← hl, ms, Fin.univ_val_map, List.ofFn_get]; rfl⟩
  have hα : ∀ i, ‖α i‖ = 1 := fun i => u _ (e ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  choose ζ hζ using fun i => QuadraticCharacterInduction.exists_q (ptV k v.1) (c := α i) fun z => by simpa [z] using hα i
  refine ⟨ζ, fun i => ?_, e.trans (congrArg ms (funext fun i => (hζ i).symm))⟩
  have := hα i
  rw [← hζ, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _), ← Real.rpow_zero (SymplecticTransfer.qv (ptV k v.1).v),
    Real.rpow_right_inj (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
  simpa using this
end UnitaryWhittaker.ShiftedNonvanishingConditional
namespace UnitaryWhittaker
theorem nonVanS (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (hU : UnitaryLift.UnramifiedCMComparison) (h00 : AutomorphicTensorProduct.NonVan) (h0 : NonVan0S) : NonVanS := by
  intro k _ _ hk n T Y hn hp hY hr hs
  obtain ⟨κ1, h1⟩ := h00 k hk n T Y hn hp hY hr hs
  obtain ⟨κ0, h0⟩ := h0 k n T hk hn hp
  choose ζ z1 z2 using ShiftedNonvanishingConditional.exZeta I (S := T.S) Y hr hs
  obtain ⟨φ, hφ⟩ := UnitaryConverseTheorem.N.exists_characterDatum k hk n T.S (AutomorphicRepresentationsGL.Hecke.one k) ζ AutomorphicTensorProduct.Sl.fin0_one z1
  refine ⟨max κ0 κ1, fun l hl s0 p0 p1 => ?_⟩
  rcases p0.eq_or_lt with rfl | hpos
  · obtain ⟨χ, τ, f0, t, R⟩ := h1 l fun e => (le_max_right _ _).trans (hl e)
    refine ⟨χ, τ, f0, t, fun ρ m P Pd ε f J df lf => ?_⟩
    simpa using R ρ m P Pd ε f J df lf
  · obtain ⟨N, R⟩ := ShiftedNonvanishingConditional.nbS I AutomorphicTensorProduct.genericClassSegments_holds AutomorphicTensorProduct.irreducibleProductProperties_holds T Y l (AutomorphicRepresentationsGL.Hecke.one k) ζ φ hn hY hr AutomorphicTensorProduct.Sl.fin0_one
      (fun v h => (hs v h).1) z1 z2 hφ
    obtain ⟨τ, z, t, ne⟩ := h0 l (fun e => (le_max_left _ _).trans (hl e)) φ N s0 hpos p1
    exact ⟨AutomorphicRepresentationsGL.Hecke.one k, τ, AutomorphicTensorProduct.Sl.fin0_one, ⟨z, t⟩, R _ τ z t ne⟩
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
theorem nonVan0S' (h58 : Lemma58S) (hE : TEnt) (hUL : UnitaryBaseChange.ULiftK) (hDS : ExistsGenericUnitaryRepLargeStepTwoConst) (hG : EndGlob) (hP : UnitaryLift.StandardAdditiveCharacterExists)
    (hUE : UnitaryLift.UnramifiedCMComparison) (hF : UnitaryLift.UnitaryCuspFamilyBoundExists) (hLF : UnitaryLift.RankinSelbergLocalFactorProperties) (hLi : UnitaryLift.LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : NonVan0S :=
  nonVan0S h58 hE hUL hDS hG hP hUE hF hLF hLi hS fun k _ _ => infSplit k
example : UnitaryConverseTheorem.UnitaryZetaEquation → TPackS → UnitaryConverseTheorem.UnitarySeriesHypotheses → UnitaryConverseTheorem.AveragingDataFromIdentity → UnitaryConverseTheorem.NonvanishingFromIdentity → Lemma58S := lemma58S
example : Lemma58S → TEnt → UnitaryBaseChange.ULiftK → ExistsGenericUnitaryRepLargeStepTwoConst → EndGlob → UnitaryLift.StandardAdditiveCharacterExists → UnitaryLift.UnramifiedCMComparison → UnitaryLift.UnitaryCuspFamilyBoundExists → UnitaryLift.RankinSelbergLocalFactorProperties → UnitaryLift.LocalFactorsLiftProperties → RankinSelbergTheory.Sha →
    (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField.IsCMField k], InfSplit k) → NonVan0S := nonVan0S
example : AutomorphicTensorProduct.In → AutomorphicTensorProduct.Fl → UnitaryLift.UnramifiedCMComparison → AutomorphicTensorProduct.NonVan → NonVan0S → NonVanS := nonVanS
end UnitaryWhittaker
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace ShiftedLocalZetaOrder
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def ShiftedDivisibilityCondition (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (φ : UnitaryLift.Datum σ0.S n b0) (t0 : ℝ) (v : RealSubfieldPlacesOutside σ0.S) (_ : FunctionalsOverPlaces (φ.F v))
    (_ _ : ZZ (φ.F v) → ℂ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1) : Prop :=
  (∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → DvS (ψ.at v.1) (φ.F v) (φ.Z v) b0 t0 p fA fB
theorem shifted_of_existsReferenceLocalPack {φ : UnitaryLift.Datum σ0.S n 0} {t0 : ℝ} {Cand : Set (RealSubfieldPlacesOutside σ0.S)} (hy0 : ∀ (v : RealSubfieldPlacesOutside σ0.S) j, (φ.Z v j).re = 0)
    (hL2 : Lift2 m σ0 ℒ) (h : ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand (ShiftedDivisibilityCondition m σ0 φ t0)) :
    ∃ pk : UnitaryLift.LocalPack m σ0 φ, ShiftedLocalPackageProperty ℒ pk t0 := by
  obtain ⟨pk, -, hχ, hd⟩ := h
  refine ⟨pk, hχ, fun ξ hξ => ?_⟩
  obtain ⟨d, hd⟩ := hd ξ hξ
  refine ⟨d, fun σ 𝒲 z h v hv W hW R hR hZ => ?_⟩
  obtain ⟨e1, e2, Λ, KN, KD, c31, κ, hκ, fB, e3, hx, e4⟩ := hd v hv
  obtain ⟨ec, hf⟩ := e4 σ
  have feh := hf 𝒲 z h
  rw [e1, e2, e3, ec] at hZ
  exact hx ⟨σ, 𝒲, z, h⟩ _ _ ⟨feh.g0, fun hsp hu => hL2 σ 𝒲 z h v.1 hsp (φ.F v) hu (φ.Z v) (hy0 v)⟩ W hW _
    (inv_ne_zero feh.2.2.2.1) R hR (zetaIdentity_of_smul hκ hZ)
theorem y_ne_one {v : V E} {𝔉 : FamilyOverPlaces n v} {χ y : ZZ 𝔉} (hn : ∀ j, ‖χ j‖ = 1) (hy : ∀ j, (y j).re = 0) {t0 : ℝ} (ht : 0 < t0)
    (w : Ov v) (i j : Fin n) : yV 𝔉 χ (fun j => y j + (t0 : ℂ)) w i * yV 𝔉 χ (fun j => y j + (t0 : ℂ)) (cO w) j ≠ 1 := fun e => by
  have h := congrArg norm e
  rw [norm_mul, UnitaryLift.SphericalIntertwiner.norm_satakeParameter hn, UnitaryLift.SphericalIntertwiner.norm_satakeParameter hn, norm_one] at h
  simp only [Complex.add_re, hy, Complex.ofReal_re, zero_add] at h
  have hq := q1 v
  have : residueCardAbove v ^ (-t0) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have p := Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-t0)
  nlinarith
theorem infV {S : Finset (Pl E)} (hI : InfSplit E) : {v : RealSubfieldPlacesOutside S | Split v.1}.Infinite := fun hf => hI (by
  have h : ∀ᶠ v : RealSubfieldPlacesOutside S in cofinite, ¬ Split v.1 := by simpa [eventually_cofinite] using hf
  simpa [eventually_cofinite] using eventually_of_eventually_placesOutside (S := S) (P := fun v => ¬ Split v) h)
end ShiftedLocalZetaOrder
open ShiftedLocalZetaOrder in
theorem tPackS (H : UnitaryLift.Pk.Hyps) : TPackS := by
  intro E _ _ _ n κ ψ m σ0 ℒ φ t0 n1 hU hInf hL hL2 h31 ht0 ht1
  let Cand : Set (UnitaryLift.RealSubfieldPlacesOutside σ0.S) := {v | UnitaryLift.Odd (ψ.at v.1) ∧ UnitaryLift.Split v.1 ∧ UnitaryLift.IsUnramifiedFamily (φ.F v) ∧ ∃ χ, UnitaryLift.IsSat (φ.F v) χ ∧
    ∀ w i j, UnitaryLift.yV (φ.F v) χ (fun j => φ.Z v j + (t0 : ℂ)) w i * UnitaryLift.yV (φ.F v) χ (fun j => φ.Z v j + (t0 : ℂ)) (UnitaryLift.cO w) j ≠ 1}
  have hc := (UnitaryLift.Pk.pkCof E σ0.S n 0 φ ψ UnitaryLift.Pk.S_closed).1
  have hy0 : ∀ (v : UnitaryLift.RealSubfieldPlacesOutside σ0.S) j, (φ.Z v j).re = 0 := fun v j => by
    have := φ.bd (v.pf j.1) j.2
    exact abs_nonpos_iff.1 this
  have hCand : Cand.Infinite := by
    refine ((infV hInf).sdiff (eventually_cofinite.1 hc)).mono ?_
    rintro v ⟨hs, hb⟩
    have hb' := not_not.1 hb
    have P := UnitaryLift.Pk.place H n1 hU ψ v.1 (φ.F v)
    obtain ⟨χ, h1, h2⟩ := ((P.2.2.2.2.2.1 hb'.1).2 hb'.2).1
    exact ⟨hb'.1, hs, hb'.2, χ, h1, fun w i j => y_ne_one h2 (hy0 v) ht0 w i j⟩
  have hP : UnitaryLift.Pk.BadPlaceHypotheses (m := m) φ Cand (ShiftedDivisibilityCondition m σ0 φ t0) := by
    refine ⟨fun v Λ hJ KN KD lN lK nK => ?_, fun v hv Λ hJ KN KD lN lK nK hrel => ?_⟩
    · have P := UnitaryLift.Pk.place H n1 hU ψ v.1 (φ.F v)
      obtain ⟨p, gen, lp, p0, hL⟩ := exists_localData_bad_place_shifted t0 ht0.le n1 P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) (hy0 v)
        lN lK nK
      exact ⟨p, gen, lp, p0, hL.mono fun _ _ h _ => h⟩
    · have P := UnitaryLift.Pk.place H n1 hU ψ v.1 (φ.F v)
      obtain ⟨ho, hs, hu, χ, h1, h2⟩ := hv
      exact lp_splitUnramifiedCandidates t0 P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) ho hu hs P.2.2.2.2.2.1
        (H.ms E n v.1 (ψ.at v.1) n1 P.1 (φ.F v) ⊥) h1 h2 lN lK nK hrel
  exact shifted_of_existsReferenceLocalPack hy0 hL2 (UnitaryLift.Pk.exists_referenceLocalPack H φ n1 le_rfl hU hL h31 hCand hP)
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
open UnitaryLift
theorem shifted_local_global_data_holds : TPackS := tPackS ⟨tOK, UnitaryLift.iwasawaPropertiesAll_holds, tFlat, casselmanShalikaFamiliesAll_holds, sec, rat, spherical_intertwining_factor, local_zeta_integral_rational, local_zeta_integral_spherical_section, unramified_zeta_integral_formula, g24, unr',
  _root_.UnitaryConverseTheorem.tComp endGlob_all, tNV_all UnitaryLift.loc RankinSelbergTheory.Main.js, sphOne, tw⟩
theorem shifted_nonvanishing_holds : Lemma58S := lemma58S (unitaryZetaEquation_holds UnitaryLift.loc RankinSelbergTheory.Main.js) shifted_local_global_data_holds
  (zeta_integral_main_theorem_of_parts UnitaryLift.loc RankinSelbergTheory.Main.js _root_.UnitaryConverseTheorem.t34 _root_.UnitaryConverseTheorem.t35 (_root_.UnitaryConverseTheorem.t36 (_root_.UnitaryConverseTheorem.tLoc UnitaryLift.iwasawaPropertiesAll_holds ext))) (_root_.UnitaryConverseTheorem.averagingDataFromIdentity_of_local_inputs UnitaryLift.iwasawaPropertiesAll_holds ext tOK) _root_.UnitaryConverseTheorem.nonvanishingFromIdentity_holds
theorem nonVanS_all (h : UnitaryBaseChange.ULiftK) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) : NonVanS := nonVanS I F tUnrE (_root_.UnitaryConverseTheorem.nonVanU h I F)
  (nonVan0S' shifted_nonvanishing_holds (tEnt RankinSelbergTheory.Main.sha (tFam' RankinSelbergTheory.Main.sha)) h existsGenericUnitaryRepLargeStep' endGlob_all tPsi tUnrE (tFam' RankinSelbergTheory.Main.sha) tLF
    (UnitaryLift.lift RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.h2) RankinSelbergTheory.Main.sha)
end UnitaryWhittaker
end
