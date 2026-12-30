import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def tDat (S : Finset (Pl E)) (n : ℕ) (t : ℝ) : Datum S n 0 where
  fam w := TemperedForms.trivFam n w.1
  z _ _ := (t : ℂ) * Complex.I
  lang _ _ _ _ := le_rfl
  bd _ _ := by simp
  unr := .of_forall fun _ => ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩
theorem tDat_y {S : Finset (Pl E)} (t : ℝ) (v : RealSubfieldPlacesOutside S) (w : Ov v.1) (i : Fin n) :
    yV ((tDat S n t).F v) 1 ((tDat S n t).Z v) w i = (SymplecticTransfer.qv w.1 : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  simp [yV, SymplecticTransfer.Fam.y, zc, UnitaryLift.Datum.Z, tDat]
theorem good_t : ∃ t : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ k : ℤ, t * Real.log N ≠ Real.pi * k := by
  have hc : (Set.range fun p : ℕ × ℤ => Real.pi * p.2 / Real.log p.1).Countable := Set.countable_range _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ Set.range fun p : ℕ × ℤ => Real.pi * p.2 / Real.log p.1 := by
    by_contra! h
    exact Cardinal.not_countable_real (by rwa [Set.eq_univ_of_forall h] at hc)
  refine ⟨t, fun N hN k e => ht ⟨(N, k), ?_⟩⟩
  have : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  simp only
  rw [← e]
  field_simp
theorem prod_ne {t : ℝ} (ht : ∀ N : ℕ, 2 ≤ N → ∀ k : ℤ, t * Real.log N ≠ Real.pi * k) (w : Pl E) :
    (SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I)) * (SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I)) ≠ 1 := by
  have hq : SymplecticTransfer.qv w = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := rfl
  have h2 : 2 ≤ Ideal.absNorm w.asIdeal := by
    have := SymplecticTransfer.two_le_residueCard₃ w; rw [hq] at this; exact_mod_cast this
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  rw [← Complex.cpow_add _ _ q0, Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ w).le]
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have := congrArg Complex.im hk
  simp at this
  apply ht _ h2 (-k)
  rw [← hq]
  push_cast
  nlinarith [Real.pi_pos]
theorem conjPlace_injective₃ : Function.Injective (cP : Pl E → Pl E) := fun a b h => by
  have := congrArg cP h
  simpa [AutomorphyLiftingStatement.cPl_cPl] using this
open Classical in
theorem tDat_inf (ψ : UnitaryLift.UnramifiedTraceCharacter E) (S : Finset (Pl E)) (n : ℕ) {t : ℝ}
    (ht : ∀ N : ℕ, 2 ≤ N → ∀ k : ℤ, t * Real.log N ≠ Real.pi * k) : UnitaryLift.InfGood ψ (tDat S n t) := by
  intro hfin
  apply UnitaryTraceComparison.Gl.split_inf E
  refine Set.Finite.subset ((S.finite_toSet.union (S.finite_toSet.preimage conjPlace_injective₃.injOn)).union
    (hfin.biUnion fun v _ => v.1.1.finite_toSet)) fun w hw => ?_
  by_contra hw'
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, not_or, not_exists] at hw'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
  have hw : cP w ≠ w := hw
  have mo : ∀ u, u ∈ (UnitaryLift.orb w).1 ↔ u = w ∨ u = cP w := fun u => by
    simp [UnitaryLift.orb]
  refine h3 ⟨UnitaryLift.orb w, fun u hu => ?_⟩ ⟨fun u => ?_, fun _ => ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩,
    1, fun _ _ _ _ => ?_, fun w' i j => ?_⟩ ?_
  · rcases (mo u).1 hu with rfl | rfl
    · exact h1
    · exact h2
  · rcases (mo u.1).1 u.2 with h | h <;> rw [h]
    · exact hw
    · simpa [UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] using hw.symm
  · exact (MonoidHom.one_apply _).trans (one_smul ℂ _).symm
  · rw [tDat_y, tDat_y, show (cO w').1 = cP w'.1 from rfl, UnitaryConverseTheorem.qv_conjPlace₂]
    exact prod_ne ht _
  · simp [UnitaryLift.orb]
end UnitaryConverseTheorem.UnitaryConverseAssembly
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.UnitaryConverseAssembly
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc Datum RealSubfieldPlacesOutside ZZ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ : ℝ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : UnitaryLift.Sigma0 ψ n κ}
theorem step (hPk : AveragingDataFromIdentity) (hU : UnitaryLift.Unr E) {ℒ : UnitaryLift.LT E n} (hn : 1 ≤ n) (φ : Datum σ0.S n 0)
    (pk : UnitaryLift.LocalPack m σ0 φ) (hP : pk.LocalPropertiesAtZero ℒ) {s0 ς κ' : ℝ} (hς : 2 ≤ ς) (hs0 : 0 ≤ s0) (hs1 : s0 < 1 / 2)
    (hκ' : 0 ≤ κ') {g : ℂ → ℂ} {kk : Pl E → ℤ} (hAB : SectionSeriesIdentity pk ℒ g kk κ' ς)
    (hOrd : ∀ k : RealSubfieldPlacesOutside σ0.S → ℕ, (∀ v, (k v : ℕ∞) = analyticOrderAt (pk.p v) s0) →
      ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, Ord d g kk s0 (∑ v ∈ pk.T, k v + 1))
    (hfreq : s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖∏' v, pk.ℓA v x‖)
    (hN : ∀ 𝒢 : SemilocalUnitaryGroup σ0.S n, CjS σ0.S → ∀ (P : LocalFunctionSpaces σ0.S n) (Q L : ℂ → ℂ) (s0 : ℝ), LocFam P → 0 ≤ s0 →
      s0 < 1 / 2 → Differentiable ℂ Q → Q s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
      DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
      (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
      (s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
      IsEmpty (KernelIdentityFamily P 𝒢 0 (0 + n ^ 2) ς κ' (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s))) : False := by
  obtain ⟨⟨χ, hχ⟩, -⟩ := hP
  have h2 : ∀ v ∉ pk.T, (∀ j, ‖χ v j‖ = 1) ∧
      pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹ := fun v hv =>
    ⟨(hχ v hv).2.2.2.1, (hχ v hv).2.2.2.2⟩
  have lp := fun v : RealSubfieldPlacesOutside σ0.S => LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) (pk.hp v).1
  choose k r hk dr r0 er using fun v => TemperedForms.fac' (lp v).1 (pk.hp v).2.1 (s0 : ℂ)
  obtain ⟨hLF, hCj, 𝒢, ⟨pkk⟩⟩ := hPk E n κ κ' 0 ς s0 (∑ v ∈ pk.T, k v + 1) ψ m σ0 ℒ φ pk g kk hn hU le_rfl
    (by linarith) hκ' (by rw [abs_of_nonneg hs0]; linarith) hAB (hOrd k fun v => hk v)
  exact core hU φ pk h2 (by linarith) k r dr r0 er hfreq
    (fun Q L => hN 𝒢 hCj (φ.P ψ) Q L s0 hLF hs0 hs1) ⟨pkk⟩
theorem lemma58 (h31 : UnitaryZetaEquation) (hPa : StPack) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hNv : NonvanishingFromIdentity) : UnitaryLift.Lemma58 := by
  intro n d n0 hn
  obtain ⟨ςN, hςN⟩ := hNv n d 0 (0 + n ^ 2) hn le_rfl (by positivity)
  obtain ⟨ςS, hςS⟩ := h36 n d n0 0 hn le_rfl
  obtain ⟨κN, hκN⟩ := hςN (max (max ςN ςS) 2) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςN ςS) 2) ((le_max_right _ _).trans (le_max_left _ _)) (max κN 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL φ g kk hNice hIG hAs => ?_⟩
  by_contra hcon
  push Not at hcon
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨pk, hP⟩ := (hPa E n κ ψ m σ0 ℒ hn hU hL e31).2 φ hIG
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL φ g kk hNice pk
  obtain ⟨⟨χ, hχ⟩, hP2⟩ := id hP
  refine step hPk hU hn φ pk hP (s0 := 0) (le_max_right _ _) le_rfl (by norm_num) (le_max_right _ _) hAB
    ?_ ?_ (fun 𝒢 => hκN (max κN 0) (le_max_left _ _) E σ0.S 𝒢 hd)
  · intro k hk ξ hξ
    obtain ⟨dd, hdd⟩ := hP2 ξ hξ
    refine ⟨dd, fun σ 𝒲 z L hT hFE W R hWR => ?_⟩
    have hL0 : L (1 / 2) = 0 := hcon σ 𝒲 z L hT hFE
    have o1 : 1 ≤ analyticOrderAt L (1 / 2 + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero, Order.one_le_iff_ne_zero]
      exact (hFE.1.analyticAt _).analyticOrderAt_ne_zero.2 hL0
    have o2 : ∀ v ∈ pk.T, (k v : ℕ∞) ≤ analyticOrderAt (R v) ((0 : ℝ) : ℂ) := fun v hv => by
      rw [hk v, Complex.ofReal_zero]
      exact hdd σ 𝒲 z hT v hv (W v) (hWR v).1 (R v) (hWR v).2.1 (hWR v).2.2
    push_cast
    rw [add_comm (analyticOrderAt L _)]
    exact add_le_add (Finset.sum_le_sum o2) o1
  · intro _ δ hδ
    have key : ∀ x : ℝ, ∏' v, pk.ℓA v x = ∏' v : {v // v ∉ pk.T},
        (invAsaiLValueAtOne (yV (φ.F v.1) (χ v.1) fun j => φ.Z v.1 j + x))⁻¹ := fun x => by
      rw [← tprod_subtype_eq_of_mulSupport_subset (s := {v | v ∉ pk.T}) (f := fun v => pk.ℓA v x)
        fun v hv h => hv (congrFun (pk.hA.1 v h) x)]
      exact tprod_congr fun v => by rw [(hχ v.1 v.2).2.2.2.2]
    exact (hAs pk.T χ (fun v hv => ⟨(hχ v hv).2.1, (hχ v hv).2.2.1⟩) δ hδ).mono fun x hx => by
      rwa [key x]
theorem lemma57 (h31 : UnitaryZetaEquation) (hPa : StPack) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hNv : NonvanishingFromIdentity) : UnitaryLift.Lemma57 := by
  intro n d n0 hn
  obtain ⟨ςN, hςN⟩ := hNv n d 0 (0 + n ^ 2) hn le_rfl (by positivity)
  obtain ⟨ςS, hςS⟩ := h36 n d n0 0 hn le_rfl
  obtain ⟨κN, hκN⟩ := hςN (max (max ςN ςS) 2) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςN ςS) 2) ((le_max_right _ _).trans (le_max_left _ _)) (max κN 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL => ?_⟩
  by_contra hcon
  obtain ⟨t, ht⟩ := good_t
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨pk, hP⟩ := (hPa E n κ ψ m σ0 ℒ hn hU hL e31).2 (tDat σ0.S n t) (tDat_inf ψ σ0.S n ht)
  have hNice : UnitaryLift.IsNiceWithTwistFactor m σ0 ℒ (tDat σ0.S n t) (fun _ => 0) (fun _ => 0) := fun σ 𝒲 z h =>
    (hcon ⟨σ, 𝒲, z, h⟩).elim
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL _ _ _ hNice pk
  refine step hPk hU hn _ pk hP (s0 := 1 / 4) (le_max_right _ _) (by norm_num) (by norm_num) (le_max_right _ _)
    hAB (fun k _ ξ hξ => ?_) (fun h => by norm_num at h)
    (fun 𝒢 => hκN (max κN 0) (le_max_left _ _) E σ0.S 𝒢 hd)
  obtain ⟨dd, -⟩ := hP.2 ξ hξ
  exact ⟨dd, fun σ 𝒲 z L h => (hcon ⟨σ, 𝒲, z, h⟩).elim⟩
theorem unitary_converse_main_theorem_of_hypotheses (h31 : UnitaryZetaEquation) (hPa : StPack) (h36 : UnitarySeriesHypotheses) (hPk : AveragingDataFromIdentity) (hTP : MainTheoremFromIdentity) : UnitaryLift.UnitaryLiftTheorem := by
  intro n d n0 b0 hn hb0
  obtain ⟨ςP, hςP⟩ := hTP n d (2 * n0) b0 (b0 + n ^ 2) hn hb0 (by positivity)
  obtain ⟨ςS, hςS⟩ := h36 n d n0 b0 hn hb0
  obtain ⟨κP, hκP⟩ := hςP (max (max ςP ςS) (b0 + 2)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨κS, hκS⟩ := hςS (max (max ςP ςS) (b0 + 2)) ((le_max_right _ _).trans (le_max_left _ _)) (max κP 0)
  obtain ⟨κE, hκE⟩ := h31 n d n0 hn
  refine ⟨max κS κE, fun κ hκ E _ _ _ hU hd ψ m σ0 ℒ hc hL φ ⟨g, kk, hNice⟩ => ?_⟩
  have e31 := hκE κ (le_of_max_le_right hκ) E hU hd ψ m σ0 ℒ hc hL
  obtain ⟨pk, hOK⟩ := (hPa E n κ ψ m σ0 ℒ hn hU hL e31).1 b0 hb0 φ
  have hAB := hκS κ (le_of_max_le_left hκ) E hU hd ψ m σ0 ℒ hc hL φ g kk hNice pk
  have hς : b0 + 2 ≤ max (max ςP ςS) (b0 + 2) := le_max_right _ _
  obtain ⟨hLF, -, 𝒢, ⟨pkk⟩⟩ := hPk E n κ (max κP 0) b0 _ 0 0 ψ m σ0 ℒ φ pk g kk hn hU hb0 hς
    (le_max_right _ _) (by norm_num) hAB fun ξ hξ => ⟨(hOK ξ hξ).some, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  exact hκP (max κP 0) (le_max_left _ _) E σ0.S 𝒢 hd (by rw [card_S, hc]) (φ.P ψ) _ hLF
    (kne φ pk (by linarith)) pkk
theorem tFin : UnitaryConverseFromZetaEquation := fun h31 hPa h36 hPk hTP hNv =>
  ⟨unitary_converse_main_theorem_of_hypotheses h31 hPa h36 hPk hTP, lemma57 h31 hPa h36 hPk hNv, lemma58 h31 hPa h36 hPk hNv⟩
end UnitaryConverseTheorem.UnitaryConverseAssembly
namespace UnitaryConverseTheorem
theorem tFin : UnitaryConverseTheorem.UnitaryConverseFromZetaEquation := UnitaryConverseTheorem.UnitaryConverseAssembly.tFin
end UnitaryConverseTheorem
end
end
