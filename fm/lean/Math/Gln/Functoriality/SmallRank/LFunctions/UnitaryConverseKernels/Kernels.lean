import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EvenMatrixIdentities
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IwasawaBounds
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IdempotentCut
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.AdditiveConductor
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem cpow_norm {u : ℝ} (hu : 0 < u) (c τ : ℝ) : ‖(u : ℂ) ^ (c + τ * Complex.I : ℂ)‖ = u ^ c := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
theorem cpow_cont {u : ℝ} (hu : 0 < u) (c : ℝ) : Continuous fun τ : ℝ => (u : ℂ) ^ (c + τ * Complex.I : ℂ) :=
  Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hu.ne'))
theorem cont_mellin (F : ℝ → ℂ) (c : ℝ) :
    ContinuousOn (fun u : ℝ => ∫ τ : ℝ, F τ * (u : ℂ) ^ (c + τ * Complex.I : ℂ)) (Set.Ioi 0) := by
  by_cases hF : Integrable F
  · intro u0 hu0
    have hu0 : (0 : ℝ) < u0 := hu0
    refine ContinuousAt.continuousWithinAt ?_
    have hI : Set.Ioo (u0 / 2) (2 * u0) ∈ nhds u0 := Ioo_mem_nhds (by linarith) (by linarith)
    refine ContinuousOn.continuousAt ?_ hI
    refine continuousOn_of_dominated (bound := fun τ => ‖F τ‖ * ((u0 / 2) ^ c + (2 * u0) ^ c))
      (fun u hu => ?_) (fun u hu => ?_) (hF.norm.mul_const _) ?_
    · exact hF.aestronglyMeasurable.mul (cpow_cont (by linarith [hu.1]) c).aestronglyMeasurable
    · refine Eventually.of_forall fun τ => ?_
      have hu1 : 0 < u := by linarith [hu.1]
      rw [norm_mul, cpow_norm hu1]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have a1 : 0 ≤ (u0 / 2) ^ c := Real.rpow_nonneg (by linarith) _
      have a2 : 0 ≤ (2 * u0) ^ c := Real.rpow_nonneg (by linarith) _
      rcases le_or_gt 0 c with hc | hc
      · have := Real.rpow_le_rpow hu1.le hu.2.le hc; linarith
      · have := Real.rpow_le_rpow_of_nonpos (by linarith) hu.1.le hc.le; linarith
    · refine Eventually.of_forall fun τ => ?_
      refine ContinuousOn.mul continuousOn_const fun u hu => ?_
      have hu1 : 0 < u := by linarith [hu.1]
      exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hu1)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · refine (continuousOn_const (c := (0 : ℂ))).congr fun u hu => ?_
    have hu : (0 : ℝ) < u := hu
    refine integral_undef fun h => hF ?_
    have e : F = fun τ : ℝ => (u : ℂ) ^ (-(c + τ * Complex.I : ℂ)) * (F τ * (u : ℂ) ^ (c + τ * Complex.I : ℂ)) := by
      funext τ
      rw [Complex.cpow_neg, ← mul_assoc, mul_comm _ (F τ), mul_assoc, inv_mul_cancel₀, mul_one]
      intro h0; rw [Complex.cpow_eq_zero_iff] at h0; exact hu.ne' (by exact_mod_cast h0.1)
    rw [e]
    refine h.bdd_mul (c := u ^ (-c)) ?_ (Eventually.of_forall fun τ => ?_)
    · exact (Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hu.ne'))).aestronglyMeasurable
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem conjPlace_mem_placeSet (σ0 : Sigma0 ψ n κ) : ∀ w ∈ σ0.S, cP w ∈ σ0.S := by
  classical
  intro w hw
  simp only [Sigma0.S, Finset.mem_union, Finset.mem_image] at hw ⊢
  rcases hw with h | ⟨u, hu, rfl⟩
  · exact Or.inr ⟨w, h, rfl⟩
  · left; rwa [show cP (cP u) = u from AutomorphyLiftingStatement.cPl_cPl u]
def KAd {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) (ς s0 : ℝ) (j N : ℕ) (γ : RationalUnitaryGroup E n) (u : ℝ) : ℂ :=
  KX ψ d.fA 1 ς (fun τ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) N (eQ γ) u
def KBd {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) (γB : ℝ → ℂ) (ς s0 : ℝ) (j N : ℕ) (γ : RationalUnitaryGroup E n) (u : ℝ) : ℂ :=
  KX ψ d.fB (-1) ς (fun τ => h0 s0 j (-ς + τ * Complex.I) * γB τ * ∏' v, pk.ℓB v (-ς + τ * Complex.I)) N (eQ γ) u
def gate (lev : ℕ) (K : ℕ → RationalUnitaryGroup E n → ℝ → ℂ) (N : ℕ) : RationalUnitaryGroup E n → ℝ → ℂ :=
  open Classical in if lev ∣ N ∧ N ≠ 0 then K N else 0
def LevelVolumeFactor (S : Finset (Pl E)) (n N : ℕ) : ℝ := ∏ᶠ w : SymplecticTransfer.Pf E S, ‖toV w.1 (N : E)‖ ^ n
def mAh : UnitaryConverseTheorem.GLAdeles E n →* GG n (AdeleRingProduct E) := UnitaryLift.emb.comp (UnitaryLift.mH.comp LocalHarmonicAnalysis.FlathNumberField.jG)
def localPackMellinKernel (pk : LocalPack m σ0 φ) (ς s0 : ℝ) (j : ℕ) : ℝ → ℂ :=
  CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => h0 s0 j s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s
def LocalConstantProduct {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) : ℝ := ∏ᶠ v, d.A v
theorem levelCutoff_of_dvd {lev N : ℕ} {K : ℕ → RationalUnitaryGroup E n → ℝ → ℂ} (h1 : lev ∣ N) (h2 : N ≠ 0) : gate lev K N = K N := by
  simp [gate, h1, h2]
theorem levelCutoff_eq_zero {lev N : ℕ} {K : ℕ → RationalUnitaryGroup E n → ℝ → ℂ} (h : ¬ (lev ∣ N ∧ N ≠ 0)) : gate lev K N = 0 := by
  simp only [gate]; rw [if_neg h]
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
variable {S : Finset (Pl E)}
open Classical in
theorem pair_eq {u w : Pl E} (h : w ∈ ({u, cP u} : Finset (Pl E))) : ({u, cP u} : Finset (Pl E)) = {w, cP w} := by
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · rw [show cP (cP u) = u from AutomorphyLiftingStatement.cPl_cPl u]; exact Finset.pair_comm _ _
theorem place_eq_of_mem_of_mem {v v' : RealSubfieldPlacesOutside S} {w : Pl E} (h : w ∈ v.1.1) (h' : w ∈ v'.1.1) : v = v' := by
  obtain ⟨u, hu⟩ := v.1.2
  obtain ⟨u', hu'⟩ := v'.1.2
  apply Subtype.ext; apply Subtype.ext
  rw [hu] at h ⊢; rw [hu'] at h' ⊢; rw [pair_eq h, pair_eq h']
theorem finite_places_below_of_finite {P : Pl E → Prop} (h : {w | P w}.Finite) : {v : RealSubfieldPlacesOutside S | ∃ w : Ov v.1, P w.1}.Finite := by
  refine (h.biUnion fun w _ => (?_ : {v : RealSubfieldPlacesOutside S | w ∈ v.1.1}.Finite)).subset ?_
  · exact Set.Subsingleton.finite fun v hv v' hv' => place_eq_of_mem_of_mem hv hv'
  · rintro v ⟨w, hw⟩; exact Set.mem_biUnion hw w.2
theorem int_cof (x : E) : {w : Pl E | ¬ ‖toV w x‖ ≤ 1}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  exact Set.Finite.subset (hasFiniteMulSupport_norm_toCompletion hx) fun w hw e => hw (le_of_eq e)
theorem unit_cof {x : E} (hx : x ≠ 0) : {w : Pl E | ‖toV w x‖ ≠ 1}.Finite := hasFiniteMulSupport_norm_toCompletion hx
theorem eval_localProj_diagonalEmbedding {v : V E} (w : Ov v) (x : E) : UnitaryLift.evO w (prA v (φK E x)) = toV w.1 x := rfl
end

section
variable {S : Finset (Pl E)}
theorem rational_mem_integralPoints_of_norm_le_one {v : V E} (γ : GG n E)
    (h : ∀ w : Ov v, ∀ i j, ‖toV w.1 (UnitaryLift.mat γ i j)‖ ≤ 1 ∧ ‖toV w.1 (UnitaryLift.mat γ⁻¹ i j)‖ ≤ 1) :
    pV v (rationalPointsToAdelic₂ γ) ∈ UnitaryLift.OddUnitaryIntegralPoints n v := by
  rw [UnitaryLift.OddUnitaryIntegralPoints, Subgroup.mem_subgroupOf, UnitaryLift.SemilocalIntegralGL, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  apply Subgroup.subset_closure
  have e : (UnitaryLift.gw w (pV v (rationalPointsToAdelic₂ γ)).1)⁻¹ = UnitaryLift.gw w (pV v (rationalPointsToAdelic₂ γ⁻¹)).1 := by
    rw [map_inv, map_inv, Subgroup.coe_inv, map_inv]
  refine ⟨fun i j => (h w i j).1, ?_⟩
  rw [e]; exact fun i j => (h w i j).2
theorem finite_setOf_pV_not_mem_KG (γ : GG n E) : {v : RealSubfieldPlacesOutside S | pV v.1 (rationalPointsToAdelic₂ γ) ∉ UnitaryLift.OddUnitaryIntegralPoints n v.1}.Finite := by
  have hf : {w : Pl E | ∃ i j, ¬ ‖toV w (UnitaryLift.mat γ i j)‖ ≤ 1 ∨ ¬ ‖toV w (UnitaryLift.mat γ⁻¹ i j)‖ ≤ 1}.Finite := by
    have : {w : Pl E | ∃ i j, ¬ ‖toV w (UnitaryLift.mat γ i j)‖ ≤ 1 ∨ ¬ ‖toV w (UnitaryLift.mat γ⁻¹ i j)‖ ≤ 1} =
        ⋃ i, ⋃ j, ({w | ¬ ‖toV w (UnitaryLift.mat γ i j)‖ ≤ 1} ∪ {w | ¬ ‖toV w (UnitaryLift.mat γ⁻¹ i j)‖ ≤ 1}) := by
      ext w; simp
    rw [this]
    exact Set.finite_iUnion fun i => Set.finite_iUnion fun j => (int_cof _).union (int_cof _)
  refine (finite_places_below_of_finite hf).subset fun v hv => ?_
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_exists, not_or, not_not] at hc
  exact hv (rational_mem_integralPoints_of_norm_le_one γ fun w i j => hc w i j)
end

section
variable {S : Finset (Pl E)}
theorem localSection_of_level (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) {P : ∀ v : RealSubfieldPlacesOutside S, Submodule ℂ (UnitaryLift.FnL n v.1)} {sg : ℤ} {f : LocalSectionFamilies₂ S n}
    (hf : ∀ v, UnitaryLift.HolSec (P v) b0 sg (f v)) (hW : ∀ v, ∀ W ∈ P v, UnitaryLift.WhL (ψ.at v.1) W)
    {N : ℕ} (hN : Lvl b0 sg f N) (h2 : 2 ∣ N) (v : RealSubfieldPlacesOutside S) {s : ℂ} (hs : b0 + 1 < sg * s.re) :
    IsWhittakerSectionOfLevel (ψ.at v.1) (sg * s) (f v s) N where
  ok := hO E ψ hU v.1
  triv w x hx := ψ.triv w.1 x hx
  sec := ⟨fun _ => Submodule.mem_top, ((hf v).1 s hs).2.1, ((hf v).1 s hs).2.2⟩
  wh x := hW v _ (((hf v).1 s hs).1 x)
  two := h2
  ne := hN.1
  lvl := hN.2 v s hs
theorem natCast_eq_toCompletion (w : Pl E) (N : ℕ) : ((N : Fv E w)) = toV w (N : E) := (map_natCast (toV w) N).symm
theorem wF_fin (hL : LocalSectionProperties) (hn : 1 ≤ n) {f : LocalSectionFamilies₂ S n} {s s' : ℂ} {N : ℕ} (hN0 : N ≠ 0) (T' : Finset (RealSubfieldPlacesOutside S))
    (hls : ∀ v, IsWhittakerSectionOfLevel (ψ.at v.1) s' (f v s) N)
    (hsph : ∀ v ∉ T', UnitaryLift.Odd (ψ.at v.1) ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, f v s k 1 = 1) (γ : GG n E) :
    (Function.mulSupport fun v : RealSubfieldPlacesOutside S => sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ γ))).Finite := by
  have h1 : {v : RealSubfieldPlacesOutside S | ∃ w : Ov v.1, ‖toV w.1 (N : E)‖ ≠ 1}.Finite :=
    finite_places_below_of_finite (unit_cof (Nat.cast_ne_zero.2 hN0))
  refine (((T' : Set (RealSubfieldPlacesOutside S)).toFinite.union h1).union (finite_setOf_pV_not_mem_KG (S := S) γ)).subset fun v hv => ?_
  by_contra hc
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hc
  obtain ⟨⟨hT, hNv⟩, hK⟩ := hc
  obtain ⟨ho, hk⟩ := hsph v hT
  exact hv ((hL E n v.1 (ψ.at v.1) hn).1 s' (f v s) N (hls v) |>.2.2.1 ho (fun w => by rw [natCast_eq_toCompletion]; exact hNv w)
    (hk) _ hK)
end
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem fin1_levelCutoff {S : Finset (Pl E)} {lev : ℕ} {sg ς b1 : ℝ} {K : ℕ → RationalUnitaryGroup E n → ℝ → ℂ}
    (h : Fin1 S lev sg ς b1 K) : Fin1 S lev sg ς b1 (gate lev K) := by
  obtain ⟨hc, Cv, C, h1, h2, hb⟩ := h
  refine ⟨fun N γ => ?_, Cv, C, h1, h2, fun N hN1 hN0 γ u hu hK => ?_⟩
  · by_cases h : lev ∣ N ∧ N ≠ 0
    · rw [levelCutoff_of_dvd h.1 h.2]; exact hc N γ
    · rw [levelCutoff_eq_zero h]; exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) _)
  · rw [levelCutoff_of_dvd hN1 hN0] at hK ⊢; exact hb N hN1 hN0 γ u hu hK
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
variable {S : Finset (Pl E)}
theorem summable_residueCardAbove_rpow_neg_of_one_lt {σ : ℝ} (hσ : 1 < σ) : Summable fun v : RealSubfieldPlacesOutside S => UnitaryLift.residueCardAbove v.1 ^ (-σ) :=
  (SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := E) hσ).comp_injective (i := fun v : RealSubfieldPlacesOutside S => (UnitaryLift.chosenPlaceAbove₂ v.1).1)
    fun v v' h => place_eq_of_mem_of_mem (UnitaryLift.chosenPlaceAbove₂ v.1).2 (by rw [show (UnitaryLift.chosenPlaceAbove₂ v.1).1 = (UnitaryLift.chosenPlaceAbove₂ v'.1).1 from h]; exact (UnitaryLift.chosenPlaceAbove₂ v'.1).2)
theorem line_re {sg : ℤ} (h : sg = 1 ∨ sg = -1) (ς τ : ℝ) :
    (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re = ς := by rcases h with rfl | rfl <;> simp
theorem continuous_and_bounded_tprod_vertical_line {T : Finset (RealSubfieldPlacesOutside S)} {sg : ℤ} {ℓ : RealSubfieldPlacesOutside S → ℂ → ℂ} (h : UnitaryLift.SymFac T b0 sg ℓ)
    (hs : sg = 1 ∨ sg = -1) {ς : ℝ} (hς : b0 + 1 < ς) :
    Continuous (fun τ : ℝ => ∏' v, ℓ v (sg * ς + τ * Complex.I)) ∧
      ∃ C, ∀ τ : ℝ, ‖∏' v, ℓ v (sg * ς + τ * Complex.I)‖ ≤ C := by
  obtain ⟨-, h1, C, h2⟩ := h
  refine SymplecticTransfer.HeightsAndSections.tprod_continuous_and_bounded ((summable_residueCardAbove_rpow_neg_of_one_lt (S := S) (σ := 3 / 2) (by norm_num)).mul_left C) (fun v => ?_)
    fun (v : RealSubfieldPlacesOutside S) (τ : ℝ) => ?_
  · exact (h1 v).continuousOn.comp_continuous (f := fun τ : ℝ => (sg : ℂ) * ς + τ * Complex.I) (by fun_prop) fun τ => by
      rw [Set.mem_ofPred_eq, line_re hs]; exact hς
  · have := (h2 v ((sg : ℂ) * ς + τ * Complex.I) (by rwa [line_re hs])).2
    simpa [neg_div] using this
theorem h0_cont (s0 x : ℝ) (j : ℕ) (hx : x ≠ s0) : Continuous fun τ : ℝ => h0 s0 j (x + τ * Complex.I) := by
  unfold h0
  refine (Complex.continuous_exp.comp (by fun_prop)).mul (Continuous.inv₀ (by fun_prop) fun τ => ?_)
  refine pow_ne_zero _ fun e => hx ?_
  have := congrArg Complex.re e
  simp at this; linarith
theorem h0_le (s0 x : ℝ) (j : ℕ) (hx : x ≠ s0) (τ : ℝ) :
    ‖h0 s0 j (x + τ * Complex.I)‖ ≤ Real.exp (x ^ 2 - τ ^ 2) / |x - s0| ^ j := by
  unfold h0
  rw [norm_mul, Complex.norm_exp, norm_inv, norm_pow, div_eq_mul_inv]
  have e : ((x + τ * Complex.I : ℂ) ^ 2).re = x ^ 2 - τ ^ 2 := by simp [sq]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hp : 0 < |x - s0| := abs_pos.2 (sub_ne_zero.2 hx)
  refine inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le ?_ _)
  have := Complex.abs_re_le_norm (x + τ * Complex.I - s0 : ℂ)
  simpa using this
theorem h0_int (s0 x : ℝ) (j : ℕ) (hx : x ≠ s0) {H : ℝ → ℂ} (hc : Continuous H)
    (hb : ∃ K c : ℝ, ∀ τ, ‖H τ‖ ≤ K * Real.exp (c * |τ|)) :
    Integrable fun τ : ℝ => h0 s0 j (x + τ * Complex.I) * H τ := by
  obtain ⟨K, c, hK⟩ := hb
  have hp : 0 < |x - s0| := abs_pos.2 (sub_ne_zero.2 hx)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (|K| * Real.exp (x ^ 2 + c ^ 2 / 2) / |x - s0| ^ j))
    ((h0_cont s0 x j hx).mul hc).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  rw [norm_mul]
  calc ‖h0 s0 j (x + τ * Complex.I)‖ * ‖H τ‖
      ≤ Real.exp (x ^ 2 - τ ^ 2) / |x - s0| ^ j * (|K| * Real.exp (c * |τ|)) :=
        mul_le_mul (h0_le s0 x j hx τ) ((hK τ).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le))
          (norm_nonneg _) (div_nonneg (Real.exp_pos _).le (pow_pos hp _).le)
    _ = |K| / |x - s0| ^ j * Real.exp (x ^ 2 - τ ^ 2 + c * |τ|) := by rw [Real.exp_add]; ring
    _ ≤ |K| / |x - s0| ^ j * Real.exp (x ^ 2 + c ^ 2 / 2 + -(1 / 2) * τ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (div_nonneg (abs_nonneg _) (pow_pos hp _).le)
        have : 0 ≤ (|τ| - c) ^ 2 := sq_nonneg _
        have e : |τ| ^ 2 = τ ^ 2 := sq_abs τ
        nlinarith
    _ = |K| * Real.exp (x ^ 2 + c ^ 2 / 2) / |x - s0| ^ j * Real.exp (-(1 / 2) * τ ^ 2) := by
        rw [Real.exp_add]; ring
end

section
variable {S : Finset (Pl E)}
theorem continuousOn_KX (f : LocalSectionFamilies₂ S n) (sg : ℤ) (ς : ℝ) (h : ℝ → ℂ) (N : ℕ) (γ : GG n E) :
    ContinuousOn (KX ψ f sg ς h N γ) (Set.Ioi 0) := by
  have := cont_mellin (fun τ => h τ * wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ γ)) (sg * ς)
  have e : KX ψ f sg ς h N γ = fun u : ℝ => (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, h τ *
      wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ γ) * (u : ℂ) ^ (((sg * ς : ℝ) : ℂ) + τ * Complex.I) := by
    funext u; simp only [KX]; congr 1; congr 1; funext τ; push_cast; ring
  rw [e]; exact continuousOn_const.mul this
theorem exists_wF_ne_zero_of_KX_ne_zero {f : LocalSectionFamilies₂ S n} {sg : ℤ} {ς : ℝ} {h : ℝ → ℂ} {N : ℕ} {γ : GG n E} {u : ℝ}
    (hK : KX ψ f sg ς h N γ u ≠ 0) : ∃ τ : ℝ, wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ γ) ≠ 0 := by
  by_contra hc; push Not at hc; apply hK; simp [KX, hc]
theorem norm_KX_le {f : LocalSectionFamilies₂ S n} {sg : ℤ} {ς : ℝ} {h : ℝ → ℂ} (hh : Integrable h) {N : ℕ} {γ : GG n E} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ τ : ℝ, ‖wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ γ)‖ ≤ M) {u : ℝ} (hu : 0 < u) :
    ‖KX ψ f sg ς h N γ u‖ ≤ (2 * Real.pi)⁻¹ * (∫ τ, ‖h τ‖) * u ^ ((sg : ℝ) * ς) * M := by
  rw [KX, norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num]
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  have hup : 0 ≤ u ^ ((sg : ℝ) * ς) := Real.rpow_nonneg hu.le _
  refine (norm_integral_le_of_norm_le (g := fun τ => ‖h τ‖ * (u ^ ((sg : ℝ) * ς) * M))
    (hh.norm.mul_const _) (Eventually.of_forall fun τ => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, add_zero]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw τ) hup) (norm_nonneg _)
  · rw [integral_mul_const]
end
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelWhittakerFamily
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter V Ov cP)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {b0 : ℝ}

theorem isWhittaker_of_mem_localProduct {v : V E} {χ : UnitaryLift.Psi v} {P : ∀ w : Ov v, Submodule ℂ (GL (Fin n) (Fv E w.1) → ℂ)}
    (hP : ∀ w, ∀ W ∈ P w, SymplecticTransfer.IsWhittakerFunctionGL (χ w) W) : ∀ W ∈ UnitaryLift.PlaceTensorSpan P, UnitaryLift.WhL χ W := by
  intro W hW
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W', h, rfl⟩ := hx
    intro u hu a
    simp only [UnitaryLift.tensorOverPlaces, map_mul, UnitaryLift.semilocalAddChar₂]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hP w _ (h w) _ (UnitaryLift.unitriangular_iff_components.1 hu w) _, UnitaryLift.placeComponent_val, SymplecticTransfer.superdiagonalSum_map₂]
  | zero => intro u hu a; simp
  | add x y _ _ hx hy => intro u hu a; simp only [Pi.add_apply, hx u hu a, hy u hu a, mul_add]
  | smul c x _ hx => intro u hu a; simp only [Pi.smul_apply, hx u hu a, smul_eq_mul]; ring

theorem isWhittaker_dual {v : V E} {χ : UnitaryLift.Psi v} (h : UnitaryLift.IsUnramifiedAdditiveDatum χ) {W : UnitaryLift.FnL n v} (hW : UnitaryLift.WhL χ W) : UnitaryLift.WhL χ (UnitaryLift.dualWhittakerFunction₂ W) :=
  fun u hu a => by
  obtain ⟨h1, h2⟩ := UnitaryLift.dual_uni hu
  have e : SymplecticTransfer.dSign n (UnitaryLift.SemilocalCompletion v) * UnitaryLift.stU (u * a) =
      (SymplecticTransfer.dSign n (UnitaryLift.SemilocalCompletion v) * UnitaryLift.stU u * (SymplecticTransfer.dSign n (UnitaryLift.SemilocalCompletion v))⁻¹) * (SymplecticTransfer.dSign n (UnitaryLift.SemilocalCompletion v) * UnitaryLift.stU a) := by
    rw [UnitaryLift.outerInvolution_mul]; group
  simp only [UnitaryLift.dualWhittakerFunction₂]
  rw [e, hW _ h1, h2, UnitaryLift.semilocalChar_star h]

theorem whittaker_localSpace (hI : UnitaryLift.IwasawaPropertiesAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) {S : Finset (Pl E)} (φ : UnitaryLift.Datum S n b0) (ψ : UnramifiedTraceCharacter E)
    (du : Bool) (v : RealSubfieldPlacesOutside S) : ∀ W ∈ φ.DatumWhittakerModel ψ du v, UnitaryLift.WhL (ψ.at v.1) W := by
  have hp := isWhittaker_of_mem_localProduct (χ := ψ.at v.1) (P := fun w => ((φ.F v) w).FamilyWhittakerModel (ψ.at v.1 w) (UnitaryLift.zc (φ.Z v) w))
    fun w W h => SymplecticTransfer.Fam.isWhittakerFunctionGL_of_mem_WM h
  intro W hW
  cases du
  · simp only [UnitaryLift.Datum.DatumWhittakerModel, UnitaryLift.WhittakerModelOverPlaces, Bool.false_eq_true, if_false] at hW
    exact hp W hW
  · simp only [UnitaryLift.Datum.DatumWhittakerModel, UnitaryLift.WhittakerModelOverPlaces, if_true] at hW
    obtain ⟨W', h, rfl⟩ := UnitaryLift.mem_dualFunctionSpace_iff.1 hW
    exact isWhittaker_dual (hO E ψ hU v.1) (hp _ h)
end KernelWhittakerFamily
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
variable {S : Finset (Pl E)}
theorem toGL_val {v : V E} (w : Ov v) (g : UnitaryLift.LocalOddUnitary n v) : (UnitaryLift.toGL w g).val = (rG g).val.map (UnitaryLift.evO w) := rfl
theorem mW_pV_eq_mv {v : V E} (w : Ov v) (γ : RationalUnitaryGroup E n) : mW w (pV v (rationalPointsToAdelic₂ (eQ γ))) = mv w.1 γ := by
  rw [rationalLocalMatrix_placeOver]; rfl
theorem fin_ev {ι M : Type} [CommMonoid M] {f : ι → M} (h : (Function.mulSupport f).Finite) :
    ∀ᶠ i in cofinite, f i = 1 := Filter.eventually_cofinite.2 (by simpa [Function.mulSupport] using h)
theorem tau_fin (γ : RationalUnitaryGroup E n) : (Function.mulSupport fun w : SymplecticTransfer.Pf E S => tau n (mv w.1 γ)).Finite := by
  refine (Set.finite_iUnion (ι := Fin (2 * n + 3)) fun k => (fin_sub S (minorSup_mv_hasFiniteMulSupport γ k) :
    (Function.mulSupport fun w : SymplecticTransfer.Pf E S => rh (mv w.1 γ) k).Finite)).subset ?_
  intro w hw
  by_contra hc
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hc
  apply hw
  simp only [tau]
  refine Finset.prod_eq_one fun k hk => ?_
  have hk' := Finset.mem_Ioo.1 hk
  rw [hc ⟨k, by omega⟩, hc ⟨k + 1, by omega⟩]; simp
theorem finite_mulSupport_rh_mv (γ : RationalUnitaryGroup E n) (k : ℕ) : (Function.mulSupport fun w : SymplecticTransfer.Pf E S => rh (mv w.1 γ) k).Finite :=
  fin_sub S (minorSup_mv_hasFiniteMulSupport γ k)
theorem norm_fp {ι : Type} {f : ι → ℂ} (h : (Function.mulSupport f).Finite) : ‖∏ᶠ i, f i‖ = ∏ᶠ i, ‖f i‖ := by
  have h' : (Function.mulSupport fun i => ‖f i‖) ⊆ h.toFinset := fun i hi => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport] at hi ⊢
    exact fun e => hi (by rw [e, norm_one])
  rw [finprod_eq_prod _ h, finprod_eq_prod_of_mulSupport_subset _ h', norm_prod]
theorem wF_rat (hS : ∀ w ∈ S, cP w ∈ S) {f : LocalSectionFamilies₂ S n} {s : ℂ} {N : ℕ} {e b1 : ℝ} (T' : Finset (RealSubfieldPlacesOutside S))
    (C' Cv : RealSubfieldPlacesOutside S → ℝ) (hC1 : ∀ v ∉ T', C' v = 1) (γ : RationalUnitaryGroup E n)
    (hfin : (Function.mulSupport fun v : RealSubfieldPlacesOutside S =>
      sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ γ)))).Finite)
    (hloc : ∀ v : RealSubfieldPlacesOutside S, sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ γ))) ≠ 0 →
      (∀ w : Ov v.1, (∃ y : Fin (2 * n + 1) → Fv E w.1, ‖y - Pi.single (mid n) 1‖ ≤ ‖(N : Fv E w.1)‖ ∧
          ∀ i : Fin (2 * n + 1), n ≤ i.1 → (mv w.1 γ *ᵥ y) i = if i = mid n then 1 else 0) ∧
        rh (mv w.1 γ) n = rh (mv w.1 γ) (n + 1) ∧
        ∀ k, n < k → k ≤ 2 * n → ‖(N : Fv E w.1)‖ * rh (mv w.1 γ) (k + 1) ≤ Cv v * rh (mv w.1 γ) k) ∧
      ‖sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ γ)))‖ ≤
        C' v * (∏ w : Ov v.1, rh (mv w.1 γ) (n + 1)) ^ (-e) * (∏ w : Ov v.1, tau n (mv w.1 γ)) ^ b1)
    (hne : wF ψ N f s (rationalPointsToAdelic₂ (eQ γ)) ≠ 0) :
    (∀ w : SymplecticTransfer.Pf E S, (∃ y : Fin (2 * n + 1) → Fv E w.1, ‖y - Pi.single (mid n) 1‖ ≤ ‖toV w.1 (N : E)‖ ∧
          ∀ i : Fin (2 * n + 1), n ≤ i.1 → (mv w.1 γ *ᵥ y) i = if i = mid n then 1 else 0) ∧
        rh (mv w.1 γ) n = rh (mv w.1 γ) (n + 1) ∧
        ∀ k, n < k → k ≤ 2 * n → ‖toV w.1 (N : E)‖ * rh (mv w.1 γ) (k + 1) ≤ Cv (LocalIwasawaBounds.oV hS w) * rh (mv w.1 γ) k) ∧
    ‖wF ψ N f s (rationalPointsToAdelic₂ (eQ γ))‖ ≤ (∏ᶠ v, |C' v|) * FiniteMinorNormProduct S γ ^ (-e) * (∏ᶠ w : SymplecticTransfer.Pf E S, tau n (mv w.1 γ)) ^ b1 := by
  classical
  set wv : RealSubfieldPlacesOutside S → ℂ := fun v => sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ γ))) with hwv
  have hF : wF ψ N f s (rationalPointsToAdelic₂ (eQ γ)) = ∏ᶠ v, wv v := rfl
  have hall : ∀ v, wv v ≠ 0 := fun v hv => hne (by
    rw [hF, finprod_eq_prod _ hfin]
    exact Finset.prod_eq_zero (i := v) (by simp [hv]) hv)
  refine ⟨fun w => ?_, ?_⟩
  · have := (hloc (LocalIwasawaBounds.oV hS w) (hall _)).1 ⟨w.1, LocalIwasawaBounds.mem_placeBelow₂ hS w⟩
    simpa only [natCast_eq_toCompletion] using this
  obtain ⟨hXf, hX⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS (fun w : SymplecticTransfer.Pf E S => rh (mv w.1 γ) (n + 1)) (finite_mulSupport_rh_mv γ _)
  obtain ⟨hYf, hY⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS (fun w : SymplecticTransfer.Pf E S => tau n (mv w.1 γ)) (tau_fin γ)
  set X : RealSubfieldPlacesOutside S → ℝ := fun v => ∏ w : Ov v.1, rh (mv (v.pf w).1 γ) (n + 1)
  set Y : RealSubfieldPlacesOutside S → ℝ := fun v => ∏ w : Ov v.1, tau n (mv (v.pf w).1 γ)
  have hCf : (Function.mulSupport fun v => |C' v|).Finite :=
    (T' : Set (RealSubfieldPlacesOutside S)).toFinite.subset fun v hv => by
      by_contra hc; exact hv (by simp [hC1 v hc])
  have hX0 : ∀ v, 0 ≤ X v := fun v => Finset.prod_nonneg fun w _ => minorSup_nonneg _ _
  have hY0 : ∀ v, 0 ≤ Y v := fun v => Finset.prod_nonneg fun w _ => zero_le_one.trans (one_le_tau (mv_det _ γ))
  have hXe : (Function.mulSupport fun v => X v ^ (-e)).Finite := hXf.subset fun v hv => by
    by_contra hc; simp only [Function.mem_mulSupport, not_not] at hc
    exact hv (show X v ^ (-e) = 1 by rw [hc, Real.one_rpow])
  have hYe : (Function.mulSupport fun v => Y v ^ b1).Finite := hYf.subset fun v hv => by
    by_contra hc; simp only [Function.mem_mulSupport, not_not] at hc
    exact hv (show Y v ^ b1 = 1 by rw [hc, Real.one_rpow])
  have hB : ∀ v, ‖wv v‖ ≤ |C' v| * X v ^ (-e) * Y v ^ b1 := fun v => by
    refine ((hloc v (hall v)).2).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (Real.rpow_nonneg (hX0 v) _) (Real.rpow_nonneg (hY0 v) _))
  have hwf : (Function.mulSupport fun v => ‖wv v‖).Finite := hfin.subset fun v hv => by
    simp only [Function.mem_mulSupport] at hv ⊢; exact fun e => hv (by rw [e, norm_one])
  rw [hF, norm_fp hfin]
  refine (finprod_le_finprod₀ hwf (fun v => norm_nonneg _) ((hCf.union hXe).union hYe |>.subset ?_) hB).trans
    (le_of_eq ?_)
  · intro v hv
    by_contra hc
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hc
    exact hv (by simp only []; rw [hc.1.1, hc.1.2, hc.2]; simp)
  · rw [finprod_mul_distrib (hCf.union hXe |>.subset fun v hv => by
        by_contra hc
        simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hc
        exact hv (by simp only []; rw [hc.1, hc.2]; simp)) hYe,
      finprod_mul_distrib hCf hXe, SymplecticTransfer.HeightsAndSections.fp_rpow (fin_ev hXf) hX0, SymplecticTransfer.HeightsAndSections.fp_rpow (fin_ev hYf) hY0, hX, hY]
    rfl
end
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
variable {S : Finset (Pl E)}
theorem line_re' {sg : ℤ} (h : sg = 1 ∨ sg = -1) (ς τ : ℝ) :
    ((sg : ℂ) * ((sg : ℂ) * ς + τ * Complex.I)).re = ς := by rcases h with rfl | rfl <;> simp
theorem finite_preimage_oV (hS : ∀ w ∈ S, cP w ∈ S) (T : Finset (RealSubfieldPlacesOutside S)) : {w : SymplecticTransfer.Pf E S | LocalIwasawaBounds.oV hS w ∈ T}.Finite := by
  refine (T.finite_toSet.biUnion fun v _ => (Set.finite_range fun w : Ov v.1 => v.pf w)).subset fun w hw => ?_
  exact Set.mem_biUnion (x := LocalIwasawaBounds.oV hS w) hw ⟨⟨w.1, LocalIwasawaBounds.mem_placeBelow₂ hS w⟩, LocalIwasawaBounds.placeAbove_oV hS w⟩
theorem fin1_gen (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) (hb : 0 ≤ b0)
    (hS : ∀ w ∈ S, cP w ∈ S) {P : ∀ v : RealSubfieldPlacesOutside S, Submodule ℂ (UnitaryLift.FnL n v.1)} {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    {f : LocalSectionFamilies₂ S n} (hf : ∀ v, UnitaryLift.HolSec (P v) b0 sg (f v)) (hW : ∀ v, ∀ W ∈ P v, UnitaryLift.WhL (ψ.at v.1) W)
    (T' : Finset (RealSubfieldPlacesOutside S)) (hsph : ∀ v ∉ T', UnitaryLift.Odd (ψ.at v.1) ∧ UnitaryLift.SphSec b0 sg (f v))
    {ς : ℝ} (hς : b0 + 1 < ς) {h : ℝ → ℂ} (hh : Integrable h) (lev : ℕ)
    (hlev : ∀ N, lev ∣ N → N ≠ 0 → Lvl b0 sg f N ∧ 2 ∣ N) :
    Fin1 S lev (sg : ℝ) ς (b0 + n ^ 2) (fun N γ u => KX ψ f sg ς h N (eQ γ) u) := by
  classical
  refine ⟨fun N γ => continuousOn_KX f sg ς h N (eQ γ), ?_⟩
  have hB : ∀ v : RealSubfieldPlacesOutside S, ∃ (C : ℝ) (c : ℤ) (D : ℕ), (v ∉ T' → C = 1 ∧ c = 0 ∧ D = n * (n - 1)) ∧
      ∀ s : ℂ, sg * s.re = ς → ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, UnitaryLift.SemilocalWhittakerBound b0 C c D (f v s k) := fun v => by
    by_cases hv : v ∈ T'
    · obtain ⟨C, c, D, h⟩ := (hf v).2.2.2 ς hς
      exact ⟨C, c, D, fun h' => absurd hv h', h⟩
    · obtain ⟨W, -, -, hWb, hWf⟩ := (hsph v hv).2
      exact ⟨1, 0, n * (n - 1), fun _ => ⟨rfl, rfl, rfl⟩, fun s hs k hk => by
        rw [hWf s (by rw [hs]; exact hς) k hk]; exact hWb⟩
  choose Cb cb Db hCb1 hCb using hB
  have hT := fun v : RealSubfieldPlacesOutside S => (hL E n v.1 (ψ.at v.1) hn).2.1 b0 (Cb v) (cb v) (Db v) hb
  choose C' Cv hCv1 hodd hbd using hT
  have hC1 : ∀ v ∉ T', C' v = 1 ∧ Cv v = 1 := fun v hv => by
    obtain ⟨a, b, c⟩ := hCb1 v hv
    exact hodd v (hsph v hv).1 a b c
  refine ⟨fun w => Cv (LocalIwasawaBounds.oV hS w), (2 * Real.pi)⁻¹ * (∫ τ, ‖h τ‖) * ∏ᶠ v, |C' v|,
    (finite_preimage_oV hS T').subset fun w hw => by
      by_contra hc; exact hw (hC1 _ hc).2, fun w => hCv1 _, fun N hN1 hN0 γ u hu hK => ?_⟩
  obtain ⟨hlv, h2⟩ := hlev N hN1 hN0
  have hs : ∀ τ : ℝ, b0 + 1 < sg * ((sg : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rw [line_re hsg]; exact hς
  have hls := fun τ v => localSection_of_level (ψ := ψ) hO hU hf hW hlv h2 v (hs τ)
  have hsp : ∀ τ : ℝ, ∀ v ∉ T', UnitaryLift.Odd (ψ.at v.1) ∧
      ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, f v ((sg : ℂ) * ς + τ * Complex.I) k 1 = 1 := fun τ v hv => by
    obtain ⟨ho, W, hW1, -, -, hWf⟩ := hsph v hv
    exact ⟨ho, fun k hk => by rw [hWf _ (hs τ) k hk]; exact hW1⟩
  have key := fun τ : ℝ => wF_rat (ψ := ψ) (f := f) (s := (sg : ℂ) * ς + τ * Complex.I) (N := N)
    (e := ς + 1 + n / 2) (b1 := b0 + n ^ 2) hS T' C' Cv (fun v hv => (hC1 v hv).1) γ
    (wF_fin hL hn hN0 T' (hls τ) (hsp τ) (eQ γ)) (fun v hv => by
      have := hbd v _ _ N (hls τ v) (fun k hk => hCb v _ (by rw [line_re hsg]) k hk) _ hv
      simp only [mW_pV_eq_mv, line_re' hsg] at this
      exact this)
  obtain ⟨τ0, hτ0⟩ := exists_wF_ne_zero_of_KX_ne_zero hK
  refine ⟨(key τ0 hτ0).1, ?_⟩
  have hM0 : 0 ≤ (∏ᶠ v, |C' v|) * FiniteMinorNormProduct S γ ^ (-(ς + 1 + n / 2)) * (∏ᶠ w : SymplecticTransfer.Pf E S, tau n (mv w.1 γ)) ^ (b0 + n ^ 2) :=
    mul_nonneg (mul_nonneg (finprod_nonneg fun v => abs_nonneg _) (Real.rpow_nonneg (finitePlaceProduct_pos γ).le _))
      (Real.rpow_nonneg (finprod_nonneg fun w => zero_le_one.trans (one_le_tau (mv_det _ γ))) _)
  have := norm_KX_le (ψ := ψ) (f := f) (sg := sg) (ς := ς) hh hM0 (fun τ => by
    by_cases hw : wF ψ N f (sg * ς + τ * Complex.I) (rationalPointsToAdelic₂ (eQ γ)) = 0
    · rw [hw, norm_zero]; exact hM0
    · exact (key τ hw).2) hu
  refine this.trans (le_of_eq ?_)
  ring
end

section
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem fin1A (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ}
    (d : pk.AdmissibleSectionData ℒ ξ) {ς s0 : ℝ} (j : ℕ) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς) (hs0 : |s0| ≤ 1 / 2) (lev : ℕ)
    (hlev : ∀ N, lev ∣ N → N ≠ 0 → Lvl b0 1 d.fA N ∧ 2 ∣ N) :
    Fin1 σ0.S lev 1 ς (b0 + n ^ 2) (KAd d ς s0 j) := by
  have hς' : b0 + 1 < ς := by linarith
  have hx : ς ≠ s0 := by have := (abs_le.1 hs0).2; intro e; linarith
  obtain ⟨hc, C, hC⟩ := continuous_and_bounded_tprod_vertical_line pk.hA (Or.inl rfl) hς'
  have hh : Integrable (fun τ : ℝ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) := by
    have := h0_int s0 ς j hx hc ⟨C, 0, fun τ => by simpa using hC τ⟩
    simpa using this
  have := fin1_gen hL hO hU hn hb (conjPlace_mem_placeSet σ0) (P := fun v => φ.DatumWhittakerModel ψ false v) (Or.inl rfl) (f := d.fA)
    (fun v => (d.hol v).1) (fun v => KernelWhittakerFamily.whittaker_localSpace hI hO hU φ ψ false v) d.T'
    (fun v hv => ⟨(d.sph v hv).2.1, (d.sph v hv).2.2.1⟩) hς' hh lev hlev
  rw [show ((1 : ℤ) : ℝ) = 1 by norm_num] at this
  exact this
theorem fin1B (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ}
    (d : pk.AdmissibleSectionData ℒ ξ) {ς s0 : ℝ} (j : ℕ) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς) (hs0 : |s0| ≤ 1 / 2) (lev : ℕ)
    {γB : ℝ → ℂ} (hγ : Continuous γB) (hγb : ∃ C c : ℝ, ∀ τ, ‖γB τ‖ ≤ C * Real.exp (c * |τ|))
    (hlev : ∀ N, lev ∣ N → N ≠ 0 → Lvl b0 (-1) d.fB N ∧ 2 ∣ N) :
    Fin1 σ0.S lev (-1) ς (b0 + n ^ 2) (KBd d γB ς s0 j) := by
  have hς' : b0 + 1 < ς := by linarith
  have hx : -ς ≠ s0 := by have := (abs_le.1 hs0).1; intro e; linarith
  obtain ⟨hc, C, hC⟩ := continuous_and_bounded_tprod_vertical_line pk.hB (Or.inr rfl) hς'
  obtain ⟨Cγ, cγ, hCγ⟩ := hγb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hh : Integrable (fun τ : ℝ => h0 s0 j (-ς + τ * Complex.I) * γB τ *
      ∏' v, pk.ℓB v (-ς + τ * Complex.I)) := by
    have := h0_int s0 (-ς) j hx (H := fun τ : ℝ => γB τ * ∏' v, pk.ℓB v (((-1 : ℤ) : ℂ) * ς + τ * Complex.I))
      (hγ.mul hc) ⟨Cγ * C, cγ, fun τ => by
        rw [norm_mul]
        calc ‖γB τ‖ * ‖∏' v, pk.ℓB v (((-1 : ℤ) : ℂ) * ς + τ * Complex.I)‖ ≤ (Cγ * Real.exp (cγ * |τ|)) * C :=
              mul_le_mul (hCγ τ) (hC τ) (norm_nonneg _) ((norm_nonneg _).trans (hCγ τ))
          _ = Cγ * C * Real.exp (cγ * |τ|) := by ring⟩
    simpa [mul_assoc] using this
  have := fin1_gen hL hO hU hn hb (conjPlace_mem_placeSet σ0) (P := fun v => φ.DatumWhittakerModel ψ true v) (Or.inr rfl) (f := d.fB)
    (fun v => (d.hol v).2) (fun v => KernelWhittakerFamily.whittaker_localSpace hI hO hU φ ψ true v) d.T'
    (fun v hv => ⟨(d.sph v hv).2.1, (d.sph v hv).2.2.2⟩) hς' hh lev hlev
  rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num] at this
  exact this
end
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
theorem ev_sum_in (F : Finset (Pl E)) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E) {w : Pl E} (hw : w ∈ F) :
    AutomorphicRepresentationsGL.ev w (∑ v ∈ F, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) = AutomorphicRepresentationsGL.ev w y := by
  rw [map_sum, Finset.sum_eq_single w (fun v _ hv => by rw [AutomorphicRepresentationsGL.ev_update_ne (Ne.symm hv), map_zero])
    (fun h => absurd hw h), AutomorphicRepresentationsGL.ev_update_self]
theorem ev_sum_out (F : Finset (Pl E)) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E) {w : Pl E} (hw : w ∉ F) :
    AutomorphicRepresentationsGL.ev w (∑ v ∈ F, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun v hv => by rw [AutomorphicRepresentationsGL.ev_update_ne (by rintro rfl; exact hw hv), map_zero]
theorem chi_fin (ψ : UnramifiedTraceCharacter E) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (F : Finset (Pl E)) (hF : ∀ w ∉ F, ‖AutomorphicRepresentationsGL.ev w y‖ ≤ 1) :
    ψ.χ (0, y) = ∏ w ∈ F, (ψ.loc w (AutomorphicRepresentationsGL.ev w y) : ℂ) := by
  have e : ((0 : ArchimedeanCompletionProduct E), y) = ((0 : ArchimedeanCompletionProduct E), ∑ w ∈ F, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) +
      ((0 : ArchimedeanCompletionProduct E), y - ∑ w ∈ F, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) := by
    ext <;> simp
  rw [e, AddChar.map_add_eq_mul, KernelLocalCharacters.chi_int ψ (y - ∑ w ∈ F, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) (fun w => ?_), mul_one]
  · have e2 : ((0 : ArchimedeanCompletionProduct E), ∑ w ∈ F, AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) = ∑ w ∈ F, ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [e2]
    have hs : ∀ s : Finset (Pl E), ψ.χ (∑ w ∈ s, ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y))) =
        ∏ w ∈ s, ψ.χ ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd w 0 (AutomorphicRepresentationsGL.ev w y)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    rw [hs]
    exact Finset.prod_congr rfl fun w _ => ψ.loc_eq w _
  · rw [map_sub]
    by_cases hw : w ∈ F
    · rw [ev_sum_in F y hw, sub_self, norm_zero]; exact zero_le_one
    · rw [ev_sum_out F y hw, sub_zero]; exact hF w hw
end

section
variable {S : Finset (Pl E)}
theorem semilocalChar_mul_finprod_eq_one (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) (q : E) :
    semilocalAddCharRational S ψ.χ q * ∏ᶠ w : SymplecticTransfer.Pf E S, (ψ.loc w.1 (toV w.1 q) : ℂ) = 1 := by
  classical
  have h := KernelLocalCharacters.semilocalChar_mul_complement_eq_one ψ S q
  set F0 := (int_cof q).toFinset
  have hev : ∀ w, AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q - ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (toV v q)) =
      if w ∈ S then 0 else toV w q := fun w => by
    have e : ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (toV v q) = ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)) := rfl
    rw [e, map_sub]
    split_ifs with hw
    · rw [ev_sum_in S _ hw, sub_self]
    · rw [ev_sum_out S _ hw, sub_zero]; rfl
  rw [chi_fin ψ _ F0 (fun w hw => by
    rw [hev]; split_ifs
    · simp
    · simpa [F0] using hw)] at h
  convert h using 2
  rw [finprod_eq_prod_of_mulSupport_subset (s := F0.subtype fun w => w ∉ S)]
  · rw [Finset.prod_subtype_eq_prod_filter (s := F0) (p := fun w => w ∉ S)
      (f := fun w : Pl E => ((ψ.loc w (toV w q) : Circle) : ℂ)), Finset.prod_filter]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hev]; split_ifs with h1 <;> simp
  · intro w hw
    simp only [Function.mem_mulSupport] at hw
    simp only [Finset.mem_coe, Finset.mem_subtype, F0, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hle
    exact hw (by rw [ψ.triv w.1 _ hle]; simp)
theorem pV_mem_NG_of_uniT (v : V E) {ν : RationalUnitaryGroup E n} (hν : SymplecticTransfer.UniT ν.1) : pV v (rationalPointsToAdelic₂ (eQ ν)) ∈ OddUnitaryBorelRadical n (UnitaryLift.SemilocalCompletion v) := by
  rw [mem_NG_iff_unitriangular_reindex]
  show SymplecticTransfer.UniT (rG (UnitaryLift.oddUnitaryMap (prA v) (UnitaryLift.adeleProjection_star v) (UnitaryLift.oddUnitaryMap (φK E) UnitaryLift.φK_star (eQ ν))))
  rw [rG_mapG_eq_map, rG_mapG_eq_map, rG_eQ_eq]
  exact unitriangular_map _ (unitriangular_map _ hν)
theorem unipotentArg_localComponent_rational (v : V E) (ν : RationalUnitaryGroup E n) : UnitaryLift.whittakerArgument (pV v (rationalPointsToAdelic₂ (eQ ν))) = prA v (φK E (rationalSuperdiagSum ν)) := by
  show UnitaryLift.whittakerArgument (UnitaryLift.oddUnitaryMap (prA v) (UnitaryLift.adeleProjection_star v) (UnitaryLift.oddUnitaryMap (φK E) UnitaryLift.φK_star (eQ ν))) = _
  rw [KernelLocalCharacters.unipotentArg_map, KernelLocalCharacters.unipotentArg_map, superdiagSum_eQ]
end

section
variable {S : Finset (Pl E)}
theorem fin_loc (x : E) : (Function.mulSupport fun w : SymplecticTransfer.Pf E S => (ψ.loc w.1 (toV w.1 x) : ℂ)).Finite :=
  ((int_cof x).preimage Subtype.val_injective.injOn).subset fun w hw => by
    simp only [Function.mem_mulSupport] at hw
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    intro hle; exact hw (by rw [ψ.triv w.1 _ hle]; simp)
theorem finiteWhittaker_rational_unipotent_mul (hL : LocalSectionProperties) (hn : 1 ≤ n) (hS : ∀ w ∈ S, cP w ∈ S) {f : LocalSectionFamilies₂ S n} {s s' : ℂ} {N : ℕ} (hN0 : N ≠ 0)
    (T' : Finset (RealSubfieldPlacesOutside S)) (hls : ∀ v, IsWhittakerSectionOfLevel (ψ.at v.1) s' (f v s) N)
    (hsph : ∀ v ∉ T', UnitaryLift.Odd (ψ.at v.1) ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, f v s k 1 = 1)
    {ν : RationalUnitaryGroup E n} (hν : SymplecticTransfer.UniT ν.1) (γ : RationalUnitaryGroup E n) :
    wF ψ N f s (rationalPointsToAdelic₂ (eQ (ν * γ))) =
      (∏ᶠ w : SymplecticTransfer.Pf E S, (ψ.loc w.1 (toV w.1 (rationalSuperdiagSum ν)) : ℂ)) * wF ψ N f s (rationalPointsToAdelic₂ (eQ γ)) := by
  set f' : SymplecticTransfer.Pf E S → ℂ := fun w => (ψ.loc w.1 (toV w.1 (rationalSuperdiagSum ν)) : ℂ)
  have e1 : ∀ v : RealSubfieldPlacesOutside S, sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ (ν * γ)))) =
      (∏ w : Ov v.1, f' (v.pf w)) * sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (f v s)) (pV v.1 (rationalPointsToAdelic₂ (eQ γ))) := by
    intro v
    rw [map_mul, map_mul, map_mul, ((hL E n v.1 (ψ.at v.1) hn).1 s' (f v s) N (hls v)).1 _ (pV_mem_NG_of_uniT v.1 hν), unipotentArg_localComponent_rational]
    rfl
  obtain ⟨h1, h2⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS f' (fin_loc (ψ := ψ) _)
  show ∏ᶠ v : RealSubfieldPlacesOutside S, _ = _ * ∏ᶠ v : RealSubfieldPlacesOutside S, _
  simp only [e1]
  rw [finprod_mul_distrib h1 (wF_fin hL hn hN0 T' hls hsph (eQ γ)), h2]
end
section
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem kernel_unipotent_mul (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ}
    (d : pk.AdmissibleSectionData ℒ ξ) {ς s0 : ℝ} (j N : ℕ) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς)
    (hN : Lvl b0 1 d.fA N ∧ 2 ∣ N ∧ N ≠ 0) (ν : RationalUnitaryGroup E n) (hν : SymplecticTransfer.UniT ν.1) (γ : RationalUnitaryGroup E n) (u : ℝ) :
    semilocalAddCharRational σ0.S ψ.χ (rationalSuperdiagSum ν) * KAd d ς s0 j N (ν * γ) u = KAd d ς s0 j N γ u := by
  have hς' : b0 + 1 < ς := by linarith
  have hs : ∀ τ : ℝ, b0 + 1 < (1 : ℤ) * (((1 : ℤ) : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rw [line_re (Or.inl rfl)]; exact hς'
  have hsp : ∀ τ : ℝ, ∀ v ∉ d.T', UnitaryLift.Odd (ψ.at v.1) ∧
      ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, d.fA v (((1 : ℤ) : ℂ) * ς + τ * Complex.I) k 1 = 1 := fun τ v hv => by
    obtain ⟨-, ho, ⟨W, hW1, -, -, hWf⟩, -⟩ := d.sph v hv
    exact ⟨ho, fun k hk => by rw [hWf _ (hs τ) k hk]; exact hW1⟩
  have key := fun τ : ℝ => finiteWhittaker_rational_unipotent_mul hL hn (conjPlace_mem_placeSet σ0) hN.2.2 d.T'
    (fun v => localSection_of_level (ψ := ψ) hO hU (fun v => (d.hol v).1) (fun v => KernelWhittakerFamily.whittaker_localSpace hI hO hU φ ψ false v) hN.1 hN.2.1 v (hs τ))
    (hsp τ) hν γ
  have hp := semilocalChar_mul_finprod_eq_one ψ σ0.S (rationalSuperdiagSum ν)
  unfold KAd KX
  simp only [key]
  have e : ∀ τ : ℝ, (fun τ : ℝ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) τ *
      (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I) *
      ((∏ᶠ w : SymplecticTransfer.Pf E σ0.S, (ψ.loc w.1 (toV w.1 (rationalSuperdiagSum ν)) : ℂ)) * wF ψ N d.fA (((1 : ℤ) : ℂ) * ς + τ * Complex.I) (rationalPointsToAdelic₂ (eQ γ))) =
      (∏ᶠ w : SymplecticTransfer.Pf E σ0.S, (ψ.loc w.1 (toV w.1 (rationalSuperdiagSum ν)) : ℂ)) *
      ((fun τ : ℝ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) τ *
      (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I) * wF ψ N d.fA (((1 : ℤ) : ℂ) * ς + τ * Complex.I) (rationalPointsToAdelic₂ (eQ γ))) :=
    fun τ => by ring
  simp only [e, integral_const_mul]
  linear_combination (2 * Real.pi : ℂ)⁻¹ * (∫ τ : ℝ, (fun τ : ℝ => h0 s0 j (ς + τ * Complex.I) * ∏' v, pk.ℓA v (ς + τ * Complex.I)) τ *
      (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I) * wF ψ N d.fA (((1 : ℤ) : ℂ) * ς + τ * Complex.I) (rationalPointsToAdelic₂ (eQ γ))) * hp
end

section
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem fac_ne {ι : Type} {g : ι → ℂ} (hf : (Function.mulSupport g).Finite) (hne : ∏ᶠ i, g i ≠ 0) (i : ι) :
    g i ≠ 0 := fun hi => hne (by
  classical
  rw [finprod_eq_prod _ hf]
  exact Finset.prod_eq_zero (i := i) (by simp [hi]) hi)
theorem transB (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ}
    (d : pk.AdmissibleSectionData ℒ ξ) {ς s0 : ℝ} (j : ℕ) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς) (γB : ℝ → ℂ) (R : ℝ)
    (hR : ∀ (s : ℂ) x, b0 + 1 < -s.re → d.fB pk.v2 s x ≠ 0 →
      ∃ a b β, (∀ i j, ‖β.1 i j‖ ≤ R) ∧ x = UnitaryLift.mH a * UnitaryLift.nH b * UnitaryLift.wH n _ * UnitaryLift.nH β) (N : ℕ)
    (hN : Lvl b0 (-1) d.fB N ∧ 2 ∣ N ∧ ∀ w : Ov pk.v2.1, ‖(N : Fv E w.1)‖ * max 1 R < 1) (γ : RationalUnitaryGroup E n) (u : ℝ)
    (h : KBd d γB ς s0 j N γ u ≠ 0) : (lowerLeftBlock₂ γ).det ≠ 0 := by
  have hς' : b0 + 1 < ς := by linarith
  obtain ⟨τ, hτ⟩ := exists_wF_ne_zero_of_KX_ne_zero h
  have hs : b0 + 1 < (-1 : ℤ) * (((-1 : ℤ) : ℂ) * ς + τ * Complex.I).re := by
    rw [line_re (Or.inr rfl)]; exact hς'
  have hls := fun v => localSection_of_level (ψ := ψ) hO hU (fun v => (d.hol v).2) (fun v => KernelWhittakerFamily.whittaker_localSpace hI hO hU φ ψ true v)
    hN.1 hN.2.1 v hs
  have hsp : ∀ v ∉ d.T', UnitaryLift.Odd (ψ.at v.1) ∧
      ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, d.fB v (((-1 : ℤ) : ℂ) * ς + τ * Complex.I) k 1 = 1 := fun v hv => by
    obtain ⟨-, ho, -, ⟨W, hW1, -, -, hWf⟩⟩ := d.sph v hv
    exact ⟨ho, fun k hk => by rw [hWf _ hs k hk]; exact hW1⟩
  have hfin := wF_fin hL hn hN.1.1 d.T' hls hsp (eQ γ)
  have hv2 := fac_ne hfin hτ pk.v2
  have hsupp : ∀ x, d.fB pk.v2 (((-1 : ℤ) : ℂ) * ς + τ * Complex.I) x ≠ 0 →
      ∃ (a : UnitaryLift.LocalSiegelLevi n pk.v2.1) (b β : UnitaryLift.Skew n (UnitaryLift.SemilocalCompletion pk.v2.1)), (∀ i j, ‖β.1 i j‖ ≤ R) ∧
        x = UnitaryLift.mH a * UnitaryLift.nH b * UnitaryLift.wH n _ * UnitaryLift.nH β := fun x hx =>
    hR _ x (by have := line_re (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1) ς τ; push_cast at this ⊢; linarith) hx
  have := ((hL E n pk.v2.1 (ψ.at pk.v2.1) hn).1 _ _ N (hls pk.v2)).2.2.2 R hsupp hN.2.2 _ hv2 (UnitaryLift.chosenPlaceAbove₂ pk.v2.1)
  rw [mW_pV_eq_mv] at this
  intro h0
  apply this
  have e : (mv (UnitaryLift.chosenPlaceAbove₂ pk.v2.1).1 γ).submatrix (hi n) (lo n) = (lowerLeftBlock₂ γ).map (toV (UnitaryLift.chosenPlaceAbove₂ pk.v2.1).1) := rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
end
end KD
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
open UnitaryLift (UnramifiedTraceCharacter RealSubfieldPlacesOutside V Ov SemilocalCompletion evO cP prA)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def IsCharIntegralOutside (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) (y : E) : Prop :=
  ∀ w : SymplecticTransfer.Pf E S, ∀ z : Fv E w.1, ‖z‖ ≤ 1 → ψ.loc w.1 (toV w.1 y * z) = 1
theorem semilocalChar_mul_eq_one_of_isCharIntegralOutside (ψ : UnramifiedTraceCharacter E) {S : Finset (Pl E)} {y : E} (h : IsCharIntegralOutside ψ S y) (x : 𝓞 E) :
    semilocalAddCharRational S ψ.χ (y * x) = 1 := by
  have key := KD.semilocalChar_mul_finprod_eq_one ψ S (y * x)
  have e : (fun w : SymplecticTransfer.Pf E S => ((ψ.loc w.1 (toV w.1 (y * x)) : Circle) : ℂ)) = fun _ => 1 := funext fun w => by
    rw [map_mul, h w _ (SymplecticTransfer.norm_toCompletion_integer_le_one x)]; simp
  rw [e, finprod_one, mul_one] at key
  exact key
theorem row_iff (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) (c : E) (r : Fin n → E) :
    (∀ x : Fin n → 𝓞 E, semilocalAddCharRational S ψ.χ (c * (r ⬝ᵥ fun i => (x i : E))) = 1) ↔ ∀ i, IsCharIntegralOutside ψ S (c * r i) := by
  classical
  refine ⟨fun h i w z hz => ann_y ψ S (y := c * r i) (fun x => ?_) w.2 z hz, fun h x => ?_⟩
  · have := h (Pi.single i x)
    have e : r ⬝ᵥ (fun j => (((Pi.single i x : Fin n → 𝓞 E) j : 𝓞 E) : E)) = r i * x := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    rwa [e, ← mul_assoc] at this
  · have e : c * (r ⬝ᵥ fun i => (x i : E)) = ∑ i, c * r i * (x i : E) := by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    rw [e]
    have := D.addChar_map_sum_complex (D.chA S ψ.χ) Finset.univ fun i => c * r i * (x i : E)
    refine this.trans (Finset.prod_eq_one fun i _ => semilocalChar_mul_eq_one_of_isCharIntegralOutside ψ (h i) (x i))
theorem addChar_map_sum {A M ι : Type} [AddCommMonoid A] [CommMonoid M] (χ : AddChar A M) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, χ.map_add_eq_mul, ih]
theorem eval_localProj_eq_toCompletion (v : V E) (w : Ov v) (q : E) : evO w (prA v (φK E q)) = toV w.1 q := rfl
theorem ev_arg (v : V E) (w : Ov v) (N : ℕ) (a : GL (Fin n) E) (x : Fin n → SemilocalCompletion v) :
    evO w ((N : SemilocalCompletion v) * ((SymplecticTransfer.eA n (SemilocalCompletion v) ᵥ* (GeneralLinearGroup.map ((prA v).comp (φK E)) a).val) ⬝ᵥ x)) =
      ∑ i, toV w.1 ((N : E) * (SymplecticTransfer.eA n E ᵥ* a.val) i) * evO w (x i) := by
  have e : SymplecticTransfer.eA n (SemilocalCompletion v) ᵥ* (GeneralLinearGroup.map ((prA v).comp (φK E)) a).val =
      fun i => (prA v).comp (φK E) ((SymplecticTransfer.eA n E ᵥ* a.val) i) := by
    ext1 i
    rw [← SymplecticTransfer.lastBasisVector_map ((prA v).comp (φK E))]
    simp only [vecMul, dotProduct, map_sum, map_mul]
    rfl
  rw [e, map_mul, map_natCast]
  simp only [dotProduct, map_sum, map_mul, Finset.mul_sum, map_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; rfl
theorem norm_ev_le {v : V E} {x : Fin n → SemilocalCompletion v} (h : ‖x‖ ≤ 1) (i : Fin n) (w : Ov v) : ‖evO w (x i)‖ ≤ 1 :=
by
  have e : ‖(x i : (u : Ov v) → Fv E u.1) w‖ ≤ ‖(x i : (u : Ov v) → Fv E u.1)‖ := norm_le_pi_norm _ w
  exact e.trans ((norm_le_pi_norm x i).trans h)
theorem condLoc {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (ψ : UnramifiedTraceCharacter E) (N : ℕ) (a : GL (Fin n) E) :
    (∀ x : Fin n → 𝓞 E, semilocalAddCharRational S ψ.χ (N * ((SymplecticTransfer.eA n E ᵥ* a.val) ⬝ᵥ fun i => (x i : E))) = 1) ↔
    ∀ v : RealSubfieldPlacesOutside S, ∀ x : Fin n → UnitaryLift.SemilocalCompletion v.1, ‖x‖ ≤ 1 →
      UnitaryLift.semilocalAddChar₂ (ψ.at v.1) (N * ((SymplecticTransfer.eA n _ ᵥ* (GeneralLinearGroup.map ((prA v.1).comp (φK E)) a).val) ⬝ᵥ x)) = 1 := by
  classical
  rw [row_iff]
  constructor
  · intro h v x hx
    refine Finset.prod_eq_one fun w _ => ?_
    rw [ev_arg]
    have e : ψ.loc w.1 (∑ i, toV w.1 ((N : E) * (SymplecticTransfer.eA n E ᵥ* a.val) i) * evO w (x i)) = 1 := by
      rw [addChar_map_sum]
      exact Finset.prod_eq_one fun i _ => h i (v.pf w) _ (norm_ev_le hx i w)
    change ((ψ.loc w.1 _ : Circle) : ℂ) = 1
    rw [e]; simp
  · intro h i w z hz
    let v := LocalIwasawaBounds.oV hS w
    let w' : Ov v.1 := ⟨w.1, LocalIwasawaBounds.mem_placeBelow₂ hS w⟩
    let t : SemilocalCompletion v.1 := Pi.single (M := fun u : Ov v.1 => Fv E u.1) w' z
    have ht : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (x := (t : (u : Ov v.1) → Fv E u.1)) zero_le_one).2 fun u => by
      by_cases e : u = w'
      · subst e; simpa [t] using hz
      · simp [t, Pi.single_eq_of_ne e]
    have hx : ‖(Pi.single i t : Fin n → SemilocalCompletion v.1)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      by_cases e : j = i
      · subst e; simpa using ht
      · simp [Pi.single_eq_of_ne e]
    have key := h v _ hx
    have ev : ∀ u : Ov v.1, ∑ j, toV u.1 ((N : E) * (SymplecticTransfer.eA n E ᵥ* a.val) j) * evO u ((Pi.single i t : Fin n → SemilocalCompletion v.1) j) =
        toV u.1 ((N : E) * (SymplecticTransfer.eA n E ᵥ* a.val) i) * evO u t := fun u => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    unfold UnitaryLift.semilocalAddChar₂ at key
    simp only [ev_arg, ev] at key
    rw [Finset.prod_eq_single w' (fun u _ hu => by
      have : evO u t = 0 := Pi.single_eq_of_ne hu _
      simp [this]) (by simp)] at key
    have e2 : evO w' t = z := Pi.single_eq_same (M := fun u : Ov v.1 => Fv E u.1) w' z
    rw [e2] at key
    exact Circle.ext key
end KernelLocalCharacters
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

section
variable {S : Finset (Pl E)}
theorem pV_ratG_mG (v : V E) (a : GL (Fin n) E) : pV v (rationalPointsToAdelic₂ (mG a)) = mG (LocalIwasawaBounds.LocalComponentOfRational v a) := by
  show UnitaryLift.oddUnitaryMap _ _ (UnitaryLift.oddUnitaryMap _ _ (mG a)) = _
  rw [mapG_leviElement, mapG_leviElement]; rfl
theorem abs_det_localComponent_eq_prod {v : V E} (a : GL (Fin n) E) : UnitaryLift.abA (LocalIwasawaBounds.LocalComponentOfRational v a) = ∏ w : Ov v, ‖toV w.1 a.val.det‖ := by
  unfold UnitaryLift.abA
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  show UnitaryLift.evO w ((a.val.map (φK E)).map (prA v)).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
theorem map_eval_rational_eq_map_toCompletion (w : Pl E) (a : GL (Fin n) E) :
    GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 = GeneralLinearGroup.map (toV w) a := rfl
theorem ofReal_fp {ι : Type} {f : ι → ℝ} (hf : (Function.mulSupport f).Finite) :
    ((∏ᶠ i, f i : ℝ) : ℂ) = ∏ᶠ i, (f i : ℂ) := by
  have h' : (Function.mulSupport fun i => (f i : ℂ)) ⊆ hf.toFinset := fun i hi => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport] at hi ⊢
    exact fun e => hi (by rw [e, Complex.ofReal_one])
  rw [finprod_eq_prod _ hf, finprod_eq_prod_of_mulSupport_subset _ h', Complex.ofReal_prod]
theorem cpow_split {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s c : ℂ) :
    (y : ℂ) ^ s * ((x : ℂ) ^ (s + c) * (z : ℂ) ^ s) = (x : ℂ) ^ c * (((z * (y * x) : ℝ)) : ℂ) ^ s := by
  rw [Complex.cpow_add _ _ (by exact_mod_cast hx.ne'), Complex.ofReal_mul z,
    Complex.mul_cpow_ofReal_nonneg hz.le (mul_pos hy hx).le, Complex.ofReal_mul y,
    Complex.mul_cpow_ofReal_nonneg hy.le hx.le]
  ring
end

section
theorem zero_lt_detNormOutside (S : Finset (Pl E)) (a : GL (Fin n) E) : 0 < dS S a :=
  fp_pos fun v => norm_pos_iff.2 ((map_ne_zero (toV v.1)).2 (det_map_ne a (RingHom.id E)))
theorem zero_lt_SDAt {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) : 0 < LocalConstantProduct d := fp_pos d.pos
theorem fin_mul {ι : Type} {f g : ι → ℂ} (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite) :
    (Function.mulSupport fun i => f i * g i).Finite := (hf.union hg).subset (Function.mulSupport_mul f g)
theorem wF_cell (hL : LocalSectionProperties) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ} (hp : Pure (φ.P ψ) ξ) (d : pk.AdmissibleSectionData ℒ ξ)
    {s : ℂ} (hs : b0 + 1 < s.re) {N : ℕ} (hN0 : N ≠ 0) (hls : ∀ v, IsWhittakerSectionOfLevel (ψ.at v.1) ((1 : ℤ) * s) (d.fA v s) N)
    (hsp : ∀ v ∉ d.T', UnitaryLift.Odd (ψ.at v.1) ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, d.fA v s k 1 = 1) (a : GL (Fin n) E) :
    wF ψ N d.fA s (rationalPointsToAdelic₂ (mG a)) = open Classical in
      if ∀ x : Fin n → 𝓞 E, semilocalAddCharRational σ0.S ψ.χ (N * ((SymplecticTransfer.eA n E ᵥ* a.val) ⬝ᵥ fun i => (x i : E))) = 1 then
        (LevelVolumeFactor σ0.S n N : ℂ) * (dS σ0.S a : ℂ) ^ ((1 : ℤ) * s + 1 + n / 2) * (∏ v ∈ pk.T, pk.p v s) *
          (LocalConstantProduct d : ℂ) ^ s * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 else 0 := by
  classical
  have hS := conjPlace_mem_placeSet σ0
  set wv := fun v : RealSubfieldPlacesOutside σ0.S => sectionWhittakerIntegral (ψ.at v.1) (sectionExtendByZero (PrincipalCongruenceOddUnitary n v.1 N) (d.fA v s)) (pV v.1 (rationalPointsToAdelic₂ (mG a))) with hwv
  have hfin : (Function.mulSupport wv).Finite := wF_fin hL hn hN0 d.T' hls hsp (mG a)
  have hloc := fun v : RealSubfieldPlacesOutside σ0.S => ((hL E n v.1 (ψ.at v.1) hn).1 _ _ N (hls v)).2.1 (LocalIwasawaBounds.LocalComponentOfRational v.1 a)
  have hF : wF ψ N d.fA s (rationalPointsToAdelic₂ (mG a)) = ∏ᶠ v, wv v := rfl
  split_ifs with hc
  · have hv : ∀ v : RealSubfieldPlacesOutside σ0.S, ∀ x : Fin n → UnitaryLift.SemilocalCompletion v.1, ‖x‖ ≤ 1 →
        UnitaryLift.semilocalAddChar₂ (ψ.at v.1) (N * ((SymplecticTransfer.eA n _ ᵥ* (LocalIwasawaBounds.LocalComponentOfRational v.1 a).val) ⬝ᵥ x)) = 1 := (KernelLocalCharacters.condLoc hS ψ N a).1 hc
    set c1 : RealSubfieldPlacesOutside σ0.S → ℂ := fun v => ((∏ w : Ov v.1, ‖(N : Fv E w.1)‖ ^ n : ℝ) : ℂ)
    set c2 : RealSubfieldPlacesOutside σ0.S → ℂ := fun v => (UnitaryLift.abA (LocalIwasawaBounds.LocalComponentOfRational v.1 a) : ℂ) ^ ((1 : ℤ) * s + 1 + n / 2)
    set c3 : RealSubfieldPlacesOutside σ0.S → ℂ := fun v => pk.p v s
    set c4 : RealSubfieldPlacesOutside σ0.S → ℂ := fun v => (d.A v : ℂ) ^ s
    set c5 : RealSubfieldPlacesOutside σ0.S → ℂ := fun v => UnitaryLift.tensorOverPlaces (fun w => ξ (v.pf w)) (LocalIwasawaBounds.LocalComponentOfRational v.1 a)
    have e : ∀ v, wv v = c1 v * c2 v * c3 v * c4 v * c5 v := fun v => by
      simp only [wv, pV_ratG_mG]
      rw [hloc v, if_pos (hv v), d.one v s hs, Pi.smul_apply, smul_eq_mul]
      simp only [c1, c2, c3, c4, c5]; ring
    set f1 : SymplecticTransfer.Pf E σ0.S → ℂ := fun w => ((‖toV w.1 (N : E)‖ ^ n : ℝ) : ℂ)
    have hf1 : (Function.mulSupport f1).Finite :=
      ((unit_cof (Nat.cast_ne_zero.2 hN0)).preimage Subtype.val_injective.injOn).subset fun w hw => by
        simp only [Function.mem_mulSupport, f1] at hw
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        intro e; exact hw (by rw [e]; simp)
    obtain ⟨h1f, h1⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS f1 hf1
    have e1 : c1 = fun v => ∏ w : Ov v.1, f1 (v.pf w) := funext fun v => by
      simp only [c1, f1, Complex.ofReal_prod, natCast_eq_toCompletion]
    set f2 : SymplecticTransfer.Pf E σ0.S → ℝ := fun w => ‖toV w.1 a.val.det‖
    have hf2 : (Function.mulSupport f2).Finite := fin_sub σ0.S (hasFiniteMulSupport_norm_toCompletion (det_map_ne a (RingHom.id E)))
    obtain ⟨h2f, h2⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS f2 hf2
    have e2 : ∀ v : RealSubfieldPlacesOutside σ0.S, UnitaryLift.abA (LocalIwasawaBounds.LocalComponentOfRational v.1 a) = ∏ w : Ov v.1, f2 (v.pf w) := fun v => abs_det_localComponent_eq_prod a
    have hc2 : ∏ᶠ v, c2 v = (dS σ0.S a : ℂ) ^ ((1 : ℤ) * s + 1 + n / 2) := by
      simp only [c2, e2]
      rw [SymplecticTransfer.HeightsAndSections.fp_cpow (fin_ev h2f) (fun v => Finset.prod_nonneg fun w _ => norm_nonneg _), h2]; rfl
    have h2f' : (Function.mulSupport c2).Finite := h2f.subset fun v hv => by
      simp only [Function.mem_mulSupport] at hv ⊢
      intro e; exact hv (by simp only [c2, e2]; rw [e, Complex.ofReal_one, Complex.one_cpow])
    have h3f : (Function.mulSupport c3).Finite := (pk.T : Set (RealSubfieldPlacesOutside σ0.S)).toFinite.subset fun v hv => by
      by_contra hc'; exact hv (by simp only [c3]; rw [((pk.hp v).2.2 hc')]; rfl)
    have hc3 : ∏ᶠ v, c3 v = ∏ v ∈ pk.T, pk.p v s := finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'; exact hv (by simp only [c3]; rw [((pk.hp v).2.2 hc')]; rfl)
    have hA1 : ∀ᶠ v in cofinite, d.A v = 1 := Filter.eventually_cofinite.2 ((d.T' : Set (RealSubfieldPlacesOutside σ0.S)).toFinite.subset
      fun v hv => by by_contra hc'; exact hv (d.sph v hc').1)
    have h4f : (Function.mulSupport c4).Finite := (Filter.eventually_cofinite.1 hA1).subset fun v hv => by
      simp only [Function.mem_mulSupport] at hv ⊢
      intro e; exact hv (by simp only [c4]; rw [e, Complex.ofReal_one, Complex.one_cpow])
    have hc4 : ∏ᶠ v, c4 v = (LocalConstantProduct d : ℂ) ^ s := SymplecticTransfer.HeightsAndSections.fp_cpow hA1 (fun v => (d.pos v).le) s
    set f5 : SymplecticTransfer.Pf E σ0.S → ℂ := fun w => ξ w (GeneralLinearGroup.map (toV w.1) a)
    have hf5 : (Function.mulSupport f5).Finite := finite_mulSupport_local_factors hp.2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2
    obtain ⟨h5f, h5⟩ := LocalIwasawaBounds.finite_mulSupport_and_finprod_placesAbove hS f5 hf5
    have e5 : c5 = fun v => ∏ w : Ov v.1, f5 (v.pf w) := rfl
    have h1f' : (Function.mulSupport c1).Finite := by rw [e1]; exact h1f
    have h5f' : (Function.mulSupport c5).Finite := by rw [e5]; exact h5f
    rw [hF, show wv = fun v => c1 v * c2 v * c3 v * c4 v * c5 v from funext e,
      finprod_mul_distrib (fin_mul (fin_mul (fin_mul h1f' h2f') h3f) h4f) h5f',
      finprod_mul_distrib (fin_mul (fin_mul h1f' h2f') h3f) h4f,
      finprod_mul_distrib (fin_mul h1f' h2f') h3f, finprod_mul_distrib h1f' h2f', hc2, hc3, hc4, e1, h1, e5, h5]
    congr 1; congr 1; congr 1; congr 1
    · rw [LevelVolumeFactor, ofReal_fp (f := fun w : SymplecticTransfer.Pf E σ0.S => ‖toV w.1 (N : E)‖ ^ n) ?_]
      exact hf1.subset fun w hw => by
        simp only [Function.mem_mulSupport, f1] at hw ⊢; exact fun e => hw (by exact_mod_cast e)
  · push Not at hc
    obtain ⟨v, hv⟩ : ∃ v : RealSubfieldPlacesOutside σ0.S, ¬ ∀ x : Fin n → UnitaryLift.SemilocalCompletion v.1, ‖x‖ ≤ 1 →
        UnitaryLift.semilocalAddChar₂ (ψ.at v.1) (N * ((SymplecticTransfer.eA n _ ᵥ* (LocalIwasawaBounds.LocalComponentOfRational v.1 a).val) ⬝ᵥ x)) = 1 := by
      by_contra h'; push Not at h'
      obtain ⟨x, hx⟩ := hc
      exact hx ((KernelLocalCharacters.condLoc hS ψ N a).2 h' x)
    have h0 : wv v = 0 := by
      simp only [wv, pV_ratG_mG]; rw [hloc v, if_neg hv]
    rw [hF, finprod_eq_prod _ hfin]
    exact Finset.prod_eq_zero (i := v) (by simp [h0]) h0
end

section
theorem kernel_eq_ite_on_cell (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) {pk : LocalPack m σ0 φ} {ξ}
    (hp : Pure (φ.P ψ) ξ) (d : pk.AdmissibleSectionData ℒ ξ) {ς s0 : ℝ} (j : ℕ) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς) (N : ℕ) (hN0 : N ≠ 0)
    (hN : Lvl b0 1 d.fA N ∧ 2 ∣ N) (a : GL (Fin n) E) (u : ℝ) (hu : 0 < u) :
    KAd d ς s0 j N ((grU σ0.S (conjPlace_mem_placeSet σ0) n).mm a) u =
    open Classical in if ∀ x : Fin n → 𝓞 E, semilocalAddCharRational σ0.S ψ.χ (N * ((SymplecticTransfer.eA n E ᵥ* a.val) ⬝ᵥ fun i => (x i : E))) = 1 then
      (LevelVolumeFactor σ0.S n N : ℂ) * (dS σ0.S a ^ (1 + n / 2 : ℝ) : ℝ) * localPackMellinKernel pk ς s0 j (LocalConstantProduct d * (u * dS σ0.S a)) *
        productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 else 0 := by
  classical
  have hς' : b0 + 1 < ς := by linarith
  have hs1 : ∀ τ : ℝ, b0 + 1 < (1 : ℤ) * (((1 : ℤ) : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rw [line_re (Or.inl rfl)]; exact hς'
  have hs : ∀ τ : ℝ, b0 + 1 < (((1 : ℤ) : ℂ) * ς + τ * Complex.I).re := fun τ => by
    have := hs1 τ; simpa using this
  have hsp : ∀ τ : ℝ, ∀ v ∉ d.T', UnitaryLift.Odd (ψ.at v.1) ∧
      ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v.1, d.fA v (((1 : ℤ) : ℂ) * ς + τ * Complex.I) k 1 = 1 := fun τ v hv => by
    obtain ⟨-, ho, ⟨W, hW1, -, -, hWf⟩, -⟩ := d.sph v hv
    exact ⟨ho, fun k hk => by rw [hWf _ (hs1 τ) k hk]; exact hW1⟩
  have key := fun τ : ℝ => wF_cell hL hn hp d (hs τ) hN0
    (fun v => localSection_of_level (ψ := ψ) hO hU (fun v => (d.hol v).1) (fun v => KernelWhittakerFamily.whittaker_localSpace hI hO hU φ ψ false v) hN.1 hN.2 v (hs1 τ))
    (hsp τ) a
  have e0 : eQ ((grU σ0.S (conjPlace_mem_placeSet σ0) n).mm a) = mG a := by rw [adelicDatum_levi, MulEquiv.apply_symm_apply]
  unfold KAd KX
  rw [e0]
  simp only [key]
  split_ifs with hc
  · unfold localPackMellinKernel CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral
    have hd := zero_lt_detNormOutside σ0.S a
    have hA := zero_lt_SDAt d
    have e : ∀ τ : ℝ, h0 s0 j (ς + τ * Complex.I) * (∏' v, pk.ℓA v (ς + τ * Complex.I)) *
        (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I) *
        ((LevelVolumeFactor σ0.S n N : ℂ) * (dS σ0.S a : ℂ) ^ (((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) * ς + τ * Complex.I) + 1 + n / 2) *
          (∏ v ∈ pk.T, pk.p v (((1 : ℤ) : ℂ) * ς + τ * Complex.I)) *
          (LocalConstantProduct d : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I) * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2) =
        ((LevelVolumeFactor σ0.S n N : ℂ) * (dS σ0.S a : ℂ) ^ ((1 : ℂ) + n / 2) * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2) *
        ((((LocalConstantProduct d * (u * dS σ0.S a) : ℝ)) : ℂ) ^ ((ς : ℂ) + τ * Complex.I) *
          (h0 s0 j (ς + τ * Complex.I) * (∏ v ∈ pk.T, pk.p v (ς + τ * Complex.I)) *
            ∏' v, pk.ℓA v (ς + τ * Complex.I))) := fun τ => by
      have := cpow_split hd hu hA ((ς : ℂ) + τ * Complex.I) (1 + n / 2)
      simp only [Int.cast_one, one_mul]
      rw [show (ς : ℂ) + τ * Complex.I + 1 + n / 2 = (ς : ℂ) + τ * Complex.I + (1 + n / 2) by ring]
      linear_combination (LevelVolumeFactor σ0.S n N : ℂ) * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 * h0 s0 j (ς + τ * Complex.I) *
        (∏' v, pk.ℓA v (ς + τ * Complex.I)) * (∏ v ∈ pk.T, pk.p v (ς + τ * Complex.I)) * this
    simp only [e, integral_const_mul]
    rw [Complex.ofReal_cpow hd.le]
    push_cast
    ring
  · simp
end
end KD
end UnitaryConverseTheorem
end
end
