import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.CosetIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.UnipotentIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.LocalTestFunctions
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open UnitaryConverseTheorem.SectionFamilyProducts (PlacesBelowFinset IsLocalWhittakerTestFunction wS continuous_of_fSmooth)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {σ0 : Sigma0 ψ n κ}
theorem mem_SP_iff_exists_orbit_eq {v : V E} : v ∈ PlacesBelowFinset σ0 ↔ ∃ w ∈ σ0.S1, orb w = v := by
  classical
  simp [PlacesBelowFinset]
theorem orb_mem {x : Pl E} (h : x ∈ σ0.S) : orb x ∈ PlacesBelowFinset σ0 := by
  classical
  rw [Sigma0.S, Finset.mem_union] at h
  rcases h with h | h
  · exact mem_SP_iff_exists_orbit_eq.2 ⟨x, h, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    exact mem_SP_iff_exists_orbit_eq.2 ⟨w, hw, (orbit_conjPlace₂ w).symm⟩
theorem notMem_S_of_notMem_SP {v : V E} (h : v ∉ PlacesBelowFinset σ0) : ∀ w ∈ v.1, w ∉ σ0.S := fun w hw hS =>
  h (mem_iff_orb.1 hw ▸ orb_mem hS)
theorem orb_S1 {w w' : Pl E} (hw : w ∈ σ0.S1) (hw' : w' ∈ σ0.S1) (e : orb w' = orb w) : w' = w := by
  classical
  have h : w' ∈ (orb w).1 := mem_iff_orb.2 e
  simp only [orb, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact h
  · exact absurd (h ▸ hw') (σ0.sp w hw)
theorem loc_bdd {v : V E} {f : LocalOddUnitary n v → ℂ} (h : IsLocalWhittakerTestFunction ψ f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ g, ‖f g‖ ≤ B := by
  obtain ⟨hs, he, ⟨C, hC, hc⟩, -⟩ := h
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (continuous_of_fSmooth hs).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun g => ?_⟩
  by_cases h0 : f g = 0
  · simp [h0]
  obtain ⟨x, hx, hxc⟩ := hc g h0
  have e : f g = semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument x) * f (x⁻¹ * g) := by rw [← he x hx]; simp
  rw [e, norm_mul, norm_semilocalAddChar, one_mul]
  exact (hB _ hxc).trans (le_max_left _ _)
theorem ex_fin (s : Finset (V E)) (h : ∀ v : V E, LocalOddUnitary n v) : ∃ b ∈ FiniteAdelicSubgroup E n, ∀ v ∈ s, pV v b = h v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v s hv ih =>
    obtain ⟨b, hb, hs⟩ := ih
    refine ⟨b * finitePlaceInclusion v ((pV v b)⁻¹ * h v), mul_mem hb (finiteIncl_mem_finiteAdelicSubgroup _), fun u hu => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp
    · have hne : u ≠ v := fun e => hv (e ▸ hu)
      rw [finiteProj_finiteIncl_of_ne hne, mul_one, hs u hu]
end UnitaryConverseTheorem.LocalTestFunctions
namespace UnitaryConverseTheorem.SectionFamilyProducts
open UnitaryLift SymplecticTransfer UnitaryConverseTheorem.LocalTestFunctions
open AdelicSymplecticBasics (Pl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ}
theorem exists_loc (hS0 : AuxiliaryPlaceVariantAll) (hn : 1 ≤ n) (hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v)) (kk : Pl E → ℤ)
    (hdiv : ∀ w ∈ σ0.S1, ∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep ((σ0.τ0 w).tw y) (σ0.τ0 w) → (SymplecticTransfer.qv w : ℂ) ^ (-(kk w * y)) = 1) :
    ∃ FA FB : ∀ v : V E, LocalOddUnitary n v → ℂ, (∀ v ∈ PlacesBelowFinset σ0, FA v ≠ 0) ∧
      (∀ v ∈ PlacesBelowFinset σ0, IsLocalWhittakerTestFunction ψ (FA v) ∧ IsLocalWhittakerTestFunction ψ (FB v)) ∧
      ∀ w ∈ σ0.S1, ∀ 𝒲, IsUnitaryWhittakerModel (ψ.at (orb w)) 𝒲 → ∀ W ∈ 𝒲,
        (∀ y, IsIsomorphicViaPlace (atO w) 𝒲 ((σ0.τ0 w).tw y) → OddUnitaryWhittakerIntegral W (FB (orb w)) = (SymplecticTransfer.qv w : ℂ) ^ (-(kk w * y)) * OddUnitaryWhittakerIntegral W (FA (orb w))) ∧
        ((∀ y, ¬ IsIsomorphicViaPlace (atO w) 𝒲 ((σ0.τ0 w).tw y)) → OddUnitaryWhittakerIntegral W (FA (orb w)) = 0 ∧ OddUnitaryWhittakerIntegral W (FB (orb w)) = 0) := by
  classical
  have key : ∀ v : V E, ∃ a b : LocalOddUnitary n v → ℂ, v ∈ PlacesBelowFinset σ0 → a ≠ 0 ∧ IsLocalWhittakerTestFunction ψ a ∧ IsLocalWhittakerTestFunction ψ b ∧
      ∀ w : Ov v, w.1 ∈ σ0.S1 → ∀ 𝒲, IsUnitaryWhittakerModel (ψ.at v) 𝒲 → ∀ W ∈ 𝒲,
        (∀ y, IsIsomorphicViaPlace w 𝒲 ((σ0.τ0 w.1).tw y) → OddUnitaryWhittakerIntegral W b = (SymplecticTransfer.qv w.1 : ℂ) ^ (-(kk w.1 * y)) * OddUnitaryWhittakerIntegral W a) ∧
        ((∀ y, ¬ IsIsomorphicViaPlace w 𝒲 ((σ0.τ0 w.1).tw y)) → OddUnitaryWhittakerIntegral W a = 0 ∧ OddUnitaryWhittakerIntegral W b = 0) := by
    intro v
    by_cases hv : v ∈ PlacesBelowFinset σ0
    · obtain ⟨w0, hw0, rfl⟩ := mem_SP_iff_exists_orbit_eq.1 hv
      obtain ⟨a, b, ha, hf, hz⟩ := hS0 E n (orb w0) (ψ.at (orb w0)) hn (hOK _) (atO w0) (σ0.τ0 w0) (kk w0)
        (fun e => σ0.sp w0 hw0 (e ▸ hw0)) (σ0.sc w0 hw0) (hdiv w0 hw0)
      refine ⟨a, b, fun _ => ⟨ha, hf a (by simp), hf b (by simp), fun w hw => ?_⟩⟩
      obtain rfl : w = atO w0 := Subtype.ext (orb_S1 hw0 hw (orb_val w))
      exact hz
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose FA FB hk using key
  exact ⟨FA, FB, fun v hv => (hk v hv).1, fun v hv => ⟨(hk v hv).2.1, (hk v hv).2.2.1⟩,
    fun w hw => (hk (orb w) (mem_SP_iff_exists_orbit_eq.2 ⟨w, hw, rfl⟩)).2.2.2 (atO w) hw⟩
theorem WR_wS_of_locOK {κ' : ℝ} (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ0 κ') (t : UnitaryWhittaker.ArchimedeanTestVectors σ0) {F : ∀ v : V E, LocalOddUnitary n v → ℂ}
    (hF : ∀ v ∈ PlacesBelowFinset σ0, IsLocalWhittakerTestFunction ψ (F v)) : UnitaryConverseTheorem.SemilocalFunctionConditions ψ σ0.S κ' (wS σ0 t F) := by
  classical
  have hW := (h34.2 t).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hW.cont.mul (continuous_finsetProd _ fun v hv => (continuous_of_fSmooth (hF v hv).1).comp (continuous_finitePlaceProj v))
  · intro g g' h1 h2
    have e := hW.dep g g' h1 (by simp)
    show t.w g * _ = t.w g' * _
    rw [e]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := mem_SP_iff_exists_orbit_eq.1 hv
    rw [h2 w (by rw [Sigma0.S]; exact Finset.mem_union_left _ hw)]
  · intro ν hν h1 g
    have hNa : UnitaryWhittaker.Pl.complexPlacesEmbedding₂ (fun w => archimedeanProjection w ν) ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := UnitaryConverseTheorem.UnipotentIntegralDecay.jI_mem_NG fun w => UnitaryConverseTheorem.UnipotentIntegralDecay.pC_mem_NR_of_mem_NG hν w
    have hG := UnitaryWhittaker.Pl.complexPlacesEmbedding_mem (E := E) (n := n) (fun w => archimedeanProjection w ν)
    set a := UnitaryWhittaker.Pl.complexPlacesEmbedding₂ (E := E) (n := n) (fun w => archimedeanProjection w ν) with ha
    have e1 : t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument a) * t.w g := by
      have e0 : ν * g = a * (a⁻¹ * ν * g) := by group
      rw [e0, (h34.2 t).2.1 a hNa hG]
      congr 1
      refine hW.dep _ _ (fun x => ?_) (by simp)
      have : archimedeanProjection x a = archimedeanProjection x ν := UnitaryWhittaker.Pl.complexProjection_infiniteEmbedding _ x
      simp [map_mul, this]
    have e2 : ψ.χ (UnitaryLift.whittakerArgument a) = ∏ x, ψ.re x (archimedeanProjection x ν) :=
      (UnitaryConverseTheorem.UnipotentIntegralDecay.chi_inf hPl hNa hG).trans (Finset.prod_congr rfl fun x _ => by rw [ha, UnitaryWhittaker.Pl.complexProjection_infiniteEmbedding])
    have e3 : ψ.χ (UnitaryLift.whittakerArgument ν) = (∏ x, ψ.re x (archimedeanProjection x ν)) * ∏ v ∈ PlacesBelowFinset σ0, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v ν)) := by
      rw [hPl.2.2.2.2.2.2.2.2.1 ν hν, finprod_eq_prod_of_mulSupport_subset (s := PlacesBelowFinset σ0)]
      intro v hv
      by_contra h
      have h' : pV v ν = 1 := h1 ⟨v, notMem_S_of_notMem_SP h⟩
      exact hv (by
        show semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v ν)) = 1
        rw [h']; simp)
    have e4 : ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (ν * g)) =
        (∏ v ∈ PlacesBelowFinset σ0, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v ν))) * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v g) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [map_mul]
      exact (hF v hv).2.1 _ (UnitaryConverseTheorem.FundamentalDomainUnfolding.pV_mem_NG_of_mem_NG hν v) _
    show t.w (ν * g) * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (ν * g)) = _ * (t.w g * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v g))
    rw [e1, e2, e3, e4]
    ring
  · obtain ⟨C0, hC0⟩ := hW.inf
    choose! B hB0 hB using fun v (hv : v ∈ PlacesBelowFinset σ0) => UnitaryConverseTheorem.LocalTestFunctions.loc_bdd (hF v hv)
    refine ⟨C0 * ∏ v ∈ PlacesBelowFinset σ0, B v, fun g τ hτ => ?_⟩
    have h1 := hC0 g τ hτ
    have h2 : ‖∏ v ∈ PlacesBelowFinset σ0, F v (pV v g)‖ ≤ ∏ v ∈ PlacesBelowFinset σ0, B v := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => hB v hv _
    show ‖t.w g * ∏ v ∈ PlacesBelowFinset σ0, F v (pV v g)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (le_of_eq ?_)
    ring
  · intro x hx
    have hv := orb_mem hx
    obtain ⟨-, -, ⟨C, hC, hc⟩, -⟩ := hF _ hv
    refine ⟨toGL (atO x) '' C, hC.image (toGL_cont _), fun g hg => ?_⟩
    have h0 : F (orb x) (pV (orb x) g) ≠ 0 := fun e => hg (by
      show t.w g * _ = 0
      rw [Finset.prod_eq_zero hv e, mul_zero])
    obtain ⟨y, hy, hyC⟩ := hc _ h0
    refine ⟨toGL (atO x) y, _, ⟨_, hyC, rfl⟩, (unitriangular_toGL_iff_mem_borelRadical _).2 hy, ?_⟩
    have e := map_mul (toGL (atO x)) y (y⁻¹ * pV (orb x) g)
    rw [mul_inv_cancel_left] at e
    exact e
theorem wS_ne_zero {κ' : ℝ} (hPl : UnitaryWhittaker.PlaceDecomposition ψ n) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ0 κ') {t : UnitaryWhittaker.ArchimedeanTestVectors σ0} (ht : t.w ≠ 0)
    {F : ∀ v : V E, LocalOddUnitary n v → ℂ} (hF : ∀ v ∈ PlacesBelowFinset σ0, F v ≠ 0) : wS σ0 t F ≠ 0 := by
  classical
  intro e
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 ht
  have hx : ∀ v : V E, ∃ x : LocalOddUnitary n v, v ∈ PlacesBelowFinset σ0 → F v x ≠ 0 := fun v => by
    by_cases hv : v ∈ PlacesBelowFinset σ0
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 (hF v hv)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hv⟩
  choose h hh using hx
  obtain ⟨b, hb, hbs⟩ := ex_fin (PlacesBelowFinset σ0) h
  have hW := (h34.2 t).1
  have hz := congrFun e (UnitaryWhittaker.Pl.complexPlacesEmbedding₂ (fun w => archimedeanProjection w g0) * b)
  have h1 : t.w (UnitaryWhittaker.Pl.complexPlacesEmbedding₂ (fun w => archimedeanProjection w g0) * b) = t.w g0 := hW.dep _ _ (fun x => by
    rw [map_mul, UnitaryWhittaker.Pl.complexProjection_infiniteEmbedding, mem_finiteAdelicSubgroup.1 hb x, mul_one]) (by simp)
  have h2 : ∏ v ∈ PlacesBelowFinset σ0, F v (pV v (UnitaryWhittaker.Pl.complexPlacesEmbedding₂ (fun w => archimedeanProjection w g0) * b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv => by
      rw [map_mul, UnitaryWhittaker.Pl.localProjection_infiniteEmbedding, one_mul, hbs v hv]
      exact hh v hv
  exact mul_ne_zero (h1 ▸ hg0) h2 hz
end UnitaryConverseTheorem.SectionFamilyProducts
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Complex
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open UnitaryLift SymplecticTransfer SectionFamilyProducts
open AdelicSymplecticBasics (Pl)
theorem t36 (hTL : UnitaryConverseTheorem.LocalSectionProperties) : UnitaryWhittaker.ZetaIntegralConclusionOfUnfolding := by
  intro hB hL hJS E _ _ _ n κ ψ m σ0 ℒ hU hn hG hLift κ' b0 ς hb0 hς h34 h35 φ g k hNice pk
  classical
  obtain ⟨hPl, hH, hEis, hSm, hFl, hWhR, hGS, hEG, hEH, hFD, hCR, hNV, hEnt, hUnf⟩ := hG
  obtain ⟨hTQ, hIwa, hWh, hSph, hFlatFrameAtMovingPoint, hCSL, hSec, hRat, hMatG, h22a, h22b, h22c, h23b, h24, hProjectiveLineFourPlaces, hUnr, hExt, hS0⟩ := hL
  have hOK : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := hPl.2.2.2.2.2.2.1
  have hOdd : ∀ᶠ v in cofinite, Odd (ψ.at v) := hPl.2.2.2.2.2.2.2.1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let Tne : Prop := ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  let kk : Pl E → ℤ := if Tne then k - pk.k else 0
  have hdiv : ∀ w ∈ σ0.S1, ∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep ((σ0.τ0 w).tw y) (σ0.τ0 w) → (SymplecticTransfer.qv w : ℂ) ^ (-(kk w * y)) = 1 := by
    by_cases h : Tne
    · obtain ⟨σ, 𝒲, z, hT⟩ := h
      simp only [kk, if_pos (show Tne from ⟨σ, 𝒲, z, hT⟩)]
      intro w hw y hy
      have := qv_cpow_eq_one_of_twist_iso hLift hNice pk hT w hw y hy
      simpa [Pi.sub_apply, Int.cast_sub] using this
    · intro w _ y _; simp [kk, h]
  obtain ⟨FA, FB, hne, hok, hZG⟩ := exists_loc hS0 hn hOK kk hdiv
  obtain ⟨⟨t, ht⟩, h34'⟩ := id h34
  let γ : ℝ → ℂ := if Tne then fun τ => g (1 / 2 + ς - τ * I) else 0
  have hγc : Continuous γ ∧ ∃ C c : ℝ, ∀ τ, ‖γ τ‖ ≤ C * Real.exp (c * |τ|) := by
    by_cases h : Tne
    · obtain ⟨σ, 𝒲, z, hT⟩ := h
      obtain ⟨L, hFE⟩ := hNice σ 𝒲 z hT
      have hg := gam_line hLift hb0 (ς := ς) (by linarith) hT hFE (eps_cof hCSL hPl hLift hn hT)
      simp only [γ, if_pos (show Tne from ⟨σ, 𝒲, z, hT⟩)]
      exact hg
    · simp only [γ, if_neg h]
      exact ⟨continuous_const, 0, 0, fun τ => by simp⟩
  refine ⟨wS σ0 t FA, wS σ0 t FB, γ, WR_wS_of_locOK hPl h34 t fun v hv => (hok v hv).1,
    WR_wS_of_locOK hPl h34 t fun v hv => (hok v hv).2, wS_ne_zero hPl h34 ht hne, hγc.1, hγc.2, ?_⟩
  intro ξ d s0 j hs0 hOrd N h2 hNA hNB Rp hRp x u hu
  obtain ⟨β, hβ⟩ := hFD.2.2.1
  obtain ⟨c, hc, h35'⟩ := h35 β hβ
  obtain ⟨w0, hw0⟩ := σ0.ne
  have hv0 : orb w0 ∈ PlacesBelowFinset σ0 := Finset.mem_image_of_mem _ hw0
  have hsphA : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, SphSec b0 1 (d.fA v) :=
    d.T'.finite_toSet.eventually_cofinite_notMem.mono fun v hv => (d.sph v hv).2.2.1
  have hsphB : ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, SphSec b0 (-1) (d.fB v) :=
    d.T'.finite_toSet.eventually_cofinite_notMem.mono fun v hv => (d.sph v hv).2.2.2
  have FwA : UnitaryWhittaker.IsLocalFunctionFamily ψ (fam σ0 FA N d.fA 1 ς) := LocalSectionFamily.section_family_isFw hTL hExt hn hOK hOdd
    (P := fun v => φ.DatumWhittakerModel ψ false v) (fun v => whittaker_localSpace_at_place φ ψ false v (hOK v.1))
    (fun v hv => ⟨(hok v (mem_SP_iff_not_forall_notMem.2 hv)).1.1, (hok v (mem_SP_iff_not_forall_notMem.2 hv)).1.2.1, (hok v (mem_SP_iff_not_forall_notMem.2 hv)).1.2.2.1⟩)
    ⟨orb w0, mem_SP_iff_not_forall_notMem.1 hv0, (hok _ hv0).1.2.2.2⟩ (Or.inl rfl) (by linarith) hb0 (fun v => (d.hol v).1) hsphA h2 hNA
  have FwB : UnitaryWhittaker.IsLocalFunctionFamily ψ (fam σ0 FB N d.fB (-1) ς) := LocalSectionFamily.section_family_isFw hTL hExt hn hOK hOdd
    (P := fun v => φ.DatumWhittakerModel ψ true v) (fun v => whittaker_localSpace_at_place φ ψ true v (hOK v.1))
    (fun v hv => ⟨(hok v (mem_SP_iff_not_forall_notMem.2 hv)).2.1, (hok v (mem_SP_iff_not_forall_notMem.2 hv)).2.2.1, (hok v (mem_SP_iff_not_forall_notMem.2 hv)).2.2.2.1⟩)
    ⟨orb w0, mem_SP_iff_not_forall_notMem.1 hv0, (hok _ hv0).2.2.2.2⟩ (Or.inr rfl) (by linarith) hb0 (fun v => (d.hol v).2) hsphB h2 hNB
  let hA : ℝ → ℂ := fun τ => (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (ς + τ * I) * ∏' v, pk.ℓA v (ς + τ * I)) *
    (u : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * I : ℂ))
  let hB' : ℝ → ℂ := fun τ => (2 * Real.pi : ℂ)⁻¹ * ((h0 s0 j (-ς + τ * I) * γ τ * ∏' v, pk.ℓB v (-ς + τ * I)) *
    (u : ℂ) ^ (((-1 : ℤ) : ℂ) * ς + τ * I : ℂ))
  have iA : Integrable hA := by
    obtain ⟨lc, K, hK⟩ := continuous_bounded_tprod_vertical pk.hA (x := ς) (by simp; linarith)
    refine (int_line (ς := ς) (by linarith) hs0 hu j (Or.inl rfl) lc (C := K) (c := 0) fun τ => by simpa using hK τ).congr
      (ae_of_all _ fun τ => ?_)
    simp only [hA, Int.cast_one, one_mul]
  have iB : Integrable hB' := by
    obtain ⟨lc, K, hK⟩ := continuous_bounded_tprod_vertical pk.hB (x := -ς) (by simp; linarith)
    obtain ⟨Cγ, cγ, hγb⟩ := hγc.2
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    refine (int_line (ς := ς) (x := -ς) (by linarith) hs0 hu j (Or.inr rfl) (hγc.1.mul lc) (C := Cγ * K) (c := cγ)
      fun τ => ?_).congr (ae_of_all _ fun τ => ?_)
    · rw [Pi.mul_apply, norm_mul]
      calc _ ≤ Cγ * Real.exp (cγ * |τ|) * K :=
            mul_le_mul (hγb τ) (by simpa using hK τ) (norm_nonneg _) ((norm_nonneg _).trans (hγb τ))
        _ = _ := by ring
    · simp only [hB', Pi.mul_apply, Int.cast_neg, Int.cast_one, Complex.ofReal_neg, neg_one_mul]
      ring
  obtain ⟨sA, CA, UA⟩ := h35' t _ hA Rp FwA iA hRp
  obtain ⟨sB, CB, UB⟩ := h35' t _ hB' Rp FwB iB hRp
  have hzero : ∀ 𝒲 : WMs E n, (∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v)) → ∀ w ∈ σ0.S1,
      (∀ y, ¬ IsIsomorphicViaPlace (atO w) (𝒲 (orb w)) ((σ0.τ0 w).tw y)) → ∀ W ∈ 𝒲 (orb w), ∀ τ,
        OddUnitaryWhittakerIntegral W (fam σ0 FA N d.fA 1 ς τ (orb w)) = 0 ∧ OddUnitaryWhittakerIntegral W (fam σ0 FB N d.fB (-1) ς τ (orb w)) = 0 := by
    intro 𝒲 hWM w hw hno W hW τ
    have hv : ¬ ∀ w' ∈ (orb w).1, w' ∉ σ0.S := mem_SP_iff_not_forall_notMem.1 (Finset.mem_image_of_mem _ hw)
    rw [famOff hv, famOff hv]
    exact (hZG w hw (𝒲 (orb w)) (hWM _) W hW).2 hno
  have key := key36 hPl hFl h34 t hβ CA CB UA UB hzero fun σ 𝒲 z hT W hW hWb _ _ => by
    have hTne : Tne := ⟨σ, 𝒲, z, hT⟩
    have hkk : kk = k - pk.k := if_pos hTne
    have hγ' : ∀ τ, γ τ = g (1 / 2 + ς - τ * I) := fun τ => by simp only [γ, if_pos hTne]
    have hZG' : ∀ w ∈ σ0.S1, ∀ W ∈ 𝒲 (orb w),
        OddUnitaryWhittakerIntegral W (FB (orb w)) = (SymplecticTransfer.qv w : ℂ) ^ (-(((k - pk.k) w : ℤ) * z w)) * OddUnitaryWhittakerIntegral W (FA (orb w)) := fun w hw W hW => by
      rw [← hkk]; exact (hZG w hw (𝒲 (orb w)) (hT.2.2.1.1 _) W hW).1 (z w) (hT.2.2.2.2 w hw)
    have e := contour_integral_local_factor_identity hExt hn hOK hLift hb0 hς pk d hs0 hOrd hNA.1 hNA hNB hu hT hNice
      (eps_cof hCSL hPl hLift hn hT) hZG' W hW hWb
    simp only [hA, hB', hγ']
    exact e
  have AB := spec_eq hB hU hPl hSm CA CB key
  have eA := fun y : Rp => glue hPl h34 t FwA hu (fun τ => h0 s0 j (ς + τ * I) * ∏' v, pk.ℓA v (ς + τ * I)) y.1 x
  have eB := fun y : Rp => glue hPl h34 t FwB hu (fun τ => h0 s0 j (-ς + τ * I) * γ τ * ∏' v, pk.ℓB v (-ς + τ * I)) y.1 x
  rw [tsum_congr eA, tsum_congr eB]
  exact congrFun AB (cut σ0 x)
end UnitaryConverseTheorem
end
end
