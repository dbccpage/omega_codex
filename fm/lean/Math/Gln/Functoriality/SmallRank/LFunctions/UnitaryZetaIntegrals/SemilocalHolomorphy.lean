import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.UnramifiedUniqueness
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ArchimedeanNonvanishing
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.LocalHeights
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SemilocalHolomorphy
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
theorem isWhittakerFunctionGL_span {w : Pl E} (ρ : AutomorphicComparison.Rp (GL (Fin n) (Fv E w))) (χ : AddChar (Fv E w) Circle) :
    ∀ W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ χ), SymplecticTransfer.IsWhittakerFunctionGL χ W := by
  intro W hW
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, hΛ, y, rfl⟩ := hx
    intro u hu a
    simp only [map_mul, Module.End.mul_apply]
    exact hΛ u hu _
  | zero => intro u hu a; simp
  | add x y _ _ hx hy => intro u hu a; simp only [Pi.add_apply, hx u hu a, hy u hu a, mul_add]
  | smul c x _ hx => intro u hu a; simp only [Pi.smul_apply, hx u hu a, smul_eq_mul]; ring
theorem isWhittaker_of_mem_placeTensor {χ : Psi v} {P : ∀ w : Ov v, Submodule ℂ (GL (Fin n) (Fv E w.1) → ℂ)}
    (hP : ∀ w, ∀ W ∈ P w, SymplecticTransfer.IsWhittakerFunctionGL (χ w) W) : ∀ W ∈ PlaceTensorSpan P, WhL χ W := by
  intro W hW
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W', h, rfl⟩ := hx
    intro u hu a
    simp only [tensorOverPlaces, map_mul, semilocalAddChar₂]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hP w _ (h w) _ (unitriangular_iff_components.1 hu w) _, placeComponent_val, SymplecticTransfer.superdiagonalSum_map₂]
  | zero => intro u hu a; simp
  | add x y _ _ hx hy => intro u hu a; simp only [Pi.add_apply, hx u hu a, hy u hu a, mul_add]
  | smul c x _ hx => intro u hu a; simp only [Pi.smul_apply, hx u hu a, smul_eq_mul]; ring
theorem isWhittaker_dual₂ {χ : Psi v} (h : IsUnramifiedAdditiveDatum χ) {W : FnL n v} (hW : WhL χ W) : WhL χ (dualWhittakerFunction₂ W) := fun u hu a => by
  obtain ⟨h1, h2⟩ := dual_uni hu
  have e : SymplecticTransfer.dSign n (SemilocalCompletion v) * stU (u * a) =
      (SymplecticTransfer.dSign n (SemilocalCompletion v) * stU u * (SymplecticTransfer.dSign n (SemilocalCompletion v))⁻¹) * (SymplecticTransfer.dSign n (SemilocalCompletion v) * stU a) := by
    rw [outerInvolution_mul]; group
  simp only [dualWhittakerFunction₂]
  rw [e, hW _ h1, h2, semilocalChar_star h]
theorem isWhittaker_of_mem_localWhittakerSpace (h : IsUnramifiedAdditiveDatum (ψ.at v)) (du : Bool) : ∀ W ∈ UV ψ π du v, WhL (ψ.at v) W := by
  have hp := isWhittaker_of_mem_placeTensor (χ := ψ.at v) (P := fun w => Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1)))
    fun w => isWhittakerFunctionGL_span _ _
  intro W hW
  cases du
  · simp only [UV, Bool.false_eq_true, if_false, id] at hW
    exact hp W hW
  · simp only [UV, if_true] at hW
    obtain ⟨W', h', rfl⟩ := mem_dualFunctionSpace_iff.1 hW
    exact isWhittaker_dual₂ h (hp _ h')
end UnitaryWhittaker.SemilocalHolomorphy
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SemilocalHolomorphy
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
theorem local_iwasawa_decomposition (hs : SiegelHeightProperties E n) (x : LocalEvenUnitary n v) : ∃ a b, ∃ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, x = UnitaryLift.mH a * UnitaryLift.nH b * k := by
  obtain ⟨a, u, hu, k, hk, e⟩ := hs.2.2.1 (UnfoldingPlaceByPlace.jH v x)
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 hu
  have h := congrArg (evenFinitePlaceProjection v) e
  rw [UnfoldingPlaceByPlace.evenFinitePlaceProjection_jH, map_mul, map_mul, GlobalInducedSections.evenFinitePlaceProjection_siegelUnipotent] at h
  rw [show evenFinitePlaceProjection v (UnitaryWhittaker.mA a) = UnitaryLift.mH (GeneralLinearGroup.map (prA v) (LocalHarmonicAnalysis.FlathNumberField.jG a)) from GlobalInducedSections.evenFinitePlaceProjection_levi v _] at h
  exact ⟨_, _, evenFinitePlaceProjection v k, GlobalInducedSections.pVH_mem_KH_of_mem_maximalCompact hk v, h⟩
theorem spherical_section_mul_maximalCompact (hs : SiegelHeightProperties E n) {W' : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W' f) (h : LocalEvenUnitary n v)
    {k : LocalEvenUnitary n v} (hk : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : f (h * k) = f h := by
  obtain ⟨a, b, k', hk', rfl⟩ := local_iwasawa_decomposition hs h
  rw [mul_assoc, UnramifiedZetaComputation₂.sph_at hf a b (mul_mem hk' hk), UnramifiedZetaComputation₂.sph_at hf a b hk']
theorem unramifiedVector_one_and_invariant (hh : UnramifiedFixedVectorUnique.IsLocalHeightEquivariant E n) (hs : SiegelHeightProperties E n) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) {W' : FnL n v}
    {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W' f) (h1 : W' 1 = 1) (s : ℂ) :
    UnramifiedFixedVectorUnique.LocalZetaIntegrand W s f 1 = 1 ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, rt k (UnramifiedFixedVectorUnique.LocalZetaIntegrand W s f) = UnramifiedFixedVectorUnique.LocalZetaIntegrand W s f := by
  refine ⟨?_, fun k hk => funext fun h => ?_⟩
  · have e1 : W (emb (1 : LocalEvenUnitary n v)) = 1 := by rw [map_one]; exact hW.1
    simp only [UnramifiedFixedVectorUnique.LocalZetaIntegrand, e1, ((hh v 1 0 1).2.2 1 (one_mem _)).2, Complex.ofReal_one, Complex.one_cpow,
      hf.2 1 (one_mem _), h1, one_mul]
  · have e1 : W (emb (h * k)) = W (emb h) := by
      rw [map_mul]; exact congrFun (hW.2 _ (UnramifiedZetaComputation₂.emb_mem_oddUnitaryIntegralPoints₂ hk)) (emb h)
    simp only [rt, UnramifiedFixedVectorUnique.LocalZetaIntegrand, e1, ((hh v 1 0 h).2.2 k hk).1, spherical_section_mul_maximalCompact hs hf h hk]
theorem exists_locSec_ne_zero_at_components (hD : ∀ f, Sec π du f → (SectionWhittakerValue₂ ψ f = 0 → f = 0) ∧ ∃ (k : ℕ) (g : Fin k → AdelicUnitaryNN E n → ℂ), f = ∑ j, g j ∧
      ∀ j, Sec π du (g j) ∧ ∃ FR fv, ArchimedeanSectionOccurs ψ π du FR ∧ LocSec ψ π du fv ∧ IsPureTensorSection ψ (g j) FR fv)
    {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n)
    (hne : SectionWhittakerValue₂ ψ f (y * x) ≠ 0) : ∃ fv, LocSec ψ π du fv ∧ ∀ v, fv v (evenFinitePlaceProjection v x) 1 ≠ 0 := by
  obtain ⟨-, k, g, e, hg⟩ := hD f hf
  have hj : ∃ j, SectionWhittakerValue₂ ψ (g j) (y * x) ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    have e2 := UnfoldingPlaceByPlace.whittaker_sum_smul (ψ := ψ) Finset.univ (fun _ => (1 : ℂ)) (fun j => (hg j).1.1) (y * x)
    simp only [one_smul, one_mul] at e2
    rw [e, e2]
    exact Finset.sum_eq_zero fun j _ => h j
  obtain ⟨j, hj⟩ := hj
  obtain ⟨-, FR, fv, -, hl, hp⟩ := hg j
  refine ⟨fv, hl, fun v h0 => hj ?_⟩
  rw [hp _ hy _ hx, finprod_eq_zero _ v h0, mul_zero]
  refine Filter.eventually_cofinite.1 (((UnfoldingPlaceByPlace.ae_K x).and hl.2).mono fun v h => ?_)
  show fv v (evenFinitePlaceProjection v x) 1 = 1
  rw [h.2.2 _ h.1]
  exact h.2.1.1
theorem W_zero (g : AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m 0 g = 0 := by simp [UnitaryLift.Wφ]
theorem W_sum {ι : Type} (t : Finset ι) {F : ι → AdelicOddUnitary E n → ℂ} (h : ∀ j, Continuous (F j)) (g : AdelicOddUnitary E n) :
    UnitaryLift.Wφ ψ m (∑ j ∈ t, F j) g = ∑ j ∈ t, UnitaryLift.Wφ ψ m (F j) g := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using W_zero g
  | insert a t ha ih =>
    have c : Continuous (∑ j ∈ t, F j) := by
      rw [Finset.sum_fn]
      exact continuous_finsetSum _ fun j _ => h j
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FlathDecomposition.W_add (h a) c, ih]
theorem exists_pureG_ne_zero_at_components {σ : Rep E n} (hσ : IsCusp m σ) {𝒲 : WMs E n}
    (hD : ∀ φ, SmV m σ φ → ∃ (k : ℕ) (f : Fin k → AdelicOddUnitary E n → ℂ), φ = ∑ j, f j ∧ ∀ j, SmV m σ (f j) ∧ ∃ WR W, ArchimedeanWhittakerOccurs ψ m σ WR ∧
      IsPureTensorOddUnitary 𝒲 W ∧ ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, UnitaryLift.Wφ ψ m (f j) (g * h) = WR g * ∏ᶠ v, W v (pV v h))
    {φ : AdelicOddUnitary E n → ℂ} (hφ : SmV m σ φ) {y : AdelicOddUnitary E n} (hy : y ∈ ArchimedeanUnitarySubgroup E n) {x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n)
    (hne : UnitaryLift.Wφ ψ m φ (y * emb x) ≠ 0) : ∃ W, IsPureTensorOddUnitary 𝒲 W ∧ ∀ v, W v (emb (evenFinitePlaceProjection v x)) ≠ 0 := by
  obtain ⟨k, g, e, hg⟩ := hD φ hφ
  have hj : ∃ j, UnitaryLift.Wφ ψ m (g j) (y * emb x) ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [e, W_sum _ (fun j => (hσ.1.1 (hg j).1.1).1)]
    exact Finset.sum_eq_zero fun j _ => h j
  obtain ⟨j, hj⟩ := hj
  obtain ⟨-, WR, W, -, hP, hp⟩ := hg j
  refine ⟨W, hP, fun v h0 => hj ?_⟩
  rw [hp _ hy _ hx, finprod_eq_zero _ v (by rw [UnfoldingPlaceByPlace.pV_emb_eq_emb_evenFinitePlaceProjection]; exact h0), mul_zero]
  refine Filter.eventually_cofinite.1 (((UnfoldingPlaceByPlace.ae_K x).and hP.2).mono fun v h => ?_)
  have := congrFun (h.2.2 _ (UnramifiedZetaComputation₂.emb_mem_oddUnitaryIntegralPoints₂ h.1)) 1
  simpa [rt, UnfoldingPlaceByPlace.pV_emb_eq_emb_evenFinitePlaceProjection, h.2.1] using this
theorem rpow_le_add {h a b c : ℝ} (h0 : 0 < h) (h1 : a ≤ c) (h2 : c ≤ b) : h ^ c ≤ h ^ a + h ^ b := by
  rcases le_total 1 h with e | e
  · exact (Real.rpow_le_rpow_of_exponent_le e h2).trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos h0 _).le)
  · exact (Real.rpow_le_rpow_of_exponent_ge h0 e h1).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos h0 _).le)
theorem norm_zI_eq_mul_hH_rpow (hs : SiegelHeightProperties E n) (WR : AdelicOddUnitary E n → ℂ) (FR : AdelicUnitaryNN E n → ℂ) (s : ℂ) (y : ArchimedeanPartUnitaryNN E n) :
    ‖zI WR FR s y‖ = ‖((βI E n y : ℝ) : ℂ) * WR (emb y.1) * FR y.1‖ * hH y.1 ^ s.re := by
  simp only [zI, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hs.2.1 y.1)]
  ring
theorem holo (hs : SiegelHeightProperties E n) {WR : AdelicOddUnitary E n → ℂ} {FR : AdelicUnitaryNN E n → ℂ} {X : ℝ}
    (hI : ∀ s : ℂ, X < s.re → Integrable (zI WR FR s) (haarAny _)) : DifferentiableOn ℂ (ArchimedeanZetaIntegral₂ WR FR) {s | X < s.re} := by
  refine RankinSelbergTheory.holo_int (G := zI WR FR) (isOpen_lt continuous_const Complex.continuous_re) (fun y => ?_)
    (fun s h => (hI s h).1) fun s₀ h₀ => ?_
  · have hy : (hH y.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs.2.1 y.1).ne'
    have d : Differentiable ℂ fun s : ℂ => (hH y.1 : ℂ) ^ s := differentiable_id.const_cpow (.inl hy)
    exact ((d.mul_const _).const_mul _).differentiableOn
  · have h₀' : X < s₀.re := h₀
    obtain ⟨a, hXa, has⟩ := exists_between h₀'
    obtain ⟨b, hsb⟩ := exists_gt s₀.re
    have ha : X < ((a : ℝ) : ℂ).re := by rwa [Complex.ofReal_re]
    have hb : X < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith
    refine ⟨fun y => ‖zI WR FR (a : ℂ) y‖ + ‖zI WR FR (b : ℂ) y‖, (hI _ ha).norm.add (hI _ hb).norm,
      {s | a < s.re ∧ s.re < b}, ?_, .of_forall fun y s hs' => ?_⟩
    · exact (isOpen_lt continuous_const Complex.continuous_re |>.inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨has, hsb⟩
    · show ‖zI WR FR s y‖ ≤ ‖zI WR FR (a : ℂ) y‖ + ‖zI WR FR (b : ℂ) y‖
      rw [norm_zI_eq_mul_hH_rpow hs, norm_zI_eq_mul_hH_rpow hs, norm_zI_eq_mul_hH_rpow hs, Complex.ofReal_re, Complex.ofReal_re, ← mul_add]
      exact mul_le_mul_of_nonneg_left (rpow_le_add (hs.2.1 _) hs'.1.le hs'.2.le) (norm_nonneg _)
end UnitaryWhittaker.SemilocalHolomorphy
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
def TConvR' : Prop := ForallCMCharacterAndMeasure fun E _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → SiegelHeightProperties E n → UnitaryFlathTheorem ψ m → StGSec ψ n → EulerH E n →
  StExFD E n → UnfoldingToUnipotent ψ m → StConvR ψ m
theorem tConvR' : TConvR' := by
  intro hB E _ _ _ n ψ m hU hn pl sm hs fl gs eH ex un
  have me := hB.2.2.2.1 E _ _ (unitaryDatumG E n) hU
  have meH := hB.2.2.2.1 E _ _ (unitaryDatumH E n) hU
  have hh : UnramifiedFixedVectorUnique.IsLocalHeightEquivariant E n := gs.1
  have hμ : (haarAny (AdelicUnitaryNN E n)).IsHaarMeasure := haarAny_haar
  obtain ⟨D, hD⟩ := (meH.2.2.2.1 _ hμ).2.1
  obtain ⟨DN, hDN⟩ := ex.2.1 _ hμ
  obtain ⟨c, hc0, hEul⟩ := eH _ DN hμ hDN
  obtain ⟨X, hX⟩ := un _ D DN hμ hD hDN
  refine ⟨X, fun σ π du WR FR hσ descentField1 hW hF => ?_⟩
  have key : ∀ s : ℂ, X < s.re → Integrable (zI WR FR s) (haarAny _) := by
    intro s hsX
    by_cases h0 : ∀ y : ArchimedeanPartUnitaryNN E n, WR (emb y.1) * FR y.1 = 0
    · have e : zI WR FR s = 0 := funext fun y => by
        simp only [zI, Pi.zero_apply]
        linear_combination (((βI E n y : ℝ) : ℂ) * (hH y.1 : ℂ) ^ s) * h0 y
      rw [e]
      exact integrable_zero _ _ _
    push Not at h0
    obtain ⟨y0, hy0⟩ := h0
    have w0 := left_ne_zero_of_mul hy0
    have f0 := right_ne_zero_of_mul hy0
    have hW' := hW
    have hF' := hF
    obtain ⟨φ0, hφ0, h00, hh0, hWR⟩ := hW
    obtain ⟨g0, hg0, x0, hx0, hFR⟩ := hF
    obtain ⟨φc, φΓ, -⟩ := hσ.1.1 hφ0.1
    have hy0e : emb y0.1 ∈ ArchimedeanUnitarySubgroup E n := y0.2
    have sm1 := (sm σ hσ).1
    have w1 : UnitaryLift.Wφ ψ m φ0 (emb y0.1 * h00) ≠ 0 := fun h => w0 ((hWR _ hy0e).trans h)
    have gen : Generic ψ m σ := ⟨rt (emb y0.1 * h00) φ0, (sm1 φ0 φ0 1 _ hφ0 hφ0).2.2.1.1, fun h => w1 (by
      simpa only [UnitaryLift.Wφ, rt, mul_one] using h)⟩
    obtain ⟨⟨𝒲, hc⟩, hall⟩ := fl σ hσ gen
    obtain ⟨hA, hDc, -, -⟩ := hall 𝒲 hc
    have gs' := gs.2.2 π descentField1 du
    obtain ⟨fv, hl, hfv⟩ := SemilocalHolomorphy.exists_locSec_ne_zero_at_components gs'.2.2.2 hg0 y0.2 hx0 (fun h => f0 ((hFR _ y0.2).trans h))
    obtain ⟨W, hP, hWv⟩ := SemilocalHolomorphy.exists_pureG_ne_zero_at_components hσ hDc (sm1 φ0 φ0 1 ((emb x0)⁻¹ * h00) hφ0 hφ0).2.2.1 hy0e hx0 (fun h => w1 (by
      simpa only [UnitaryLift.Wφ, rt, mul_assoc, mul_inv_cancel_left] using h))
    obtain ⟨φ, hφ, hφe⟩ := hA WR W hW' hP
    obtain ⟨f, hf, hp⟩ := gs'.2.2.1 FR fv hF' hl
    obtain ⟨-, hInt, -⟩ := hX σ φ π du f hσ hφ descentField1 hf s hsX
    have localCharacter_admissible_of_unramified : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v) := pl.2.2.2.2.2.2.1
    have R := (hEul (UnramifiedFixedVectorUnique.Phi ψ m φ f s) (UnramifiedFixedVectorUnique.fR WR FR s) (fun v => UnramifiedFixedVectorUnique.LocalZetaIntegrand (W v) s (fv v))
      (UnramifiedFixedVectorUnique.fR_cont hs φc hWR hg0.1 hFR s) (UnramifiedFixedVectorUnique.fR_N hs me φΓ hWR hg0 hFR s)
      (fun v => UnramifiedFixedVectorUnique.continuous_Fv hh ((hc.1 v).1.2.2.1 _ (hP.1 v)) (hl.1 v) s)
      (fun v => UnramifiedFixedVectorUnique.Fv_mul_left_of_mem_NH hh ((hc.1 v).2.1 _ (hP.1 v)) (hl.1 v) (fun h => SemilocalHolomorphy.isWhittaker_of_mem_localWhittakerSpace (localCharacter_admissible_of_unramified v) du _ ((hl.1 v).1 h)) s)
      ((hl.2.and hP.2).mono fun v h => SemilocalHolomorphy.unramifiedVector_one_and_invariant hh hs h.2 ⟨⟨fun _ => trivial, (hl.1 v).2.1, (hl.1 v).2.2⟩, h.1.2⟩ h.1.1.1 s)
      (fun y hy x hx => UnramifiedFixedVectorUnique.phi_fac hs gs hφe hP.2 hp hl s hy hx) hInt
      ⟨y0.1, y0.2, mul_ne_zero w0 (mul_ne_zero
        (Complex.cpow_ne_zero_iff.2 (.inl (Complex.ofReal_ne_zero.2 (hs.2.1 _).ne'))) f0)⟩
      (fun v h => mul_ne_zero (hWv v) (mul_ne_zero
        (Complex.cpow_ne_zero_iff.2 (.inl (Complex.ofReal_ne_zero.2 (hh v 1 0 _).2.1.ne'))) (hfv v))
        (congrFun h (evenFinitePlaceProjection v x0)))).1
    refine R.congr (.of_forall fun y => ?_)
    simp only [zI, UnramifiedFixedVectorUnique.fR]
    ring
  exact ⟨key, SemilocalHolomorphy.holo hs key⟩
end UnitaryWhittaker
end
end
