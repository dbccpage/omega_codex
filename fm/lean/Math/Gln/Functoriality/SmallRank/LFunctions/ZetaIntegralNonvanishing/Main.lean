import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.GenuineFunction
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.MatrixIdentities
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ExtensionFromFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.TorusLatticeDecay
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {m : SymplecticMeasureData F S0 n} {σ : Submodule ℂ (GA F S0 n → ℂ)}
theorem exists_mul_ne_one_of_field {k : Type} [Field k] {f : k → ℂ} (h : ∃ x, f x ≠ 1) {t : k} (ht : t ≠ 0) : ∃ y, f (t * y) ≠ 1 :=
  let ⟨x, hx⟩ := h
  ⟨t⁻¹ * x, by rwa [mul_inv_cancel_left₀ ht]⟩
theorem semilocalChar_nondegenerate (ψ : GlobalAddCharacter F S0) (t : RR F S0) (ht : t ≠ 0) : ∃ y, ψ.rr (t * y) ≠ 1 := by
  classical
  have r0 : ∀ w, ψ.re w 0 = 1 := fun w => by simp [GlobalAddCharacter.re]
  by_cases h : t.1 = 0
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 (show t.2 ≠ 0 from fun e => ht (Prod.ext h e))
    obtain ⟨y, hy⟩ := exists_mul_ne_one_of_field (f := fun x => (ψ.ψS v x : ℂ)) (by
      by_contra! e
      exact ψ.neS v (by ext x; simpa using e x)) hv
    refine ⟨(0, Pi.single v y), ?_⟩
    rw [GlobalAddCharacter.rr, Finset.prod_eq_one (fun w _ => by simp [r0]), one_mul, Finset.prod_eq_single v
      (fun v' _ e => by simp [e]) (by simp)]
    simpa using hy
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 h
    obtain ⟨y, hy⟩ := exists_mul_ne_one_of_field (f := ψ.re w) ⟨(2 * ψ.α w)⁻¹, by
      have : ψ.α w * (2 * ψ.α w)⁻¹ = 2⁻¹ := by field_simp [ψ.neR w]
      rw [GlobalAddCharacter.re, this, show (2 * Real.pi * Complex.I * ((2⁻¹ : ℝ) : ℂ)) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]; norm_num⟩ hw
    refine ⟨(Pi.single w y, 0), ?_⟩
    rw [GlobalAddCharacter.rr, Finset.prod_eq_one (s := Finset.univ (α := S0)) (fun w _ => by simp), mul_one, Finset.prod_eq_single w
      (fun v' _ e => by simp [e, r0]) (by simp)]
    simpa using hy
def chr (ψ : GlobalAddCharacter F S0) : Chr (RR F S0) := ⟨ψ.rr, ψ.semilocalChar_add, ψ.norm_semilocalChar₂, ψ.continuous_semilocalChar, semilocalChar_nondegenerate ψ, toSemilocalRing F S0 2⁻¹, by
  rw [← map_ofNat (toSemilocalRing F S0) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]⟩
theorem sgn {k : Type} [Field k] (f : RR F S0 →+* k) (ε : Zs (RR F S0)) : f ε.1.val = 1 ∨ f ε.1.val = -1 :=
  mul_self_eq_one_iff.1 (by rw [← map_mul, ← Units.val_mul, sign_mul_self_eq_one, Units.val_one, map_one])
instance finZ : Finite (Zs (RR F S0)) := by
  have h : (Set.univ.pi (fun _ : InfinitePlace F => ({1, -1} : Set ℝ)) ×ˢ
      Set.univ.pi (fun v : S0 => ({1, -1} : Set (Fv F v.1)))).Finite :=
    (Set.Finite.pi fun _ => by simp).prod (Set.Finite.pi fun _ => by simp)
  refine Set.finite_univ_iff.1 (Set.Finite.of_injOn (f := fun ε : Zs (RR F S0) => ε.1.val)
    (fun ε _ => ?_) (fun a _ b _ e => Subtype.ext (Units.ext e)) h)
  exact ⟨fun w _ => sgn (evR w) ε, fun v _ => sgn (evS v) ε⟩
theorem map_centralSign_val {k : Type} [CommRing k] (f : RR F S0 →+* k) (ε : Zs (RR F S0)) :
    (spMap f (centralSign n ε)).val = f ε.1.val • (1 : Mat n k) := by
  ext i j
  show f ((centralSign n ε).val i j) = _
  rw [centralSign, siegelLevi_scalar_val (sign_mul_self_eq_one ε)]
  by_cases e : i = j <;> simp [e]
theorem toR_zz_mem_KR (ε : Zs (RR F S0)) : toR (centralSign n ε) ∈ SemilocalMaximalCompact₂ S0 n := mem_semilocalMaximalCompact_iff.2 ⟨fun w => mem_Kre.2 (by
    rw [symplecticSemilocalEquiv_fst, map_centralSign_val]; rcases sgn (evR w) ε with h | h <;> simp [h]), fun v => mem_integralSp_iff.2 fun i j => by
    rw [symplecticSemilocalEquiv_snd, map_centralSign_val]
    by_cases e : i = j <;> rcases sgn (evS v) ε with h | h <;> simp [h, e]⟩
theorem e_ne {k : Type} [Field k] [CharZero k] (hn : 1 ≤ n) : eA n k ≠ -eA n k := fun h => by
  have := congrFun h ⟨n - 1, by omega⟩
  rw [Pi.neg_apply, eA, if_pos (by simp; omega)] at this
  norm_num at this
theorem exists_schwartz_separating_eA (hn : 1 ≤ n) : ∃ Φ : SchwartzMap (Fin n → ℝ) ℂ, Φ (eA n ℝ) = 1 ∧ Φ (-eA n ℝ) = 0 := by
  obtain ⟨f, h1, h2, h3, -, h4⟩ := exists_contDiff_tsupport_subset (n := ⊤) (isOpen_ne.mem_nhds (e_ne (k := ℝ) hn))
  refine ⟨(h2.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp h3), by simp [h4], ?_⟩
  simp [image_eq_zero_of_notMem_tsupport fun h => h1 h rfl]
theorem exists_schwartzBruhat_one_and_neg_zero (hn : 1 ≤ n) (v : Pl F) : ∃ Φ : SchwartzBruhatSpace n v, Φ.1 (eA n _) = 1 ∧ Φ.1 (-eA n _) = 0 := by
  have hd : 0 < dist (-eA n (Fv F v)) (eA n _) := dist_pos.2 (e_ne hn).symm
  have hK := IsUltrametricDist.isClopen_closedBall (eA n (Fv F v)) (half_pos hd).ne'
  refine ⟨⟨(Metric.closedBall (eA n _) (dist (-eA n (Fv F v)) (eA n _) / 2)).indicator 1, ?_,
    HasCompactSupport.intro (isCompact_closedBall _ _) fun x hx => Set.indicator_of_notMem hx _⟩,
    Set.indicator_of_mem (Metric.mem_closedBall_self (half_pos hd).le) _, Set.indicator_of_notMem (by simp; simpa using hd) _⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ Metric.closedBall (eA n _) (dist (-eA n (Fv F v)) (eA n _) / 2)
  · filter_upwards [hK.isOpen.mem_nhds hx] with y hy
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply]
  · filter_upwards [hK.compl.isOpen.mem_nhds hx] with y hy
    simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
def act (y : C.G) (Φ : C.S) : C.S := (fun w => (C.re w).ω (y.1 w) (Φ.1 w), fun v => (C.fin v).ω (y.2 v) (Φ.2 v))
theorem ωR_act (y y' : C.G) (Φ : C.S) (r) : ωR C (act y' Φ) y r = ωR C Φ (y * y') r := by simp [ωR, act]
theorem Cpr_mul (y y' : C.G) : C.pr (y * y') = C.pr y * C.pr y' :=
  Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)
theorem e_sc {k : Type} [CommRing k] (f : RR F S0 →+* k) (ε : Zs (RR F S0)) (h : f ε.1.val = -1) :
    eA n k ᵥ* (sc n ε.1).val.map f = -eA n k := by
  have : (sc n ε.1).val.map f = -1 := by
    ext i j
    show f ((sc n ε.1).val i j) = _
    rw [sc_val]; by_cases e : i = j <;> simp [e, h]
  rw [this, Matrix.vecMul_neg, Matrix.vecMul_one]
theorem ex_Φ (hn : 1 ≤ n) : ∃ Φ : C.S, ωR C Φ 1 (eA n F) = 1 ∧
    ∀ (ε : Zs (RR F S0)) y, ε ≠ 1 → C.pr y = toR (centralSign n ε) → ωR C Φ y (eA n F) = 0 := by
  obtain ⟨Φ, h1, h2⟩ := exists_schwartz_separating_eA hn
  choose Φ' h3 h4 using fun v : S0 => exists_schwartzBruhat_one_and_neg_zero hn v.1
  refine ⟨(fun _ => Φ, Φ'), by simp [ωR, lastBasisVector_map, h1, h3], fun ε y hε hy => ?_⟩
  by_contra hne
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hne
  refine hε (Subtype.ext (Units.ext (Prod.ext (funext fun w => (sgn (evR w) ε).resolve_right fun h => ?_)
    (funext fun v => (sgn (evS v) ε).resolve_right fun h => ?_))))
  · refine a (Finset.prod_eq_zero (Finset.mem_univ w) ?_)
    have : (C.re w).pr (y.1 w) = (C.re w).pr ((C.re w).mt (GeneralLinearGroup.map (evR w) (sc n ε.1))) := by
      rw [(C.re w).proj_auxMap_eq, ← spMap_siegelLevi]; exact congrFun (congrArg Prod.fst hy) w
    rcases realMetaplectic_eq_or_eq_center_mul _ this with e | e <;> simp [e, lastBasisVector_map, (C.re w).weilRep_central_eq_neg, (C.re w).ω_m, e_sc _ ε h, h2]
  · refine b (Finset.prod_eq_zero (Finset.mem_univ v) ?_)
    have : (C.fin v).pr (y.2 v) = (C.fin v).pr ((C.fin v).mt (GeneralLinearGroup.map (evS v) (sc n ε.1))) := by
      rw [(C.fin v).proj_auxMap_eq, ← spMap_siegelLevi]; exact congrFun (congrArg Prod.snd hy) v
    rcases (C.fin v).eq_or_eq_central_mul_of_proj_eq this with e | e <;> simp [e, lastBasisVector_map, (C.fin v).weilRep_central_eq_neg, (C.fin v).ω_m, e_sc _ ε h, h4]
theorem ex_data (hn : 1 ≤ n) {FR : C.G → ℂ} (h : SectionOccursIn ψ M C l ρ false FR) (h0 : FR ≠ 0) : ∃ Φ x, uR C Φ FR x ≠ 0 ∧
    ∀ ε : Zs (RR F S0), ε ≠ 1 → uR C Φ FR (x * toR (centralSign n ε)) = 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨Φ, h1, h2⟩ := ex_Φ (C := C) hn
  refine ⟨act y⁻¹ Φ, C.pr y, by rw [uR_pr_eq_weil_mul h, ωR_act, mul_inv_cancel, h1, one_mul]; exact hy, fun ε hε => ?_⟩
  obtain ⟨z, hz⟩ := exists_CG (C := C) (toR (centralSign n ε))
  rw [← hz, ← Cpr_mul, uR_pr_eq_weil_mul h, ωR_act, h2 ε _ hε, zero_mul]
  obtain ⟨x, hx⟩ := toR.surjective (C.pr y)
  have := Cpr_mul (y * z * y⁻¹) y
  rw [inv_mul_cancel_right, Cpr_mul, hz, ← hx, ← map_mul, ← centralSign_comm₂, map_mul] at this
  exact (mul_right_cancel this).symm
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {m : SymplecticMeasureData F S0 n} {σ : Submodule ℂ (GA F S0 n → ℂ)}
theorem sum_centralSign_weyl_eq_zero (ψ : GlobalAddCharacter F S0) [Fintype (Zs (RR F S0))] {μ : Measure (Sp n (RR F S0))} [μ.IsOpenPosMeasure] (hn : 1 ≤ n)
    {W w : Sp n (RR F S0) → ℂ} (Wc : Continuous W) (Wb : ∃ C, ∀ g, ‖W g‖ ≤ C)
    (WN : ∀ x ∈ unipotentRadicalSp (wtB n) (RR F S0), ∀ g, W (x * g) = (ψ.rr (genericCharacterArg (toSemilocalRing F S0 2⁻¹) x))⁻¹ * W g)
    {β : Sp n (RR F S0) → ℝ} (βc : Continuous β) (β0 : ∀ x, 0 ≤ β x) (wc : Continuous w)
    (wN : ∀ x ∈ unipotentRadicalSp (wtB n) (RR F S0), ∀ g, w (x * g) = ψ.rr (genericCharacterArg (toSemilocalRing F S0 2⁻¹) x) * w g)
    (hi : ∀ ε, Integrable (fun x => β x * w (x * centralSign n ε)) μ)
    (H : ∀ c : Sp n (RR F S0) → ℂ, Continuous c → (∃ C, ∀ x, ‖c x‖ ≤ C) → (∀ a b x, c (mS a * nS b * x) = c x) →
      ∀ ε g, ∫ x, β x * w (x * centralSign n ε) * c x * W (x * g) ∂μ = 0) (hβ : β (wSp n _) ≠ 0) (g : Sp n (RR F S0)) :
    ∑ ε, w (wSp n _ * centralSign n ε) * W (wSp n _ * centralSign n ε * g) = 0 := by
  letI : MeasurableSpace (RR F S0) := borel _
  haveI : BorelSpace (RR F S0) := ⟨rfl⟩
  have h1 : ∀ u g, UniT u → W (mS u * g) = (ψ.rr (supA u.val))⁻¹ * W g := fun u g hu => by
    rw [WN _ (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu), genericCharacterArg_siegelLevi]
  have h2 : ∀ b g, W (nS b * g) = (ψ.rr ((eA n _ ᵥ* b.1) ⬝ᵥ eA n _ * toSemilocalRing F S0 2⁻¹))⁻¹ * W g := fun b g => by
    rw [WN _ (siegelUnipotent_mem_unipotentRadical_wtB b), genericCharacterArg_siegelUnipotent]
  have h3 : ∀ u g, UniT u → w (mS u * g) = ψ.rr (supA u.val) * w g := fun u g hu => by
    rw [wN _ (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu), genericCharacterArg_siegelLevi]
  have h4 : ∀ b g, w (nS b * g) = ψ.rr ((eA n _ ᵥ* b.1) ⬝ᵥ eA n _ * toSemilocalRing F S0 2⁻¹) * w g := fun b g => by
    rw [wN _ (siegelUnipotent_mem_unipotentRadical_wtB b), genericCharacterArg_siegelUnipotent]
  exact abs_main (R := RR F S0) (ψ := chr ψ) hn ⟨Wc, Wb, h1, h2⟩ βc β0 wc h3 h4 hi H hβ g
theorem adelicIwasawaHeight_semilocal_unipotent_mul {x : Sp n (RR F S0)} (hx : x ∈ unipotentRadicalSp (wtB n) (RR F S0)) (g : SAdicSymplecticGroup F S0 n) :
    AdelicIwasawaHeight ((toR x * g, 1) : GA F S0 n) = AdelicIwasawaHeight (g, 1) := by
  obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  have := adelicHeight_siegelParabolic_mul (u, 1) (nA_mem_siegelRadical b 0) ((g, 1) : GA F S0 n)
  rw [show abDet ((u, 1) : AdelicGL F S0 (Fin n)) = 1 by simp [abDet, hu.det, semilocalAbs_one, finiteAdelicAbs_one], one_mul] at this
  rw [← this, map_mul, symplecticSemilocalEquiv_siegelLevi u 1, symplecticSemilocalEquiv_siegelUnipotent b 0]
  congr 1
  exact Prod.ext rfl (by simp [mA, nA])
def eqv (x0 : SAdicSymplecticGroup F S0 n) : Sp n (RR F S0) ≃ₜ SAdicSymplecticGroup F S0 n :=
  toR.toHomeomorph.trans (Homeomorph.mulRight ((toR (wSp n _))⁻¹ * x0))
theorem eqv_apply (x0 : SAdicSymplecticGroup F S0 n) (x) : eqv x0 x = toR x * ((toR (wSp n _))⁻¹ * x0) := rfl
theorem eqv_w (x0 : SAdicSymplecticGroup F S0 n) : eqv x0 (wSp n _) = x0 := by rw [eqv_apply, mul_inv_cancel_left]
theorem eqv_left (x0 : SAdicSymplecticGroup F S0 n) (x y) : eqv x0 (x * y) = toR x * eqv x0 y := by
  rw [eqv_apply, eqv_apply, map_mul, mul_assoc]
theorem toR_zz_comm (ε : Zs (RR F S0)) (g : SAdicSymplecticGroup F S0 n) : toR (centralSign n ε) * g = g * toR (centralSign n ε) := by
  obtain ⟨x, rfl⟩ := toR.surjective g
  rw [← map_mul, centralSign_comm₂, map_mul]
theorem eqv_z (x0 : SAdicSymplecticGroup F S0 n) (x ε) : eqv x0 (x * centralSign n ε) = eqv x0 x * toR (centralSign n ε) := by
  rw [← centralSign_comm₂, eqv_left, toR_zz_comm]
theorem eqv_right (x0 : SAdicSymplecticGroup F S0 n) (g) : ∃ g', ∀ x, eqv x0 (x * g) = eqv x0 x * g' :=
  ⟨((toR (wSp n _))⁻¹ * x0)⁻¹ * toR g * ((toR (wSp n _))⁻¹ * x0), fun x => by
    rw [eqv_apply, eqv_apply, map_mul]; group⟩
theorem eqv_symm (x0 : SAdicSymplecticGroup F S0 n) (x g) : (eqv x0).symm (toR x * g) = x * (eqv x0).symm g := by
  rw [Homeomorph.symm_apply_eq, eqv_left, Homeomorph.apply_symm_apply]
theorem wRs_z {FR : C.G → ℂ} (h : SectionOccursIn ψ M C l ρ false FR) (Φ : C.S) (s : ℂ) (ε : Zs (RR F S0)) :
    ∃ Φ' FR', SectionOccursIn ψ M C l ρ false FR' ∧ ∀ g, semilocalThetaSectionProduct ψ C Φ' FR' s g =
      (βR S0 n g : ℝ) * ((AdelicIwasawaHeight (g * toR (centralSign n ε), 1) : ℂ) ^ s * uR C Φ FR (g * toR (centralSign n ε))) := by
  obtain ⟨z, hz⟩ := exists_CG (C := C) (toR (centralSign n ε))
  refine ⟨act z Φ, _, sectionOccursIn_rightTranslate h (y0 := z) (hz ▸ toR_zz_mem_KR ε), fun g => ?_⟩
  have : AdelicIwasawaHeight ((g * toR (centralSign n ε), 1) : GA F S0 n) = AdelicIwasawaHeight (g, 1) := by
    rw [← adelicHeight_mul_of_mem_KA (g, 1) (k := (toR (centralSign n ε), 1)) (toR_zz_mem_KR ε)]; simp
  rw [wRs_eq, this]
  conv_rhs => rw [← semilocalCover_proj_lift (C := C) g, ← hz, ← Cpr_mul, uR_pr_eq_weil_mul h, semilocalCover_proj_lift]
  rw [uR, ωR_act]
theorem nonvan (hn : 1 ≤ n) (hP : PeterWeylDensity) (hM : InMeas m) (hB : InBruhat) (hσ : IsCusp m σ) (hρ : l.Cusp ρ) {φ} (hφ : Bd σ φ)
    (h1 : Wφ ψ m φ 1 ≠ 0) {FR} (hF : SectionOccursIn ψ M C l ρ false FR) (h0 : FR ≠ 0) {s : ℂ}
    (hi : ∀ Φ FR, SectionOccursIn ψ M C l ρ false FR → Integrable (semilocalThetaSectionProduct ψ C Φ FR s) (haarAny _))
    (H : ∀ W Φ FR, WhittakerOccursIn ψ m σ W → SectionOccursIn ψ M C l ρ false FR → SemilocalZetaIntegral ψ C W Φ FR s = 0) : False := by
  classical
  have := Fintype.ofFinite (Zs (RR F S0))
  obtain ⟨βc, β1⟩ := LatticeCoverIntegrals.βR_spec hM hB
  obtain ⟨Φ, x0, hβ, u1, u0⟩ : ∃ Φ x, βR S0 n x ≠ 0 ∧ uR C Φ FR x ≠ 0 ∧
      ∀ ε : Zs (RR F S0), ε ≠ 1 → uR C Φ FR (x * toR (centralSign n ε)) = 0 := by
    obtain ⟨Φ, x, u1, u0⟩ := ex_data hn hF h0
    obtain ⟨a, ha⟩ : ∃ a : SemilocalUnipotent (F := F) S0 n, βR S0 n (a.1 * x) ≠ 0 := by
      by_contra! e
      simpa [e] using β1 x
    have N := uR_unipotent_mul hn hρ hF Φ (x := (a.1, 1)) (LatticeCoverIntegrals.mem_semilocalUnipotent_iff.1 a.2)
    exact ⟨Φ, _, ha, by rw [N]; exact mul_ne_zero (ψ.N_ne _) u1, fun ε hε => by rw [mul_assoc, N, u0 ε hε, mul_zero]⟩
  have Wc : ∀ {φ}, Bd σ φ → Continuous fun g : SAdicSymplecticGroup F S0 n => Wφ ψ m φ (g, 1) := fun h =>
    (WhittakerL2Bounds.W_cont ψ m (h.cont hσ)).comp (continuous_id.prodMk continuous_const)
  have Wb : ∀ {φ}, Bd σ φ → ∃ c, ∀ g : SAdicSymplecticGroup F S0 n, ‖Wφ ψ m φ (g, 1)‖ ≤ c := fun h =>
    h.2.1.imp fun _ hb _ => WhittakerL2Bounds.W_le ψ m fun _ _ => hb _
  let e := (eqv x0).symm.toMeasurableEquiv
  have : ((haarAny (SAdicSymplecticGroup F S0 n)).map e).IsOpenPosMeasure :=
    (eqv x0).symm.continuous.isOpenPosMeasure_map (eqv x0).symm.surjective
  have key := sum_centralSign_weyl_eq_zero ψ (μ := (haarAny (SAdicSymplecticGroup F S0 n)).map e) hn (W := fun x => Wφ ψ m φ (eqv x0 x, 1))
    (w := fun x => (AdelicIwasawaHeight (eqv x0 x, 1) : ℂ) ^ s * uR C Φ FR (eqv x0 x)) ((Wc hφ).comp (eqv x0).continuous)
    ((Wb hφ).imp fun _ h _ => h _) (fun x hx g => ?_) (β := fun x => βR S0 n (eqv x0 x))
    (NNReal.continuous_coe.comp (βc.comp (eqv x0).continuous)) (fun _ => NNReal.coe_nonneg _) ?_ (fun x hx g => ?_)
    (fun ε => ?_) (fun c cc cb cP ε g => ?_) (by rw [eqv_w]; exact_mod_cast hβ) ((wSp n _)⁻¹ * (eqv x0).symm 1)
  · rw [Finset.sum_eq_single 1 (fun ε _ hε => by rw [eqv_z, eqv_w, u0 ε hε]; simp) (by simp), centralSign_one, mul_one,
      mul_inv_cancel_left, eqv_w, Homeomorph.apply_symm_apply] at key
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (adelicHeight_pos _).ne'))) u1)
      h1 key
  · rw [eqv_left, ← unipotentCharacter_symplecticSemilocalEquiv, ← WhittakerL2Bounds.W_left ψ m hM (hσ.1.1 hφ.1).2.1 (symplecticSemilocalEquiv_mem_radical hx)]
    exact congrArg _ (Prod.ext rfl (mul_one _).symm)
  · refine Continuous.mul ?_ ((continuous_thetaSection_of_sectionOccursIn hn hρ hF Φ).comp (eqv x0).continuous)
    exact (Complex.continuous_ofReal.comp (continuous_adelicHeight.comp ((eqv x0).continuous.prodMk continuous_const))).cpow
      continuous_const fun x => Complex.ofReal_mem_slitPlane.2 (adelicHeight_pos _)
  · rw [eqv_left, adelicIwasawaHeight_semilocal_unipotent_mul hx, uR_unipotent_mul hn hρ hF Φ (symplecticSemilocalEquiv_mem_radical hx), unipotentCharacter_symplecticSemilocalEquiv]; ring
  · obtain ⟨Φ', FR', o, he⟩ := wRs_z hF Φ s ε
    rw [integrable_map_equiv]
    refine (hi Φ' FR' o).congr (.of_forall fun g => ?_)
    simp only [he, Function.comp, eqv_z, e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.apply_symm_apply]
  · obtain ⟨Φ', FR', o, he⟩ := wRs_z hF Φ s ε
    obtain ⟨g', hg⟩ := eqv_right x0 g
    have b := hφ.rt hσ g'
    rw [integral_map_equiv, ← ext_c hP (Wc b) (Wb b) o (hi Φ' FR' o)
      (fun FR o => ext_W hP hM hσ (hi Φ' FR o) (fun W hW => H W Φ' FR hW o) b) (c := fun x => c ((eqv x0).symm x))
      (cc.comp (eqv x0).symm.continuous) (cb.imp fun _ h _ => h _) fun a u g hu => ?_]
    · congr 1; funext x
      simp only [he, eqv_z, hg, e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.apply_symm_apply]
      have : Wφ ψ m (rt (g', 1) φ) (x, 1) = Wφ ψ m φ (x * g', 1) := by
        simp only [Wφ, rt, mul_assoc, Prod.mk_mul_mk, mul_one]
      rw [this]; ring
    · obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
      rw [Prod.fst_mul, ← symplecticSemilocalEquiv_siegelLevi, ← symplecticSemilocalEquiv_siegelUnipotent, ← map_mul, eqv_symm, cP]
end SymplecticTransfer.E5
namespace SymplecticTransfer
theorem tNonvan : NonvanishingObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I hd _ hc σ ρ hσ hρ X
  obtain ⟨X0, hX⟩ := hc
  obtain ⟨FR, hF, h0⟩ := E5.exists_occF_ne_zero_of_inputsEis hn I hρ
  obtain ⟨φ, h1, h2, h3, h4⟩ := WhittakerL2Bounds.exists_bdd ψ m hd hσ.1 hσ.2.1
  by_contra! H
  exact E5.nonvan hn I.pw P.1.meas P.1.bruhat hσ.1 hρ ⟨h1, h2, h3⟩ h4 hF h0 (s := ((max X X0 + 1 : ℝ) : ℂ))
    (fun Φ FR o => (hX ρ false Φ FR hρ o).1 _ (by rw [Complex.ofReal_re]; linarith [le_max_right X X0]))
    fun W Φ FR hW o => H W Φ FR _ hW o (by rw [Complex.ofReal_re]; linarith [le_max_left X X0])
end SymplecticTransfer
end
end
