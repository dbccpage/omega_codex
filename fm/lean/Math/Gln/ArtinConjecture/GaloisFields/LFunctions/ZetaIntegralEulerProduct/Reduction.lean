import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.LevelIndexProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.FiniteLocalSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.OpenLevels
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerProductReduction
open ArtinGalois.Z ArtinGalois.HeckeEigenStandardLevel

theorem jF_mem_U_of_mem_J {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X) {w : RamanujanSelberg.Pl K}
    {h : GL (Fin N) (w.adicCompletion K)} (hh : h ∈ Λ.J w) : finitePlaceInclusion₂ w h ∈ X.U :=
  (Λ.mem _).2 fun w' => by
    by_cases hw : w' = w
    · subst hw; rw [component_localInclusion_same]; exact hh
    · rw [component_localInclusion_ne hw]; exact one_mem _

theorem jF_mem_U0_of_mem_J0 {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X) {w : RamanujanSelberg.Pl K}
    {h : GL (Fin N) (w.adicCompletion K)} (hh : h ∈ Λ.J₀ w) : finitePlaceInclusion₂ w h ∈ Λ.U₀ :=
  (Λ.mem₀ _).2 fun w' => by
    by_cases hw : w' = w
    · subst hw; rw [component_localInclusion_same]; exact hh
    · rw [component_localInclusion_ne hw]; exact one_mem _

theorem norm_intg_eq_re_and_re_nonneg {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K)
    (l : Matrix (Fin N) (Fin N) (w.adicCompletion K)) : ‖intg w l‖ = (intg w l).re ∧ 0 ≤ (intg w l).re := by
  unfold intg; split_ifs <;> simp

theorem norm_trm_intg_le_re_mul_norm_det_rpow {K : Type} [Field K] [NumberField K] {N : ℕ} (w : RamanujanSelberg.Pl K)
    (h : GL (Fin N) (w.adicCompletion K) → ℂ) (hh : ∀ g, ‖h g‖ ≤ 1) (e : ℝ) (s : ℂ)
    (g : GL (Fin N) (w.adicCompletion K)) :
    ‖trm w (intg w) e h s g‖ ≤ (intg w g.val).re * ‖g.val.det‖ ^ (e + s.re) := by
  have hd : 0 < ‖g.val.det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨h1, h2⟩ := norm_intg_eq_re_and_re_nonneg w g.val
  unfold trm
  rw [norm_mul, norm_mul, norm_mul, h1, Complex.norm_cpow_eq_rpow_re_of_pos hd, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hd.le _), Real.rpow_add hd]
  have := hh g
  have h3 := Real.rpow_nonneg hd.le e
  have h4 := Real.rpow_nonneg hd.le s.re
  calc _ ≤ (intg w g.val).re * ‖g.val.det‖ ^ e * 1 * ‖g.val.det‖ ^ s.re := by gcongr
    _ = _ := by ring

theorem red (hD : StandardCharacterSelfDualMeasure) (hE : DoubleCosetEulerProduct) (hLv : LvlFacts) (hC : SphSer) (hU : LocUnr) (hT : LocalSeriesFunctionalEquation) : S4N := by
  have hS : LocalSeriesFiniteSum := local_series_finite_sum
  intro hGJ hSph hLLC hLW π' X Λ D η' η φ f S T b hM hP hSΛ hTS hStd hBr
  obtain ⟨σ, τ, B, r, a, bb, hloc, hisoκ, hone, hbd, hpair, hconv⟩ := hM
  have hTC := of_setup π' X
  obtain ⟨hJo, hfi⟩ := hLv _ _ X Λ
  have hidx := relIndex_prod Λ
  obtain ⟨r₀, hCr⟩ := hC π'.K π'.f.n
  obtain ⟨cB, hcB⟩ := hBr.2
  set e : ℝ := ((π'.N : ℝ) - 1) / 2 + π'.x with he
  have hTw : ∀ (i : Fin r) (w : RamanujanSelberg.Pl π'.K), ∃ c : ℝ, w ∈ π'.pl '' T → ∀ s : ℂ, c < s.re →
      (Summable fun g => ‖ser w (Λ.J w) (f w) e (fun g => B w ((σ w).π g (a i w)) (bb i w)) s g‖) ∧
      HasSum (ser w (Λ.J w) (f w) e (fun g => B w ((σ w).π g (a i w)) (bb i w)) s)
        (((Λ.J w).relIndex (Λ.J₀ w) : ℂ) * B w (a i w) (bb i w) * (π'.gamma w s)⁻¹) := by
    intro i w
    by_cases hw : w ∈ π'.pl '' T
    · have hwS : w ∈ Λ.S := by
        have : w ∈ π'.pl '' S := Set.image_mono hTS hw
        rw [hSΛ] at this; exact this
      obtain ⟨c, hc⟩ := hT hD hGJ hSph hLLC hLW π' w (Λ.J w) (Λ.J₀ w) (fun g => Λ.κ (finitePlaceInclusion₂ w g)) (f w) (σ w) (τ w) (B w)
        (a i w) (bb i w) hTC (Λ.le w).1 (Λ.le w).2 (hJo w)
        (fun g hg g' hg' => by rw [localInclusion_mul]; exact Λ.mul _ (jF_mem_U0_of_mem_J0 Λ hg) _ (jF_mem_U0_of_mem_J0 Λ hg'))
        (fun g hg => Λ.one _ (jF_mem_U_of_mem_J Λ hg)) (hP.schwartzBruhat w).1 (hP.schwartzBruhat w).2 (fun g hg l => hP.inv w g hg l)
        ((hStd w hwS).2 hw) (hloc w).1 (hloc w).2.1 (hloc w).2.2.1 (hloc w).2.2.2 (hisoκ i w)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose cT hcT using hTw
  refine ⟨|cB| + |r₀ - e| + ∑ i, ∑ w ∈ Λ.S, |cT i w|, fun s hs => ?_⟩
  have key : ∀ i : Fin r, HasSum (fun c : DoubleCoset.Quotient (X.U : Set (FiniteAdelicGeneralLinear₂ π'.K π'.f.n)) X.U =>
      (Setup.adet c.out : ℂ) ^ s * ∏ᶠ w, ∑ᶠ g ∈ MulAction.orbit (Λ.J w)
        ((cpt w c.out : GL (Fin π'.f.n) (w.adicCompletion π'.K)) : _ ⧸ Λ.J w),
        f w g.out.val * ((‖g.out.val.det‖ ^ e : ℝ) : ℂ) * B w ((σ w).π g.out (a i w)) (bb i w))
      ((X.U.relIndex Λ.U₀ : ℂ) * b s * ∏ w ∈ Λ.S, B w (a i w) (bb i w)) := by
    intro i
    have hsumnn : 0 ≤ ∑ i, ∑ w ∈ Λ.S, |cT i w| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have ht : r₀ ≤ e + s.re := by
      have := le_abs_self (r₀ - e); have := abs_nonneg cB; linarith
    have hbd1 : ∀ w ∉ Λ.S, ∀ g, ‖B w ((σ w).π g (a i w)) (bb i w)‖ ≤ 1 := fun w hw => by
      obtain ⟨M, hM1, hMb⟩ := hbd i w; rw [hM1 hw] at hMb; exact hMb
    have hκmul : ∀ w, ∀ g ∈ Λ.J₀ w, ∀ g' ∈ Λ.J₀ w, Λ.κ (finitePlaceInclusion₂ w (g * g')) = Λ.κ (finitePlaceInclusion₂ w g) * Λ.κ (finitePlaceInclusion₂ w g') :=
      fun w g hg g' hg' => by rw [localInclusion_mul]; exact Λ.mul _ (jF_mem_U0_of_mem_J0 Λ hg) _ (jF_mem_U0_of_mem_J0 Λ hg')
    set F : ∀ w : RamanujanSelberg.Pl π'.K, GL (Fin π'.f.n) (w.adicCompletion π'.K) → ℂ := fun w g =>
      f w g.val * ((‖g.val.det‖ ^ e : ℝ) : ℂ) * B w ((σ w).π g (a i w)) (bb i w) with hF
    have hσJ : ∀ w, ∀ j ∈ Λ.J w, (σ w).π j (a i w) = a i w := fun w j hj => by
      have := (hisoκ i w j ((Λ.le w).1 hj)).1
      rwa [Λ.one _ (jF_mem_U_of_mem_J Λ hj), Units.val_one, one_smul] at this
    have hFinv : ∀ w g, ∀ j ∈ Λ.J w, F w (g * j) = F w g := by
      intro w g j hj
      have hjK : j ∈ RamanujanSelberg.KO w π'.f.n := (Λ.le w).2 ((Λ.le w).1 hj)
      simp only [hF, Units.val_mul, (hP.inv w j hj g.val).1, det_mul, norm_mul, norm_det_of_mem_integralGL₃ hjK, mul_one, map_mul,
        Module.End.mul_apply, hσJ w j hj]
    have hF1 : ∀ w ∉ Λ.S, F w 1 = 1 := by
      intro w hw
      have h1 : ∀ a b : Fin π'.f.n, ‖(1 : Matrix (Fin π'.f.n) (Fin π'.f.n) (w.adicCompletion π'.K)) a b‖ ≤ 1 :=
        fun a b => by rw [Matrix.one_apply]; split_ifs <;> simp
      simp [hF, hP.sph w hw, h1, hone i w hw]
    have hSw : ∀ w ∈ Λ.S, (Summable fun g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w =>
        ‖F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖) ∧ HasSum (fun g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w =>
        F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s) (((Λ.J w).relIndex (Λ.J₀ w) : ℂ) * B w (a i w) (bb i w) *
          (if w ∈ π'.pl '' T then (π'.gamma w s)⁻¹ else 1)) := by
      intro w hwS
      have hlt : cT i w < s.re := by
        have h1 : |cT i w| ≤ ∑ w ∈ Λ.S, |cT i w| :=
          Finset.single_le_sum (f := fun w => |cT i w|) (fun _ _ => abs_nonneg _) hwS
        have h2 : ∑ w ∈ Λ.S, |cT i w| ≤ ∑ i, ∑ w ∈ Λ.S, |cT i w| :=
          Finset.single_le_sum (f := fun i => ∑ w ∈ Λ.S, |cT i w|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
        have := le_abs_self (cT i w); have := abs_nonneg cB; have := abs_nonneg (r₀ - e); linarith
      by_cases hwT : w ∈ π'.pl '' T
      · rw [if_pos hwT]; exact hcT i w hwT s hlt
      · rw [if_neg hwT, mul_one]
        have hh : ∀ g ∈ Λ.J₀ w, B w ((σ w).π g (a i w)) (bb i w) =
            ((Λ.κ (finitePlaceInclusion₂ w g) : ℂ))⁻¹ * B w ((σ w).π 1 (a i w)) (bb i w) := by
          intro g hg
          have h1 := (hisoκ i w g hg).1
          have hne : (Λ.κ (finitePlaceInclusion₂ w g) : ℂ) ≠ 0 := Units.ne_zero _
          have h2 : (σ w).π g (a i w) = ((Λ.κ (finitePlaceInclusion₂ w g) : ℂ))⁻¹ • a i w := by
            rw [eq_inv_smul_iff₀ hne]; exact h1
          rw [h2, map_one, Module.End.one_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have := hS π'.K π'.f.n w (Λ.J w) (Λ.J₀ w) (fun g => Λ.κ (finitePlaceInclusion₂ w g)) (f w) e
          (fun g => B w ((σ w).π g (a i w)) (bb i w)) (Λ.le w).1 (Λ.le w).2 (hfi w) (hκmul w)
          (fun g hg => Λ.one _ (jF_mem_U_of_mem_J Λ hg)) ((hStd w hwS).1 hwT) hh s
        simp only [map_one, Module.End.one_apply] at this
        exact this
    have hloc_sum : ∀ w, Summable fun g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w =>
        ‖F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖ := by
      intro w
      by_cases hw : w ∈ Λ.S
      · exact (hSw w hw).1
      · have hfw : f w = intg w := hP.sph w hw
        rw [Λ.max w hw]
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => ?_) ((hCr _ ht).1 w)
        show ‖trm w (f w) e (fun g => B w ((σ w).π g (a i w)) (bb i w)) s g.out‖ ≤ _
        rw [hfw]
        exact norm_trm_intg_le_re_mul_norm_det_rpow w _ (hbd1 w hw) e s g.out
    have hglob : Summable (fun w : RamanujanSelberg.Pl π'.K => ∑' g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w,
        if g.out ∈ Λ.J w then 0 else ‖F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖) := by
      refine (Finset.summable_compl_iff Λ.S).mp ?_
      refine Summable.of_nonneg_of_le (fun w => tsum_nonneg (fun g => by split_ifs; exact le_rfl; exact norm_nonneg _)) (fun w => ?_)
        ((hCr _ ht).2.subtype _)
      have hw := w.2
      have hfw : f w.1 = intg w.1 := hP.sph w.1 hw
      show _ ≤ ∑' g : GL (Fin π'.f.n) (w.1.adicCompletion π'.K) ⧸ RamanujanSelberg.KO w.1 π'.f.n,
        (if g.out ∈ RamanujanSelberg.KO w.1 π'.f.n then 0 else (intg w.1 g.out.val).re * ‖g.out.val.det‖ ^ (e + s.re))
      rw [Λ.max w.1 hw]
      have hnn : ∀ g : GL (Fin π'.f.n) (w.1.adicCompletion π'.K),
          0 ≤ (intg w.1 g.val).re * ‖g.val.det‖ ^ (e + s.re) :=
        fun g => mul_nonneg (norm_intg_eq_re_and_re_nonneg w.1 g.val).2 (Real.rpow_nonneg (norm_nonneg _) _)
      have hbound : ∀ g : GL (Fin π'.f.n) (w.1.adicCompletion π'.K) ⧸ RamanujanSelberg.KO w.1 π'.f.n,
          (if g.out ∈ RamanujanSelberg.KO w.1 π'.f.n then 0 else ‖F w.1 g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s‖) ≤
          (if g.out ∈ RamanujanSelberg.KO w.1 π'.f.n then 0 else (intg w.1 g.out.val).re * ‖g.out.val.det‖ ^ (e + s.re)) := by
        intro g
        split_ifs
        · exact le_rfl
        · show ‖trm w.1 (f w.1) e (fun g => B w.1 ((σ w.1).π g (a i w.1)) (bb i w.1)) s g.out‖ ≤ _
          rw [hfw]
          exact norm_trm_intg_le_re_mul_norm_det_rpow w.1 _ (hbd1 w.1 hw) e s g.out
      have hsR : Summable fun g : GL (Fin π'.f.n) (w.1.adicCompletion π'.K) ⧸ RamanujanSelberg.KO w.1 π'.f.n =>
          (if g.out ∈ RamanujanSelberg.KO w.1 π'.f.n then 0 else (intg w.1 g.out.val).re * ‖g.out.val.det‖ ^ (e + s.re)) :=
        Summable.of_nonneg_of_le (fun g => by split_ifs; exact le_rfl; exact hnn _)
          (fun g => by split_ifs; exact hnn _; exact le_rfl) ((hCr _ ht).1 w.1)
      exact Summable.tsum_le_tsum hbound
        (Summable.of_nonneg_of_le (fun g => by split_ifs; exact le_rfl; exact norm_nonneg _) hbound hsR) hsR
    obtain ⟨P, hPP, hSum⟩ := hE π'.K π'.f.n X Λ F s hFinv hF1 hloc_sum hglob
    have hvalS : ∀ w ∈ Λ.S, ∑' g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w,
        F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s = ((Λ.J w).relIndex (Λ.J₀ w) : ℂ) * B w (a i w) (bb i w) *
          (if w ∈ π'.pl '' T then (π'.gamma w s)⁻¹ else 1) := fun w hw => (hSw w hw).2.tsum_eq
    have hvalU : ∀ w ∉ Λ.S, ∑' g : GL (Fin π'.f.n) (w.adicCompletion π'.K) ⧸ Λ.J w,
        F w g.out * ((‖g.out.val.det‖ : ℝ) : ℂ) ^ s = ((π'.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹ := by
      intro w hw
      have hfw : f w = intg w := hP.sph w hw
      have hJ := Λ.max w hw
      have hKO : ∀ g ∈ RamanujanSelberg.KO w π'.f.n, (σ w).π g (a i w) = a i w ∧ (τ w).π g (bb i w) = bb i w := fun g hg => by
        have hgJ : g ∈ Λ.J w := hJ ▸ hg
        have h1 := hisoκ i w g ((Λ.le w).1 hgJ)
        rw [Λ.one _ (jF_mem_U_of_mem_J Λ hgJ), Units.val_one, one_smul, one_smul] at h1
        exact h1
      have hsum := hU hGJ hSph hLLC hLW π' w (σ w) (τ w) (B w) (a i w) (bb i w) hTC (hloc w).1 (hloc w).2.1
        (hloc w).2.2.1 (hloc w).2.2.2 hKO (hone i w hw) (hbd1 w hw) r₀ ((hCr r₀ le_rfl).1 w) s
        (by have := le_abs_self (r₀ - e); have := abs_nonneg cB; linarith)
      show ∑' g : _ ⧸ Λ.J w, trm w (f w) e (fun g => B w ((σ w).π g (a i w)) (bb i w)) s g.out = _
      rw [hfw, hJ]
      exact hsum.tsum_eq
    obtain ⟨L, hL, hbs⟩ := hcB s (by
      have := le_abs_self cB; have h1 := abs_nonneg (r₀ - e); linarith)
    have hPL : P = L := by
      let e' : {w : RamanujanSelberg.Pl π'.K // w ∉ Λ.S} ≃ {w : RamanujanSelberg.Pl π'.K // w ∉ π'.pl '' S} :=
        Equiv.subtypeEquivRight (fun w => by rw [hSΛ, Finset.mem_coe])
      have h2 := e'.hasProd_iff.mpr hL
      refine hPP.unique ?_
      convert h2 using 1
      funext w
      exact hvalU w.1 w.2
    have hsub : ∀ w ∈ π'.pl '' T, w ∈ Λ.S := fun w hw => by
      have : w ∈ π'.pl '' S := Set.image_mono hTS hw
      rw [hSΛ] at this; exact this
    have hfin : (∏ᶠ w ∈ π'.pl '' T, (π'.gamma w s)⁻¹) = ∏ w ∈ Λ.S with w ∈ π'.pl '' T, (π'.gamma w s)⁻¹ := by
      rw [← finprod_mem_coe_finset]
      apply finprod_mem_congr _ (fun _ _ => rfl)
      ext w
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun hw => ⟨hsub w hw, hw⟩, fun h => h.2⟩
    convert hSum using 1
    rw [Finset.prod_congr rfl hvalS, hbs, hPL, hidx, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite, Finset.prod_const_one, hfin]
    ring
  have hsum := hasSum_sum (s := Finset.univ) fun i _ => key i
  convert hsum using 1
  · funext c
    rw [hconv φ f c hP, Finset.mul_sum]
  · rw [hpair, Finset.mul_sum]

end ArtinGaloisProofs.EulerProductReduction
