import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.PoincareSeriesEigenvalues
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.LatticeFourierTransform
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace PoincareSeriesEigenforms
open B2 WhittakerUnfolding GoodLocalData Approximation₂
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
theorem four {I : Type} (ψ : AddChar K Om) {x : K} (hx : ψ x ≠ 1) (s : Finset I) (y : I → Fin k → K) (f : I → Om) (h : ∀ u, ∑ c ∈ s, ψ (y c ⬝ᵥ u) * f c = 0) (y₀) :
    ∑ c ∈ s with y c = y₀, f c = 0 := by
  let χ : (Fin k → K) → Multiplicative (Fin k → K) →* Om := fun y => ⟨⟨fun u => ψ (y ⬝ᵥ u.toAdd), by simp⟩, fun a b => by simp [AddChar.map_add_eq_mul]⟩
  have inj : Function.Injective χ := fun a b e => funext fun i => by_contra fun c => hx (by
    have : ψ (a ⬝ᵥ Pi.single i (x / (a i - b i))) = ψ (b ⬝ᵥ Pi.single i (x / (a i - b i))) := DFunLike.congr_fun e (Multiplicative.ofAdd (Pi.single i (x / (a i - b i)) : Fin k → K))
    have c' := sub_ne_zero.2 c
    rw [dotProduct_single, dotProduct_single, show a i * (x / (a i - b i)) = x + b i * (x / (a i - b i)) by field_simp; ring, AddChar.map_add_eq_mul] at this
    exact (mul_eq_right₀ (ψ.val_isUnit _).ne_zero).1 this)
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ Om).comp χ inj) (insert y₀ (s.image y)) (fun y₀ => ∑ c ∈ s with y c = y₀, f c) (funext fun u => ?_) y₀ (Finset.mem_insert_self _ _)
  rw [Finset.sum_apply, Pi.zero_apply, ← h u.toAdd, ← Finset.sum_fiberwise_of_maps_to (t := insert y₀ (s.image y)) (g := y) fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem y hi)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2, mul_comm]; rfl
theorem isMirabolicMatrix_inv {γ : GL (Fin (k + 1)) K} (h : IsMirabolicMatrix γ) : IsMirabolicMatrix γ⁻¹ := fun b => by
  have := congrFun (congrFun γ.mul_inv (Fin.last k)) b
  simpa [mul_apply, h _, one_apply, eq_comm, -coe_units_inv] using this
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} {t κ} (hW : Sph F w Wh) (hκ : Kap F t κ) {s : GL (Fin (k + 2)) K} (hs : s = 1 ∨ s = cy (k + 2) K)
include kf kl hF hW hκ
theorem exists_poincareSeries_ne_zero : ∃ g, IsAdelicFamily g ∧ WhittakerCosetSum 1 Wh κ g 1 ≠ 0 := by
  have E := enf kf kl hF
  have p := ConverseTheoremTwists.PE_Pc_of_eigAt E hW hκ (Or.inl rfl) fun V hV h hh => poincareSeries_eigAt kf kl hF hW hκ (Or.inl rfl) hV hh
  have a1 : IsAdelicFamily (1 : Fam ka K (k + 1)) := E.cst 1
  by_contra! h0
  have z : ∀ g h, IsAdelicFamily g → IsAdelicFamily h → WhittakerCosetSum 1 Wh κ g h = 0 := fun g h hg hh => by
    obtain ⟨γ, hγ⟩ := ((kG1 kf ka K Om _ _ _ _ (k + 1) hF.1).2 F.T).2 h 2
    have ad := ad_mul (ConverseTheoremTwists.ad_up (ad_mul (E.cst γ) hh)) hg
    rw [← p.l g h γ hg hh, ← one_mul (cst γ * h), p.r1 (u := cst γ * h) (g := g) hF E ad a1 (fun z hz => (hγ z (Finset.mem_insert_of_mem hz)).1) (hγ _ vT) fun V _ => by simp [mul_assoc], h0 _ ad]
  have := hF.1.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hF.1.2.1
  obtain ⟨V, hV⟩ := Infinite.exists_notMem_finset F.T
  obtain ⟨ψ, ⟨-, -, -, -, -, x, -, hx⟩, hψ⟩ := (frame hF (kG1 kf) V).2
  rw [hψ] at hx
  let g : Fam ka K (k + 2) := tp F.pi fun i => ((i : ℕ) : ℤ) • F.D
  have hg : IsAdelicFamily g := isAdelicFamily_tp_of_units _ _
  have wh : IsWhittakerFunction₂ F.om F.ψ 0 (ConverseTheoremTwists.tr (PoincareSeriesTerm 1 Wh κ g)) := ⟨fun n h hn hh => by rw [ConverseTheoremTwists.tr_ad (ad_mul hn.1 hh), ConverseTheoremTwists.tr_ad hh, pt_N kf kl hF hW hκ (Or.inl rfl) hg hn hh],
    fun _ => ConverseTheoremTwists.truncation_eq_zero_of_not_isAdelicFamily, fun h hh => by
      simp only [fun γ => ConverseTheoremTwists.tr_ad (f := PoincareSeriesTerm 1 Wh κ g) (ad_mul (E.cst γ) hh)]
      have fi := pt_fin kf kl hF hW hκ (Or.inl rfl) hg hh
      refine ⟨fi.subset fun _ c => c.2, ?_⟩
      rw [Pi.zero_apply, ← four (psA F V) hx fi.toFinset (fun c => c.out⁻¹.val (Fin.last k)) (fun c => PoincareSeriesTerm 1 Wh κ g (cst c.out⁻¹ * h)) (fun u => ?_) (Pi.single (Fin.last k) 1),
        Finset.sum_filter, finsum_eq_sum_of_support_subset (s := fi.toFinset)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [finsum_eq_if]
        refine if_congr ⟨fun e => isMirabolicMatrix_inv (γ := c.out⁻¹) fun b => by rw [e, Pi.single_apply], fun e => funext fun b => by rw [isMirabolicMatrix_inv e, Pi.single_apply]⟩ rfl rfl
      · intro c hc
        rw [Function.mem_support, finsum_eq_if] at hc
        simpa using (ite_ne_right_iff.1 hc).2
      · refine Eq.trans ?_ (z _ h (ad_mul (ad_single V ((up (h V))⁻¹ * col u * up (h V))) hg) hh)
        rw [← finsum_eq_sum_of_support_subset _ fun c hc => by simpa using right_ne_zero_of_mul hc]
        refine finsum_congr fun c => ?_
        rw [PoincareSeriesTerm, ← mul_assoc]
        congr 1
        refine Eq.trans ?_ ((spherical_mulSingle_unipotent_mul hW hV _ _ (col_up matrix_identities_hold (c.out⁻¹.val *ᵥ u)).1 (pt_ad kf kl hF 1 hg (ad_mul (E.cst c.out⁻¹) hh))).symm.trans (congrArg _ (funext fun W => ?_)))
        · rw [(col_up matrix_identities_hold _).2]; rfl
        · by_cases e : W = V
          · subst e
            simp only [Pi.mul_apply, Pi.mulSingle_eq_same, cst, ConverseTheoremTwists.up_hom, one_mul, ← mul_assoc, mul_inv_cancel_right, ((matrix_identities_hold K k).2.1 u).2.2]
          · simp [e, cst]⟩
  have := congrFun ((kf.2.2.2.2.2.2.2.2.2.2.2.2.1 ka K Om _ _ _ _ k hF.1 _ _ 0 0 wh).1 fun _ _ => rfl) (on F t)
  rw [ConverseTheoremTwists.tr_ad (ad_fin F.T fun V hV => by simp [on, hV]), PoincareSeriesTerm, ← hκ.1, sph_congr hW (g' := g) fun V hV => by simp [on, hV, ConverseTheoremTwists.up_id],
    show Wh g = 1 from hW.2.2.2.2, one_mul] at this
  exact hκ.2.2.1 this
include hs
theorem poincareSeries_cst_mul_of_deep : ∃ N : ℕ, ∀ (r : GL (Fin (k + 2)) K) g, Deep F N r → IsAdelicFamily g → (∀ y, Lo.Up (s * up y * r * (up y)⁻¹ * s⁻¹)) → WhittakerCosetSum s Wh κ (cst r * g) 1 = WhittakerCosetSum s Wh κ g 1 := by
  have E := enf kf kl hF
  have g0 := (kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 2) hF.1).2.2
  have l0 : 0 ≤ (K0 F).mapRange abs abs_zero := fun V => abs_nonneg _
  obtain ⟨M, m1, -, m3⟩ := ((g0 _ l0).2.2.1 _ (ad_inv (ad_mul (E.cst s) (ConverseTheoremTwists.ad_up (h := on F t) (ad_fin F.T fun V hV => by simp [on, hV]))))).2
  refine ⟨F.T.sup fun z => (M z).toNat, fun r g hr hg hu => finsum_congr fun c => ?_⟩
  by_cases h0 : κ (cst c.out⁻¹ * 1) = 0
  · simp only [h0, mul_zero]
  congr 1
  generalize c.out⁻¹ = y at h0
  obtain ⟨n, u, p, q1, q2, e⟩ := hκ.2.2.2.2 _ h0
  have uK : ∀ V, (up (on F u V))⁻¹ ∈ Kx _ V := fun V => inv_mem (ConverseTheoremTwists.up_K (by
    unfold on; split_ifs with hV
    · rcases Finset.mem_insert.1 hV with rfl | c
      exacts [mem_Kg_of_iwahori (unV hF _) q2, q1 V c]
    · exact one_mem _))
  obtain ⟨M', -, k2, k3⟩ := ((g0 M (l0.trans m1)).2.2.1 _ (ad_K uK)).2
  have c2 := m3 _ (k3 (on F (cst r)) fun V => by
    unfold on; split_ifs with hV
    · rw [k2 V (uK V)]
      exact HeckeRootBoundMain.cong_mono (E.un V) ((Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.le_sup (f := fun z => (M z).toNat) hV))) (hr V hV)
    · exact cong_one _ _)
  have e1 := psN_off_mul_psN_on (F := F) (n := cst (s * up y * r * (up y)⁻¹ * s⁻¹)) fun _ => rfl
  rw [unipotentCharacter_on_eq_prod, Finset.prod_eq_one, mul_one] at e1
  · rw [← one_mul (Wh fun V => s * up (y * (1 : Fam ka K _) V) * g V), ← F.ψ.map_zero_eq_one, ← hF.1.2.2.2.2.1.2.2.2.2.1 (Lo.sd (s * up y * r * (up y)⁻¹ * s⁻¹))]
    refine Eq.trans (congrArg _ (funext fun V => by simp [cst, mul_assoc])) ((hW.2.1 _ _ ⟨E.cst _, fun _ => hu y⟩ (pt_ad kf kl hF s hg (E.cst (y * 1)))).trans (congrArg (· * _) e1))
  · intro z hz
    have e2 := congrFun e z
    have c3 := c2 z
    simp only [on, if_pos hz, Pi.mul_apply, Pi.inv_apply, cst, Pi.one_apply, mul_one, inv_inv, Finsupp.mapRange_apply] at e2 c3 ⊢
    have u1 := (ConverseTheoremTwists.up_conj_s hs (p.2 z)).1
    have u2 := hu (t z * u z)
    rw [show s * up y * r * (up y)⁻¹ * s⁻¹ = s * up (n z) * s⁻¹ * (s * up (t z * u z) * r * (up (t z * u z))⁻¹ * s⁻¹) * (s * up (n z) * s⁻¹)⁻¹ by
      simp only [e2, ConverseTheoremTwists.up_hom]; group, sd_mul (up_mul u1 u2) (up_inv u1), sd_mul u1 u2, sd_inv u1, add_neg_cancel_comm,
      show s * up (t z * u z) * r * (up (t z * u z))⁻¹ * s⁻¹ = s * up (t z) * (up (u z) * r * (up (u z))⁻¹) * (s * up (t z))⁻¹ by simp only [ConverseTheoremTwists.up_hom]; group]
    obtain ⟨ψ, fr, hψ⟩ := (frame hF (kG1 kf) z).2
    rw [← fr.2.2.2.2.1 _ (GodementJacquetCoefficient.uniformizerPowDvd_sum Finset.univ fun (i : Fin (k + 1)) _ => dv_sub_one_of_cong (E.un z) (neg_le_abs _) c3 i.castSucc i.succ), hψ, sd_eq, _root_.zpow_neg, div_inv_eq_mul,
      mul_div_cancel_right₀ _ (zpow_ne_zero _ (F.pi z).ne_zero)]
theorem poincareSeries_cst_mul_of_parabolic (hw : HasRankAndHeckeDeterminant F (k + 2) w) : ∃ N, ∀ (γ : GL (Fin (k + 2)) K) g, Deep F N γ → IsAdelicFamily g →
    (∀ a : Fin (k + 1), (if s = 1 then γ.val (Fin.last _) a.castSucc else γ.val a.castSucc (Fin.last _)) = 0) → WhittakerCosetSum s Wh κ (cst γ * g) 1 = WhittakerCosetSum s Wh κ g 1 := by
  have E := enf kf kl hF
  have p := ConverseTheoremTwists.PE_Pc_of_eigAt E hW hκ hs fun V hV h hh => poincareSeries_eigAt kf kl hF hW hκ hs hV hh
  have a1 : IsAdelicFamily (1 : Fam ka K (k + 1)) := E.cst 1
  obtain ⟨N1, h1⟩ := poincareSeries_cst_mul_of_deep kf kl hF hW hκ hs
  obtain ⟨N2, h2⟩ := cen kf hF hw hW
  refine ⟨N1 + N2 + 2, fun γ g hγ hg h => ?_⟩
  have v1 : ∀ z ∈ F.T, z.1.valuation (γ.val (Fin.last _) (Fin.last _) - 1) ≤ z.1.valuation (F.pi z) ^ ((N1 + N2 + 2 : ℕ) : ℤ) := fun z hz => by
    simpa using (hγ z hz).2 _ (E.un z) (Fin.last _) (Fin.last _)
  have v2 : ∀ z ∈ F.T, z.1.valuation (γ.val (Fin.last _) (Fin.last _)) = 1 := fun z hz => by
    simpa using z.1.valuation.map_one_add_of_lt ((v1 z hz).trans_lt (zpow_lt_one₀ (by simp [zero_lt_iff]) (E.un z).1 (by omega)))
  let a := Units.mk0 (γ.val (Fin.last _) (Fin.last _)) fun e => by simpa [e] using v2 _ vT
  have c1 : ∀ z ∈ F.T, Cong z (N1 + N2 + 2 : ℕ) (γ * sc _ a⁻¹) := fun z hz => cong_mul (hγ z hz) (sc_inv a ▸ cong_inv (cong_of (E.un z) (by omega)
    (by simp [sc_val, a, v2 z hz]) fun i j => by
      by_cases e : i = j
      · simpa [sc_val, e, a] using v1 z hz
      · simp [sc_val, e]))
  obtain ⟨δ, d1, d2⟩ := dec (γ := γ * sc _ a⁻¹) hs (by rw [Units.val_mul, sc_val, mul_diagonal]; exact a.mul_inv) fun i => by
    have := h i
    simp only [Units.val_mul, sc_val, mul_diagonal]
    split_ifs at this ⊢ <;> rw [this, zero_mul]
  have c2 : ∀ z ∈ F.T, Cong z (N1 + N2 + 2 : ℕ) δ := fun z hz => cong_of (E.un z) (by omega) (by
      have := up_det (d2 1)
      rw [ConverseTheoremTwists.up_id, mul_one, inv_one, mul_one, Units.val_mul, Units.val_mul, det_units_conj] at this
      rw [← valuation_det_eq_one_of_mem_Kg (c1 z hz).1, ← inv_mul_cancel_right (γ * sc _ a⁻¹) (up δ), Units.val_mul, det_mul, this, ConverseTheoremTwists.up_eq, ConverseTheoremTwists.bG]
      simp [ConverseTheoremTwists.det_blockTriangular])
    fun i j => by simpa [d1, one_apply] using (c1 z hz).2 _ (E.un z) i.castSucc j.castSucc
  have ad := ad_mul (E.cst (up δ)) hg
  rw [← p.l g 1 δ hg a1, mul_one, ← one_mul (cst δ), p.r1 (u := cst δ) (g := g) hF E ad a1 (fun z hz => (c2 z (Finset.mem_insert_of_mem hz)).1)
    (HeckeRootBoundMain.cong_mono (E.un _) (by omega) (c2 _ vT)) fun V _ => by simp [cst, mul_assoc],
    ← h1 _ _ (fun z hz => HeckeRootBoundMain.cong_mono (E.un _) (by omega) (cong_mul (c1 z hz) (cong_inv (ConverseTheoremTwists.up_cong (c2 z hz))))) ad d2]
  refine finsum_congr fun c => congrArg (· * _) (Eq.trans (congrArg _ (funext fun V => ?_)) (h2 a (fun z hz => ⟨v2 z hz, GodementJacquetCoefficient.uniformizerPowDvd_mono (unV hF z) (GodementJacquetCoefficient.dv_iff_valuation_le_zpow₃.2 (v1 z hz)) (by omega)⟩) _
    (pt_ad kf kl hF s (ad_mul (E.cst _) ad) (E.cst (c.out⁻¹ * 1)))))
  simp only [Pi.mul_apply, cst, Pi.one_apply, mul_assoc, inv_mul_cancel_left, sc_comm a (g V), ← sc_inv]
end PoincareSeriesEigenforms
open PoincareSeriesEigenforms
theorem whittakerSumInvariance_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → WhittakerSumInvariance := fun kf kl _ _ _ _ _ _ _ _ _ hF _ _ _ _ _ hw hW hκ _ hs =>
  ⟨fun _ _ => pt_fin kf kl hF hW hκ hs, fun _ hV _ => poincareSeries_eigAt kf kl hF hW hκ hs hV, fun e => e ▸ exists_poincareSeries_ne_zero kf kl hF hW hκ, poincareSeries_cst_mul_of_parabolic kf kl hF hW hκ hs hw⟩
end PadicSections.G.FunctionFieldLanglands.Cv
