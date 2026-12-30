import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.DensityArgument
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TwistedActionTruncations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def jetToTruncation {g R : ℕ} (ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (k : ℕ) :
    (Fin R → (Fin g →₀ ℕ) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe g k → ℂ_[p]) where
  toFun J jK := ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree jK.2.1), J jK.1 I * coeff jK.2.1 (∏ i, ψ i ^ (I i))
  map_add' J J' := by
    funext jK
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c J := by
    funext jK
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

def jetAtPointOfOrderLe {g R : ℕ} (z : Fin g → ℂ_[p]) (k : ℕ) (v : Fin R → MvPowerSeries (Fin g) ℂ_[p]) :
    Fin R → (Fin g →₀ ℕ) → ℂ_[p] :=
  fun r I => if multiIndexTotalDegree I ≤ k then taylorCoeffAt z (v r) I else 0

theorem mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ {g : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) : f ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  show MvPowerSeries.IsRestricted _ _
  have ht := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := g) (rh := fun _ => r) (fun _ => ⟨hr0, hr1⟩)
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂
    (fun _ => hr0) t).le) (fun t => ?_) ht
  calc ‖coeff t f‖ * t.prod (fun i e => (fun _ : Fin g => r) i ^ e)
      ≤ 1 * t.prod (fun i e => (fun _ : Fin g => r) i ^ e) :=
        mul_le_mul_of_nonneg_right (hf t) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le
    _ = _ := one_mul _

theorem jet_level (hp3 : 3 ≤ p) {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
    (Y : leafFunctionData S L) (hι : ∀ a, S.ι a = (rankOneBaseCp p).ι a)
    (hchi : ∀ σ, S.chi σ = inertiaCyclotomicChar p σ) (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p)
    {R : ℕ} {H0 H : Subgroup (padicInertiaSubgroup p)}
    (act : padicInertiaSubgroup p →* (padicRationalSpace p S.g ≃ₗ[ℚ_[p]] padicRationalSpace p S.g))
    (hlat : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p S.g), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hh : S.h = S.g) (hB : ∀ σ a, S.act σ (a ∘ Fin.cast hh) = act σ a ∘ Fin.cast hh)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (T : Matrix (Fin R) (Fin R) S.PS)
    (hGal : hasGaloisHodgeTateJetsCocycle p S.g R act H0 U)
    (hT : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r)
    (hact : ∀ σ f, Y.act σ (padicSeriesToLeafSeries rfl f) = padicSeriesToLeafSeries rfl (latticeActionSubst p act σ f))
    {M : ℕ} (hM : ∀ a ∈ S.lat 0, (p : ℚ_[p]) ^ M • a ∈ S.T)
    (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ} (hn : L.n0 ≤ n)
    {m : ℕ} (hm : Y.rho n ≤ torsionPointRadius p m)
    (hPin : isSenOperatorAtRadius₃ Y (torsionPointRadius p m) H (fun σ => (U σ).map (padicSeriesToLeafSeries rfl)) T)
    (hz : ∀ i, (1 + constantCoeff (taylorCharOfLift Y χ n (X i))) ^ (p ^ (n + M + 1)) = 1)
    (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → (Fin R × multiIndexDegLe S.g k → ℂ_[p])) (wt : κ → ℕ),
      LinearIndependent ℂ_[p] e ∧ (k = 0 → ∀ t, wt t ≤ 1) ∧
      (∀ t, eulerOpOnTruncation 0 (T.map (taylorCharOfLift Y χ n)) k (e t) = (wt t : ℂ_[p]) • e t) ∧
      ∀ v : Fin R → S.PS, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g (torsionPointRadius p m)) →
        ∃ c : κ → ℂ_[p], truncateDegree k (fun j => taylorCharOfLift Y χ n (v j)) = ∑ t, c t • e t := by
  classical
  set r := torsionPointRadius p m with hrdef
  have hrad : r ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ m
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  set φ := taylorCharOfLift Y χ n with hφdef
  have hφ : PowerSeriesMapHypotheses r φ := powerSeriesMapHypotheses_taylorCharOfLift Y χ hχ hn hrad hm
  have hρ0 : 0 < Y.rho n := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)).1
  have hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r, f ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n) := fun f hf =>
    (mem_tateAlgebra_and_gaussNorm_le_of_radius_le hρ0 hm hf).1
  have hembR : ∀ F : padicIntMvPowerSeries p S.g, (padicSeriesToLeafSeries rfl F : S.PS) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun F =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.emb_mem_int S rfl F)
  set z : Fin S.g → ℂ_[p] := fun i => constantCoeff (φ (X i)) with hzdef
  obtain ⟨Hz, hHzo, -, hHz, Nk, Kk, c, mm, w, hw1, heigJ, hspanJ⟩ :=
    hGal.2.2.2.2 (n + M + 1) z hz k
  set πk : (Fin R → S.PS) → (Fin R × multiIndexDegLe S.g k → ℂ_[p]) :=
    fun v => truncateDegree k (fun j => φ (v j)) with hπk
  set Ucal : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS := fun σ => (U σ).map (padicSeriesToLeafSeries rfl) with hUcal
  set A : Matrix (Fin R) (Fin R) S.PS := T.map φ with hA
  have hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → πk (v + v') = πk v + πk v' := by
    intro v v' hv hv'
    have e : (fun j => φ ((v + v') j)) = (fun j => φ (v j)) + (fun j => φ (v' j)) :=
      funext fun j => hφ.add _ (hv j) _ (hv' j)
    simp only [hπk]
    rw [e, map_add]
  have hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      πk (fun i => MvPowerSeries.C a * v i) = a • πk v := by
    intro a v hv
    have e : (fun j => φ (MvPowerSeries.C a * v j)) = a • (fun j => φ (v j)) := by
      funext j
      rw [hφ.mul _ (MvPowerSeries.isRestricted_C _ a) _ (hv j), hφ.map_C, Pi.smul_apply,
        MvPowerSeries.smul_eq_C_mul]
    simp only [hπk]
    rw [e, map_smul]
  have hCK : ∀ K : Fin S.g →₀ ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r,
      ‖coeff K (φ f)‖ ≤ C * polyradiusGaussNorm (fun _ => r) f := fun K => exists_norm_coeff_map_le_mul_gaussNorm hφ K
  choose CK hCK0 hCK using hCK
  set Cb := ∑ K ∈ multiIndicesDegreeLe S.g k, CK K with hCb
  have hbd : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → ∀ j, ‖πk v j‖ ≤ Cb * vectorGaussNorm r v := by
    intro v hv jK
    simp only [hπk]
    rw [truncateDegree_apply]
    have h1 : CK jK.2.1 ≤ Cb :=
      Finset.single_le_sum (f := CK) (fun K _ => hCK0 K) jK.2.2
    have h2 : polyradiusGaussNorm (fun _ : Fin S.g => r) (v jK.1) ≤ vectorGaussNorm r v :=
      by unfold vectorGaussNorm; exact le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin S.g => r) (v i)) (Finite.bddAbove_range _) jK.1
    have h3 : 0 ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) (v jK.1) :=
      AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _
    calc ‖coeff jK.2.1 (φ (v jK.1))‖ ≤ CK jK.2.1 * polyradiusGaussNorm (fun _ => r) (v jK.1) :=
          hCK _ _ (hv _)
      _ ≤ Cb * vectorGaussNorm r v := mul_le_mul h1 h2 h3 ((hCK0 _).trans h1)
  have hσχ : ∀ σ ∈ Hz, ∀ a ∈ S.lat n, χ (S.act σ a) = σ • χ a := by
    intro σ hσ a ha
    obtain ⟨hGam, hmat⟩ := hHz σ hσ
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hsub : S.act σ a - a ∈ S.T := by
      have hb : (((p : ℚ_[p]) ^ M)⁻¹ • (S.act σ a - a)) ∈ S.lat 0 := by
        intro j
        rw [pow_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p]
        have h1 := norm_act_sub_self_apply_le hh act hlat hB σ hmat ha j
        have h2 : ((p : ℝ)⁻¹ ^ M)⁻¹ * ((p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ (n + M + 1)) = (p : ℝ)⁻¹ := by
          have hpne : (p : ℝ) ≠ 0 := hp0.ne'
          rw [inv_pow, inv_inv, inv_pow, show (p : ℝ) ^ (n + M + 1) = (p : ℝ) ^ M * (p : ℝ) ^ n * p by ring]
          field_simp
        have h3 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
        calc ((p : ℝ)⁻¹ ^ M)⁻¹ * ‖(S.act σ a - a) j‖
            ≤ ((p : ℝ)⁻¹ ^ M)⁻¹ * ((p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ (n + M + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (p : ℝ)⁻¹ := h2
          _ ≤ 1 := h3
      have := hM _ hb
      rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hpq), one_smul] at this
    have h1 : χ (S.act σ a) = χ a := by
      have e : S.act σ a = a + (S.act σ a - a) := by abel
      rw [e, AddChar.map_add_eq_mul, hχ _ hsub, mul_one]
    rw [h1]
    symm
    refine smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one (S := S) (K := n + M + 1) (by omega) ?_ σ ?_
    · have h2 := addChar_pow_prime_pow_eq_one_of_mem_lat S χ hχ hM ha
      rw [pow_succ, pow_mul, h2, one_pow]
    · rw [hchi]; exact hGam
  set WL : padicInertiaSubgroup p → (Fin R × multiIndexDegLe S.g k → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe S.g k → ℂ_[p]) :=
    fun σ => twistedActOnTruncation 0 ((Ucal σ).map φ) (S.ι (S.chi σ : ℤ_[p])) k with hWL
  have hUR : ∀ σ i j, Ucal σ i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun σ i j => hembR _
  have hactk : ∀ σ ∈ Hz, ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (∀ i, cocycleTwistedAction₂ Y Ucal σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) ∧
      πk (cocycleTwistedAction₂ Y Ucal σ v) = WL σ fun j => σ • πk v j := by
    intro σ hσ v hv
    have hAv : ∀ l, Y.act σ (v l) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun l =>
      (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 (hv l)).1
    have hact_eq : ∀ i, cocycleTwistedAction₂ Y Ucal σ v i = ∑ l, Ucal σ i l * Y.act σ (v l) := fun i => by
      unfold cocycleTwistedAction₂; rw [Matrix.mulVec, dotProduct]
    have hmemA : ∀ i, cocycleTwistedAction₂ Y Ucal σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun i => by
      rw [hact_eq]
      exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hUR σ i l) (hAv l)
    refine ⟨hmemA, ?_⟩
    have e : (fun j => φ (cocycleTwistedAction₂ Y Ucal σ v j)) =
        fun j => ∑ l, ((Ucal σ).map φ) j l * S.semilinearActPowerSeries σ (φ (v l)) := by
      funext j
      rw [hact_eq, map_sum_of_powerSeriesMapHypotheses hφ _ _ fun l _ => Subring.mul_mem _ (hUR σ j l) (hAv l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hφ.mul _ (hUR σ j l) _ (hAv l), Matrix.map_apply]
      congr 1
      exact taylorCharOfLift_act Y χ hχ hn σ (hσχ σ hσ) (hmem _ (hv l))
    simp only [hπk]
    rw [e, truncateDegree_twistedAct_eq_twistedActOnTruncation]
  have hΘφ : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      (fun j => φ (Y.sF * Y.ds (v j) + (T *ᵥ v) j)) = eulerPlusMatrixEnd 0 A (fun j => φ (v j)) := by
    intro v hv
    funext j
    have hsF : Y.sF * Y.ds (v j) ∈ tateAlgebraEqualRadius ℂ_[p] S.g r :=
      Subring.mul_mem _ (Y.leafCoord_mem r hrad) (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) hrad (hv j))
    have eT : (T *ᵥ v) j = ∑ l, T j l * v l := by rw [Matrix.mulVec, dotProduct]
    have hTv : (T *ᵥ v) j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
      rw [eT]
      exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hT r hrad j l) (hv l)
    have eA : (A *ᵥ fun j => φ (v j)) j = ∑ l, A j l * φ (v l) := by rw [Matrix.mulVec, dotProduct]
    have hsds := taylorCharOfLift_sF_mul_ds Y χ hχ hn (hmem _ (hv j))
    rw [← hφdef] at hsds
    rw [hφ.add _ hsF _ hTv, hsds, eulerPlusMatrixEnd_apply, eA, eT]
    congr 1
    rw [map_sum_of_powerSeriesMapHypotheses hφ _ _ fun l _ => Subring.mul_mem _ (hT r hrad j l) (hv l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hφ.mul _ (hT r hrad j l) _ (hv l)]
    rfl
  have hThk : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      πk (fun i => Y.sF * Y.ds (v i) + (T *ᵥ v) i) = eulerOpOnTruncation 0 A k (πk v) := by
    intro v hv
    simp only [hπk]
    rw [hΘφ v hv, truncateDegree_Th]
  set Mv : Fin Nk → Fin R → S.PS :=
    fun l i => ∑ q, MvPowerSeries.C (c l q) * padicSeriesToLeafSeries rfl (mm l q i) with hMv
  have hMmem : ∀ l i, Mv l i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := fun l i =>
    Subring.sum_mem _ fun q _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hembR _)
  set ψ : Fin S.g → S.PS := fun i => φ (X i) - MvPowerSeries.C (z i) with hψ
  set Λ := jetToTruncation (R := R) ψ k with hΛ
  have hπΛ : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) → πk v = Λ (jetAtPointOfOrderLe z k v) := by
    intro v hv
    funext jK
    simp only [hπk]
    rw [truncateDegree_apply, tateAlg_tay_id hφ (hv jK.1)]
    show _ = ∑ I ∈ multiIndicesDegreeLe S.g (multiIndexTotalDegree jK.2.1),
      jetAtPointOfOrderLe z k v jK.1 I * coeff jK.2.1 (∏ i, ψ i ^ (I i))
    refine Finset.sum_congr rfl fun I hI => ?_
    have hdeg : multiIndexTotalDegree I ≤ k := (mem_multiIndicesDegreeLe_iff.1 hI).trans (mem_multiIndicesDegreeLe_iff.1 jK.2.2)
    simp only [jetAtPointOfOrderLe, if_pos hdeg]
    rfl
  have hjet_emb : ∀ F : Fin R → padicIntMvPowerSeries p S.g,
      jetAtPointOfOrderLe z k (fun i => (padicSeriesToLeafSeries rfl (F i) : S.PS)) = padicSeriesVecJet p k z F := by
    intro F
    funext i I
    simp only [jetAtPointOfOrderLe, padicSeriesVecJet]
    split_ifs
    · exact taylorCoeffAt_emb hι z (F i) I
    · rfl
  have hπemb : ∀ F : Fin R → padicIntMvPowerSeries p S.g,
      πk (fun i => padicSeriesToLeafSeries rfl (F i)) = Λ (padicSeriesVecJet p k z F) := fun F => by
    rw [hπΛ _ (fun i => hembR _), hjet_emb]
  have hMexp : ∀ l, πk (Mv l) = ∑ q, c l q • πk (fun i => padicSeriesToLeafSeries rfl (mm l q i)) := fun l =>
    map_sum_C_mul_eq_sum_smul πk hadd hsmul Finset.univ (c l) (fun q i => padicSeriesToLeafSeries rfl (mm l q i))
      (fun q i => hembR _)
  have hπM : ∀ l, πk (Mv l) = Λ (∑ q, c l q • padicSeriesVecJet p k z (mm l q)) := by
    intro l
    rw [hMexp, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, hπemb]
  have hMeig : ∀ σ ∈ Hz, ∀ l, WL σ (fun j => σ • πk (Mv l) j) =
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • πk (Mv l) := by
    intro σ hσ l
    have hq : ∀ q, WL σ (fun j => σ • πk (fun i => padicSeriesToLeafSeries rfl (mm l q i)) j) =
        Λ (padicSeriesVecJet p k z ((U σ).mulVec fun i => latticeActionSubst p act σ (mm l q i))) := by
      intro q
      rw [← (hactk σ hσ _ (fun i => hembR _)).2]
      have e : cocycleTwistedAction₂ Y Ucal σ (fun i => padicSeriesToLeafSeries rfl (mm l q i)) =
          fun i => padicSeriesToLeafSeries rfl (((U σ).mulVec fun i => latticeActionSubst p act σ (mm l q i)) i) := by
        funext i
        unfold cocycleTwistedAction₂
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
          ← AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.leafEmbeddingHom_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.leafEmbeddingHom_apply, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.leafEmbeddingHom_apply, hact]
        rfl
      rw [e, hπemb]
    rw [hMexp, inertia_smul_sum_smul_apply]
    have hsum : WL σ (∑ q, (σ • c l q) • fun j => σ • πk (fun i => padicSeriesToLeafSeries rfl (mm l q i)) j) =
        Λ (∑ q, (σ • c l q) • padicSeriesVecJet p k z ((U σ).mulVec fun i => latticeActionSubst p act σ (mm l q i))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul, hq]
    rw [hsum, heigJ σ hσ l, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, hπemb]
  have hspank : ∀ v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
      πk v ∈ Submodule.span ℂ_[p] (Set.range fun l => πk (Mv l)) := by
    intro v hv
    have hsupp : ∀ i I, k < multiIndexTotalDegree I → jetAtPointOfOrderLe z k v i I = 0 := fun i I hI => by
      simp [jetAtPointOfOrderLe, not_le.2 hI]
    have h1 := hspanJ (jetAtPointOfOrderLe z k v) hsupp
    have h2 := Submodule.mem_map_of_mem (f := Λ) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    rw [hπΛ v hv]
    have e : (⇑Λ ∘ fun l => ∑ q, c l q • padicSeriesVecJet p k z (mm l q)) = fun l => πk (Mv l) := by
      funext l
      exact (hπM l).symm
    rwa [e] at h2
  obtain ⟨κ, hκ, a, hli, hThe, hspe⟩ := jet_gen₂ Y hι hD0 πk WL (eulerOpOnTruncation 0 A k) Mv w hHzo
    hadd hsmul hbd hactk hThk hMmem hMeig hspank hPin
  exact ⟨κ, hκ, fun t => πk (Mv (a t)), fun t => w (a t), hli, fun hk0 t => hw1 hk0 (a t),
    hThe, hspe⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
