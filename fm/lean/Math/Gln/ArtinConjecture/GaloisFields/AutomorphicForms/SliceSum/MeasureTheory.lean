import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem aestronglyMeasurable_tsum_of_ae_summable {α ι : Type} [MeasurableSpace α] {μ : Measure α} [Countable ι] {f : ι → α → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hs : ∀ᵐ x ∂μ, Summable fun i => f i x) :
    AEStronglyMeasurable (fun x => ∑' i, f i x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι)) (f := fun s x => ∑ i ∈ s, f i x)
    (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hf i) ?_
  filter_upwards [hs] with x hx using hx.hasSum

theorem hasSum_core {α T A : Type} [MeasurableSpace α] {μ : Measure α} [Countable T] [Countable A]
    (F : T → A → α → ℂ) (Hf : α → A → ℂ) (c : α → ℂ)
    (hF : ∀ t a, AEStronglyMeasurable (F t a) μ)
    (hfin : ∫⁻ p, ∑' q : T × A, ‖F q.1 q.2 p‖ₑ ∂μ ≠ ⊤)
    (hc : AEStronglyMeasurable c μ) (hc1 : ∀ p, ‖c p‖ ≤ 1)
    (hH : ∀ p a, HasSum (fun t => F t a p) (Hf p a)) :
    (∀ t, Integrable (fun p => (∑' a, F t a p) * c p) μ) ∧ Integrable (fun p => (∑' a, Hf p a) * c p) μ ∧
    HasSum (fun t => ∫ p, (∑' a, F t a p) * c p ∂μ) (∫ p, (∑' a, Hf p a) * c p ∂μ) := by
  have hEm : AEMeasurable (fun p => ∑' q : T × A, ‖F q.1 q.2 p‖ₑ) μ :=
    AEMeasurable.tsum fun q => (hF q.1 q.2).enorm
  have hEf : ∀ᵐ p ∂μ, ∑' q : T × A, ‖F q.1 q.2 p‖ₑ < ⊤ := ae_lt_top' hEm hfin
  have hG : Integrable (fun p => (∑' q : T × A, ‖F q.1 q.2 p‖ₑ).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hEm hfin
  have hGeq : ∀ p, (∑' q : T × A, ‖F q.1 q.2 p‖ₑ).toReal = ∑' q : T × A, ‖F q.1 q.2 p‖ := fun p => by
    rw [ENNReal.tsum_toReal_eq fun _ => enorm_ne_top]
    simp only [toReal_enorm]
  have hS : ∀ᵐ p ∂μ, Summable fun q : T × A => ‖F q.1 q.2 p‖ := by
    filter_upwards [hEf] with p hp
    have h1 : ∑' q : T × A, ((‖F q.1 q.2 p‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
      simpa only [enorm_eq_nnnorm] using hp.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)
  set bound : T → α → ℝ := fun t p => ∑' a, ‖F t a p‖ with hbound
  have hbsum : ∀ p, Summable (fun q : T × A => ‖F q.1 q.2 p‖) → ∑' t, bound t p = ∑' q : T × A, ‖F q.1 q.2 p‖ :=
    fun p hp => (hp.tsum_prod' fun t => hp.prod_factor t).symm
  have hbI : Integrable (fun p => ∑' t, bound t p) μ := by
    refine hG.congr ?_
    filter_upwards [hS] with p hp
    rw [hGeq, hbsum p hp]
  have hFn : ∀ t, AEStronglyMeasurable (fun p => (∑' a, F t a p) * c p) μ := fun t =>
    (aestronglyMeasurable_tsum_of_ae_summable (hF t) (by filter_upwards [hS] with p hp using (hp.prod_factor t).of_norm)).mul hc
  have hle : ∀ t, ∀ᵐ p ∂μ, ‖(∑' a, F t a p) * c p‖ ≤ bound t p := fun t => by
    filter_upwards [hS] with p hp
    rw [norm_mul]
    calc ‖∑' a, F t a p‖ * ‖c p‖ ≤ ‖∑' a, F t a p‖ * 1 := by gcongr; exact hc1 p
      _ = ‖∑' a, F t a p‖ := mul_one _
      _ ≤ bound t p := norm_tsum_le_tsum_norm (hp.prod_factor t)
  have hbs : ∀ᵐ p ∂μ, Summable fun t => bound t p := by
    filter_upwards [hS] with p hp using hp.prod
  have hlim : ∀ᵐ p ∂μ, HasSum (fun t => (∑' a, F t a p) * c p) ((∑' a, Hf p a) * c p) := by
    filter_upwards [hS] with p hp
    have hs : Summable fun q : T × A => F q.1 q.2 p := hp.of_norm
    have h1 : HasSum (fun t => ∑' a, F t a p) (∑' q : T × A, F q.1 q.2 p) :=
      hs.hasSum.prod_fiberwise fun t => (hs.prod_factor t).hasSum
    have hs' : Summable fun q : A × T => F q.2 q.1 p :=
      (Equiv.prodComm A T).summable_iff.2 hs
    have h2 : ∑' q : T × A, F q.1 q.2 p = ∑' a, Hf p a := by
      rw [← (Equiv.prodComm A T).tsum_eq]
      show ∑' q : A × T, F q.2 q.1 p = _
      rw [hs'.tsum_prod' fun a => hs'.prod_factor a]
      exact tsum_congr fun a => (hH p a).tsum_eq
    rw [← h2]
    exact h1.mul_right (c p)
  have hmain := hasSum_integral_of_dominated_convergence bound hFn hle hbs hbI hlim
  have hbt : ∀ t, ∀ᵐ p ∂μ, bound t p ≤ ∑' t', bound t' p := fun t => by
    filter_upwards [hbs] with p hp
    exact hp.le_tsum t fun t' _ => tsum_nonneg fun a => norm_nonneg _
  refine ⟨fun t => hbI.mono' (hFn t) ?_, ?_, hmain⟩
  · filter_upwards [hle t, hbt t] with p h1 h2 using h1.trans h2
  · have hall : ∀ᵐ p ∂μ, ∀ t, ‖(∑' a, F t a p) * c p‖ ≤ bound t p := ae_all_iff.2 hle
    have hsF : ∀ᵐ p ∂μ, Summable fun t => (∑' a, F t a p) * c p := by
      filter_upwards [hbs, hall] with p hp hl using Summable.of_norm_bounded hp hl
    refine hbI.mono' ((aestronglyMeasurable_tsum_of_ae_summable hFn hsF).congr ?_) ?_
    · filter_upwards [hlim] with p hp using hp.tsum_eq
    · filter_upwards [hlim, hall, hbs] with p hp hl hb
      rw [← hp.tsum_eq]
      exact tsum_of_norm_bounded hb.hasSum hl

section fixd
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem countable_generalLinearGroup_numberField (k : Type) [Field k] [NumberField k] (r : ℕ) : Countable (GL (Fin r) k) := by
  have : Countable (Fin r → Fin r → k) := inferInstance
  exact Function.Injective.countable (f := fun (u : GL (Fin r) k) (i j : Fin r) => u.val i j)
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

instance cntGQ (k : Type) [Field k] [NumberField k] (r : ℕ) : Countable (RationalGeneralLinear k r) := by
  have := countable_generalLinearGroup_numberField k r
  exact Function.Surjective.countable (f := fun y : GL (Fin r) k => (⟨Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) y, y, rfl⟩ : RationalGeneralLinear k r))
    fun x => by obtain ⟨x, y, hy⟩ := x; exact ⟨y, Subtype.ext hy⟩

theorem cont_chi (Z : Fix k r) : Continuous fun u : RamanujanSelberg.G k r => Z.χ u := by
  unfold Fix.χ
  have h : Continuous fun u : RamanujanSelberg.G k r => ∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else (0 : RamanujanSelberg.Ad k) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact Units.continuous_val.matrix_elem i j
    · exact continuous_const
  exact continuous_subtype_val.comp (Z.cont.comp h)

theorem norm_chi (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖Z.χ u‖ = 1 := by
  unfold Fix.χ; exact Circle.norm_coe _

theorem meas_chi (Z : Fix k r) : Measurable fun u : AdelicUpperUnipotent k r => Z.χ u.1 := by
  have : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩
  exact ((cont_chi Z).comp continuous_subtype_val).measurable

theorem whittakerCoeff_series_eq_integral_integral (Z : Fix k r) (w : RamanujanSelberg.G k r → ℂ) : Z.WhittakerCoefficientAt (Z.P w) 1 = ∫ u in Z.DU, ∫ u' in Z.DU,
    (∑' a : RationalGeneralLinear k r, w (u'.1⁻¹ * a.1 * u.1)) * (Z.χ u'.1 * (Z.χ u.1)⁻¹) ∂Z.μU ∂Z.μU := by
  unfold Fix.WhittakerCoefficientAt Fix.P
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [mul_one]
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  simp only
  ring

theorem q_gt (w : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
end fixd

section gl
open ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

instance cntV : Countable (places k).V := by
  unfold places; exact Subtype.countable

end gl

section gl2
open ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem assemble {N : ℕ} (g : GlobalChoices k) (r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (hmeas : ∀ (t : ValuationSlice k) (a : RationalGeneralLinear k r), AEStronglyMeasurable
      (fun p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r => slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1))
      (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)))
    (hfin : ∫⁻ p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r, ∑' q : ValuationSlice k × RationalGeneralLinear k r, ‖slice g N r Φ M q.1 (p.2.1⁻¹ * q.2.1 * p.1.1)‖ₑ
      ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) ≠ ⊤)
    (hP : ∀ (a : RationalGeneralLinear k r) (u u' : AdelicUpperUnipotent k r), ab (u'.1⁻¹ * a.1 * u.1) = 1)
    (hC : ∀ x : RamanujanSelberg.G k r, ∃ t : ValuationSlice k, ∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v)) :
    HasSum (fun t => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g N r Φ M t)) 1) (GeometricRankTerm g N r Φ) := by
  have hfm : IsFiniteMeasure ((g.Z r).μU.restrict (g.Z r).DU) :=
    ⟨by rw [Measure.restrict_apply_univ, (g.Z r).one]; exact ENNReal.one_lt_top⟩
  have hsf : SFinite ((g.Z r).μU.restrict (g.Z r).DU) :=
    @MeasureTheory.instSFiniteOfSigmaFinite _ _ _ (@MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _ _ hfm)
  have hslice : ∀ x : RamanujanSelberg.G k r, ab x = 1 → HasSum (fun t => slice g N r Φ M t x) (g.H N r Φ ab x) := by
    intro x hx
    obtain ⟨t0, ht0⟩ := hC x
    have hz : ∀ t, t ≠ t0 → slice g N r Φ M t x = 0 := by
      intro t ht
      unfold slice
      rw [if_neg]
      intro h
      apply ht
      ext v
      have e := (h v).symm.trans (ht0 v)
      exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans (q_gt v.1)) (q_gt v.1).ne' e)
    convert hasSum_single t0 hz using 1
    unfold slice
    rw [if_pos ht0, hx]
    simp
  have hcm : Measurable fun p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r => (g.Z r).χ p.2.1 * ((g.Z r).χ p.1.1)⁻¹ :=
    ((meas_chi (g.Z r)).comp measurable_snd).mul ((meas_chi (g.Z r)).comp measurable_fst).inv
  have hc1 : ∀ p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r, ‖(g.Z r).χ p.2.1 * ((g.Z r).χ p.1.1)⁻¹‖ ≤ 1 := fun p => by
    rw [norm_mul, norm_inv, norm_chi, norm_chi]; norm_num
  have hH : ∀ (p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (a : RationalGeneralLinear k r), HasSum (fun t => slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1))
      (g.H N r Φ ab (p.2.1⁻¹ * a.1 * p.1.1)) := fun p a => hslice _ (hP a p.1 p.2)
  have key := @hasSum_core (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) (ValuationSlice k) (RationalGeneralLinear k r) _
    (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) _ _
    (fun t a p => slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1)) (fun p a => g.H N r Φ ab (p.2.1⁻¹ * a.1 * p.1.1))
    (fun p => (g.Z r).χ p.2.1 * ((g.Z r).χ p.1.1)⁻¹) hmeas hfin hcm.aestronglyMeasurable hc1 hH
  obtain ⟨hI, hI2, hsum⟩ := key
  have e1 : (fun t => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g N r Φ M t)) 1) = fun t => ∫ p,
      (∑' a : RationalGeneralLinear k r, slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1)) * ((g.Z r).χ p.2.1 * ((g.Z r).χ p.1.1)⁻¹)
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := funext fun t => by
    rw [whittakerCoeff_series_eq_integral_integral, integral_prod _ (hI t)]
  have e2 : GeometricRankTerm g N r Φ = ∫ p,
      (∑' a : RationalGeneralLinear k r, g.H N r Φ ab (p.2.1⁻¹ * a.1 * p.1.1)) * ((g.Z r).χ p.2.1 * ((g.Z r).χ p.1.1)⁻¹)
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := by
    unfold GeometricRankTerm
    rw [whittakerCoeff_series_eq_integral_integral, integral_prod _ hI2]
  rw [e1, e2]
  exact hsum
end gl2
end ArtinGaloisProofs.SliceSumConvergence
