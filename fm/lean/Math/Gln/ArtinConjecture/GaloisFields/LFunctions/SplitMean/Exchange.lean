import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.UniformBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitMeanExchange

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ} {ι : Type} [Fintype ι]

def shiftedZetaExponent (n r : ℕ) (s : ℂ) : ℂ := s + ((n : ℂ) - (r : ℂ) - 1) / 2

theorem re_shiftedExponent (n r : ℕ) (s : ℂ) : (shiftedZetaExponent n r s).re = s.re + ((n : ℝ) - r - 1) / 2 := by simp [shiftedZetaExponent]

def cf (c : ι → ℂ) (t : ι → RamanujanSelberg.KO x.v r) (W : x.G r → ℂ) (z : ℂ) (p : (Fin r → ℤ) × ι) : ℂ :=
  dl x p.1 * c p.2 * W (el D p.1 (t p.2)) * (dd D p.1 : ℂ) ^ z

def pt (t : ι → RamanujanSelberg.KO x.v r) (V : x.G n → ℂ) (p : (Fin r → ℤ) × ι) : ℂ :=
  LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D p.1 (t p.2)).val)

theorem tsum_split {F : (Fin r → ℤ) × ι → ℂ} (hF : Summable F) : ∑' p, F p = ∑' μ, ∑ i, F (μ, i) := by
  rw [hF.tsum_prod]
  exact tsum_congr fun μ => tsum_fintype _

theorem term_bd (h : r < n) {Ω : Type} {V : Ω → x.G n → ℂ} {W : x.G r → ℂ} (hV : GaugeW D V)
    (hW : GaugeW D fun _ : Unit => W) (c : ι → ℂ) (t : ι → RamanujanSelberg.KO x.v r) :
    ∃ (C₀ : ℝ) (b : ℝ → (Fin r → ℤ) × ι → ℝ), (∀ σ, σ < C₀ → Summable (b σ)) ∧
      (∀ o z p, ‖cf D c t W z p * pt D t (V o) p‖ ≤ b z.re p) ∧
      ∀ (_ : Ω) (σ σ₁ σ₂ : ℝ), σ₁ ≤ σ → σ ≤ σ₂ → ∀ p, b σ p ≤ b σ₁ p + b σ₂ p := by
  obtain ⟨M, C, B, hB, hb⟩ := gauge_bd D h hV hW
  obtain ⟨C₀, hC⟩ := summable_bd (r := r) D hB
  refine ⟨C₀, fun σ p => |C| * bd D M B σ p.1 * ‖c p.2‖, fun σ hσ => ?_, fun o z p => ?_,
    fun _ σ σ₁ σ₂ h1 h2 p => ?_⟩
  · have h1 : Summable fun μ : Fin r → ℤ => ‖|C| * bd D M B σ μ‖ := ((hC M σ hσ).mul_left |C|).norm
    have h2 : Summable fun i : ι => ‖‖c i‖‖ := Summable.of_finite
    exact summable_mul_of_summable_norm h1 h2
  · have e : cf D c t W z p * pt D t (V o) p = dl x p.1 * (LocalCorrespondence.ev (V o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D p.1 (t p.2)).val) *
        W (el D p.1 (t p.2))) * (dd D p.1 : ℂ) ^ z * c p.2 := by unfold cf pt; ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ((hb o p.1 (t p.2) z).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (bd_nonneg D (by linarith) _)
  · simp only
    rw [← add_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bd_between D (by linarith) h1 h2 _) (abs_nonneg C)) (norm_nonneg _)

variable {U : Set (RamanujanSelberg.KO x.v r)} {c : ι → ℂ} {t : ι → RamanujanSelberg.KO x.v r}

theorem norm_el' (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) : ‖(el D μ k).val.det‖ = dd D μ := norm_det_iwasawaElement D μ k

theorem absDetCpow_el (μ : Fin r → ℤ) (k : RamanujanSelberg.KO x.v r) (z : ℂ) : absDetCpow (el D μ k) z = (dd D μ : ℂ) ^ z := by
  simp only [absDetCpow, norm_det_iwasawaElement, dd]

theorem psi_eq (hq : ∀ G : RamanujanSelberg.KO x.v r → ℂ, Inv U G → ∫ k, G k ∂D.dk r = ∑ i, c i * G (t i))
    (V : x.G n → ℂ) (W : x.G r → ℂ) (hV : ∀ μ, Inv U fun k => LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val))
    (hW : ∀ μ, Inv U fun k => W (el D μ k)) (s : ℂ)
    (hs : Summable fun p => cf D c t W (shiftedZetaExponent n r s) p * pt D t V p) :
    DualZetaIntegral D n r V W s = ∑' p, cf D c t W (shiftedZetaExponent n r s) p * pt D t V p := by
  rw [tsum_split hs, DualZetaIntegral, unipotentQuotientIntegral_eq_tsum_quadrature D hq]
  · refine tsum_congr fun μ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [absDetCpow_el, cf, pt, shiftedZetaExponent]
    ring
  · intro μ k u hu
    simp only [absDetCpow_el]
    rw [show LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ (k * u)).val) = _ from hV μ k u hu,
      show W (el D μ (k * u)) = _ from hW μ k u hu]

theorem doubleZetaIntegral_eq_sum_integral (hq : ∀ G : RamanujanSelberg.KO x.v r → ℂ, Inv U G → ∫ k, G k ∂D.dk r = ∑ i, c i * G (t i))
    {Ω : Type} [MeasurableSpace Ω] (μ₀ : Measure Ω) (f : Ω → ℂ) (V₁ V₂ : Ω → x.G n → ℂ) (W₁ W₂ : x.G r → ℂ)
    (h1 : ∀ o μ, Inv U fun k => LocalCorrespondence.ev (V₁ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val))
    (h2 : ∀ o μ, Inv U fun k => LocalCorrespondence.ev (V₂ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val))
    (hW₁ : ∀ μ, Inv U fun k => W₁ (el D μ k)) (hW₂ : ∀ μ, Inv U fun k => W₂ (el D μ k)) (hn : r ≤ n) (s : ℂ)
    (hs : Summable fun pq : ((Fin r → ℤ) × ι) × ((Fin r → ℤ) × ι) => ∫ o, f o *
      (cf D c t W₁ (shiftedZetaExponent n r s) pq.1 * pt D t (V₁ o) pq.1 * (cf D c t W₂ (shiftedZetaExponent n r s) pq.2 * pt D t (V₂ o) pq.2)) ∂μ₀) :
    SplitDualZetaIntegral D n r (fun g₁ g₂ => ∫ o, f o * V₁ o g₁ * V₂ o g₂ ∂μ₀) W₁ W₂ s =
      ∑' pq : ((Fin r → ℤ) × ι) × ((Fin r → ℤ) × ι), ∫ o, f o *
        (cf D c t W₁ (shiftedZetaExponent n r s) pq.1 * pt D t (V₁ o) pq.1 * (cf D c t W₂ (shiftedZetaExponent n r s) pq.2 * pt D t (V₂ o) pq.2)) ∂μ₀ := by
  let M : x.G r → x.G r → ℂ := fun a b => ∫ o, f o * LocalCorrespondence.ev (V₁ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) *
    LocalCorrespondence.ev (V₂ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n b.val) ∂μ₀
  have eM : ∀ a b : x.G r, LocalCorrespondence.ev (fun g₁ => LocalCorrespondence.ev (fun g₂ => ∫ o, f o * V₁ o g₁ * V₂ o g₂ ∂μ₀)
      (blockShiftPermMatrix n r * upperLeftBlockEmbed n b.val)) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) = M a b := fun a b => by
    have ea : (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) = (weylElementGL hn * ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit hn a).val := rfl
    have eb : (blockShiftPermMatrix n r * upperLeftBlockEmbed n b.val) = (weylElementGL hn * ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit hn b).val := rfl
    simp only [M, ea, eb, ev_unit]
  have i2 : ∀ (a : x.G r) μ, Inv U fun k => M a (el D μ k) := fun a μ k u hu => by
    refine integral_congr_ae (.of_forall fun o => ?_)
    simp only
    rw [show LocalCorrespondence.ev (V₂ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ (k * u)).val) = _ from h2 o μ k u hu]
  have i1 : ∀ (b : x.G r) μ, Inv U fun k => M (el D μ k) b := fun b μ k u hu => by
    refine integral_congr_ae (.of_forall fun o => ?_)
    simp only
    rw [show LocalCorrespondence.ev (V₁ o) (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ (k * u)).val) = _ from h1 o μ k u hu]
  have inner : ∀ a : x.G r, (LocalCorrespondence.iwasawaIntegral₂ D fun a₂ : x.G r => M a a₂ * W₁ a * W₂ a₂ *
      ((‖a.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ shiftedZetaExponent n r s) = ∑' ν, dl x ν * ∑ j, c j * (M a (el D ν (t j)) * W₁ a *
        W₂ (el D ν (t j)) * ((‖a.val.det‖ * dd D ν : ℝ) : ℂ) ^ shiftedZetaExponent n r s) := fun a => by
    rw [unipotentQuotientIntegral_eq_tsum_quadrature D hq]
    · simp only [norm_el']
    · intro ν k u hu
      simp only [norm_el']
      rw [show M a (el D ν (k * u)) = _ from i2 a ν k u hu, show W₂ (el D ν (k * u)) = _ from hW₂ ν k u hu]
  unfold SplitDualZetaIntegral
  simp only [eM]
  change LocalCorrespondence.iwasawaIntegral₂ D (fun a => LocalCorrespondence.iwasawaIntegral₂ D fun a₂ : x.G r => M a a₂ * W₁ a * W₂ a₂ *
      ((‖a.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ shiftedZetaExponent n r s) = _
  simp only [inner]
  rw [unipotentQuotientIntegral_eq_tsum_quadrature D hq, hs.tsum_prod, tsum_split hs.prod]
  · refine tsum_congr fun μ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_split (hs.prod_factor (μ, i)), ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun ν => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun o => f o * (cf D c t W₁ (shiftedZetaExponent n r s) (μ, i) * pt D t (V₁ o) (μ, i) *
        (cf D c t W₂ (shiftedZetaExponent n r s) (ν, j) * pt D t (V₂ o) (ν, j)))) = fun o =>
        cf D c t W₁ (shiftedZetaExponent n r s) (μ, i) * cf D c t W₂ (shiftedZetaExponent n r s) (ν, j) *
          (f o * pt D t (V₁ o) (μ, i) * pt D t (V₂ o) (ν, j)) := funext fun o => by ring
    rw [e, integral_const_mul]
    simp only [M, cf, pt, norm_el']
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (exponentWeight_pos D μ).le (exponentWeight_pos D ν).le]
    ring
  · intro μ k u hu
    simp only [norm_el']
    refine tsum_congr fun ν => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [show M (el D μ (k * u)) (el D ν (t j)) = _ from i1 _ μ k u hu,
      show W₁ (el D μ (k * u)) = _ from hW₁ μ k u hu]

theorem psi_diff (hq : ∀ G : RamanujanSelberg.KO x.v r → ℂ, Inv U G → ∫ k, G k ∂D.dk r = ∑ i, c i * G (t i))
    (V : x.G n → ℂ) (W : x.G r → ℂ) (hV : ∀ μ, Inv U fun k => LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n (el D μ k).val))
    (hW : ∀ μ, Inv U fun k => W (el D μ k)) (C₀ : ℝ) (b : ℝ → (Fin r → ℤ) × ι → ℝ)
    (hb : ∀ σ, σ < C₀ → Summable (b σ)) (hle : ∀ z p, ‖cf D c t W z p * pt D t V p‖ ≤ b z.re p)
    (hbt : ∀ σ σ₁ σ₂ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ p, b σ p ≤ b σ₁ p + b σ₂ p)
    (s : ℂ) (hs : (shiftedZetaExponent n r s).re < C₀) : DifferentiableAt ℂ (DualZetaIntegral D n r V W) s := by
  obtain ⟨σ₂, h1, h2⟩ := exists_between hs
  let S : Set ℂ := {w | (shiftedZetaExponent n r s).re - 1 < (shiftedZetaExponent n r w).re} ∩ {w | (shiftedZetaExponent n r w).re < σ₂}
  have hc : Continuous fun w => (shiftedZetaExponent n r w).re := by unfold shiftedZetaExponent; fun_prop
  have hS : IsOpen S := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hsS : s ∈ S := ⟨show (shiftedZetaExponent n r s).re - 1 < (shiftedZetaExponent n r s).re by linarith, h1⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' p, cf D c t W (shiftedZetaExponent n r w) p * pt D t V p) S := by
    refine Complex.differentiableOn_tsum_of_summable_norm ((hb ((shiftedZetaExponent n r s).re - 1) (by linarith)).add (hb σ₂ h2))
      (fun p => ?_) hS fun p w hw => (hle _ p).trans (hbt _ _ _ hw.1.le hw.2.le p)
    have h0 : (dd D p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exponentWeight_pos D p.1).ne'
    intro w _
    refine DifferentiableAt.differentiableWithinAt ?_
    have hz : DifferentiableAt ℂ (fun w => shiftedZetaExponent n r w) w := by unfold shiftedZetaExponent; fun_prop
    exact ((hz.const_cpow (Or.inl h0)).const_mul _).mul_const _
  refine ((hd.congr fun w hw => ?_).differentiableAt (hS.mem_nhds hsS))
  exact psi_eq D hq V W hV hW w (Summable.of_norm_bounded (hb _ (hw.2.trans h2)) fun p => hle _ p)

end ArtinGaloisProofs.SplitMeanExchange

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.SplitMeanExchange

theorem splitZetaMeanExchangeClaim_holds : ArtinGalois.EllipticWhittakerLocal.SplitZetaMeanExchangeClaim := by
  intro x D n r' hn Ω _ μ hμ V₁ V₂ f hf hfb hg₁ hg₂ hl₁ hl₂ hm W₁ W₂ hw₁ hv₁ hw₂ hv₂
  obtain ⟨Bf, hBf⟩ := hfb
  have hrn : r' + 1 < n := by omega
  obtain ⟨U₁, hU₁, i1, j1⟩ := exists_nhd D hrn.le hl₁ hv₁
  obtain ⟨U₂, hU₂, i2, j2⟩ := exists_nhd D hrn.le hl₂ hv₂
  obtain ⟨ι, _, c, t, hq⟩ := quad D (inter_mem hU₁ hU₂)
  have i1' : ∀ o ν, Inv (U₁ ∩ U₂) fun k => LocalCorrespondence.ev (V₁ o) (blockShiftPermMatrix n (r' + 1) * upperLeftBlockEmbed n (el D ν k).val) :=
    fun o ν k u hu => i1 o ν k u hu.1
  have i2' : ∀ o ν, Inv (U₁ ∩ U₂) fun k => LocalCorrespondence.ev (V₂ o) (blockShiftPermMatrix n (r' + 1) * upperLeftBlockEmbed n (el D ν k).val) :=
    fun o ν k u hu => i2 o ν k u hu.2
  have j1' : ∀ ν, Inv (U₁ ∩ U₂) fun k => W₁ (el D ν k) := fun ν k u hu => j1 ν k u hu.1
  have j2' : ∀ ν, Inv (U₁ ∩ U₂) fun k => W₂ (el D ν k) := fun ν k u hu => j2 ν k u hu.2
  obtain ⟨C₁, b₁, hb₁, hle₁, hbt₁⟩ := term_bd D hrn hg₁ hw₁ c t
  obtain ⟨C₂, b₂, hb₂, hle₂, hbt₂⟩ := term_bd D hrn hg₂ hw₂ c t
  refine ⟨min C₁ C₂ - ((n : ℝ) - (r' + 1 : ℕ) - 1) / 2, fun s hs => ?_⟩
  have hz₁ : (shiftedZetaExponent n (r' + 1) s).re < C₁ := by rw [re_shiftedExponent]; have := min_le_left C₁ C₂; linarith
  have hz₂ : (shiftedZetaExponent n (r' + 1) s).re < C₂ := by rw [re_shiftedExponent]; have := min_le_right C₁ C₂; linarith
  refine ⟨fun o => ⟨psi_diff D hq _ _ (i1' o) j1' C₁ b₁ hb₁ (hle₁ o) (hbt₁ o) s hz₁,
    psi_diff D hq _ _ (i2' o) j2' C₂ b₂ hb₂ (hle₂ o) (hbt₂ o) s hz₂⟩, ?_⟩
  set z := shiftedZetaExponent n (r' + 1) s
  let F : ((Fin (r' + 1) → ℤ) × ι) × ((Fin (r' + 1) → ℤ) × ι) → Ω → ℂ := fun pq o =>
    f o * (cf D c t W₁ z pq.1 * pt D t (V₁ o) pq.1 * (cf D c t W₂ z pq.2 * pt D t (V₂ o) pq.2))
  have s1 := hb₁ _ hz₁
  have s2 := hb₂ _ hz₂
  have hbd : ∀ pq o, ‖F pq o‖ ≤ |Bf| * (|b₁ z.re pq.1| * |b₂ z.re pq.2|) := fun pq o => by
    simp only [F]
    rw [norm_mul, norm_mul]
    exact mul_le_mul ((hBf o).trans (le_abs_self _))
      (mul_le_mul ((hle₁ o z pq.1).trans (le_abs_self _)) ((hle₂ o z pq.2).trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _)) (by positivity) (abs_nonneg _)
  have hmF : ∀ pq, Measurable (F pq) := fun pq => by
    have e : F pq = fun o => cf D c t W₁ z pq.1 * cf D c t W₂ z pq.2 *
        (f o * (pt D t (V₁ o) pq.1 * pt D t (V₂ o) pq.2)) := funext fun o => by simp only [F]; ring
    rw [e]
    refine (hf.mul ?_).const_mul _
    have e' : ∀ (V : x.G n → ℂ) p, pt D t V p =
        V (weylElementGL hrn.le * ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit hrn.le (el D p.1 (t p.2))) := fun V p => by
      have ea : blockShiftPermMatrix n (r' + 1) * upperLeftBlockEmbed n (el D p.1 (t p.2)).val =
          (weylElementGL hrn.le * ArtinGaloisProofs.WhittakerUnipotentIntegral₂.UpperLeftBlockUnit hrn.le (el D p.1 (t p.2))).val := rfl
      rw [pt, ea, ev_unit]
    simp only [e']
    exact hm _ _
  have hint : ∀ pq, Integrable (F pq) μ := fun pq =>
    Integrable.of_bound (hmF pq).aestronglyMeasurable _ (.of_forall (hbd pq))
  have hsum : Summable fun pq : ((Fin (r' + 1) → ℤ) × ι) × ((Fin (r' + 1) → ℤ) × ι) =>
      |Bf| * (|b₁ z.re pq.1| * |b₂ z.re pq.2|) :=
    (summable_mul_of_summable_norm (f := fun p => |b₁ z.re p|) (g := fun p => |b₂ z.re p|)
      s1.abs.norm s2.abs.norm).mul_left _
  have hI : ∀ pq, ∫ o, ‖F pq o‖ ∂μ ≤ |Bf| * (|b₁ z.re pq.1| * |b₂ z.re pq.2|) := fun pq => by
    refine (integral_mono (hint pq).norm (integrable_const _) (hbd pq)).trans_eq ?_
    simp
  have hIs : Summable fun pq => ∫ o, ‖F pq o‖ ∂μ :=
    Summable.of_nonneg_of_le (fun pq => integral_nonneg fun o => norm_nonneg _) hI hsum
  have hs' : Summable fun pq => ∫ o, F pq o ∂μ :=
    Summable.of_norm_bounded hIs fun pq => norm_integral_le_integral_norm _
  rw [doubleZetaIntegral_eq_sum_integral D hq μ f V₁ V₂ W₁ W₂ i1' i2' j1' j2' hrn.le s hs']
  show ∑' pq, ∫ o, F pq o ∂μ = _
  rw [integral_tsum_of_summable_integral_norm hint hIs]
  refine integral_congr_ae (.of_forall fun o => ?_)
  have n1 : Summable fun p => ‖cf D c t W₁ z p * pt D t (V₁ o) p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle₁ o z) s1
  have n2 : Summable fun p => ‖cf D c t W₂ z p * pt D t (V₂ o) p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle₂ o z) s2
  simp only [F]
  rw [psi_eq D hq _ _ (i1' o) j1' s n1.of_norm, psi_eq D hq _ _ (i2' o) j2' s n2.of_norm,
    tsum_mul_tsum_of_summable_norm n1 n2, tsum_mul_left]

end ArtinGalois.EllipticWhittakerLocal
