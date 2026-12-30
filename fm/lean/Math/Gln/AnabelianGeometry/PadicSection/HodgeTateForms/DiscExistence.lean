import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.LocalModel
import Gln.AnabelianGeometry.PadicSection.Covers.SpecialFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve Covers ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.CurveTowers.G (IsSpecialFibrePoint₂ ModelLocalRing IsParameterAt PlaceLiesInResidueDisc)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z W : ValuationSubring X.Ω} {f t : X.Ω}

namespace SmoothModel
variable [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)

theorem valuation_eq_one_iff : v.valuation f = 1 ↔ Φ.abs f = 1 := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← Φ.mem_iff, ← Φ.mem_nonunits_iff, v.valuation_le_one_iff,
    ValuationSubring.mem_nonunits_iff]

include Φ

theorem isAlgebraic_constant (c : PadicAlgCl p) : IsAlgebraic X.k (algebraMap _ X.Ω c) :=
  (Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩

theorem mem_openDisc_iff : f ∈ openDisc v ↔ ∃ c : PadicAlgCl p, ‖c‖ < 1 ∧ algebraMap _ X.Ω c = f := by
  simp only [openDisc, Set.mem_ofPred_eq, Φ.isAlgebraic_iff, Φ.mem_nonunits_iff, ← Φ.abs_algebraMap]
  aesop

theorem isPlace_iff : IsPlace X.k z ↔ ProPGrothendieck.IsPlaceTrivialOnConstants (PadicAlgCl p) z := by
  refine ⟨fun h => ProPGrothendieck.SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed h.ne fun c =>
    (constant_mem_germs h ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_constant Φ c)⟩).2,
    fun h => ⟨h.1, fun a => ?_⟩⟩
  obtain ⟨c, e⟩ := (Φ.isAlgebraic_iff _).1 (isAlgebraic_algebraMap a)
  exact e ▸ ProPGrothendieck.SurfaceActionLimitTower.A.place_algebraMap_mem h c

theorem exists_apply_constant (σ : X.Galois) (c : PadicAlgCl p) : ∃ d : PadicAlgCl p,
    algebraMap _ X.Ω d = σ (algebraMap _ X.Ω c) ∧ (‖c‖ ≤ 1 → ‖d‖ ≤ 1) ∧ (‖c‖ = 1 → ‖d‖ = 1) := by
  obtain ⟨d, e⟩ := (Φ.isAlgebraic_iff _).1 ((isAlgebraic_apply_iff σ).2 (isAlgebraic_constant Φ c))
  refine ⟨d, e, ?_⟩
  simp only [← Φ.abs_algebraMap, ← Φ.mem_iff, ← valuation_eq_one_iff, ← v.valuation_le_one_iff, e,
    Φ.isTypeTwo.isPadic.valuation_apply σ (isAlgebraic_constant Φ c), imp_self, and_self]

omit Φ in
theorem isParameter {Φ : Frame X v} (hY : X.IsEtale Y) (hz : ProPGrothendieck.IsPlaceTrivialOnConstants (PadicAlgCl p) z)
    (h : IsParameterAt (Φ.field Y) z t) : IsParameter z t := by
  replace hz := (isPlace_iff Φ).2 hz
  have ht : t ∈ X.universalCover := sup_le hY.le X.geometric_le_universalCover h.1
  obtain ⟨π, hπ, hπ₁⟩ := exists_uniformizer hz
  have le := h.2.2 π ((bot_le : ⊥ ≤ Y ⊔ X.geometric) hπ) ((hπ₁.mem_nonunits_iff hz).2 one_pos)
  obtain ⟨m, hm⟩ := exists_hasOrder hz ht (by rintro rfl; simp [hπ₁.ne_zero hz] at le)
  obtain rfl : m = 1 := le_antisymm ((hπ₁.le_iff hm hz).1 le) ((hm.mem_nonunits_iff hz).1 h.2.1)
  exact ⟨hz, ht, hm⟩

theorem isIntegral_apply (σ : X.Galois) {y : X.Ω} {S : Subring X.Ω} (hy : σ y ∈ S)
    (hS : ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → algebraMap _ X.Ω c ∈ S)
    (hf : f ∈ ProPGrothendieck.CurveTowers.G.ModelChart (Φ.field Y) y) : IsIntegral S (σ f) := by
  have le : Subring.closure (insert y (algebraMap (PadicAlgCl p) X.Ω '' {c | ‖c‖ ≤ 1})) ≤
      S.comap (σ : X.Ω →+* X.Ω) := Subring.closure_le.2 (by
    rintro a (rfl | ⟨c, hc, rfl⟩)
    · exact hy
    obtain ⟨d, e, hd, -⟩ := exists_apply_constant Φ σ c
    exact show σ _ ∈ S from e ▸ hS d (hd hc))
  exact hf.2.map_of_comp_eq ((σ : X.Ω →+* X.Ω).restrict _ S fun _ h => le h) (σ : X.Ω →+* X.Ω) rfl

variable {Φ} (hY : Φ.IsSmooth Y)
include hY

theorem exists_denominator (hG : GenericFibreStep) (hf : f ∈ Φ.field Y) (hv : f ∈ v) :
    ∃ (Q : Polynomial (PadicAlgCl p)) (j : ℕ), Q.coeff j = 1 ∧ (∀ i, ‖Q.coeff i‖ ≤ 1) ∧
      Q.aeval Φ.x * f ∈ ProPGrothendieck.CurveTowers.G.ModelChart (Φ.field Y) Φ.x := by
  obtain ⟨_, g, -, -, hg, -⟩ := hG p X v Φ Y hY.isEtale
  have := (CurvesPositiveChar.u0_C Φ.isNonarchimedean Φ.abs_algebraMap hg hY.good).alg
  obtain ⟨⟨b, hb⟩, hb₀, hbf⟩ := (Φ.isAlgebraic_integralPolynomials f).exists_integral_multiple
  have hbY : b ∈ Φ.field Y := Φ.integralPolynomials_le (S := (Φ.field Y).toSubring) hY.good.1.1.1
    (fun c _ => (Φ.field Y).algebraMap_mem c) hb
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial (PadicAlgCl p), Q.aeval Φ.x = b :=
    Φ.integralPolynomials_le (S := (Polynomial.aeval (R := PadicAlgCl p) Φ.x).toRingHom.range)
      ⟨.X, Polynomial.aeval_X _⟩ (fun c _ => ⟨.C c, Polynomial.aeval_C _ _⟩) hb
  obtain ⟨j, hj, hmax⟩ := Q.support.exists_max_image (‖Q.coeff ·‖)
    (Polynomial.support_nonempty.2 (by rintro rfl; exact hb₀ (Subtype.ext (map_zero _))))
  rw [Polynomial.mem_support_iff] at hj
  have le (i : ℕ) : ‖((Q.coeff j)⁻¹ • Q).coeff i‖ ≤ 1 := by
    obtain h | h := eq_or_ne (Q.coeff i) 0
    · simp [h]
    rw [Polynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax i (Polynomial.mem_support_iff.2 h)) (norm_nonneg _)
  refine ⟨_, j, by simp [hj], le, ?_⟩
  rw [map_smul, smul_mul_assoc]
  refine hY.good.2.1 _ (.inl rfl) _ ⟨mul_mem hbY hf, hbf⟩ _ ((Φ.mem_iff _).1 ?_)
  rw [← smul_mul_assoc, ← map_smul, Polynomial.aeval_eq_sum_range]
  refine mul_mem (sum_mem fun i _ => ?_) hv
  rw [Algebra.smul_def]
  exact mul_mem ((Φ.mem_iff _).2 ((Φ.abs_algebraMap _).trans_le (le i)))
    (pow_mem ((Φ.mem_iff _).2 hY.good.1.1.2.1) i)

variable (hW : IsSpecialFibrePoint₂ p Φ.abs W)
include hW

section Conjugation
variable (hG : GenericFibreStep) {A : Subring X.Ω} (H : IsLocalModel Y v A t)
  (hA : ∀ {f}, f ∈ A ↔ f ∈ ModelLocalRing (Φ.field Y) Φ.x W) (htW : W.valuation t < 1) (ht : Φ.abs t = 1)
  {σ : X.Galois} (hσ : σ ∈ Y.fixingSubgroup) (hσv : σ • v ∈ X.fibre (Y ⊔ X.geometric) v)
include hG H hA htW ht hσ hσv

theorem apply_mem_or_inv_mem : σ Φ.x ∈ A ∨ (σ Φ.x)⁻¹ ∈ A := by
  have const (c : PadicAlgCl p) (hc : ‖c‖ ≤ 1) : algebraMap _ X.Ω c ∈ A := hA.2 (ProPGrothendieck.CurveTowers.G.a0_c hc)
  have le : A ≤ W.toSubring := fun _ h => ProPGrothendieck.CurveTowers.G.a0_W hW (hA.1 h)
  let π := (IsLocalRing.residue W).comp (Subring.inclusion le)
  have hπ (a : A) : π a = 0 ↔ W.valuation a < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := W) _).trans (W.valuation_lt_one_iff _)
  have hinv := inv_mem (H.mem_cover t H.coord_mem)
  obtain ⟨Q, j, hj, hQ, h⟩ := exists_denominator (f := σ⁻¹ t⁻¹) hY hG
    (apply_mem_sup (inv_mem hσ) hinv) (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1
      ((hσv _ hinv).2 ((Φ.mem_iff _).2 (by simp [ht]))))
  refine H.mem_or_inv_mem π (fun a ha => hA.2 (ProPGrothendieck.CurveTowers.G.a0_inv (hA.1 a.2)
    (CurvesPositiveChar.valuation_eq_one_iff_mem_and_not_lt_one.2 ⟨le a.2, mt (hπ a).2 ha⟩))) (apply_mem_sup hσ hY.good.1.1.1) ((hπ _).2 htW)
    (by rintro rfl; simp at ht) (Q := (Q.map (algebraMap _ X.Ω)).map (σ : X.Ω →+* X.Ω)) (j := j)
    (fun i => ?_) (by simp [hj]) fun S hS hx => ?_
  · obtain ⟨d, e, hd, -⟩ := exists_apply_constant Φ σ (Q.coeff i)
    simpa [e] using const d (hd (hQ i))
  convert isIntegral_apply Φ σ hx (fun c hc => hS (const c hc)) h using 1
  rw [map_mul, ← AlgEquiv.mul_apply, mul_inv_cancel, div_eq_mul_inv, ← Polynomial.eval_map_algebraMap]
  exact congrArg (· * t⁻¹) (Polynomial.eval_map_apply (σ : X.Ω →+* X.Ω) Φ.x)

theorem apply_mem_localRing (hz : PlaceLiesInResidueDisc (Φ.field Y) Φ.x W z) (hσz : σ • z = z) (hf : f ∈ A) : σ f ∈ A := by
  obtain ⟨y, hyW, hy, b, hb, hb₁, hfb⟩ := hA.1 hf
  have loc {b : X.Ω} (h : b ∈ ProPGrothendieck.CurveTowers.G.ModelChart (Φ.field Y) y) : b ∈ ModelLocalRing (Φ.field Y) Φ.x W :=
    ProPGrothendieck.CurveTowers.G.a0_lr hyW hy h
  have value {a : X.Ω} (ha : a ∈ ModelLocalRing (Φ.field Y) Φ.x W) : ∃ d : PadicAlgCl p,
      z.valuation (σ a - algebraMap _ X.Ω d) < 1 ∧ ‖d‖ ≤ 1 ∧ (W.valuation a = 1 → ‖d‖ = 1) := by
    obtain ⟨c, hc, -⟩ := hz.2 a ha
    obtain ⟨d, e, hd, hd₁⟩ := exists_apply_constant Φ σ c
    exact ⟨d, by rwa [e, ← map_sub, valuation_apply_of_smul_eq hσz],
      hd (CurvesPositiveChar.norm_value_le_one_of_mem_lr Φ.abs_algebraMap hY.good hW hz ha hc),
      fun h => hd₁ ((CurvesPositiveChar.valuation_eq_one_iff_norm_value_eq_one Φ.abs_algebraMap hY.good hW hz ha hc).1 h)⟩
  have hσy : σ y ∈ A := by
    obtain h₀ | h₀ := eq_or_ne (σ y) 0
    · exact h₀ ▸ zero_mem _
    obtain h | h : σ y ∈ A ∨ (σ y)⁻¹ ∈ A := by
      have := apply_mem_or_inv_mem hY hW hG H hA htW ht hσ hσv
      rcases hy with rfl | rfl
      exacts [this, by simpa using this.symm]
    · exact h
    obtain ⟨d, hd, hd₁, -⟩ := value (loc (ProPGrothendieck.CurveTowers.G.mem_dsB_of_mem_integralPolynomialRing (CurvesPositiveChar.mem_of_eq_or_eq_inv hY.good.1.1.1 hy) ProPGrothendieck.CurveTowers.G.self_mem_integralPolynomialRing))
    obtain ⟨c, hc, hc₁⟩ := hz.2 _ (hA.1 h)
    exact inv_inv (σ y) ▸ hA.2 (ProPGrothendieck.CurveTowers.G.a0_inv (hA.1 h) (CurvesPositiveChar.valuation_eq_one_iff_mem_and_not_lt_one.2 ⟨ProPGrothendieck.CurveTowers.G.a0_W hW (hA.1 h), fun h =>
      ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans_lt (hc₁ h)).ne (CurvesPositiveChar.norm_value_mul_norm_value_inv_eq_one hz.1 h₀ hd hc)⟩))
  have chart {a : X.Ω} (ha : a ∈ ProPGrothendieck.CurveTowers.G.ModelChart (Φ.field Y) y) : σ a ∈ A :=
    H.mem_of_forall_mem (apply_mem_sup hσ ha.1) fun w hw => by
      have : IsIntegral w (σ a) := isIntegral_apply (S := w.toSubring) Φ σ (hw _ hσy)
        (fun c hc => hw _ (hA.2 (ProPGrothendieck.CurveTowers.G.a0_c hc))) ha
      obtain ⟨b, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
      exact e ▸ b.2
  obtain ⟨d, hd, -, hd₁⟩ := value (loc hb)
  have h₁ := (CurvesPositiveChar.valuation_eq_one_iff_norm_value_eq_one Φ.abs_algebraMap hY.good hW hz (hA.1 (chart hb)) hd).2 (hd₁ hb₁)
  have := mul_mem (chart hfb) (hA.2 (ProPGrothendieck.CurveTowers.G.a0_inv (hA.1 (chart hb)) h₁))
  rwa [map_mul, mul_inv_cancel_right₀ (fun h => by simp [h] at h₁)] at this

end Conjugation

theorem exists_isLocalModel (hG : GenericFibreStep) : (∃ z, PlaceLiesInResidueDisc (Φ.field Y) Φ.x W z) ∧
    ∀ z, PlaceLiesInResidueDisc (Φ.field Y) Φ.x W z → ∃ A t, IsLocalModel Y v A t ∧ IsParameter z t ∧
      W.valuation t < 1 ∧ Φ.abs t = 1 ∧ ∀ {f}, f ∈ A ↔ f ∈ ModelLocalRing (Φ.field Y) Φ.x W := by
  obtain ⟨hgal, g, -, -, hg, -⟩ := hG p X v Φ Y hY.isEtale
  obtain ⟨hx₀, charts⟩ := CurvesPositiveChar.d0_chart p X.Ω Φ.abs Φ.D (Φ.field Y) Φ.ne_two Φ.isNonarchimedean
    Φ.abs_algebraMap g Φ.x hg hgal Φ.D_x hY.good
  obtain ⟨y, hy, hyW⟩ : ∃ y, (y = Φ.x ∨ y = Φ.x⁻¹) ∧ y ∈ W :=
    (W.mem_or_inv_mem Φ.x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H := (charts y hy).2 W hW hyW
  obtain ⟨s₀, -, hs₀⟩ := H.par
  obtain ⟨A, s, φ, hA, hss, -, -, points, -, division⟩ := (CurvesPositiveChar.d0_holds p X.Ω Φ.abs Φ.D (Φ.field Y)
    Φ.ne_two Φ.isNonarchimedean Φ.abs_algebraMap g Φ.x hg hgal Φ.D_x hY.good).2 W hW s₀ hs₀
  have hA' {f : X.Ω} := Set.ext_iff.1 (hA.trans (ProPGrothendieck.CurveTowers.G.chartLocalRing_eq_Lr hx₀ hY.good.1.1.1 hyW hy).symm) f
  replace hA {f : X.Ω} : f ∈ A ↔ f ∈ ModelLocalRing (Φ.field Y) Φ.x W := Set.ext_iff.1 hA f
  have hs : IsParameterAt (Φ.field Y) W s := ⟨ProPGrothendieck.CurveTowers.G.a0_L (hA.1 s.2), by
    rw [W.valuation.map_eq_of_sub_lt (ProPGrothendieck.CurveTowers.G.valuation_lt_valuation_of_abv_lt_one hW hss (H.un1 hs₀))]; exact hs₀.2⟩
  refine ⟨(points 0 (by simp)).imp fun _ h => h.1, fun z hz => ?_⟩
  obtain ⟨c₀, hzc, hc₀⟩ := hz.2 s (hA.1 s.2)
  replace hc₀ := hc₀ hs.2.1
  have ht : IsParameterAt (Φ.field Y) W (s - algebraMap _ X.Ω c₀) := H.unc hs hc₀
  have htA : s - algebraMap _ X.Ω c₀ ∈ A := sub_mem s.2 (hA.2 (ProPGrothendieck.CurveTowers.G.a0_c hc₀.le))
  have key (c : X.Ω) (hc : c ∈ openDisc v) : ∃ w, IsParameter w (s.1 - algebraMap _ X.Ω c₀ - c) ∧
      ∀ f ∈ A, f ∈ w ∧ ∃ b, IsAlgebraic X.k b ∧ (f - b) / (s - algebraMap _ X.Ω c₀ - c) ∈ A := by
    obtain ⟨c, hc₁, rfl⟩ := (mem_openDisc_iff Φ).1 hc
    obtain ⟨w, hw, h⟩ := points (c₀ + c)
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc₀ hc₁))
    rw [sub_sub, ← map_add]
    refine ⟨w, isParameter hY.isEtale hw.1 (division w _ hw h).1, fun f hf => ?_⟩
    obtain ⟨b, -, hb, h⟩ := (division w _ hw h).2 ⟨f, hf⟩
    exact ⟨ProPGrothendieck.SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ hw.1 hb, _, isAlgebraic_constant Φ b, h⟩
  refine ⟨A, _, ?_, isParameter hY.isEtale hz.1 (division z c₀ hz hzc).1, ht.2.1, H.un1 ht, hA⟩
  refine ⟨hY.isEtale, Φ.isTypeTwo.isPadic, fun f hf => (Φ.mem_field Y).1 (ProPGrothendieck.CurveTowers.G.a0_L (hA.1 hf)),
    fun f hf => (Φ.mem_iff f).2 (hW.1 _ (ProPGrothendieck.CurveTowers.G.a0_W hW (hA.1 hf))), htA, fun a ha f hf h => ?_,
    fun f hf h₀ => ?_, fun f hf => ?_,
    fun c hc => (key c hc).imp fun _ h => ⟨h.1, fun f hf => (h.2 f hf).1⟩, fun c hc f hf => ?_,
    fun f hf h₁ => ?_⟩
  · obtain ⟨a, rfl⟩ := (Φ.isAlgebraic_iff a).1 ha
    rw [← Algebra.smul_def] at h ⊢
    exact hA.2 (ProPGrothendieck.CurveTowers.G.a0_sat hW hY.good (hA.1 hf) ((Φ.mem_iff _).1 h))
  · obtain ⟨a, -, h⟩ := CurvesPositiveChar.exists_ne_zero_abs_smul_eq_one Φ.abs_algebraMap hY.good hf h₀
    exact ⟨_, isAlgebraic_constant Φ a, by rwa [valuation_eq_one_iff Φ, ← Algebra.smul_def]⟩
  · obtain ⟨b, hb, hb₀, h⟩ := ProPGrothendieck.CurveTowers.G.a0_fr (W := W) hY.good.1.1.1 ((Φ.mem_field Y).2 hf)
      ((charts _ (.inl rfl)).1.alg.1 _)
    exact ⟨b, hA.2 hb, hb₀, hA.2 h⟩
  · obtain ⟨w, hw, h⟩ := key c hc
    obtain ⟨b, hb, h⟩ := (h f hf).2
    exact ⟨b, hb, _, h, by rw [mul_div_cancel₀ _ (hw.hasOrder.ne_zero hw.isPlace), add_sub_cancel]⟩
  refine H.fac (hA'.1 htA) ht (fun f => ∃ u ∈ A, u⁻¹ ∈ A ∧ ∃ l : Multiset X.Ω,
      (∀ c ∈ l, c ∈ openDisc v) ∧ f = u * (l.map (s - algebraMap _ X.Ω c₀ - ·)).prod)
    (fun u hu hu₁ => ⟨u, hA'.2 hu, hA'.2 (ProPGrothendieck.CurveTowers.G.inv_mem_chartLocalRing hu hu₁), 0, by simp⟩) ?_ (hA'.1 hf)
    ((valuation_eq_one_iff Φ).1 h₁)
  rintro _ - c hc ⟨u, hu, hu', l, hl, rfl⟩
  refine ⟨u, hu, hu', algebraMap _ X.Ω c ::ₘ l,
    Multiset.forall_mem_cons.2 ⟨(mem_openDisc_iff Φ).2 ⟨c, hc, rfl⟩, hl⟩, ?_⟩
  rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]

end SmoothModel

open SmoothModel in
theorem IsGoodAt.hasResidueDiscs {g : ℕ} (good : IsGoodAt X Y v g) (hG : GenericFibreStep)
    (hY : IsSmoothAt X v Y) : HasResidueDiscs Y v := by
  obtain ⟨_, Φ, hY⟩ := hY
  obtain ⟨-, ρ, d, hρ, hr⟩ := specialFibreStep_of hG p X v Φ Y hY
  have reduce_eq (f : integers X Y v) : reduce X Y v f.1 = IsLocalRing.residue _ f :=
    dif_pos ⟨f.1.2, f.2⟩
  have disc {W z} {P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v)}
      (hP : CurvesPositiveChar.ValuationLiesOverPlace Φ.abs (Φ.field Y) (reduce X Y v) W P) (hz : PlaceLiesInResidueDisc (Φ.field Y) Φ.x W z) :
      ∃ D : ResidueDisc Y v z, D.place = P.1 := by
    obtain ⟨A, t, H, ht, htW, ht₁, hA⟩ := (exists_isLocalModel hY hP.1 hG).2 z hz
    have hAz (f : X.Ω) (hf : f ∈ A) : f ∈ z :=
      let ⟨_, h, _⟩ := hz.2 f (hA.1 hf)
      ProPGrothendieck.SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ hz.1 h
    exact ⟨{
      ring := A
      coord := t
      place := P.1
      isEtale := H.isEtale
      isPadic := H.isPadic
      isParameter := ht
      coord_mem := H.coord_mem
      mem_iff := H.mem_iff ht hAz
      gauss := fun _ => H.mem_fibre ht hAz
      fraction := fun f hf =>
        let ⟨b, hb, h₀, h⟩ := H.fraction f hf
        ⟨_, h, b, hb, (mul_div_cancel_left₀ f h₀).symm⟩
      mem_of_pow_mem := fun _ hf _ => H.mem_of_pow_mem hf
      normalize := fun _ hs h₀ _ => H.normalize ht hAz hs h₀
      apply_mem := fun σ hσ hσz _ => apply_mem_localRing hY hP.1 hG H hA htW ht₁ hσ (good.unique σ) hz hσz
      isPlace := ⟨P.2.2, P.2.1⟩
      residue_mem := fun f hf => by
        rw [← reduce_eq]
        exact (hP.2 _ f.1.2 ((Φ.mem_iff _).1 f.2)).1 (ProPGrothendieck.CurveTowers.G.a0_W hP.1 (hA.1 hf))
      residue_coord := fun f hf => by
        rw [← reduce_eq, ValuationSubring.mem_nonunits_iff]
        exact (CurvesPositiveChar.valuation_lt_one_iff_valuation_residue_lt_one hr hP f.1.2 ((Φ.mem_iff _).1 f.2)).1 (hf ▸ htW) }, rfl⟩
  refine ⟨fun z hz => ?_, fun P hP => ?_⟩
  · obtain ⟨hgal, g, -, -, hg, -⟩ := hG p X v Φ Y hY.isEtale
    obtain ⟨W, hW, hWz⟩ := (CurvesPositiveChar.d0_holds p X.Ω Φ.abs Φ.D (Φ.field Y) Φ.ne_two Φ.isNonarchimedean
      Φ.abs_algebraMap g Φ.x hg hgal Φ.D_x hY.good).1 z ((isPlace_iff Φ).1 hz)
    obtain ⟨A, t, H, ht, htW, ht₁, -⟩ := (exists_isLocalModel hY hW hG).2 z hWz
    obtain ⟨P, hP⟩ := CurvesPositiveChar.exists_residue_place_under_valuationSubring (a := t⁻¹) hr Φ.isNonarchimedean Φ.abs_algebraMap hρ hW
      (inv_mem (H.mem_cover t H.coord_mem)) (by simp [ht₁])
      ((W.mem_nonunits_iff_or.1 htW).resolve_left (ht.hasOrder.ne_zero hz))
    exact (disc hP hWz).nonempty
  · obtain ⟨W, hW⟩ := CurvesPositiveChar.exists_valuationSubring_over_residue_place hr Φ.isNonarchimedean Φ.abs_algebraMap ⟨P, hP.mem, hP.ne⟩
    obtain ⟨z, hz⟩ := (exists_isLocalModel hY hW.1 hG).1
    exact ⟨z, disc hW hz⟩

end MainClauses.AnabelianReciprocity.PadicSection.Forms
