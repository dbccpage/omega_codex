import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.PolynomialEvaluation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.InverseApproximation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.SourceFactor
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.RegularSingularParts
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma meas_prod {α : Type} (F : α → ℝ → ℂ) : ∀ l : List α, (∀ a ∈ l, Measurable (F a)) →
    Measurable fun t => (l.map fun a => F a t).prod
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h a (by simp)).mul (meas_prod F l fun a' ha' => h a' (by simp [ha']))

lemma half_shift (M : Set B.Form) (κ : Kind B) {h : KindPoint B → List (Ptc B)} (hh : IsHalf h) :
    ∃ σ : ℂ, σ.re = 0 ∧ ∀ t : ℝ, h (pt W i M κ t) = (h (pt W i M κ 0)).map fun a => (a.1, a.2 + σ * t) := by
  rcases hh with rfl | rfl
  · refine ⟨I, by simp, fun t => ?_⟩
    rcases κ with π | ⟨π, π', z⟩ <;> simp [kindPointMembers, pt] <;> ring_nf <;> trivial
  · refine ⟨-I, by simp, fun t => ?_⟩
    rcases κ with π | ⟨π, π', z⟩ <;> simp [hmL, kindPointMembers, pt] <;> ring_nf <;> trivial

lemma measurable_pairL_comp_real (hx : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) (w : ℝ → ℂ)
    (hw : Continuous w) (hre : ∀ t, -c.ϑ ≤ (w t).re) : Measurable fun t => W.DL π π' (w t) := by
  have hd : Measurable fun t => W.DD π π' (w t) :=
    ((hx.a4.hol π π' h h').continuousOn.comp_continuous hw hre).measurable
  have hwm := hw.measurable
  unfold TowerWithFamilies.DL
  split_ifs
  · exact (hd.mul (hwm.add_const 1)).div hwm
  · exact hd

lemma measurable_listPairProduct (hx : W.Ax c) (M : Set B.Form) (κ : Kind B) {h₁ : KindPoint B → List (Ptc B)} (hh : IsHalf h₁)
    (l : List (Ptc B)) (α : ℂ) (hgood : ∀ a ∈ l, ∀ b ∈ h₁ (pt W i M κ 0),
      B.rank a.1 ≤ c.R ∧ B.rank b.1 ≤ c.R ∧ -c.ϑ ≤ (α + a.2 + b.2).re) :
    Measurable fun t => ContinuedListDirichletProduct W l (h₁ (pt W i M κ t)) α := by
  obtain ⟨σ, hσ, hs⟩ := half_shift (W := W) (i := i) M κ hh
  rw [show (fun t => ContinuedListDirichletProduct W l (h₁ (pt W i M κ t)) α) = fun t : ℝ =>
      ContinuedListDirichletProduct W l ((h₁ (pt W i M κ 0)).map fun a => (a.1, a.2 + σ * t)) α from funext fun t => by rw [← hs t]]
  simp only [ContinuedListDirichletProduct, List.map_map, Function.comp_def]
  refine meas_prod _ l fun a ha => meas_prod _ _ fun b hb => ?_
  obtain ⟨h1, h2, h3⟩ := hgood a ha b hb
  refine measurable_pairL_comp_real hx h1 (by rw [(hx.a4.star b.1).2.1]; exact h2) _ (by fun_prop) fun t => ?_
  simp only [Complex.add_re, Complex.mul_re, hσ, Complex.ofReal_re, Complex.ofReal_im] at h3 ⊢
  linarith

lemma continuous_pointwise_halfDatum (hn : ∀ p : B.P, nm p ≠ 0) (a : B.P → ℂ) (M : Set B.Form) (κ : Kind B)
    {h : KindPoint B → List (Ptc B)} (hh : IsHalf h) (p : B.P) :
    Continuous fun t => pw a (hv W (h (pt W i M κ t))) p :=
  continuous_const.mul (ArtinGaloisProofs.SourceFactorBound.cont_half W hn i M κ hh (bar p))

lemma cont_mono (f : ℝ → B.P → ℂ) (hf : ∀ p, Continuous fun t => f t p) (μ : B.P →₀ ℕ) :
    Continuous fun t => mono (f t) μ :=
  continuous_finsetProd _ fun p _ => (hf p).pow _

lemma continuous_cutExp_real (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {Y : ℝ} (hY : 0 < Y) (f : ℝ → B.P → ℂ)
    (hf : ∀ p, Continuous fun t => f t p) : Continuous fun t => lengthTruncatedExponential (f t) Y := by
  have hfin := ((hM B.toPlaces hB).2.1 (3 * Y)).2
  simp only [fun t => ArtinGaloisProofs.DenominatorFactorBound.cutE_eq_sum (f t) hY hfin.toFinset fun μ hμ => hfin.mem_toFinset.2 hμ]
  exact continuous_finsetSum _ fun μ _ => (continuous_const.mul (cont_mono f hf μ)).div_const _

lemma cont_sReg (E : ArtinGaloisProofs.SourceFactorBound.Env B) (f : ℝ → B.P → ℂ) (hs : ∀ t, E.Supp (f t))
    (hf : ∀ p, Continuous fun t => f t p) : Continuous fun t => A6.sReg (f t) E.Y := by
  have ce : ∀ g : ℝ × ℝ → ℂ, Continuous g → Continuous fun x : ℝ × ℝ => A6.eT (f x.1) E.Y (g x) := fun g hg => by
    simp only [E.eT_eq]
    exact continuous_finsetSum _ fun μ _ => (hg.pow _).mul (((cont_mono f hf μ).comp continuous_fst).div_const _)
  have cg : Continuous fun x : ℝ × ℝ => A6.gT (f x.1) E.Y x.2 := by
    simp only [fun x : ℝ × ℝ => E.gT_eq_sum_term (hs x.1) (x.2 : ℂ)]
    refine continuous_finsetSum _ fun y _ => ?_
    unfold ArtinGaloisProofs.SourceFactorBound.Env.term
    exact ((continuous_ofReal.comp continuous_snd).pow _).mul
      ((((hf y.1).comp continuous_fst).mul ((cont_mono f hf y.2).comp continuous_fst)).div_const _)
  unfold A6.sReg
  have c1 : Continuous fun t => A6.eT (f t) E.Y 1 := by
    simp only [E.eT_eq]
    exact continuous_finsetSum _ fun μ _ => continuous_const.mul ((cont_mono f hf μ).div_const _)
  refine Continuous.add c1 ?_
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun t u => A6.eT (f t) E.Y (1 - (u : ℂ)) * A6.gT (f t) E.Y u)
    ((ce (fun x => 1 - (x.2 : ℂ)) (by fun_prop)).mul cg) 0 1
  exact this

lemma im_congr' (M : Set B.Form) (f g : KindPoint B → ℝ) (h : ∀ ξ, OnC W c i M ξ → f ξ = g ξ) :
    A6.im W c i M f = A6.im W c i M g := by
  unfold A6.im
  refine tsum_congr fun κ => setLIntegral_congr_fun (ArtinGaloisProofs.SourceFactorBound.meas_rng W c i κ.1) fun t ht => ?_
  exact congrArg (fun x => ENNReal.ofReal (x / rho W κ.1)) (h _ ⟨κ.2, t, ht, rfl⟩)

lemma im_four (M : Set B.Form) (f u₁ u₂ u₃ u₄ : KindPoint B → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hr : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ) (h₁ : ∀ ξ, 0 ≤ u₁ ξ) (h₂ : ∀ ξ, 0 ≤ u₂ ξ) (h₃ : ∀ ξ, 0 ≤ u₃ ξ)
    (h₄ : ∀ ξ, 0 ≤ u₄ ξ) (m₁ : ∀ κ, IsAdmissibleKind W c i M κ → Measurable fun t => u₁ (pt W i M κ t))
    (m₂ : ∀ κ, IsAdmissibleKind W c i M κ → Measurable fun t => u₂ (pt W i M κ t))
    (m₃ : ∀ κ, IsAdmissibleKind W c i M κ → Measurable fun t => u₃ (pt W i M κ t))
    (h : ∀ ξ, OnC W c i M ξ → f ξ ≤ k * (u₁ ξ + u₂ ξ + u₃ ξ + u₄ ξ)) :
    A6.im W c i M f ≤ ENNReal.ofReal k *
      (A6.im W c i M u₁ + A6.im W c i M u₂ + A6.im W c i M u₃ + A6.im W c i M u₄) := by
  unfold A6.im
  simp only [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun κ => ?_
  have M1 := ((m₁ κ.1 κ.2).div_const (rho W κ.1)).ennreal_ofReal
  have M2 := ((m₂ κ.1 κ.2).div_const (rho W κ.1)).ennreal_ofReal
  have M3 := ((m₃ κ.1 κ.2).div_const (rho W κ.1)).ennreal_ofReal
  rw [← lintegral_add_left M1, ← lintegral_add_left (M1.fun_add M2), ← lintegral_add_left ((M1.fun_add M2).fun_add M3),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (ArtinGaloisProofs.SourceFactorBound.meas_rng W c i κ.1) fun t ht => ?_
  have hρ := hr κ.1 κ.2
  have p : ∀ x : ℝ, 0 ≤ x → 0 ≤ x / rho W κ.1 := fun x hx => div_nonneg hx hρ.le
  rw [← ENNReal.ofReal_add (p _ (h₁ _)) (p _ (h₂ _)), ← ENNReal.ofReal_add (by have := p _ (h₁ (pt W i M κ.1 t)); have := p _ (h₂ (pt W i M κ.1 t)); linarith) (p _ (h₃ _)),
    ← ENNReal.ofReal_add (by have := p _ (h₁ (pt W i M κ.1 t)); have := p _ (h₂ (pt W i M κ.1 t)); have := p _ (h₃ (pt W i M κ.1 t)); linarith) (p _ (h₄ _)),
    ← ENNReal.ofReal_mul hk]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_div, ← add_div, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ ⟨κ.2, t, ht, rfl⟩) hρ.le

lemma J_eq (l : List (Ptc B)) :
    W.J l = hv W (l.map fun a => (B.star a.1, -a.2)) - hv W l := by
  induction l with
  | nil => simp [TowerWithFamilies.J, hv]
  | cons a l ih =>
    simp only [TowerWithFamilies.J, hv, List.map_cons, List.sum_cons, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp] at ih ⊢
    rw [ih]; abel

lemma src_eq (E : ArtinGaloisProofs.SourceFactorBound.Env B) (a : B.P → ℂ) (α : ℂ) (ha : ∀ p, p ∉ E.P → a p = 0) (ξ : KindPoint B) :
    src W a α ξ = D ((1 : ℂ) • sh a α) (hv W (hmL ξ)) * D ((-1 : ℂ) • sh a α) (hv W (kindPointMembers ξ)) := by
  have e : ∀ f g : B.P → ℂ, (∀ p, p ∉ E.P → f p = 0) → pr f g = ∑ p ∈ E.P, f p * g (bar p) :=
    fun f g hf => tsum_eq_sum fun p hp => by simp [hf p hp]
  have hs : ∀ (s : ℂ) p, p ∉ E.P → (s • sh a α) p = 0 := fun s p hp => by simp [sh, ha p hp]
  rw [src, chG, J_eq, show (kindPointMembers ξ).map (fun a => (B.star a.1, -a.2)) = hmL ξ from rfl]
  simp only [D, ← Complex.exp_add]
  congr 1
  rw [e (sh a α) _ (fun p hp => by simp [sh, ha p hp]), e _ _ (hs 1), e _ _ (hs (-1)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma srcReg_eq (Y : ℝ) (a : B.P → ℂ) (α : ℂ) (ξ : KindPoint B) : srcReg W Y a α ξ =
    sReg ((1 : ℂ) • pw (sh a α) (hv W (hmL ξ))) Y * sReg ((-1 : ℂ) • pw (sh a α) (hv W (kindPointMembers ξ))) Y := by
  rw [one_smul, neg_one_smul]; rfl

end ArtinGaloisProofs.RegularSingularParts
