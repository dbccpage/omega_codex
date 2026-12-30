import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Mollifier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Complex ComplexConjugate
open scoped ContDiff

variable {d : ℕ} {M : RiemannDomain d} {w w' : M → ℂ} {X : Option (Fin d) → M → ℂ} {p : M} {φ τ : M → ℝ}

def jet (ε : ℂ) : Option (Fin d) → (M → ℂ) → M → ℂ
  | none, f => f
  | some j, f => wirtinger ε j f

theorem isTest_jet (h : IsTest w) (ε : ℂ) : ∀ a, IsTest (jet ε a w)
  | none => h
  | some j => h.wirtinger ε j

theorem tsupport_jet_subset (ε : ℂ) : ∀ a, tsupport (jet ε a w) ⊆ tsupport w
  | none => subset_rfl
  | some _ => tsupport_wirtinger_subset

theorem jet_add (h : IsTest w) (h' : IsTest w') (ε : ℂ) :
    ∀ a, jet ε a (fun p => w p + w' p) = fun p => jet ε a w p + jet ε a w' p
  | none => rfl
  | some _ => funext fun p => wirtinger_add (h.1 p) (h'.1 p)

theorem jet_zero (ε : ℂ) : ∀ a, jet ε a (fun _ : M => 0) = fun _ => 0
  | none => rfl
  | some _ => funext fun _ => wirtinger_const 0

def jetForm (w : M → ℂ) (X : Option (Fin d) → M → ℂ) (p : M) : ℂ :=
  ∑ a : _ × _, jet (-I) a.1 (jet I a.2 w) p * X a.1 p * conj (X a.2 p)

theorem integrable_jetForm (h : IsTest w) (hX : ∀ a, IsLocallyL2 (X a)) : Integrable (jetForm w X) :=
  integrable_finsetSum _ fun _ _ => (isTest_jet (isTest_jet h _ _) _ _).integrable_mul_mul (hX _) (hX _).star

theorem integral_jetForm (h : IsTest w) (hX : ∀ a, IsLocallyL2 (X a)) : ∫ p, jetForm w X p =
    ∑ a : _ × _, ∫ p, jet (-I) a.1 (jet I a.2 w) p * X a.1 p * conj (X a.2 p) :=
  integral_finsetSum _ fun _ _ => (isTest_jet (isTest_jet h _ _) _ _).integrable_mul_mul (hX _) (hX _).star

theorem jetForm_eq : jetForm w X p = w p * X none p * conj (X none p) +
    ∑ j, wirtinger (-I) j w p * X (some j) p * conj (X none p) +
    ∑ k, wirtinger I k w p * X none p * conj (X (some k) p) +
    ∑ k, ∑ j, wirtinger (-I) j (wirtinger I k w) p * X (some j) p * conj (X (some k) p) := by
  simp only [jetForm, Fintype.sum_prod_type_right, Fintype.sum_option, jet, Finset.sum_add_distrib]
  ring

theorem exists_divergence_term (h : IsTest w) {f g : M → ℂ} (hf : ∀ p, SmoothAt ℝ f p) (hg : ∀ p, SmoothAt ℝ g p)
    (j k : Fin d) : ∃ T : M → ℂ, Integrable T ∧ ∫ p, T p = 0 ∧ ∀ p, T p =
      w p * wirtinger (-I) j f p * wirtinger I k g p + wirtinger (-I) j w p * f p * wirtinger I k g p +
        wirtinger I k w p * wirtinger (-I) j f p * g p + wirtinger (-I) j (wirtinger I k w) p * f p * g p -
          w p * (wirtinger I k f p * wirtinger (-I) j g p) := by
  have h1 := ((h.wirtinger I k).mul hf).mul hg
  have h2 ε i := (h.mul hf).mul fun p => (hg p).wirtinger (ε := ε) (j := i)
  have i1 := ((h1.add (h2 I k)).wirtinger (-I) j).integrable
  have i2 := ((h2 (-I) j).wirtinger I k).integrable
  refine ⟨_, i1.sub i2, ?_, fun p => ?_⟩
  · rw [integral_sub' i1 i2, (h1.add (h2 I k)).integral_wirtinger, (h2 (-I) j).integral_wirtinger, sub_zero]
  simp only [Pi.sub_apply, wirtinger_add (h1.1 p) ((h2 _ _).1 p), wirtinger_mul ((h.1 p).wirtinger.mul (hf p)) (hg p),
    wirtinger_mul ((h.1 p).mul (hf p)) (hg p).wirtinger, wirtinger_mul (h.1 p) (hf p),
    wirtinger_mul (h.1 p).wirtinger (hf p)]
  rw [wirtinger_comm (hg p)]
  ring

theorem integral_jetForm_nonneg_of_smooth (h : IsTest w) (h0 : ∀ p, 0 ≤ (w p).re) (hX : ∀ a p, SmoothAt ℝ (X a) p)
    (hD : ∀ p ∈ tsupport w, X none p = ∑ j, wirtinger (-I) j (X (some j)) p)
    (hc : ∀ p ∈ tsupport w, ∀ j k, wirtinger I k (X (some j)) p = wirtinger I j (X (some k)) p) :
    0 ≤ (∫ p, jetForm w X p).re := by
  choose T hi hT he using fun k j => exists_divergence_term h (hX (some j)) (fun p => (hX (some k) p).conj) j k
  have i1 k := integrable_finsetSum Finset.univ fun j _ => hi k j
  have i2 := integrable_finsetSum Finset.univ fun k _ => i1 k
  have i3 := integrable_jetForm h fun a => isLocallyL2_of_continuous (continuous_of_smoothAt (hX a))
  have h1 : ∫ p, ∑ k, ∑ j, T k j p = 0 := by
    simp only [integral_finsetSum _ fun k _ => i1 k, integral_finsetSum _ fun j _ => hi _ j, hT, Finset.sum_const_zero]
  have := integral_mono i2.re i3.re fun p => ?_
  · rwa [integral_re i2, integral_re i3, h1] at this
  by_cases hp : p ∈ tsupport w
  · have e j k : wirtinger I k (X (some j)) p * conj (wirtinger I j (X (some k)) p) =
        normSq (wirtinger I j (X (some k)) p) := by rw [hc p hp, mul_conj]
    have : ∑ k, ∑ j, T k j p = jetForm w X p - w p * (∑ k, ∑ j, normSq (wirtinger I j (X (some k)) p) : ℝ) := by
      simp only [he, jetForm_eq, hD p hp, wirtinger_conj (hX _ p), conj_I, conj_neg_I, e, map_sum, ofReal_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [this, RCLike.re_to_complex, sub_re, re_mul_ofReal, sub_le_self_iff]
    exact mul_nonneg (h0 p) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  · have e ε j : p ∉ tsupport (wirtinger ε j w) := fun h => hp (tsupport_wirtinger_subset h)
    have e' j k : p ∉ tsupport (wirtinger (-I) j (wirtinger I k w)) := fun h => e _ _ (tsupport_wirtinger_subset h)
    simp [he, jetForm_eq, image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport (e _ _),
      image_eq_zero_of_notMem_tsupport (e' _ _)]

structure IsClosedWithDivergence (β : Fin d → M → ℂ) (D : M → ℂ) : Prop where
  form : ∀ j, IsLocallyL2 (β j)
  divergence : IsLocallyL2 D
  closed : ∀ θ j k, IsTest θ → ∫ p, wirtinger I k θ p * β j p = ∫ p, wirtinger I j θ p * β k p
  eq : ∀ θ, IsTest θ → ∫ p, θ p * D p = -∑ j, ∫ p, wirtinger (-I) j θ p * β j p

theorem integral_jetForm_nonneg (h : IsTest w) (h0 : ∀ p, 0 ≤ (w p).re)
    (hβ : IsClosedWithDivergence (fun j => X (some j)) (X none)) : 0 ≤ (∫ p, jetForm w X p).re := by
  have hX : ∀ a, IsLocallyL2 (X a) := Option.forall.2 ⟨hβ.2, hβ.1⟩
  refine h.induction (fun w => 0 ≤ (∫ p, jetForm w X p).re) (by simp [jetForm, jet_zero]) (fun f g hf hg h1 h2 => ?_)
    fun p => ?_
  · refine (add_nonneg h1 h2).trans_eq ?_
    rw [← add_re, ← integral_add (integrable_jetForm hf hX) (integrable_jetForm hg hX)]
    simp only [jetForm, jet_add hf hg, jet_add (isTest_jet hf _ _) (isTest_jet hg _ _), add_mul, Finset.sum_add_distrib]
  obtain ⟨P, rfl⟩ := exists_patch p
  have hs := P.isSection.mono isOpen_ball (P.subset_base le_rfl)
  refine ⟨_, hs.isOpen_image.mem_nhds ⟨_, mem_ball_self P.pos, rfl⟩, fun f hf hV hfw => ?_⟩
  have hlim : Tendsto (fun n => ∫ p, jetForm f (fun a => P.approx (X a) n) p) atTop (𝓝 (∫ p, jetForm f X p)) := by
    rw [integral_jetForm hf hX]
    refine (tendsto_finsetSum _ fun a _ => P.tendsto_integral (isTest_jet (isTest_jet hf _ _) _ _) ?_ (hX _)
      (P.tendstoL2_approx (hX _))).congr fun n => (integral_jetForm hf fun a =>
        isLocallyL2_of_continuous (continuous_of_smoothAt (P.smoothAt_approx (hX a) n))).symm
    exact (tsupport_jet_subset _ _).trans <| (tsupport_jet_subset _ _).trans <| hV.trans <|
      image_mono (P.subset_base le_rfl)
  have hb q (hq : q ∈ tsupport f) : M.proj q ∈ ball P.centre P.r := by
    obtain ⟨x, hx, rfl⟩ := hV hq
    rwa [hs.proj_eq x hx]
  refine ge_of_tendsto' ((continuous_re.tendsto _).comp hlim) fun n => integral_jetForm_nonneg_of_smooth hf
    (fun q => ?_) (fun a => P.smoothAt_approx (hX a) n) (fun q hq => ?_) fun q hq j k => ?_
  · obtain ⟨c, hc, he⟩ := hfw q
    simpa [he] using mul_nonneg (h0 q) hc
  all_goals
    unfold Patch.approx
    simp only [P.wirtinger_mollify (P.isKernel_bump n) (hX _) (hb q hq)]
    have hk := (P.isTest_kernel (P.isKernel_bump n) (hb q hq)).1
  · rw [P.mollify_eq, hβ.eq _ hk, Finset.sum_neg_distrib]
  · rw [hβ.closed _ j k hk]

@[simps] def delReal (φ : M → ℝ) (p : M) (ξ : Fin d → ℂ) : ℂ := ⟨diff φ p ξ / 2, -diff φ p (I • ξ) / 2⟩

theorem delReal_eq_sum (h : SmoothAt ℝ φ p) (ξ : Fin d → ℂ) :
    delReal φ p ξ = ∑ j, wirtinger (-I) j (fun q => φ q) p * ξ j := by
  rw [← del_eq_sum]
  apply Complex.ext <;> simp [del, diff_ofReal _ h]

def bochner (τ : M → ℝ) (p : M) (ξ : Fin d → ℂ) (D : ℂ) : ℝ :=
  levi τ p ξ + 2 * (delReal τ p ξ * conj D).re + τ p * ‖D‖ ^ 2

theorem re_jetForm (h : ∀ p, SmoothAt ℝ τ p) :
    (jetForm (fun q => τ q) X p).re = bochner τ p (fun j => X (some j) p) (X none p) := by
  have h1 (ξ : Fin d → ℂ) : ∑ k, ∑ j, wirtinger (-I) j (wirtinger I k fun q => τ q) p * ξ j * conj (ξ k) =
      del (delBar (fun q => τ q) · ξ) p ξ := by
    rw [Finset.sum_comm, del_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [delBar_eq_sum]
    rw [wirtinger_sum fun k _ => (h p).ofReal.wirtinger.mul (smoothAt_const _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wirtinger_mul (h p).ofReal.wirtinger (smoothAt_const _), wirtinger_const]
    ring
  rw [jetForm_eq, h1]
  simp only [mul_right_comm _ (X none p), ← Finset.sum_mul]
  rw [← delReal_eq_sum (h p), ← delBar_eq_sum]
  simp only [del, delBar, diff_ofReal _ (h _), div_eq_inv_mul,
    diff_combination ((h p).diff_apply _).ofReal ((h p).diff_apply _).ofReal, diff_ofReal _ ((h p).diff_apply _)]
  simp [bochner, levi, Complex.sq_norm, normSq_apply]
  ring

theorem IsClosedWithDivergence.bochner_nonneg {β : Fin d → M → ℂ} {D : M → ℂ} (hβ : IsClosedWithDivergence β D)
    (h : ∀ p, SmoothAt ℝ τ p) (hc : HasCompactSupport τ) (h0 : ∀ p, 0 ≤ τ p) :
    Integrable (fun p => bochner τ p (β · p) (D p)) ∧ 0 ≤ ∫ p, bochner τ p (β · p) (D p) := by
  have hw : IsTest fun p => τ p := ⟨fun p => (h p).ofReal, hc.comp_left ofReal_zero⟩
  have hi := integrable_jetForm (X := fun a => a.elim D β) hw (Option.forall.2 ⟨hβ.2, hβ.1⟩)
  simpa only [RCLike.re_to_complex, re_jetForm h, Option.elim] using And.intro hi.re
    ((integral_jetForm_nonneg (X := fun a => a.elim D β) hw h0 hβ).trans_eq (integral_re hi).symm)

theorem bochner_mul_exp (h : SmoothAt ℝ τ p) (hφ : SmoothAt ℝ φ p) (ξ : Fin d → ℂ) (D : ℂ) :
    bochner (fun q => τ q * Real.exp (-φ q)) p ξ D =
      (bochner τ p ξ (D - delReal φ p ξ) - τ p * levi φ p ξ) * Real.exp (-φ p) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
  have h2 := levi_comp (G := fun t => Real.exp (-t)) ξ hφ (by fun_prop)
  rw [deriv_eq h1, (h1 _).fun_neg.deriv] at h2
  simp [bochner, levi_mul ξ h hφ.neg.exp, h2, diff_mul _ h hφ.neg.exp, diff_comp_real _ hφ (h1 _), Complex.sq_norm,
    normSq_apply]
  ring

theorem levi_comp' {G : ℝ → ℝ} (h : SmoothAt ℝ φ p) (hG : ContDiffAt ℝ ∞ G (φ p)) (ξ : Fin d → ℂ) :
    levi (fun q => G (φ q)) p ξ = deriv G (φ p) * levi φ p ξ + deriv (deriv G) (φ p) * ‖delReal φ p ξ‖ ^ 2 := by
  simp only [levi_comp ξ h hG, Complex.sq_norm, normSq_apply, delReal]
  ring

theorem delReal_comp {G : ℝ → ℝ} {G' : ℝ} (h : SmoothAt ℝ φ p) (hG : HasDerivAt G G' (φ p)) (ξ : Fin d → ℂ) :
    delReal (fun q => G (φ q)) p ξ = G' * delReal φ p ξ := by
  apply Complex.ext <;> simp [diff_comp_real _ h hG] <;> ring

theorem delReal_add_mul (h : SmoothAt ℝ φ p) (h' : SmoothAt ℝ τ p) (c : ℝ) (ξ : Fin d → ℂ) :
    delReal (fun q => φ q + c * τ q) p ξ = delReal φ p ξ + c * delReal τ p ξ := by
  apply Complex.ext <;> simp [diff_add _ h ((smoothAt_const c).mul h'), diff_mul _ (smoothAt_const c) h'] <;> ring

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
