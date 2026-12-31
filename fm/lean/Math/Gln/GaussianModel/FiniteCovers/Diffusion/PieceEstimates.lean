import Gln.GaussianModel.Foundations.CurveSquare.Energy
import Gln.GaussianModel.FiniteCovers.Diffusion.CutoffProfiles
import Gln.GaussianModel.FiniteCovers.Diffusion.Marginals.Main

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (G : Factor C) {α χ : Z → ℝ} {X M' M Y : L.Sub Unit} {a c v w : ℝ} {f : Z → ℝ → ℝ}

theorem le_K_of_local (o : IsOpenProfile χ) (h : ∀ θ, ∀ c ∈ Ico 0 (χ θ), ∃ γ, IsProfile γ ∧ X ≤ G.K γ ∧ ∀ᶠ z in 𝓝 θ, c < γ z) : X ≤ G.K χ := by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (exc_nonneg ..))
  obtain ⟨φ, -, w, e⟩ := G.exists_elementary o p
  obtain ⟨γ, g, l, k⟩ : ∃ γ, IsProfile γ ∧ X ≤ G.K γ ∧ ∀ z ∈ tsupport φ, φ z ≤ γ z := by
    refine IsCompact.induction_on w.profile.compact (p := fun s => ∃ γ, IsProfile γ ∧ X ≤ G.K γ ∧ ∀ z ∈ s, φ z ≤ γ z)
      ⟨0, .zero, by simp, by simp⟩ (fun _ _ s ⟨γ, g, l, k⟩ => ⟨γ, g, l, fun z m => k z (s m)⟩) ?_ fun θ m => ?_
    · rintro _ _ ⟨γ, g, l, k⟩ ⟨γ', g', l', k'⟩
      exact ⟨_, g.sup g', G.K_sup g g' ▸ le_inf l l', fun z m => le_sup_iff.2 (m.imp (k z) (k' z))⟩
    · obtain ⟨c, a, b⟩ := exists_between (w.lt θ m)
      obtain ⟨γ, g, l, k⟩ := h θ c ⟨(w.profile.nonneg θ).trans a.le, b⟩
      exact ⟨_, nhdsWithin_le_nhds (k.and (w.continuous.continuousAt.eventually_lt_const a)), γ, g, l, fun z m => (m.2.trans m.1).le⟩
  refine (excess_mono₃ (l.trans (G.K_anti w.profile g fun z => ?_)) le_rfl).trans e
  by_cases m : z ∈ tsupport φ
  exacts [k z m, (image_eq_zero_of_notMem_tsupport m).trans_le (g.nonneg z)]

variable (C) in
def gap (χ : Z → ℝ) (a w : ℝ) : ℝ := C.defect χ (w - mass χ) (a - comass χ)

theorem gap_eq : gap C χ a w = (w - mass χ) * (a - comass χ) - C.V χ w a := by simp [gap, Square.defect]

variable [C.Wide]

theorem gap_nonneg (o : IsOpenProfile χ) (m : mass χ ≤ w) (n : comass χ ≤ a) : 0 ≤ gap C χ a w :=
  Square.defect_nonneg o (by linarith) (by linarith)

theorem gap_mono (o : IsOpenProfile χ) (m : mass χ ≤ v) (n : comass χ ≤ a) (l : v ≤ w) : gap C χ a v ≤ gap C χ a w :=
  Square.defect_mono o (by linarith) (by linarith) (by linarith) le_rfl

theorem fin_of_gap [C.OneWidth] [C.Flat] (o : IsOpenProfile χ) (n : comass χ < a) (h : ∀ᶠ w : ℕ in atTop, gap C χ a w ≤ c) :
    C.Fin χ ∧ C.E χ ≤ c := by
  have k : ∀ x ≥ 0, C.defect (Z.adj χ) (a - comass χ) x ≤ c := fun x p => by
    obtain ⟨w, b, l⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (x + mass χ))).exists
    exact (Square.defect_adj o ..).trans_le ((Square.defect_mono o p (by linarith) (by linarith) le_rfl).trans b)
  have f := Square.OneWidth.out o.adj (sub_pos.2 n) k
  exact ⟨by simpa using f.adj, Square.E_adj (C := C) o ▸ le_of_tendsto (Square.Flat.out f (sub_pos.2 n)) (eventually_atTop.2 ⟨0, k⟩)⟩

theorem deg_le (f : C.Fin α) (o : IsOpenProfile χ) (le : χ ≤ α) (m : mass α ≤ G.width) (b : Bdl X) (l : G.K α ≤ X) (l' : X ≤ G.K χ) :
    G.width * (ht (G.K α) - ht X) + gap C χ (2 * comass α) G.width ≤ G.width * (comass α - comass χ) + (C.E α + mass α * comass α) := by
  have h := (G.bundle_kernel_inf_truncation f le_rfl).2
  have r := mul_le_mul_of_nonneg_left (rk_mono l) G.width_pos.le
  have v := mul_le_mul_of_nonneg_left (le_h0_bot b l' (2 * comass α)) G.width_pos.le
  rw [G.T_width, inf_top_eq] at h
  rw [G.rk_K f.profile] at r
  rw [max_eq_left (by linarith)] at h r
  rw [G.h0_K o] at v
  have n := comass_nonneg f.profile
  have := mul_nonneg (mass_nonneg o.profile) (by linarith [comass_mono o.profile f.profile le] : 0 ≤ 2 * comass α - comass χ)
  rw [gap_eq]; linarith [mul_le_mul_of_nonneg_left r n]

theorem integrable_gap (o : IsOpenProfile α) (cont : ∀ t, Continuous (f · t)) (m : mass α ≤ w) (n : comass α ≤ a) (M : ℝ) :
    IntegrableOn (fun u => gap C (cutoffProfile α f u) a w) (Ioo 0 M) := by
  have r := isOpenProfile_cutoffProfile o cont
  have i : Monotone fun u => -C.V (cutoffProfile α f u) w a := fun u v l => neg_le_neg (Square.V_mono (r u) (r v) (cutoffProfile_mono o l) le_rfl le_rfl)
  have j : Monotone fun u => -((w - mass (cutoffProfile α f u)) * (a - comass (cutoffProfile α f u))) := fun u v l => neg_le_neg <|
    mul_le_mul (sub_le_sub_left (mass_cutoffProfile_mono o cont l) _) (sub_le_sub_left (comass_cutoffProfile_mono o cont l) _)
      (by linarith [comass_mono (r v).profile o.profile (cutoffProfile_le o)]) (by linarith [mass_mono (r u).profile o.profile (cutoffProfile_le o)])
  exact ((integrable_of_monotone i M).sub (integrable_of_monotone j M)).congr (.of_forall fun u => by simp only [gap_eq, Pi.sub_apply]; ring)

theorem piece (fin : C.Fin α) (m : mass α ≤ G.width) (cont : ∀ t, Continuous (f · t)) (s : IsSubbundlePair M' M) (o' : On G.sitesᶜ M') (o : On G.sitesᶜ M)
    (y : Bdl Y) (ge : M' ⊔ M ⊓ G.K α ≤ Y) (le : Y ≤ M)
    (h : ∀ θ, ∀ t ≥ 0, ∀ u > f θ t, ∃ N, ∃ ε > 0, On G.sitesᶜ N ∧ M' ≤ N ∧ rk (N ⊓ M) - rk M' < u ∧
      Y ≤ N ⊔ G.K ((Metric.ball θ ε).indicator (cut α t))) :
    G.width * (rk Y - rk (M' ⊔ M ⊓ G.K α)) ≤ (∫ u in Ioo 0 (rk M - rk M'), (mass α - mass (cutoffProfile α f u))) ∧
      ∀ b, G.width * (ht (M' ⊔ M ⊓ G.K α) - ht Y + b * (rk Y - rk (M' ⊔ M ⊓ G.K α))) +
        ∫ u in Ioo 0 (rk M - rk M'), gap C (cutoffProfile α f u) (2 * comass α) G.width ≤
          G.width * (∫ u in Ioo 0 (rk M - rk M'), (comass α - comass (cutoffProfile α f u))) + (rk M - rk M') * (C.E α + mass α * comass α) +
            mass α * h0 M' M b := by
  have a := fin.isOpen
  have r := isOpenProfile_cutoffProfile a cont
  obtain ⟨V, k⟩ := exists_marginals s (isSubbundlePair_top (G.bundle_kernel_of_finite fin)) o' o (by simpa using G.on_K α) (Class.top _) y (by rwa [inf_top_eq]) (by simpa)
  have key u : V u ≤ G.K (cutoffProfile α f u) := le_K_of_local G (r u) fun θ c l => by
    obtain ⟨t, p, lt, l⟩ := exists_lt_cut_of_lt_cutoffProfile a l
    obtain ⟨N, ε, e, on, ge, rank, le⟩ := h θ t p u lt
    have q := (isOpen_cut a p).profile.indicator (measurableSet_ball (x := θ) (ε := ε))
    refine ⟨_, q, k.le_of on (by simpa using G.on_K _) ge (G.K_anti q a.profile ?_) le rank, ?_⟩
    · exact (indicator_le_self' fun z _ => (isOpen_cut a p).nonneg z).trans cut_le
    · filter_upwards [(isOpen_cut a p).lsc θ c l, Metric.ball_mem_nhds θ e] with z l m
      rwa [indicator_of_mem m]
  have rank {χ} (p : IsProfile χ) (l : χ ≤ α) : G.width * rk (G.K χ) = G.width - mass χ := by
    rw [G.rk_K p, max_eq_left (by linarith [mass_mono p a.profile l])]
  have e := k.rk_eq
  rw [inf_top_eq] at e
  refine ⟨?_, fun b => ?_⟩
  · rw [← e, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun u => mul_nonneg G.width_pos.le (sub_nonneg.2 (rk_mono (k.ge u))))
      ((integrable_const _).sub (integrable_of_monotone (mass_cutoffProfile_mono a cont) _)) (.of_forall fun u => ?_)
    dsimp only
    linarith [rank a.profile le_rfl, rank (r u).profile (cutoffProfile_le a), mul_le_mul_of_nonneg_left (rk_mono (key u)) G.width_pos.le]
  · have d := mul_le_mul_of_nonneg_left (k.deg_le b) G.width_pos.le
    have i := ((integrable_const (ht (G.K α))).sub' k.integrable).const_mul G.width
    have j := integrable_gap (C := C) (a := 2 * comass α) a cont m (by linarith [comass_nonneg a.profile]) (rk M - rk M')
    have l := ((integrable_const (comass α)).sub' (integrable_of_monotone (comass_cutoffProfile_mono a cont) (rk M - rk M'))).const_mul G.width
    have := integral_mono_ae (i.add j) (l.add (integrable_const (C.E α + mass α * comass α)))
      (k.bdl.mono fun u b => deg_le G fin (r u) (cutoffProfile_le a) m b (k.ge u) (key u))
    rw [integral_add' i j, integral_add' l (integrable_const _), integral_const_mul, integral_const_mul, setIntegral_const,
      Real.volume_real_Ioo_of_le (sub_nonneg.2 (rk_mono s.le)), smul_eq_mul] at this
    simp only [inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one] at d
    linear_combination d + this - h0 M' M b * rank a.profile le_rfl

end FiniteCoverTheory.Diffusion
