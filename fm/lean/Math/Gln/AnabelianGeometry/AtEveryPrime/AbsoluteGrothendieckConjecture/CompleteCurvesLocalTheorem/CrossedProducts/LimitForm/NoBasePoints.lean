import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.NoBasePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ConjugatePoints


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem norm_visible_coord_le_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (l : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in NonprincipalUltrafilter, ∀ y : Φ.J l → Φ.C l,
    (Φ.zt t l).IsVisiblePoint₂ y → ∀ j, ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ ≤ C * ‖y‖ := by
  classical
  have n2 := (levelMatricesCocycle_holds₅_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he0 : ∀ t (m : ℕ) b, Φ.e t m (Φ.ι0 m b) = 0 := fun t m b => by
    induction m with
    | zero => exact Φ.e0 t b
    | succ m ih => exact (Φ.eι t m _).trans ih
  have h1 : ∀ x : Φ.I l, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in NonprincipalUltrafilter, ∀ y : Φ.J l → Φ.C l, (Φ.zt t l).BlockHasPointAt (Φ.rep l x t) y →
      ∀ j, ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ ≤ C * ‖y‖ := fun x => by
    obtain ⟨a1, ⟨C, a2⟩, -⟩ := (hB0 X A Φ).1 l x
    obtain ⟨r, F, hr, hF, hE⟩ := cl_E_R1_atEveryPrime Φ hI (Φ.ancestorZero l x)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hF
    have hne : Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0 := hE a a ▸ mul_ne_zero (mul_ne_zero hr ha) ha
    have hpos : 0 < ‖Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a‖ / 2 := half_pos (norm_pos_iff.2 hne)
    have a3 := (a1 a a).norm.eventually (lt_mem_nhds (show ‖Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a‖ / 2 < _ by
      rw [n2]; exact half_lt_self (norm_pos_iff.2 hne)))
    refine ⟨(|C| + 1) / (‖Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a a‖ / 2), by positivity, ?_⟩
    filter_upwards [a2, a3] with t b2 b3 y hy j
    obtain ⟨la, hla⟩ : ∃ la : Φ.C l, ∀ j, (p : Φ.C l) ^ Φ.e t l j * Φ.Y l x t j a = la * y j :=
      let ⟨la, h⟩ := hy.2 (Φ.ι0 l a)
      ⟨la, fun j => (classMatrix_rep_eq_pow_mul_atEveryPrime Φ l x t j a).symm.trans (h j)⟩
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have e1 : Φ.Y l x t j a = la * (((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j) := by
      rw [mul_left_comm, ← hla, inv_mul_cancel_left₀ hp]
    have e2 : Φ.Y l x t (Φ.ι0 l a) a = la * y (Φ.ι0 l a) := by
      rw [← hla, he0, pow_zero, one_mul]
    have f1 := b2 j a
    rw [e1, norm_mul] at f1
    rw [e2, norm_mul] at b3
    have f2 := norm_le_pi_norm y (Φ.ι0 l a)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc _ ≤ ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ * (‖la‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (b3.le.trans (by gcongr)) (norm_nonneg _)
      _ = ‖la‖ * ‖((p : Φ.C l) ^ Φ.e t l j)⁻¹ * y j‖ * ‖y‖ := by ring
      _ ≤ (|C| + 1) * ‖y‖ := by
          gcongr
          exact f1.trans ((le_abs_self C).trans (by linarith))
  choose C hC h2 using h1
  refine ⟨∑ x, C x + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun x _ => (hC x).le) one_pos, ?_⟩
  filter_upwards [Filter.eventually_all.2 h2, Φ.reps l] with t a1 a2 y ⟨_, XX, hX, hne⟩ j
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ XX, (Φ.zt t l).BlockHasPointAt x y := by
    by_contra hc
    push Not at hc
    apply hne
    funext i k
    simp only [PtAtEveryPrime.etaAt, Finset.filter_false_of_mem hc, Finset.sum_empty, Pi.zero_apply]
  obtain ⟨u, hu, e1⟩ := a2.2.2.2 x (hX.1 x hx)
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
  have e2 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ e1).2
  refine (a1 u y (by simpa only [PtAtEveryPrime.BlockHasPointAt, PtAtEveryPrime.E, e2] using hxy) j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := Finset.single_le_sum (fun x _ => (hC x).le) (Finset.mem_univ u)
  linarith

theorem exists_baseCoord_ne_zero_of_mem_support_atEveryPrime (hI : InAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1))
    (hAB : ∀ t y, (Φ.zt t l).IsVisiblePoint₂ y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧ ∀ y' : Φ.J l → Φ.C l, y' ≠ 0 →
      Spec p y y' → ∑ j, (Φ.z l).G.θ j * y' j = 0 → (Φ.zt t l).IsVisiblePoint₂ y')
    (h0 : Ch ≠ 0) (hlim : ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m)))
    (hev : ∀ᶠ t in NonprincipalUltrafilter, SplitsOnHyperplanes p ℂ_[p] δ (Cht t) ∧ ∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p (Cht t) y →
      ∃ y0, (Φ.zt t l).IsVisiblePoint₂ y0 ∧ Spec p y0 fun j => algebraMap ℂ_[p] ℂ_[p] ((p : ℂ_[p]) ^ Φ.e t l j) * y j)
    (y : Φ.J l → ℂ_[p]) (hy : y ≠ 0) (hS : Supp p Ch y) : ∃ j, y (Φ.ι0 l j) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨C, hC, hb⟩ := norm_visible_coord_le_atEveryPrime Φ hI hB0 l
  have norms_le_uniformBound : ∀ t (m : ℕ) j, j ∉ Set.range (Φ.ι0 m) → t ≤ Φ.e t m j := fun t m => by
    induction m with
    | zero => exact fun j h => absurd ⟨j, rfl⟩ h
    | succ m ih =>
      intro j h
      by_cases hj : j ∈ Set.range (Φ.s m).ι
      · obtain ⟨j', rfl⟩ := hj
        rw [Φ.eι]
        exact ih j' fun ⟨b, hb⟩ => h ⟨b, congrArg (Φ.s m).ι hb⟩
      · exact Φ.big t m j hj
  obtain ⟨l1, -, l3⟩ := hI.lim (hyperfilter ℕ) ℂ_[p] _ δ Cht Ch (fun _ => rfl) (hev.mono fun _ h => h.1) h0 hlim
  obtain ⟨θ, t1, t2⟩ := (hI.pts ℂ_[p] _ δ Ch l1).1 y hy
  obtain ⟨yt, y1, y2⟩ := (l3 (fun _ => θ) θ tendsto_const_nhds t2).2.2 y hy t1 hS
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ᶠ t in NonprincipalUltrafilter, ‖yt t‖ ≤ C * (‖fun b => yt t (Φ.ι0 l b)‖ + (p : ℝ) ^ (-(t : ℝ)) * ‖yt t‖) := by
    filter_upwards [hb, hev, y2] with t a1 a2 a3
    obtain ⟨y0, b1, b2⟩ := a2.2 _ a3.1 a3.2.2
    have hp : ∀ j, (p : ℂ_[p]) ^ Φ.e t l j ≠ 0 := fun j =>
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hap : ∀ {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (c : ℂ_[p]) (j : Φ.J l) (w : Φ.J l → Ω),
        ap p (Pi.single j c) w = algebraMap ℂ_[p] Ω c * w j := fun c j w => by
      simp [ap, Pi.single_apply, apply_ite]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have := hI.pl (Φ.zt t l).G.CC _ _ y0 (Φ.z l).G (fun j => Pi.single j 1) (Pi.single j ((p : ℂ_[p]) ^ Φ.e t l j)⁻¹) C
      (hAB t y0 b1).1 (fun w _ h => funext fun i => by simpa [hap] using h i) (fun w h1 h2 => by
        simp only [hap, map_one, one_mul, map_inv₀, map_pow, map_natCast] at h2 ⊢
        by_cases hw : w = 0
        · simp [hw]
        · exact a1 w ((hAB t y0 b1).2 w hw h1 h2) j) _ b2
    simp only [hap, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel_left₀ (hp j)] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) hC.le)
    rw [norm_mul, norm_pow, padicComplex_norm_prime₄]
    by_cases hi : i ∈ Set.range (Φ.ι0 l)
    · obtain ⟨b, rfl⟩ := hi
      exact le_add_of_le_of_nonneg ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1.le))).trans
        (norm_le_pi_norm (fun b => yt t (Φ.ι0 l b)) b)) (by positivity)
    · refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) (by positivity))
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (norms_le_uniformBound t l i hi)
  have l4 : Tendsto (fun t => fun b => yt t (Φ.ι0 l b)) NonprincipalUltrafilter (𝓝 0) :=
    tendsto_pi_nhds.2 fun b => by simpa [hc b] using tendsto_pi_nhds.1 y1 (Φ.ι0 l b)
  have l5 := (l4.norm.add ((cl_pow_neg (p := p)).mul y1.norm)).const_mul C
  have := le_of_tendsto_of_tendsto y1.norm l5 key
  rw [norm_zero, zero_mul, add_zero, mul_zero] at this
  exact hy (norm_le_zero_iff.1 this)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt

end
