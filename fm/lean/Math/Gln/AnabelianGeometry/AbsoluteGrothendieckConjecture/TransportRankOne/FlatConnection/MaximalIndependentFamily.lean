import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.TorsionPointValues
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightMinusOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationEvaluation

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_maximal_independent_family_leftInverse {A : Type} [CommRing A] [IsDomain A] {R : ℕ} (M0 : Submodule A (Fin R → A)) (m0 : Fin R → A)
    (h0 : m0 ∈ M0) (hne : m0 ≠ 0) : ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) A) (La : Matrix (Fin m) (Fin R) A) (g : A),
      0 < m ∧ g ≠ 0 ∧ La * E = g • (1 : Matrix (Fin m) (Fin m) A) ∧ (∀ j, (fun r => E r j) ∈ M0) ∧
      ∀ v ∈ M0, g • v = E.mulVec (La.mulVec v) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ (E : Matrix (Fin R) (Fin n) A) (l : Fin n → Fin R),
    (∀ j, (fun r => E r j) ∈ M0) ∧ (E.submatrix l id).det ≠ 0
  have hle : ∀ n, Q n → n ≤ R := by
    rintro n ⟨E, l, -, hd⟩
    have : Function.Injective l := fun i j hij => by
      by_contra hn
      exact hd (Matrix.det_zero_of_row_eq hn (by funext k; simp [hij]))
    simpa using Fintype.card_le_of_injective l this
  obtain ⟨r0, hr0⟩ := Function.ne_iff.1 hne
  have h1 : Q 1 := ⟨fun r _ => m0 r, fun _ => r0, fun _ => h0, by rw [Matrix.det_unique]; exact hr0⟩
  have hQ : Q (Nat.findGreatest Q R) := Nat.findGreatest_spec (hle 1 h1) h1
  have hpos : 1 ≤ Nat.findGreatest Q R := Nat.le_findGreatest (hle 1 h1) h1
  have hmax : ¬ Q (Nat.findGreatest Q R + 1) := fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hle _ h) h
  generalize Nat.findGreatest Q R = m at hQ hpos hmax
  obtain ⟨E, l, hE, hd⟩ := hQ
  let La : Matrix (Fin m) (Fin R) A := (E.submatrix l id).adjugate * (1 : Matrix (Fin R) (Fin R) A).submatrix l id
  have hs : ∀ v : Fin R → A, ((1 : Matrix (Fin R) (Fin R) A).submatrix l id).mulVec v = v ∘ l := fun v => by
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  refine ⟨m, E, La, _, hpos, hd, ?_, hE, fun v hv => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.adjugate_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  · set w := (E.submatrix l id).det • v - E.mulVec (La.mulVec v) with hw
    have hwM : w ∈ M0 := by
      refine sub_mem (M0.smul_mem _ hv) ?_
      have : E.mulVec (La.mulVec v) = ∑ j, La.mulVec v j • fun r => E r j := by
        generalize La.mulVec v = y
        funext r
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [this]
      exact sum_mem fun j _ => M0.smul_mem _ (hE j)
    have hwl : ∀ i, w (l i) = 0 := fun i => by
      have : (E.submatrix l id).mulVec (La.mulVec v) = (E.submatrix l id).det • (v ∘ l) := by
        rw [← Matrix.mulVec_mulVec, hs, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      exact sub_eq_zero.2 (congrFun this i).symm
    refine sub_eq_zero.1 (funext fun r => ?_)
    by_contra hr
    let e := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)).symm
    refine hmax ⟨(Matrix.fromCols E (Matrix.of fun r (_ : Fin 1) => w r)).submatrix id e,
      Sum.elim l (fun _ => r) ∘ e, fun j => ?_, ?_⟩
    · show (fun r => Matrix.fromCols E (Matrix.of fun r (_ : Fin 1) => w r) r (e j)) ∈ M0
      rcases e j with k | k
      exacts [hE k, hwM]
    · have : ((Matrix.fromCols E (Matrix.of fun r (_ : Fin 1) => w r)).submatrix id e).submatrix
          (Sum.elim l (fun _ => r) ∘ e) id = (Matrix.fromBlocks (E.submatrix l id) 0
            (Matrix.of fun (_ : Fin 1) j => E r j) (Matrix.of fun _ _ => w r)).submatrix e e := by
        ext i j
        simp only [Matrix.submatrix_apply, id, Function.comp]
        rcases e i with a | a <;> rcases e j with b | b <;> simp [hwl]
      rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      exact mul_ne_zero hd (by rw [Matrix.det_unique]; exact fun h => hr h)

theorem bounded_C₂ {h : ℕ} (a : ℂ_[p]) : Bd p (C a : padicComplexPowerSeries p h) :=
  ⟨‖a‖, fun I => by classical rw [coeff_C]; split_ifs <;> simp⟩

theorem Bd_iA {h : ℕ} (f : padicIntMvPowerSeries p h) : Bd p (iA p f) := ⟨1, AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.polydisc_tay_int f⟩

theorem bounded_twisted_substitution {h h' : ℕ} (σ : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) {f : padicComplexPowerSeries p h} (hf : Bd p f) :
    Bd p (ps_R σ M f) := by
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B, fun I => ?_⟩
  have h1 : ∀ r : ℝ, 0 < r → r < 1 → ‖coeff I (ps_R σ M f)‖ * ∏ m, r ^ I m ≤ B := by
    intro r hr0 hr1
    have hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
      show MvPowerSeries.IsRestricted _ _
      have ht := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := h) (rh := fun _ => r) (fun _ => ⟨hr0, hr1⟩)).const_mul B
      rw [mul_zero] at ht
      exact squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le)
        (fun t => mul_le_mul_of_nonneg_right (hB t) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le) ht
    obtain ⟨h2, h3⟩ := th_gauss σ M hr0 hr1 hf
    rw [ps_R_eq] at h2 h3
    refine (norm_coeff_mul_prod_le_gaussNorm p h2 I).trans (h3.trans ?_)
    refine Real.iSup_le (fun J => ?_) hB0
    rw [finsupp_prod_const_pow_eq_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => by positivity)
      fun _ _ => pow_le_one₀ hr0.le hr1.le)).trans (hB J)
  have h2 : Tendsto (fun r : ℝ => ‖coeff I (ps_R σ M f)‖ * ∏ m, r ^ I m) (𝓝[<] 1)
      (𝓝 (‖coeff I (ps_R σ M f)‖ * ∏ m, (1 : ℝ) ^ I m)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  simp only [one_pow, Finset.prod_const_one, mul_one] at h2
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
  exact h1 r hr.1 hr.2

theorem exists_mulVec_eq_mulVec_of_fibre_action (hJ : SenMatrixOnTorsionFibre p) (hp : 3 ≤ p) {d e R : ℕ} {act c up U T} (hB : Bare p d e R act c up U T)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (H : Subgroup (padicInertiaSubgroup p)) {m : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p])
    (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p]) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hinj : Function.Injective E.mulVec) (hTE : T.map (evZ p ζ) * E = 0)
    (hcol : ∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j) (a : Matrix (Fin R) (Fin m) ℂ_[p])
    (ha : ∀ σ ∈ H, ∀ y : Fin m → ℂ_[p], ∃ b, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (a.mulVec y) -
      a.mulVec ((cc σ).mulVec fun j => σ • y j) = E.mulVec b) (y : Fin m → ℂ_[p]) : ∃ b, a.mulVec y = E.mulVec b := by
  obtain ⟨⟨H0, v, w, hH0, hv⟩, h2⟩ := hJ hp d e R act c up U T hB ζ hζ
  have hT := fun l => (hv l).2.1
  have hv' := fun l => (hv l).2.2
  have hH' : IsOpen ((H ⊓ H0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hH0
  have hle := le_span_fixed_vectors_of_stable₂ p (H ⊓ H0) (imageCoordinateSubmodule v E) (smul_mem_imageCoordinateSubmodule U ζ v w H H0 _ hT hv' E cc hTE hcol)
  let g := v.equivFun.toLinearMap ∘ₗ E.mulVecLin
  have hg : Function.Injective g := v.equivFun.injective.comp hinj
  have hsp : Submodule.span ℂ_[p] {f | f ∈ imageCoordinateSubmodule v E ∧ ∀ σ ∈ H ⊓ H0, ∀ y, σ • f y = f y} ≤
      Submodule.map g ((LinearMap.range E.mulVecLin).comap a.mulVecLin) := by
    rw [Submodule.span_le]
    rintro u ⟨hu, hfix⟩
    obtain ⟨x, rfl⟩ := (mem_imageCoordinateSubmodule v E u).1 hu
    refine ⟨x, ?_, rfl⟩
    have h1 : ∀ σ ∈ H ⊓ H0, (cc σ).mulVec (fun j => σ • x j) = x := by
      intro σ hσ
      apply hinj
      apply v.equivFun.injective
      rw [← fib_E U ζ σ E (cc σ) (hcol σ hσ.1), equivFun_fib_mulVec U ζ v w H0 _ hT hv' E hTE σ hσ.2 x]
      funext y
      exact hfix σ hσ y
    obtain ⟨b, hb⟩ := (h2 (H ⊓ H0) m E cc hH' hinj hTE fun σ hσ => hcol σ hσ.1).1 (a.mulVec x) fun σ hσ => by
      have := ha σ hσ.1 x
      rwa [h1 σ hσ] at this
    exact ⟨b, hb.symm⟩
  obtain ⟨x, ⟨b, hb⟩, hxa⟩ := hsp (hle ((mem_imageCoordinateSubmodule v E _).2 ⟨y, rfl⟩))
  rw [← hg hxa]
  exact ⟨b, hb.symm⟩

end
end AbsoluteGrothendieck.TransportRankOne.Fl
