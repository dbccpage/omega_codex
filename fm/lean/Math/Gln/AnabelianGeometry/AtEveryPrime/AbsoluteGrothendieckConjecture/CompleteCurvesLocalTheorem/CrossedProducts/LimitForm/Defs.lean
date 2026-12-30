import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def VisibleCurvePoints₃AtEveryPrime (Φ : FamAtEveryPrime A) (t l : ℕ) (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] : Set (Φ.J l → Ω) :=
  {y | ∃ y0, (Φ.zt t l).IsVisiblePoint₂ y0 ∧ Spec p y0 fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j}

def IsLimitForm₄AtEveryPrime (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1)) : Prop :=
  Ch ≠ 0 ∧ HasAlgebraicCoefficients p Ch ∧ (∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m))) ∧
    ∀ᶠ t in NonprincipalUltrafilter, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ (Cht t) ∧
      ∀ y : Φ.J l → Ω, y ≠ 0 → (Supp p (Cht t) y ↔ y ∈ VisibleCurvePoints₃AtEveryPrime Φ t l Ω)

theorem limitForm_splits_on_hyperplanes₃_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (Cht : ℕ → BigradedPolynomial p ((Φ.M l).d + 1))
    (h : IsLimitForm₄AtEveryPrime Φ l δ Ch Cht) : SplitsOnHyperplanes p (Φ.C 0) δ Ch :=
  (hI.lim (hyperfilter ℕ) (Φ.C 0) ((Φ.M l).d + 1) δ Cht Ch (Φ.z 0).G.io_norm
    (h.2.2.2.mono fun _ ht => (ht (Φ.C 0)).1) h.1 h.2.2.1).1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem exponent_baseIndex_eq_zero_atEveryPrime (Φ : ApAtEveryPrime A) (t : ℕ) : ∀ l b, Φ.e t l (Φ.ι0 l b) = 0
  | 0, b => Φ.e0 t b
  | l + 1, b => by
    change Φ.e t (l + 1) ((Φ.s l).ι (Φ.ι0 l b)) = 0
    rw [Φ.eι]
    exact exponent_baseIndex_eq_zero_atEveryPrime Φ t l b

theorem yy_largeWeight_atEveryPrime (Φ : ApAtEveryPrime A) (t : ℕ) : ∀ l j, j ∉ Set.range (Φ.ι0 l) → t ≤ Φ.e t l j
  | 0, j, h => absurd ⟨j, rfl⟩ h
  | l + 1, j, h => by
    by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨j', rfl⟩ := hj
      rw [Φ.eι]
      refine yy_largeWeight_atEveryPrime Φ t l j' fun ⟨b, hb⟩ => h ⟨b, ?_⟩
      change (Φ.s l).ι (Φ.ι0 l b) = _
      rw [hb]
    · exact Φ.big t l j hj

def baseHyperplane₂AtEveryPrime (Φ : FamAtEveryPrime A) (l : ℕ) (i : Φ.J l) : Φ.C 0 :=
  ∑ b, (Φ.z 0).G.θ b * algebraMap ℂ_[p] (Φ.C 0) ((Pi.single (Φ.ι0 l b) (1 : ℂ_[p]) : Φ.J l → ℂ_[p]) i)

theorem sum_baseHyperplane_mul₂_atEveryPrime (Φ : FamAtEveryPrime A) (l : ℕ) (y : Φ.J l → Φ.C 0) :
    ∑ i, baseHyperplane₂AtEveryPrime Φ l i * y i = ∑ b, (Φ.z 0).G.θ b * y (Φ.ι0 l b) := by
  simp only [baseHyperplane₂AtEveryPrime, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (Φ.ι0 l b)]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · simp

theorem form_at_baseHyperplane_ne_zero_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) (δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hB : ∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p Ch y → ∃ j, y (Φ.ι0 l j) ≠ 0) :
    polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0 := by
  have h := (hI.pts (Φ.C 0) ((Φ.M l).d + 1) δ Ch hF).2.2.1 ((Φ.M 0).d + 1)
    (fun b => (Pi.single (Φ.ι0 l b) (1 : ℂ_[p]) : Φ.J l → ℂ_[p])) (Φ.z 0).G.θ (gaussField_algebraicIndependent_theta (Φ.z 0).G) ?_
  · exact h
  intro y hS h0
  by_contra hne
  obtain ⟨j, hj⟩ := hB y hne hS
  apply hj
  have := h0 j
  simpa [ap, Pi.single_apply] using this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chowForm_splits_on_hyperplanes_atEveryPrime (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} (hG : G0AtEveryPrime X) (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) (hM : M.IsFull) (h3 : L1.N3AtEveryPrime X M.V)
    (hz : z.Level) :
    ∃ δ Ch, δ < M.R ∧ (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
      ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 → (Supp p Ch y' ↔ ∃ y0, z.IsVisiblePoint₂ y0 ∧ Spec p y0 y')) ∧
      (∀ y, z.IsVisiblePoint₂ y → ∑ j, z.G.θ j * y j = 0) ∧
      ∀ (σ : padicAbsGaloisGroup p) (γ : z.G.CC ≃+* z.G.CC), (∀ a, γ (z.G.io a) = z.G.io (σ • a)) → (∀ j, γ (z.G.θ j) = z.G.θ j) →
        (∀ y, z.IsVisiblePoint₂ y → z.IsVisiblePoint₂ fun j => γ (y j)) → (∀ y, z.IsVisiblePoint₂ y → z.IsVisiblePoint₂ fun j => γ.symm (y j)) →
        ∃ c : ℂ_[p], ∀ d, σ • Ch.coeff d = c * Ch.coeff d := by
  obtain ⟨δ, Ch, hδ, hC, hsw, hU, hΩ⟩ := hI.chow X hG.2.2 M z hM h3 hz
  obtain ⟨c, y, hc, hvis, hun, heq⟩ := hC.2.2
  have hne' : polynomialInSecondVariables p Ch z.G.θ ≠ 0 := by rw [heq]; exact linProd_ne_zero₂ c y hc fun i => (hvis i).1
  have hne : Ch ≠ 0 := by
    intro h0
    rw [h0] at hne'
    exact hne' (by simp [polynomialInSecondVariables])
  have hF : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
      ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 → (Supp p Ch y' ↔ ∃ y0, z.IsVisiblePoint₂ y0 ∧ Spec p y0 y') :=
    fun Ω _ _ _ => hI.link Ω (M.d + 1) δ Ch {y' | ∃ y0, z.IsVisiblePoint₂ y0 ∧ Spec p y0 y'} hne hC.1 hsw
      fun t ht => (hΩ Ω t).2 ht
  refine ⟨δ, Ch, hδ, hF, fun y' hy' => ?_, fun σ γ h1 h2 h3 h4 => ?_⟩
  · exact (((hI.pts z.G.CC _ δ Ch (hF _).1).2.1 _ c y hne' heq y' hy'.1).1 (hun y' hy').exists).1
  · obtain ⟨-, c', h⟩ := hU δ _ (isChow_map_galoisExtendCompletion₂_atEveryPrime z δ Ch hC σ γ h1 h2 h3 h4)
    refine ⟨c', fun d => ?_⟩
    have h5 := congrArg (MvPolynomial.coeff d) h
    rwa [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_C_mul] at h5

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem isAlgebraic_of_mem_support_baseHyperplane_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hnz : polynomialInSecondVariables p Ch (baseHyperplane₂AtEveryPrime Φ l) ≠ 0) (y : Φ.J l → Φ.C 0) (hS : Supp p Ch y)
    (hH : ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0) (j0 : Φ.J l) (h1 : y j0 = 1) :
    ∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j) := by
  classical
  have hth : ∀ i, baseHyperplane₂AtEveryPrime Φ l i ∈ (Φ.z 0).G.FF := fun i =>
    Subfield.sum_mem _ fun b _ => Subfield.mul_mem _ (gaussField_theta_mem₂ _ b) (io_mem_gaussField _ _)
  obtain ⟨c, ys, hcy, -⟩ := hF.2.2.2 (baseHyperplane₂AtEveryPrime Φ l) hnz
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at h1
    exact zero_ne_one h1
  obtain ⟨i, la, hla⟩ := ((hI.pts (Φ.C 0) _ δ Ch hF).2.1 (baseHyperplane₂AtEveryPrime Φ l) c ys hnz hcy y hy0).2
    ⟨by rw [sum_baseHyperplane_mul₂_atEveryPrime]; exact hH, hS⟩
  have hyj : ∀ j, y j = la * ys i j := fun j => by rw [hla]; rfl
  have hk : ys i j0 ≠ 0 := by
    intro h
    have h2 := hyj j0
    rw [h1, h, mul_zero] at h2
    exact one_ne_zero h2
  have hla' : la = 1 / ys i j0 := eq_one_div_of_mul_eq_one_left (by rw [← hyj, h1])
  intro j
  have h3 : y j = ys i j / ys i j0 := by rw [hyj, hla']; ring
  rw [h3]
  exact linearFactor_ratio_isAlgebraicOverSubfield _ c ys _ (chAt_mem_range_map_gaussField₂ _ Ch _ hth) hcy hnz i j j0 hk

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_ultralimit_form_atEveryPrime (hI : InAtEveryPrime p) (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (hK : FiniteDimensional ℚ_[p] K)
    (n R : ℕ) (δt : ℕ → ℕ) (Cht : ℕ → BigradedPolynomial p n) (h1 : ∀ t, δt t < R) (h2 : ∀ t, IsBihomogeneous₂ p (δt t) (Cht t))
    (h3 : ∀ t, ∃ m, (Cht t).coeff m = 1) (h4 : ∀ t m, ‖(Cht t).coeff m‖ ≤ 1)
    (h5 : ∀ t m, ∃ a ∈ K, (Cht t).coeff m = algebraMap (PadicAlgCl p) ℂ_[p] a) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p n), (∀ᶠ t in NonprincipalUltrafilter, δt t = δ) ∧ Ch ≠ 0 ∧ HasAlgebraicCoefficients p Ch ∧
      ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (Ch.coeff m)) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_eventually_eq_of_eventually_mem_finite (Set.Iio R) (Set.finite_Iio R) δt (Eventually.of_forall h1)
  choose a haK ha using h5
  choose mt hmt using h3
  have hc : Continuous (algebraMap (PadicAlgCl p) ℂ_[p]) :=
    (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicAlgCl₃).continuous
  have hl : ∀ m, ∃ a0 ∈ K, Tendsto (fun t => a t m) NonprincipalUltrafilter (𝓝 a0) := fun m =>
    hI.cpt (hyperfilter ℕ) K (fun t => a t m) 1 hK (Eventually.of_forall fun t =>
      ⟨haK t m, by rw [← norm_algebraMap_padicAlgCl₃, ← ha]; exact h4 t m⟩)
  choose a0 _ ha0 using hl
  have hl2 : ∀ m, Tendsto (fun t => (Cht t).coeff m) NonprincipalUltrafilter (𝓝 (algebraMap (PadicAlgCl p) ℂ_[p] (a0 m))) := fun m => by
    simp only [ha]
    exact (hc.tendsto _).comp (ha0 m)
  have hS := finite_bidegree_monomials n δ
  have hz : ∀ m, m ∉ hS.toFinset → algebraMap (PadicAlgCl p) ℂ_[p] (a0 m) = 0 := fun m hm => by
    refine tendsto_nhds_unique (hl2 m) (tendsto_const_nhds.congr' (hδ.mono fun t ht => ?_))
    by_contra hne
    have h6 := h2 t (Ne.symm hne)
    rw [ht] at h6
    exact hm (hS.mem_toFinset.2 h6)
  have hco : ∀ m, (∑ d ∈ hS.toFinset, MvPolynomial.monomial d (algebraMap (PadicAlgCl p) ℂ_[p] (a0 d)) : BigradedPolynomial p n).coeff m =
      algebraMap (PadicAlgCl p) ℂ_[p] (a0 m) := fun m => by
    simp only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hz m h).symm
  obtain ⟨m0, hm0⟩ := exists_eventually_eq_of_eventually_mem_finite _ hS mt (hδ.mono fun t ht => by
    have h6 := h2 t (d := mt t) (by (first | (unfold MvPolynomial.coeff at *; (rw [hmt])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [hmt])) | ((first | rewrite [hmt] | (unfold MvPolynomial.coeff; rewrite [hmt]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [hmt]) | (have hh_ := hmt; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @hmt; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [hmt] | simp only [hmt] | skip); (try with_reducible rfl))); exact one_ne_zero)
    rw [ht] at h6
    exact h6)
  refine ⟨δ, _, hδ, fun h0 => ?_, fun m => ⟨a0 m, hco m⟩, fun m => by rw [hco]; exact hl2 m⟩
  have h7 : algebraMap (PadicAlgCl p) ℂ_[p] (a0 m0) = 1 :=
    tendsto_nhds_unique (hl2 m0) (tendsto_const_nhds.congr' (hm0.mono fun t ht => by rw [← ht]; exact (hmt t).symm))
  rw [← hco, h0] at h7
  simp at h7

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_unscaled_curve_form_atEveryPrime (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (l t : ℕ) :
    ∃ δ Ch, δ < (Φ.M l).R ∧ (∃ m, Ch.coeff m = 1) ∧ (∀ m, ‖Ch.coeff m‖ ≤ 1) ∧
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ Ch ∧
        ∀ y : Φ.J l → Ω, y ≠ 0 → (Supp p Ch y ↔ y ∈ VisibleCurvePoints₃AtEveryPrime Φ t l Ω)) ∧
      ∀ (σ : padicAbsGaloisGroup p) (γ : Φ.C l ≃+* Φ.C l), (∀ a, γ ((Φ.z l).G.io a) = (Φ.z l).G.io (σ • a)) →
        (∀ j, γ ((Φ.z l).G.θ j) = (Φ.z l).G.θ j) →
        (∀ y, (Φ.zt t l).IsVisiblePoint₂ y → (Φ.zt t l).IsVisiblePoint₂ fun j => γ (y j)) →
        (∀ y, (Φ.zt t l).IsVisiblePoint₂ y → (Φ.zt t l).IsVisiblePoint₂ fun j => γ.symm (y j)) → ∀ d, σ • Ch.coeff d = Ch.coeff d := by
  classical
  obtain ⟨δ, Ch0, hδ, hF, -, hσ⟩ := chowForm_splits_on_hyperplanes_atEveryPrime hI hG (Φ.M l) (Φ.zt t l) (Φ.full l) (Φ.n3 l) (Φ.lev t l)
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set u : Φ.J l → ℂ_[p] := fun j => ((p : ℂ_[p]) ^ Φ.e t l j)⁻¹ with hu_def
  have hu : ∀ j, u j ≠ 0 := fun j => inv_ne_zero (pow_ne_zero _ hp)
  have hF1 : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω], SplitsOnHyperplanes p Ω δ (diagonalRescale u Ch0) :=
    fun Ω _ _ _ => chF_diagonalRescale u hu Ω δ Ch0 (hF Ω).1
  have hne : diagonalRescale u Ch0 ≠ 0 := (hF1 ℂ_[p]).1
  obtain ⟨d0, hd0⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.1 hne
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image (diagonalRescale u Ch0).support
    (fun m => ‖(diagonalRescale u Ch0).coeff m‖) ⟨d0, CompatibilityTheory.MvPolynomial.mem_support_iff.2 hd0⟩
  have hc0 : (diagonalRescale u Ch0).coeff m0 ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm0
  refine ⟨δ, MvPolynomial.C ((diagonalRescale u Ch0).coeff m0)⁻¹ * diagonalRescale u Ch0, hδ,
    ⟨m0, by rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0]⟩, fun m => ?_, fun Ω _ _ _ =>
    ⟨chF_C_mul _ (inv_ne_zero hc0) Ω δ _ (hF1 Ω), fun y hy => ?_⟩, fun σ γ g1 g2 g3 g4 d => ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, norm_mul, norm_inv]
    by_cases hm : m ∈ (diagonalRescale u Ch0).support
    · rw [inv_mul_le_iff₀ (norm_pos_iff.2 hc0), mul_one]
      exact hmax m hm
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, norm_zero, mul_zero]
      exact zero_le_one
  · rw [supp_C_mul_iff₂ _ (inv_ne_zero hc0), supp_diagonalRescale_iff u hu]
    have e : (fun j => y j / algebraMap ℂ_[p] Ω (u j)) =
        fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j := by
      funext j
      simp only [hu_def, map_inv₀, div_inv_eq_mul, mul_comm]
    rw [e]
    have hy' : (fun j => algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j) ≠ 0 := by
      intro h0
      apply hy
      funext j
      have h1 : algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) * y j = 0 := congrFun h0 j
      have h2 : algebraMap ℂ_[p] Ω ((p : ℂ_[p]) ^ Φ.e t l j) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective]; exact pow_ne_zero _ hp
      exact (mul_eq_zero.1 h1).resolve_left h2
    exact (hF Ω).2 _ hy'
  · obtain ⟨c, hc⟩ := hσ σ γ g1 g2 g3 g4
    have h1 : ∀ m, σ • (diagonalRescale u Ch0).coeff m = c * (diagonalRescale u Ch0).coeff m := fun m => by
      rw [yy_sub_coeff, Dc.padicAbsGalois_smul_mul₂, hc]
      have h2 : σ • (m.prod fun v k => u (Sum.elim id id v) ^ k) = m.prod fun v k => u (Sum.elim id id v) ^ k := by
        change galoisExtendCompletion σ _ = _
        rw [map_finsuppProd]
        simp only [hu_def, map_pow, map_inv₀, map_natCast]
      rw [h2]
      ring
    have hcn : c ≠ 0 := by
      intro h0
      have h2 := h1 m0
      rw [h0, zero_mul] at h2
      exact hc0 ((map_eq_zero (galoisExtendCompletion σ)).1 h2)
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, Dc.padicAbsGalois_smul_mul₂, Dc.padicAbsGalois_smul_inv, h1, h1]
    field_simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Yy

end
