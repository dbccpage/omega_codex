import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.ExponentialBasisMatrix

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {U : Type} {n : ℕ}

def cmV (l : Filter U) (t0 : U) {r : ℝ} (hr : 0 < r) : Subring (U → PowerSeries CC) where
  carrier := {g | (∀ t, Conv r (g t)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, Bd r ε (g t - g t0)}
  zero_mem' := ⟨fun _ => conv_zero, fun ε hε => .of_forall fun t => by simpa using bd_zero hε.le⟩
  one_mem' := ⟨fun _ => conv_one, fun ε hε => .of_forall fun t => by simpa using bd_zero hε.le⟩
  neg_mem' := fun {g} hg => ⟨fun t => conv_neg (hg.1 t), fun ε hε => (hg.2 ε hε).mono fun t ht => by
    have := bd_neg ht
    rwa [show -(g t - g t0) = (-g) t - (-g) t0 by simp only [Pi.neg_apply]; ring] at this⟩
  add_mem' := fun {f g} hf hg => ⟨fun t => conv_add hr.le (hf.1 t) (hg.1 t), fun ε hε =>
    ((hf.2 ε hε).and (hg.2 ε hε)).mono fun t ht => by
      have := bd_add hr.le ht.1 ht.2
      rwa [show f t - f t0 + (g t - g t0) = (f + g) t - (f + g) t0 by simp only [Pi.add_apply]; ring] at this⟩
  mul_mem' := fun {f g} hf hg => ⟨fun t => conv_mul hr.le (hf.1 t) (hg.1 t), fun ε hε => by
    obtain ⟨a, ha, ha'⟩ := conv_bd (hf.1 t0)
    obtain ⟨b, hb, hb'⟩ := conv_bd (hg.1 t0)
    filter_upwards [hf.2 (ε / b) (by positivity), hg.2 (ε / a) (by positivity), hg.2 b hb] with t h1 h2 h3
    have h4 : Bd r b (g t) := by simpa using bd_add hr.le h3 hb'
    have h5 := bd_mul hr.le h1 h4
    have h6 := bd_mul hr.le ha' h2
    rw [div_mul_cancel₀ _ hb.ne'] at h5
    rw [mul_div_cancel₀ _ ha.ne'] at h6
    have := bd_add hr.le h5 h6
    rwa [show (f t - f t0) * g t + f t0 * (g t - g t0) = (f * g) t - (f * g) t0 by
      simp only [Pi.mul_apply]; ring] at this⟩

variable {l : Filter U} {t0 : U} {r : ℝ} (hr : 0 < r)

theorem const_X_mem_continuousFamilies : (fun _ => (PowerSeries.X : PowerSeries CC)) ∈ cmV l t0 hr :=
  ⟨fun _ => conv_X, fun ε hε => .of_forall fun t => by simpa using bd_zero hε.le⟩
theorem C_mem_continuousFamilies {c : U → CC} (hc : Tendsto c l (𝓝 (c t0))) : (fun t => PowerSeries.C (c t)) ∈ cmV l t0 hr :=
  ⟨fun _ => conv_C _, fun ε hε => ((Metric.tendsto_nhds.1 hc) ε hε).mono fun t ht => by
    rw [← map_sub]
    exact bd_mono (bd_C _) (by rw [← dist_eq_norm]; exact ht.le)⟩
theorem derivative_mem_continuousFamilies {g : U → PowerSeries CC} (hg : g ∈ cmV l t0 hr) :
    (fun t => PowerSeries.derivative (R := CC) (g t)) ∈ cmV l t0 hr :=
  ⟨fun t => conv_deriv hr (hg.1 t), fun ε hε => (hg.2 (ε * r) (by positivity)).mono fun t ht => by
    have := bd_deriv hr ht
    rwa [mul_div_cancel_right₀ _ hr.ne', map_sub] at this⟩
theorem mem_continuousFamilies_of_X_mul {g : U → PowerSeries CC} (hg : (fun t => PowerSeries.X * g t) ∈ cmV l t0 hr) : g ∈ cmV l t0 hr :=
  ⟨fun t => conv_divX hr (hg.1 t), fun ε hε => (hg.2 (ε * r) (by positivity)).mono fun t ht => by
    have := bd_divX (f := g t - g t0) hr (by rw [mul_sub]; exact ht)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this⟩

def cmW (l : Filter U) (t0 : U) {r : ℝ} (hr : 0 < r) : Subring (U → PowerSeries CC) where
  carrier := {g | g ∈ cmV l t0 hr ∧ ∀ᶠ t in l, PowerSeries.constantCoeff (g t) = PowerSeries.constantCoeff (g t0)}
  zero_mem' := ⟨zero_mem _, .of_forall fun _ => rfl⟩
  one_mem' := ⟨one_mem _, .of_forall fun _ => rfl⟩
  neg_mem' := fun hg => ⟨neg_mem hg.1, hg.2.mono fun t ht => by simp only [Pi.neg_apply, map_neg, ht]⟩
  add_mem' := fun hf hg => ⟨add_mem hf.1 hg.1, (hf.2.and hg.2).mono fun t ht => by
    simp only [Pi.add_apply, map_add, ht.1, ht.2]⟩
  mul_mem' := fun hf hg => ⟨mul_mem hf.1 hg.1, (hf.2.and hg.2).mono fun t ht => by
    simp only [Pi.mul_apply, map_mul, ht.1, ht.2]⟩

def cmT (y : U → Fin n → CC) (S : Subring (U → PowerSeries CC)) : Subring (U → PowerSeries CC) where
  carrier := {f | ∃ m : Fin n → Fin n → U → PowerSeries CC, (∀ a b, m a b ∈ S) ∧
    ∀ t b, f t * es (y t b) = ∑ a, es (y t a) * m a b t}
  zero_mem' := ⟨0, fun _ _ => zero_mem _, fun t b => by simp⟩
  one_mem' := ⟨fun a b => if a = b then 1 else 0, fun a b => by dsimp only; split_ifs; exacts [one_mem _, zero_mem _],
    fun t b => by simp [ite_apply]⟩
  neg_mem' := by
    rintro f ⟨m, h1, h2⟩
    exact ⟨-m, fun a b => neg_mem (h1 a b), fun t b => by simp [h2]⟩
  add_mem' := by
    rintro f g ⟨m, h1, h2⟩ ⟨m', h1', h2'⟩
    exact ⟨m + m', fun a b => add_mem (h1 a b) (h1' a b), fun t b => by
      simp [h2, h2', add_mul, mul_add, Finset.sum_add_distrib]⟩
  mul_mem' := by
    rintro f g ⟨m, h1, h2⟩ ⟨m', h1', h2'⟩
    refine ⟨fun a b => ∑ c, m a c * m' c b, fun a b => sum_mem fun c _ => mul_mem (h1 a c) (h1' c b), fun t b => ?_⟩
    simp only [Pi.mul_apply, Finset.sum_apply, mul_assoc, h2', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

variable {y : U → Fin n → CC}

theorem mem_normalFormFamilies_of_mem {S : Subring (U → PowerSeries CC)} {g : U → PowerSeries CC} (hg : g ∈ S) : g ∈ cmT y S :=
  ⟨fun a b => if a = b then g else 0, fun a b => by dsimp only; split_ifs; exacts [hg, zero_mem _],
    fun t b => by simp [ite_apply, mul_comm]⟩
theorem normalFormFamilies_mono {S S' : Subring (U → PowerSeries CC)} (h : S ≤ S') : cmT y S ≤ cmT y S' :=
  fun _ ⟨m, h1, h2⟩ => ⟨m, fun a b => h (h1 a b), h2⟩
theorem X_mul_mem_normalFormFamilies {f : U → PowerSeries CC} (hf : f ∈ cmT y (cmV l t0 hr)) :
    (fun t => PowerSeries.X * f t) ∈ cmT y (cmW l t0 hr) := by
  obtain ⟨m, h1, h2⟩ := hf
  refine ⟨fun a b t => PowerSeries.X * m a b t, fun a b => And.intro ?_ ?_, fun t b => ?_⟩
  · exact (cmV l t0 hr).mul_mem (const_X_mem_continuousFamilies hr) (h1 a b)
  · exact .of_forall fun t => by simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  rw [mul_assoc, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring
theorem derivative_mem_normalFormFamilies (hy : ∀ a, Tendsto (fun t => y t a) l (𝓝 (y t0 a))) {f : U → PowerSeries CC}
    (hf : f ∈ cmT y (cmV l t0 hr)) : (fun t => PowerSeries.derivative (R := CC) (f t)) ∈ cmT y (cmV l t0 hr) := by
  obtain ⟨m, h1, h2⟩ := hf
  refine ⟨fun a b t => PowerSeries.derivative (R := CC) (m a b t) + PowerSeries.C (y t a - y t b) * m a b t,
    fun a b => add_mem (derivative_mem_continuousFamilies hr (h1 a b)) (mul_mem (C_mem_continuousFamilies hr (c := fun t => y t a - y t b) ((hy a).sub (hy b)))
      (h1 a b)), fun t b => ?_⟩
  have hD := congrArg (PowerSeries.derivative (R := CC)) (h2 t b)
  rw [map_sum] at hD
  simp only [Derivation.leibniz, exponentialBasis_derivative_es, smul_eq_mul] at hD
  have : ∑ a, es (y t a) * (PowerSeries.derivative (R := CC) (m a b t) + PowerSeries.C (y t a - y t b) * m a b t) =
      ∑ a, (es (y t a) * PowerSeries.derivative (R := CC) (m a b t) + m a b t * (PowerSeries.C (y t a) * es (y t a))) -
        PowerSeries.C (y t b) * ∑ a, es (y t a) * m a b t := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this, ← hD, ← h2]
  ring
theorem mem_normalFormFamilies_of_X_mul (hI : ∀ t, cmInd (y t) r) {f : U → PowerSeries CC}
    (hN : ∀ t b, ∃ g : Fin n → PowerSeries CC, (∀ a, Conv r (g a)) ∧ f t * es (y t b) = ∑ a, es (y t a) * g a)
    (hf : (fun t => PowerSeries.X * f t) ∈ cmT y (cmV l t0 hr)) : f ∈ cmT y (cmV l t0 hr) := by
  obtain ⟨m, h1, h2⟩ := hf
  choose g g1 g2 using hN
  refine ⟨fun a b t => g t b a, fun a b => mem_continuousFamilies_of_X_mul hr ?_, g2⟩
  have : (fun t => PowerSeries.X * g t b a) = m a b := funext fun t =>
    congrFun (eq_of_sum_es_mul_eq (hI t) hr.le (g := fun a => PowerSeries.X * g t b a) (g' := fun a => m a b t)
      (fun a => conv_mul hr.le conv_X (g1 t b a)) (fun a => (h1 a b).1 t) (by
        rw [← h2, mul_assoc, g2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring)) a
  rw [this]; exact h1 a b

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
