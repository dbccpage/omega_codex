import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev pureTensor₃ ArchimedeanFourierTransform₂ Ff FT RapidDecayWithFourier Rap act ad iT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsFiniteSumOfPureTensors (Φ : AdelicRowVector K ι → ℂ) : Prop := ∀ P : (AdelicRowVector K ι → ℂ) → Prop, P 0 →
  (∀ (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) b Ψ, FiniteSchwartzBruhat b → P Ψ → P (pureTensor₃ a b + Ψ)) → P Φ
theorem IsFiniteSumOfPureTensors.zero : IsFiniteSumOfPureTensors (0 : AdelicRowVector K ι → ℂ) := fun _ h _ => h
theorem IsFiniteSumOfPureTensors.cons {Ψ : AdelicRowVector K ι → ℂ} (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b} (hb : FiniteSchwartzBruhat b) (h : IsFiniteSumOfPureTensors Ψ) : IsFiniteSumOfPureTensors (pureTensor₃ a b + Ψ) :=
  fun P h0 h1 => h1 a b Ψ hb (h P h0 h1)
theorem IsFiniteSumOfPureTensors.one (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b} (hb : FiniteSchwartzBruhat b) : IsFiniteSumOfPureTensors (pureTensor₃ a b) := by
  simpa using IsFiniteSumOfPureTensors.cons a hb IsFiniteSumOfPureTensors.zero
theorem IsFiniteSumOfPureTensors.add {Φ Ψ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) (h' : IsFiniteSumOfPureTensors Ψ) : IsFiniteSumOfPureTensors (Φ + Ψ) :=
  h (fun Φ => IsFiniteSumOfPureTensors (Φ + Ψ)) (by simpa using h') fun a b Θ hb ih => by rw [add_assoc]; exact IsFiniteSumOfPureTensors.cons a hb ih
theorem schwartzBruhat_zero : RapidDecayWithFourier (0 : AdelicRowVector K ι → ℂ) := by
  have h : FiniteSchwartzBruhat (0 : (ι → FiniteAdeles₄ K) → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  have := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor (0 : SchwartzMap (ArchimedeanRowVector K ι) ℂ) h
  have e : pureTensor₃ ((0 : SchwartzMap (ArchimedeanRowVector K ι) ℂ) : ArchimedeanRowVector K ι → ℂ) 0 = 0 := funext fun x => by simp [pureTensor₃]
  rwa [e] at this
theorem IsFiniteSumOfPureTensors.sb {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : RapidDecayWithFourier Φ :=
  h RapidDecayWithFourier schwartzBruhat_zero fun a b Ψ hb ih => (RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a hb).add ih
theorem IsFiniteSumOfPureTensors.ft {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : IsFiniteSumOfPureTensors (FT Φ) :=
  (h (fun Φ => RapidDecayWithFourier Φ ∧ IsFiniteSumOfPureTensors (FT Φ)) ⟨schwartzBruhat_zero, by
      have : FT (0 : AdelicRowVector K ι → ℂ) = 0 := funext fun y => by simp [FT]
      rw [this]; exact IsFiniteSumOfPureTensors.zero⟩ fun a b Ψ hb ih => ⟨(RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a hb).add ih.1, by
      rw [RankinSelbergTheory.adelicFourierTransform_add (RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a hb).1.int ih.1.1.int, RankinSelbergTheory.D.fourier_pure_tensor, ← RankinSelbergTheory.D.coe_schwartzFourierTransform₂]
      exact IsFiniteSumOfPureTensors.cons _ hb.ft ih.2⟩).2
theorem IsFiniteSumOfPureTensors.comp (e : ArchimedeanRowVector K ι ≃L[ℝ] ArchimedeanRowVector K ι) (f : (ι → FiniteAdeles₄ K) ≃ₜ (ι → FiniteAdeles₄ K)) {M : AdelicRowVector K ι → AdelicRowVector K ι}
    (h1 : ∀ p, inf (M p) = e (inf p)) (h2 : ∀ p, fin (M p) = f (fin p)) {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : IsFiniteSumOfPureTensors (Φ ∘ M) :=
  h (fun Φ => IsFiniteSumOfPureTensors (Φ ∘ M)) IsFiniteSumOfPureTensors.zero fun a b Ψ hb ih => by
    have hb' : FiniteSchwartzBruhat (b ∘ f) := ⟨hb.1.comp_continuous f.continuous, hb.2.comp_homeomorph f⟩
    have : (pureTensor₃ a b + Ψ) ∘ M = pureTensor₃ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e a) (b ∘ f) + Ψ ∘ M := funext fun p => by
      simp only [Function.comp, Pi.add_apply, pureTensor₃, h1, h2]; rfl
    rw [this]; exact IsFiniteSumOfPureTensors.cons _ hb' ih
def mV (u : ι → IdeleGroup₃ K) (p : AdelicRowVector K ι) : AdelicRowVector K ι := fun i => p i * ideleToAdele (u i)
def mCL (c : ι → ArchimedeanCompletionProduct K) : ArchimedeanRowVector K ι →L[ℝ] ArchimedeanRowVector K ι :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.mul ℝ (ArchimedeanCompletionProduct K)).flip (c i) ∘L ContinuousLinearMap.proj i
theorem vI_mul_vI_inv (u : IdeleGroup₃ K) : ideleToAdele u * ideleToAdele u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
def mE (u : ι → IdeleGroup₃ K) : ArchimedeanRowVector K ι ≃L[ℝ] ArchimedeanRowVector K ι := ContinuousLinearEquiv.equivOfInverse (mCL fun i => (ideleToAdele (u i)).1)
  (mCL fun i => (ideleToAdele (u i)⁻¹).1)
  (fun x => funext fun i => by
    show x i * (ideleToAdele (u i)).1 * (ideleToAdele (u i)⁻¹).1 = x i
    rw [mul_assoc, ← Prod.fst_mul, vI_mul_vI_inv]; simp)
  (fun x => funext fun i => by
    show x i * (ideleToAdele (u i)⁻¹).1 * (ideleToAdele (u i)).1 = x i
    rw [mul_assoc, ← Prod.fst_mul, mul_comm (ideleToAdele (u i)⁻¹), vI_mul_vI_inv]; simp)
def mH (u : ι → IdeleGroup₃ K) : (ι → FiniteAdeles₄ K) ≃ₜ (ι → FiniteAdeles₄ K) where
  toFun y i := y i * (ideleToAdele (u i)).2
  invFun y i := y i * (ideleToAdele (u i)⁻¹).2
  left_inv y := funext fun i => by
    show y i * (ideleToAdele (u i)).2 * (ideleToAdele (u i)⁻¹).2 = y i
    rw [mul_assoc, ← Prod.snd_mul, vI_mul_vI_inv]; simp
  right_inv y := funext fun i => by
    show y i * (ideleToAdele (u i)⁻¹).2 * (ideleToAdele (u i)).2 = y i
    rw [mul_assoc, ← Prod.snd_mul, mul_comm (ideleToAdele (u i)⁻¹), vI_mul_vI_inv]; simp
  continuous_toFun := continuous_pi fun i => (continuous_apply i).mul continuous_const
  continuous_invFun := continuous_pi fun i => (continuous_apply i).mul continuous_const
theorem IsFiniteSumOfPureTensors.mul (u : ι → IdeleGroup₃ K) {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : IsFiniteSumOfPureTensors (Φ ∘ mV u) :=
  IsFiniteSumOfPureTensors.comp (mE u) (mH u) (fun p => rfl) (fun p => rfl) h
def permCoordCLM (σ : Equiv.Perm ι) : ArchimedeanRowVector K ι →L[ℝ] ArchimedeanRowVector K ι := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
def pE (σ : Equiv.Perm ι) : ArchimedeanRowVector K ι ≃L[ℝ] ArchimedeanRowVector K ι := ContinuousLinearEquiv.equivOfInverse (permCoordCLM σ) (permCoordCLM σ⁻¹)
  (fun x => funext fun i => by simp [permCoordCLM]) (fun x => funext fun i => by simp [permCoordCLM])
def coordinatePermHomeomorph (σ : Equiv.Perm ι) : (ι → FiniteAdeles₄ K) ≃ₜ (ι → FiniteAdeles₄ K) where
  toFun y i := y (σ i)
  invFun y i := y (σ⁻¹ i)
  left_inv y := funext fun i => by simp
  right_inv y := funext fun i => by simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _
theorem IsFiniteSumOfPureTensors.perm (σ : Equiv.Perm ι) {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : IsFiniteSumOfPureTensors (Φ ∘ fun p i => p (σ i)) :=
  IsFiniteSumOfPureTensors.comp (pE σ) (coordinatePermHomeomorph σ) (fun p => rfl) (fun p => rfl) h
theorem isAdelicSchwartzBruhat_zero : IsAdelicSchwartzBruhat (0 : AdelicRowVector K ι → ℂ) := ⟨1, one_pos, by simp, by simp, fun b => by
  simpa using (contDiff_const (c := (0 : ℂ))), fun m N => ⟨0, fun a b => by
    have : (fun a => (0 : AdelicRowVector K ι → ℂ) (jn a b)) = fun _ => (0 : ℂ) := rfl
    rw [this]; simp⟩⟩
theorem isAdelicSchwartzBruhat_add {Φ Ψ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Ψ) : IsAdelicSchwartzBruhat (Φ + Ψ) := by
  obtain ⟨L, L0, s, pr, sm, d⟩ := h
  obtain ⟨L', L0', s', pr', sm', d'⟩ := h'
  refine ⟨L * L', mul_pos L0 L0', fun p e => ?_, fun a b c hc => ?_, fun b => (sm b).add (sm' b), fun m N => ?_⟩
  · by_cases c : Φ p = 0
    · have : Ψ p ≠ 0 := fun c' => e (by simp [c, c'])
      exact fun i => by
        have := s' p this i
        rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) this
    · exact fun i => by
        have := s p c i
        rw [Nat.cast_mul, mul_comm (L : FiniteAdeles₄ K), mul_assoc]; exact mul_mem (natCast_mem _ _) this
  · have e1 : (fun i => b i + ((L * L' : ℕ) : FiniteAdeles₄ K) * c i) = fun i => b i + (L : FiniteAdeles₄ K) * ((L' : FiniteAdeles₄ K) * c i) := by
      funext i; rw [Nat.cast_mul, mul_assoc]
    have e2 : (fun i => b i + ((L * L' : ℕ) : FiniteAdeles₄ K) * c i) = fun i => b i + (L' : FiniteAdeles₄ K) * ((L : FiniteAdeles₄ K) * c i) := by
      funext i; rw [Nat.cast_mul, mul_left_comm, mul_assoc]
    simp only [Pi.add_apply]
    rw [congrArg (fun z => Φ (jn a z)) e1, congrArg (fun z => Ψ (jn a z)) e2,
      pr a b _ fun i => mul_mem (natCast_mem _ _) (hc i), pr' a b _ fun i => mul_mem (natCast_mem _ _) (hc i)]
  · obtain ⟨C, hC⟩ := d m N
    obtain ⟨C', hC'⟩ := d' m N
    refine ⟨C + C', fun a b => ?_⟩
    have e : (fun a => (Φ + Ψ) (jn a b)) = (fun a => Φ (jn a b)) + fun a => Ψ (jn a b) := rfl
    rw [e, iteratedFDeriv_add_apply ((sm b).contDiffAt.of_le (by exact_mod_cast le_top))
      ((sm' b).contDiffAt.of_le (by exact_mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC a b) (hC' a b))
theorem isAdelicSchwartzBruhat_tensor₂ (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b} (hb : FiniteSchwartzBruhat b) : IsAdelicSchwartzBruhat (pureTensor₃ a b) := by
  obtain ⟨N, β, N0, β0, h⟩ := hb.lev
  obtain ⟨M, M0, hM⟩ := hb.inv
  refine ⟨N * M, mul_pos N0 M0, fun p e i => ?_, fun x y c hc => ?_, fun y => ?_, fun m n => ?_⟩
  · have := (h (fin p)).2 (right_ne_zero_of_mul e) i
    rw [Nat.cast_mul, mul_right_comm]; exact mul_mem this (natCast_mem _ _)
  · have : (fun i => y i + ((N * M : ℕ) : FiniteAdeles₄ K) * c i) = y + (M : FiniteAdeles₄ K) • fun i => (N : FiniteAdeles₄ K) * c i := by
      funext i; simp [Nat.cast_mul, mul_assoc, mul_left_comm]
    show a x * b _ = a x * b y
    rw [show fin (jn x fun i => y i + ((N * M : ℕ) : FiniteAdeles₄ K) * c i) = _ from this,
      hM _ (fun i => mul_mem (natCast_mem _ _) (hc i)) y]
  · show ContDiff ℝ ∞ fun x => a x * b y
    exact a.smooth'.mul contDiff_const
  · let f : Finset (ℕ × ℕ) := Finset.Iic (n, m)
    refine ⟨β * (2 ^ n * (f.sup fun q => SchwartzMap.seminorm ℝ q.1 q.2) a), fun x y => ?_⟩
    have e : (fun x => pureTensor₃ a b (jn x y)) = b y • (a : ArchimedeanRowVector K ι → ℂ) := funext fun x => mul_comm _ _
    have hs : ContDiffAt ℝ m (a : ArchimedeanRowVector K ι → ℂ) x := a.smooth'.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_const_smul_apply hs, norm_smul]
    have k := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, m)) (k := n) (n := m) le_rfl le_rfl a x
    have p : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg p.le, Real.rpow_natCast, mul_assoc, ← div_eq_mul_inv]
    refine mul_le_mul (h y).1 ((le_div_iff₀ (by positivity)).2 ?_) (norm_nonneg _) β0
    rw [mul_comm]; exact k
theorem IsFiniteSumOfPureTensors.isSchwartzBruhat₃ {Φ : AdelicRowVector K ι → ℂ} (h : IsFiniteSumOfPureTensors Φ) : IsAdelicSchwartzBruhat Φ :=
  h IsAdelicSchwartzBruhat isAdelicSchwartzBruhat_zero fun a b Ψ hb ih => isAdelicSchwartzBruhat_add (isAdelicSchwartzBruhat_tensor₂ a hb) ih
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev pureTensor₃ ArchimedeanFourierTransform₂ Ff FT RapidDecayWithFourier Rap act ad iT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem row {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) (y : ι → FiniteAdeles₄ K) : ∃ A : SchwartzMap (ArchimedeanRowVector K ι) ℂ, ∀ x, A x = Φ (jn x y) := by
  obtain ⟨L, L0, s, pr, sm, d⟩ := h
  refine ⟨⟨fun x => Φ (jn x y), sm y, fun k n => ?_⟩, fun x => rfl⟩
  obtain ⟨C, hC⟩ := d n k
  refine ⟨|C|, fun x => ?_⟩
  have p : 0 < 1 + ‖x‖ := by positivity
  have h1 := hC x y
  rw [Real.rpow_neg p.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h1
  have h2 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  calc _ ≤ ‖iteratedFDeriv ℝ n (fun a => Φ (jn a y)) x‖ * (1 + ‖x‖) ^ k := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C := h1
    _ ≤ |C| := le_abs_self C
theorem inv_mulN {L : ℕ} (h : 0 < L) : algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * (L : FiniteAdeles₄ K) = 1 := by
  rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast h.ne'), map_one]
def ScaledIntegralAdelicLattice (K : Type) [Field K] [NumberField K] (ι : Type) (L : ℕ) : AddSubgroup (ι → FiniteAdeles₄ K) where
  carrier := {y | ∀ i, algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * y i ∈ IntegralFiniteAdeles₃ K}
  zero_mem' i := by simp [zero_mem]
  add_mem' h h' i := by simpa [mul_add] using add_mem (h i) (h' i)
  neg_mem' h i := by simpa using neg_mem (h i)
theorem isOpen_Wl (L : ℕ) : IsOpen (ScaledIntegralAdelicLattice K ι L : Set (ι → FiniteAdeles₄ K)) := by
  have : (ScaledIntegralAdelicLattice K ι L : Set (ι → FiniteAdeles₄ K)) = ⋂ i, (fun y : ι → FiniteAdeles₄ K => algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * y i) ⁻¹' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
    ext y; simp [ScaledIntegralAdelicLattice]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_integralFiniteAdeles₄.preimage ((continuous_apply i).const_mul _)
theorem lev_coset {L : ℕ} (h : 0 < L) {y c : ι → FiniteAdeles₄ K} (hc : HasFiniteAdelicLevel L c) (e : y - c ∈ ScaledIntegralAdelicLattice K ι L) : HasFiniteAdelicLevel L y := fun i => by
  have h1 := mul_mem (mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) L) (natCast_mem (IntegralFiniteAdeles₃ K) L)) (e i)
  have h2 : ((L : FiniteAdeles₄ K) * L) * (algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * (y - c) i) = L * (y i - c i) := by
    rw [mul_assoc, ← mul_assoc (L : FiniteAdeles₄ K) (algebraMap _ _ _), mul_comm (L : FiniteAdeles₄ K) (algebraMap _ _ _), inv_mulN h, one_mul]; rfl
  rw [h2] at h1
  have := add_mem h1 (hc i)
  rwa [← mul_add, sub_add_cancel] at this
theorem Sch.fs {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) : IsFiniteSumOfPureTensors Φ := by
  have h' := h
  obtain ⟨L, L0, s, pr, sm, d⟩ := h'
  let W := ScaledIntegralAdelicLattice K ι L
  have : DiscreteTopology ((ι → FiniteAdeles₄ K) ⧸ W) := QuotientAddGroup.discreteTopology (isOpen_Wl L)
  let mk : (ι → FiniteAdeles₄ K) → (ι → FiniteAdeles₄ K) ⧸ W := QuotientAddGroup.mk
  have mkc : Continuous mk := continuous_quotient_mk'
  have fin' : (mk '' {y | HasFiniteAdelicLevel L y}).Finite := ((RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel L0).image mkc).finite_of_discrete
  have key : ∀ q : (ι → FiniteAdeles₄ K) ⧸ W, ∃ A : SchwartzMap (ArchimedeanRowVector K ι) ℂ, ∀ x, A x = Φ (jn x q.out) := fun q => row h _
  choose A hA using key
  let ind : (ι → FiniteAdeles₄ K) ⧸ W → (ι → FiniteAdeles₄ K) → ℂ := fun q y => if mk y = q then 1 else 0
  have hind : ∀ q ∈ fin'.toFinset, FiniteSchwartzBruhat (ind q) := fun q hq => by
    obtain ⟨c, hc, rfl⟩ := fin'.mem_toFinset.1 hq
    refine ⟨(IsLocallyConstant.of_discrete (fun z => if z = mk c then (1 : ℂ) else 0)).comp_continuous mkc,
      HasCompactSupport.intro (RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel L0) fun y hy => ?_⟩
    by_contra e
    have e' : mk y = mk c := by by_contra n; exact e (by simp [ind, n])
    exact hy (lev_coset L0 hc (by have := QuotientAddGroup.eq.1 e'.symm; rwa [neg_add_eq_sub] at this))
  have hs : Φ = ∑ q ∈ fin'.toFinset, pureTensor₃ (A q) (ind q) := funext fun p => by
    rw [Finset.sum_apply]
    simp only [pureTensor₃, hA, ind]
    have ep : p = jn (inf p) (fin p) := rfl
    by_cases m : mk (fin p) ∈ fin'.toFinset
    · rw [Finset.sum_eq_single_of_mem _ m fun q _ n => by simp [Ne.symm n]]
      simp only [if_true, mul_one]
      set q := mk (fin p)
      have e1 : mk q.out = q := QuotientAddGroup.out_eq' q
      have e2 : -q.out + fin p ∈ W := QuotientAddGroup.eq.1 e1
      have e3 : fin p = fun i => q.out i + (L : FiniteAdeles₄ K) * (algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹ * (-q.out + fin p) i) := funext fun i => by
        rw [← mul_assoc, mul_comm (L : FiniteAdeles₄ K), inv_mulN L0, one_mul]; simp
      conv_lhs => rw [ep, e3]
      exact pr _ _ _ e2
    · rw [Finset.sum_eq_zero fun q hq => ?_]
      · by_contra c
        exact m (fin'.mem_toFinset.2 ⟨_, s p c, rfl⟩)
      · have : mk (fin p) ≠ q := fun e => m (e ▸ hq)
        simp [this]
  rw [hs]
  exact Finset.sum_induction _ IsFiniteSumOfPureTensors (fun _ _ => IsFiniteSumOfPureTensors.add) IsFiniteSumOfPureTensors.zero fun q hq => IsFiniteSumOfPureTensors.one _ (hind q hq)
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev pureTensor₃ ArchimedeanFourierTransform₂ Ff FT RapidDecayWithFourier Rap act ad iT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
variable {K : Type} [Field K] [NumberField K]
def sp (p : V2 K) : V2 K := fun i => p (Equiv.swap 0 1 i)
theorem swapCoord_swapCoord (p : V2 K) : sp (sp p) = p := funext fun i => by simp [sp]
theorem sp0 (p : V2 K) : sp p 0 = p 1 := by simp [sp]
theorem sp1 (p : V2 K) : sp p 1 = p 0 := by simp [sp]
theorem swapFourier_apply (Φ : V2 K → ℂ) (p : V2 K) : swappedFourierTransform Φ p = FT Φ (sp p) := by
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [dotProduct, Fin.sum_univ_two, sp0, sp1]
  rw [add_comm, mul_comm (q 1)]
theorem sp_eq : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => AdeleRingProduct K) (Equiv.swap (0 : Fin 2) 1) : V2 K → V2 K) = sp :=
  funext fun p => funext fun i => by
    have : i = Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 i) := by simp
    conv_lhs => rw [this]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
theorem measurePreserving_swapCoord : MeasurePreserving (sp : V2 K → V2 K) (μV K (Fin 2)) (μV K (Fin 2)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin 2 => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)) (Equiv.swap (0 : Fin 2) 1)
  rw [sp_eq] at h; exact h
theorem measurableEmbedding_sp : MeasurableEmbedding (sp : V2 K → V2 K) := by
  rw [← sp_eq]; exact MeasurableEquiv.measurableEmbedding _
theorem FT_comp_sp (Ψ : V2 K → ℂ) (y : V2 K) : FT (Ψ ∘ sp) y = FT Ψ (sp y) := by
  have hd : ∀ x : V2 K, sp x ⬝ᵥ sp y = x ⬝ᵥ y := fun x => by
    simp only [dotProduct, Fin.sum_univ_two, sp0, sp1]; rw [add_comm]
  rw [FT, FT, ← (measurePreserving_swapCoord (K := K)).integral_comp measurableEmbedding_sp (fun x => Ψ x * χK K (x ⬝ᵥ sp y))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Function.comp, hd]
def dU {R : Type} [CommRing R] (a : Fin 2 → Rˣ) : GL (Fin 2) R :=
  ⟨diagonal fun i => (a i).val, diagonal fun i => ((a i)⁻¹).val, by rw [diagonal_mul_diagonal]; simp,
    by rw [diagonal_mul_diagonal]; simp⟩
theorem det_diagonalUnit {R : Type} [CommRing R] (a : Fin 2 → Rˣ) : GeneralLinearGroup.det (dU a) = a 0 * a 1 :=
  Units.ext (by simp [dU, GeneralLinearGroup.val_det_apply, det_diagonal, Fin.prod_univ_two])
def gd (u : Fin 2 → IdeleGroup₃ K) : GA K (Fin 2) :=
  ((fun w => dU fun i => (u i).1.1 w, fun w => dU fun i => (u i).1.2 w), dU fun i => (u i).2)
theorem vG_gd_eq_diagonal (u : Fin 2 → IdeleGroup₃ K) : adelicMatrixHom₂ (gd u) = diagonal fun i => ideleToAdele (u i) := by
  refine Matrix.ext fun a b => ?_
  rcases eq_or_ne a b with rfl | e
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;> simp [adelicMatrixHom₂, gd, dU, ideleToAdele]
  · rw [diagonal_apply_ne _ e]
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;> simp [adelicMatrixHom₂, gd, dU, e]
theorem act_diagonalIdele (u : Fin 2 → IdeleGroup₃ K) (x : V2 K) : RankinSelbergTheory.act x (gd u) = mV u x := by
  funext i; rw [RankinSelbergTheory.act, vG_gd_eq_diagonal, vecMul_diagonal]; rfl
theorem adelicDet_diagonalIdele (u : Fin 2 → IdeleGroup₃ K) : adelicDet (gd u) = u 0 * u 1 :=
  Prod.ext (Prod.ext (funext fun w => det_diagonalUnit _) (funext fun w => det_diagonalUnit _)) (det_diagonalUnit _)
theorem absDet_diagonalIdele (u : Fin 2 → IdeleGroup₃ K) : ad (gd u) = abI (u 0) * abI (u 1) := by
  rw [ad, adelicDet_diagonalIdele, ideleNorm_mul₃]
theorem diagonalIdele_mul (u v : Fin 2 → IdeleGroup₃ K) : gd u * gd v = gd (u * v) := RankinSelbergTheory.vG_injective (by
  rw [map_mul, vG_gd_eq_diagonal, vG_gd_eq_diagonal, vG_gd_eq_diagonal, diagonal_mul_diagonal]
  simp only [Pi.mul_apply, map_mul])
theorem diagonalIdele_one : gd (1 : Fin 2 → IdeleGroup₃ K) = 1 := RankinSelbergTheory.vG_injective (by
  rw [vG_gd_eq_diagonal, map_one]; simp)
theorem diagonalIdele_inv (u : Fin 2 → IdeleGroup₃ K) : (gd u)⁻¹ = gd u⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [diagonalIdele_mul, mul_inv_cancel, diagonalIdele_one])
theorem iT_gd_eq_gd_inv (u : Fin 2 → IdeleGroup₃ K) : iT (gd u) = gd u⁻¹ := RankinSelbergTheory.vG_injective (by
  rw [RankinSelbergTheory.vG_iT_eq_transpose, diagonalIdele_inv, vG_gd_eq_diagonal, diagonal_transpose])
theorem tr1_eq (t : IdeleGroup₃ K) (Φ : V2 K → ℂ) : tr1 t Φ = fun x => Φ (RankinSelbergTheory.act x (gd ![t, 1])) := funext fun p => by
  rw [act_diagonalIdele, tr1]; congr 1; funext i; fin_cases i <;> simp [mV]
theorem tr2_eq (t : IdeleGroup₃ K) (Φ : V2 K → ℂ) : tr2 t Φ = fun x => Φ (RankinSelbergTheory.act x (gd ![1, t])) := funext fun p => by
  rw [act_diagonalIdele, tr2]; congr 1; funext i; fin_cases i <;> simp [mV]
theorem sw_tr1_eq_smul_tr2 (t : IdeleGroup₃ K) (Φ : V2 K → ℂ) : swappedFourierTransform (tr1 t Φ) = ((abI t)⁻¹ : ℂ) • tr2 t⁻¹ (swappedFourierTransform Φ) := funext fun p => by
  rw [Pi.smul_apply, smul_eq_mul, swapFourier_apply, tr1_eq, RankinSelbergTheory.fourier_comp_act, absDet_diagonalIdele, tr2, swapFourier_apply, iT_gd_eq_gd_inv, act_diagonalIdele]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ideleNorm_one₂, mul_one]
  congr 2
  funext i; fin_cases i <;> simp [mV, sp]
theorem sw_tr2_eq_smul_tr1 (t : IdeleGroup₃ K) (Φ : V2 K → ℂ) : swappedFourierTransform (tr2 t Φ) = ((abI t)⁻¹ : ℂ) • tr1 t⁻¹ (swappedFourierTransform Φ) := funext fun p => by
  rw [Pi.smul_apply, smul_eq_mul, swapFourier_apply, tr2_eq, RankinSelbergTheory.fourier_comp_act, absDet_diagonalIdele, tr1, swapFourier_apply, iT_gd_eq_gd_inv, act_diagonalIdele]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ideleNorm_one₂, one_mul]
  congr 2
  funext i; fin_cases i <;> simp [mV, sp]
theorem unit_cof {c : K} (h : c ≠ 0) : ∀ᶠ v in cofinite, ‖toV (F := K) v c‖ = 1 := by
  filter_upwards [ev_int (algebraMap K (FiniteAdeles₄ K) c), ev_int (algebraMap K (FiniteAdeles₄ K) c⁻¹)] with v h1 h2
  rw [ev_alg] at h1 h2
  have e : ‖toV (F := K) v c‖ * ‖toV (F := K) v c⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel₀ h]; simp
  nlinarith [norm_nonneg (toV (F := K) v c), norm_nonneg (toV (F := K) v c⁻¹)]
theorem exists_finset_addChar_unramified : ∃ T0 : Finset (Pl K), ∀ w ∉ T0, ∀ x : Fv K w, (∀ y, ‖y‖ ≤ 1 → psi w (x * y) = 1) ↔ ‖x‖ ≤ 1 := by
  obtain ⟨N, h0, hN⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_bd (F := K)
  have hc : (N : K) ≠ 0 := by exact_mod_cast h0
  have hf := Filter.eventually_cofinite.1 (unit_cof hc)
  refine ⟨hf.toFinset, fun w hw x => ⟨fun h => ?_, fun h y hy => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv w _ (by
    rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) hy)⟩⟩
  have hw1 : ‖toV (F := K) w (N : K)‖ = 1 := by simpa using hw
  by_contra c
  have c' : 1 < ‖x‖ := not_le.1 c
  have x0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have := hN w x c' fun y hy => by
    have := h (y / x) (by rw [norm_div]; exact div_le_one_of_le₀ hy (norm_nonneg _))
    rwa [mul_div_cancel₀ _ x0] at this
  rw [hw1, one_mul] at this
  exact c this
theorem sph_of {Φ : V2 K → ℂ} (h : IsAdelicSchwartzBruhat Φ) : ∃ T0 : Finset (Pl K), ∀ T, T0 ⊆ T → IsSphericalOutside T Φ := by
  obtain ⟨L, L0, s, pr, sm, d⟩ := h
  obtain ⟨Tp, hTp⟩ := exists_finset_addChar_unramified (K := K)
  have hc : (L : K) ≠ 0 := by exact_mod_cast L0.ne'
  have hf := Filter.eventually_cofinite.1 (unit_cof hc)
  refine ⟨hf.toFinset ∪ Tp, fun T hT => ?_⟩
  have hw1 : ∀ w ∉ T, ‖toV (F := K) w (L : K)‖ = 1 := fun w hw => by
    have : w ∉ hf.toFinset := fun c => hw (hT (Finset.mem_union_left _ c))
    simpa using this
  have hL : ∀ w ∉ T, ‖ev w (L : FiniteAdeles₄ K)‖ = 1 := fun w hw => by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ev_alg]; exact hw1 w hw
  refine ⟨fun w hw => hTp w fun c => hw (hT (Finset.mem_union_right _ c)), fun p hp w hw => ?_, fun p q e1 e2 e3 => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := mem_integralFiniteAdeles.1 (s p hp i) w
    rwa [map_mul, norm_mul, hL w hw, one_mul] at this
  · let u := algebraMap K (FiniteAdeles₄ K) (L : K)⁻¹
    let c : Fin 2 → FiniteAdeles₄ K := fun i => u * ((q i).2 - (p i).2)
    have hcO : ∀ i, c i ∈ IntegralFiniteAdeles₃ K := fun i => mem_integralFiniteAdeles.2 fun w => by
      by_cases hw : w ∈ T
      · have : ev w (p i).2 = ev w (q i).2 := congrFun (e2 w hw) i
        simp [c, this]
      · have h1 : ‖ev w u‖ = 1 := by
          rw [ev_alg, map_inv₀, norm_inv, hw1 w hw, inv_one]
        simp only [c, map_mul, norm_mul, h1, one_mul, map_sub]
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact (norm_le_pi_norm (cv w q) i).trans (e3 w hw).2
        · rw [norm_neg]; exact (norm_le_pi_norm (cv w p) i).trans (e3 w hw).1
    have eq : q = jn (inf p) fun i => fin p i + (L : FiniteAdeles₄ K) * c i := funext fun i => Prod.ext (congrFun e1.symm i) (by
      show (q i).2 = (p i).2 + (L : FiniteAdeles₄ K) * (u * ((q i).2 - (p i).2))
      rw [← mul_assoc, mul_comm (L : FiniteAdeles₄ K), inv_mulN L0, one_mul]; ring)
    rw [eq, pr _ _ _ hcO]; rfl
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open TateIntegralConvergence
theorem schwartzTwoVariableClosure_holds : SchwartzTwoVariableClosure := by
  intro L _ _ Φ h
  have hf := TateIntegralConvergence.Sch.fs h
  have hs : swappedFourierTransform Φ = RankinSelbergTheory.FT Φ ∘ sp := funext fun p => swapFourier_apply Φ p
  have hsw : IsFiniteSumOfPureTensors (swappedFourierTransform Φ) := by rw [hs]; exact hf.ft.perm (Equiv.swap 0 1)
  have t1 : ∀ t, tr1 t Φ = Φ ∘ mV ![t, 1] := fun t => by
    rw [tr1_eq]; funext x; simp only [Function.comp, act_diagonalIdele]
  have t2 : ∀ t, tr2 t Φ = Φ ∘ mV ![1, t] := fun t => by
    rw [tr2_eq]; funext x; simp only [Function.comp, act_diagonalIdele]
  obtain ⟨T1, h1⟩ := sph_of h
  obtain ⟨T2, h2⟩ := sph_of hsw.isSchwartzBruhat₃
  refine ⟨hsw.isSchwartzBruhat₃, fun t => ⟨t1 t ▸ (hf.mul _).isSchwartzBruhat₃, t2 t ▸ (hf.mul _).isSchwartzBruhat₃⟩, hf.sb, fun p => ?_, ?_, fun t => ⟨sw_tr1_eq_smul_tr2 t Φ, sw_tr2_eq_smul_tr1 t Φ⟩⟩
  · rw [swapFourier_apply, hs, FT_comp_sp, swapCoord_swapCoord]
    exact congrFun hf.sb.inv p
  · filter_upwards [eventually_ge_atTop (T1 ∪ T2)] with T hT
    exact ⟨h1 T (Finset.union_subset_left hT), h2 T (Finset.union_subset_right hT)⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
namespace TateIntegralConvergence
def U1 : Set ℂ := {s | 0 < s.re}
def U2 : Set ℂ := {s | s.re < 1}
theorem U1o : IsOpen U1 := isOpen_lt continuous_const Complex.continuous_re
theorem U2o : IsOpen U2 := isOpen_lt Complex.continuous_re continuous_const
theorem U1c : Convex ℝ U1 := convex_halfSpace_re_gt 0
theorem U2c : Convex ℝ U2 := convex_halfSpace_re_lt 1
theorem refl_diff {f : ℂ → ℂ} (h : DifferentiableOn ℂ f U1) : DifferentiableOn ℂ (fun s => f (1 - s)) U2 :=
  h.comp (f := fun s : ℂ => 1 - s) (by fun_prop) fun s hs => by
    simp only [U1, U2, mem_setOf_eq, Complex.sub_re, Complex.one_re] at *; linarith
theorem core {Z Zd Y Yd E2 E2' F : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z U1) (hZd : DifferentiableOn ℂ Zd U1)
    (hY : DifferentiableOn ℂ Y U1) (hYd : DifferentiableOn ℂ Yd U1) (hE : Differentiable ℂ E2) (hE' : Differentiable ℂ E2')
    (hF : Differentiable ℂ F) (f1 : ∀ s : ℂ, 1 < s.re → F s = Y s * E2 s) (f2 : ∀ s : ℂ, s.re < 0 → F s = Yd (1 - s) * E2' (1 - s))
    (ex : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s * Yd (1 - s) = Zd (1 - s) * Y s) (nz : ∃ s, F s ≠ 0) :
    ∀ s ∈ U1 ∩ U2, Z s * E2 s = Zd (1 - s) * E2' (1 - s) := by
  have dE' : DifferentiableOn ℂ (fun s => E2' (1 - s)) U2 := refl_diff hE'.differentiableOn
  have aF1 : AnalyticOnNhd ℂ F U1 := hF.differentiableOn.analyticOnNhd U1o
  have aF2 : AnalyticOnNhd ℂ F U2 := hF.differentiableOn.analyticOnNhd U2o
  have aY : AnalyticOnNhd ℂ (fun s => Y s * E2 s) U1 := (hY.mul hE.differentiableOn).analyticOnNhd U1o
  have aYd : AnalyticOnNhd ℂ (fun s => Yd (1 - s) * E2' (1 - s)) U2 := ((refl_diff hYd).mul dE').analyticOnNhd U2o
  have e1 : EqOn F (fun s => Y s * E2 s) U1 := aF1.eqOn_of_preconnected_of_eventuallyEq aY U1c.isPreconnected
    (z₀ := 2) (by simp [U1]) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
      exact f1 s hs)
  have e2 : EqOn F (fun s => Yd (1 - s) * E2' (1 - s)) U2 := aF2.eqOn_of_preconnected_of_eventuallyEq aYd U2c.isPreconnected
    (z₀ := -1) (by simp [U2]) (by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show (-1 : ℂ) ∈ {s : ℂ | s.re < 0} by simp)] with s hs
      exact f2 s hs)
  have So : IsOpen (U1 ∩ U2) := U1o.inter U2o
  have Sc : IsPreconnected (U1 ∩ U2) := (U1c.inter U2c).isPreconnected
  have ah : AnalyticOnNhd ℂ (fun s => Yd (1 - s)) (U1 ∩ U2) := ((refl_diff hYd).mono inter_subset_right).analyticOnNhd So
  have ak : AnalyticOnNhd ℂ (fun s => Z s * E2 s - Zd (1 - s) * E2' (1 - s)) (U1 ∩ U2) :=
    (((hZ.mul hE.differentiableOn).mono inter_subset_left).sub
      (((refl_diff hZd).mul dE').mono inter_subset_right)).analyticOnNhd So
  have hk : ∀ z ∈ U1 ∩ U2, Yd (1 - z) * (Z z * E2 z - Zd (1 - z) * E2' (1 - z)) = 0 := fun z hz => by
    have x := ex z hz.1 hz.2
    have a := e1 hz.1
    have b := e2 hz.2
    beta_reduce at a b
    linear_combination E2 z * x - Zd (1 - z) * a + Zd (1 - z) * b
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero ah ak hk Sc with h0 | k0
  · exfalso
    obtain ⟨s, hs⟩ := nz
    have hm : (1 / 2 : ℂ) ∈ U1 ∩ U2 := by
      constructor <;> simp [U1, U2] <;> norm_num
    have : EqOn F 0 univ := (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := 1 / 2) (mem_univ _) (by
        filter_upwards [So.mem_nhds hm] with z hz
        have b := e2 hz.2
        beta_reduce at b
        rw [b, h0 z hz, zero_mul]; rfl)
    exact hs (this (mem_univ s))
  · exact fun s hs => sub_eq_zero.1 (k0 s hs)
theorem glue {Gz Gd : ℂ → ℂ} (h1 : DifferentiableOn ℂ Gz U1) (h2 : DifferentiableOn ℂ Gd U2) (e : ∀ s ∈ U1 ∩ U2, Gz s = Gd s) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 1 / 2 ≤ s.re → E s = Gz s) ∧ ∀ s : ℂ, s.re < 1 / 2 → E s = Gd s := by
  refine ⟨fun s => if 1 / 2 ≤ s.re then Gz s else Gd s, fun s => ?_, fun s h => if_pos h, fun s h => if_neg (not_le.2 h)⟩
  by_cases c : 0 < s.re
  · refine ((h1 s c).differentiableAt (U1o.mem_nhds c)).congr_of_eventuallyEq ?_
    filter_upwards [U1o.mem_nhds c] with t ht
    split_ifs with q
    · rfl
    · have q' := not_le.1 q
      exact (e t ⟨ht, show t.re < 1 by linarith⟩).symm
  · have hs : s ∈ U2 := show s.re < 1 by linarith
    refine ((h2 s hs).differentiableAt (U2o.mem_nhds hs)).congr_of_eventuallyEq ?_
    have hn : s ∈ {t : ℂ | t.re < 1 / 2} := show s.re < 1 / 2 by linarith
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hn] with t ht
    exact if_neg (not_le.2 ht)
theorem pb {u v c C X D : ℝ} {N M : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : u ≤ c) (h2 : v ≤ C * X ^ N) (hX : 1 ≤ X) (hD : 0 ≤ D) :
    u * v ≤ (|c * C| + D) * X ^ (N + M) := by
  have x0 : 0 < X := by linarith
  calc u * v ≤ c * (C * X ^ N) := mul_le_mul h1 h2 hv (hu.trans h1)
    _ = (c * C) * X ^ N := by ring
    _ ≤ |c * C| * X ^ N := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ (|c * C| + D) * X ^ (N + M) := mul_le_mul (by linarith) (pow_le_pow_right₀ hX (by omega)) (by positivity) (by positivity)
def lf (a b : ℂ) (q : ℝ) (s : ℂ) : ℂ := (1 - a * (q : ℂ) ^ (-s)) * (1 - b * (q : ℂ) ^ (-s))
theorem differentiable_lf (a b : ℂ) {q : ℝ} (hq : 1 < q) : Differentiable ℂ (lf a b q) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have h : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ (-s) := differentiable_neg.const_cpow (Or.inl q0)
  exact ((differentiable_const _).sub ((differentiable_const _).mul h)).mul ((differentiable_const _).sub ((differentiable_const _).mul h))
theorem norm_cpow_neg_le_rpow_neg {q : ℝ} (hq : 1 < q) {A : ℝ} {s : ℂ} (h : A ≤ s.re) : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-A) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (by simpa using h)
theorem poly_lf_of_one_lt (a b : ℂ) {q : ℝ} (hq : 1 < q) : RankinSelbergTheory.Poly (lf a b q) := fun A B => by
  refine ⟨(1 + ‖a‖ * q ^ (-A)) * (1 + ‖b‖ * q ^ (-A)), 0, fun s h1 h2 => ?_⟩
  have k : ∀ c : ℂ, ‖1 - c * (q : ℂ) ^ (-s)‖ ≤ 1 + ‖c‖ * q ^ (-A) := fun c => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr
    exact norm_cpow_neg_le_rpow_neg hq h1
  simp only [pow_zero, mul_one, lf, norm_mul]
  exact mul_le_mul (k a) (k b) (norm_nonneg _) ((norm_nonneg _).trans (k a))
theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := fun A B => by
  obtain ⟨C, N, h⟩ := hf A B
  obtain ⟨C', N', h'⟩ := hg A B
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (h s h1 h2))
end TateIntegralConvergence
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
namespace TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]
theorem unC_mono {T T' : Finset (AdelicSymplecticBasics.Pl L)} (h : T ⊆ T') {α : IdeleGroup₃ L →* ℂˣ} (u : UnC T α) : UnC T' α :=
  ⟨u.1, u.2.1, fun w hw => u.2.2 w fun c => hw (h c)⟩
theorem unC_inv {T : Finset (AdelicSymplecticBasics.Pl L)} {α : IdeleGroup₃ L →* ℂˣ} (u : UnC T α) : UnC T α⁻¹ :=
  ⟨u.1.inv, fun a => by simp [u.2.1 a], fun w hw x hx => by simp [u.2.2 w hw x hx]⟩
theorem one_sub_ne {a : ℂ} {q : ℝ} (hq : 1 < q) (ha : ‖a‖ = 1) {s : ℂ} (hs : 0 < s.re) : 1 - a * (q : ℂ) ^ (-s) ≠ 0 := fun e => by
  have h1 : a * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 e).symm
  have h2 : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simpa using hs)
  have := congrArg (fun z : ℂ => ‖z‖) h1
  beta_reduce at this
  rw [norm_mul, ha, one_mul, norm_one] at this
  linarith
theorem LT_insert_mul_lf {T : Finset (AdelicSymplecticBasics.Pl L)} {w} {α β : IdeleGroup₃ L →* ℂˣ} {E : ℂ → ℂ} (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1)
    (h : ContinuesPartialLProduct T α β E) (hw : w ∉ T) :
    ContinuesPartialLProduct (insert w T) α β fun s => E s * lf (α (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) (β (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) (SymplecticTransfer.qv w) s := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ w
  refine ⟨h.1.mul (differentiable_lf _ _ hq), poly_mul h.2.1 (poly_lf_of_one_lt _ _ hq), fun s hs => ?_⟩
  let f : AdelicSymplecticBasics.Pl L → ℂ := fun w => ((1 - α (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) *
    (1 - β (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹
  have h1 : HasProd (mulIndicator {v | v ∉ T} f) (E s) := hasProd_subtype_iff_mulIndicator.1 (h.2.2 s hs)
  have h2 := h1.mul (hasProd_ite_eq w (lf (α (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) (β (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) (SymplecticTransfer.qv w) s))
  refine (hasProd_subtype_iff_mulIndicator (f := f) (s := {v | v ∉ insert w T})).2 ?_
  convert h2 using 1
  funext v
  by_cases e : v = w
  · subst e
    have n : lf (α (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) (β (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) (SymplecticTransfer.qv v) s ≠ 0 :=
      mul_ne_zero (one_sub_ne hq (ua _) (by linarith)) (one_sub_ne hq (ub _) (by linarith))
    have m1 : v ∉ {x | x ∉ insert v T} := by simp
    have m2 : v ∈ {x | x ∉ T} := hw
    rw [mulIndicator_of_notMem m1, mulIndicator_of_mem m2, if_pos rfl]
    exact (inv_mul_cancel₀ n).symm
  · have : v ∈ {x | x ∉ insert w T} ↔ v ∈ {x | x ∉ T} := by simp [e]
    by_cases c : v ∈ {x | x ∉ T}
    · rw [mulIndicator_of_mem (this.2 c), mulIndicator_of_mem c, if_neg e, mul_one]
    · rw [mulIndicator_of_notMem (fun k => c (this.1 k)), mulIndicator_of_notMem c, if_neg e, mul_one]
theorem LT_mono {T T' : Finset (AdelicSymplecticBasics.Pl L)} (hT : T ⊆ T') {α β : IdeleGroup₃ L →* ℂˣ} {E : ℂ → ℂ} (ua : ∀ a, ‖(α a : ℂ)‖ = 1)
    (ub : ∀ a, ‖(β a : ℂ)‖ = 1) (h : ContinuesPartialLProduct T α β E) : ∃ E2, ContinuesPartialLProduct T' α β E2 := by
  have : ∀ D : Finset (AdelicSymplecticBasics.Pl L), ∃ E2, ContinuesPartialLProduct (D ∪ T) α β E2 := fun D => by
    induction D using Finset.induction_on with
    | empty => exact ⟨E, by simpa using h⟩
    | insert w D _ ih =>
      obtain ⟨E2, k⟩ := ih
      by_cases c : w ∈ D ∪ T
      · refine ⟨E2, ?_⟩
        rw [Finset.insert_union, Finset.insert_eq_of_mem c]; exact k
      · rw [Finset.insert_union]; exact ⟨_, LT_insert_mul_lf ua ub k c⟩
  obtain ⟨E2, k⟩ := this (T' \ T)
  rw [Finset.sdiff_union_of_subset hT] at k
  exact ⟨E2, k⟩
end TateIntegralConvergence
open TateIntegralConvergence
theorem oneTestFunctionSuffices_of_eulerProduct (sb : SchwartzTwoVariableClosure) (fz : DoubleTateEulerProduct) : OneTestFunctionSuffices := by
  intro L _ _ T α β E E' Ψ uα uβ hE hE' hΨ hy Φ hΦ m hm
  obtain ⟨hsΦ, -, -, -, evΦ, -⟩ := sb L Φ hΦ
  obtain ⟨hsΨ, -, -, -, evΨ, -⟩ := sb L Ψ hΨ
  obtain ⟨T', hT, ⟨sΦ, sΦd⟩, sΨ, sΨd⟩ := ((eventually_ge_atTop T).and (evΦ.and evΨ)).exists
  have u1 := unC_mono hT uα
  have u2 := unC_mono hT uβ
  have u1' := unC_inv u1
  have u2' := unC_inv u2
  obtain ⟨E2, h2⟩ := LT_mono hT uα.2.1 uβ.2.1 hE
  obtain ⟨E2', h2'⟩ := LT_mono hT (unC_inv uβ).2.1 (unC_inv uα).2.1 hE'
  obtain ⟨⟨F, hF⟩, s0, hs0, nz⟩ := hy m hm
  have A := fz L T' m α β Φ hm u1 u2 hΦ sΦ
  have B := fz L T' m β⁻¹ α⁻¹ (swappedFourierTransform Φ) hm u2' u1' hsΦ sΦd
  have C := fz L T' m α β Ψ hm u1 u2 hΨ sΨ
  have D := fz L T' m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) hm u2' u1' hsΨ sΨd
  have eA : ∀ s : ℂ, 1 < s.re → DoubleTateIntegral Set.univ m α β Φ s = DoubleTateIntegral (IdelesUnitOutside T') m α β Φ s * E2 s := fun s hs => by
    obtain ⟨e, -, hp, he⟩ := A.2.2.1 s hs
    rwa [hp.unique (h2.2.2 s hs)] at he
  have eB : ∀ s : ℂ, 1 < s.re → DoubleTateIntegral Set.univ m β⁻¹ α⁻¹ (swappedFourierTransform Φ) s = DoubleTateIntegral (IdelesUnitOutside T') m β⁻¹ α⁻¹ (swappedFourierTransform Φ) s * E2' s := fun s hs => by
    obtain ⟨e, -, hp, he⟩ := B.2.2.1 s hs
    rwa [hp.unique (h2'.2.2 s hs)] at he
  have eC : ∀ s : ℂ, 1 < s.re → DoubleTateIntegral Set.univ m α β Ψ s = DoubleTateIntegral (IdelesUnitOutside T') m α β Ψ s * E2 s := fun s hs => by
    obtain ⟨e, -, hp, he⟩ := C.2.2.1 s hs
    rwa [hp.unique (h2.2.2 s hs)] at he
  have eD : ∀ s : ℂ, 1 < s.re → DoubleTateIntegral Set.univ m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) s = DoubleTateIntegral (IdelesUnitOutside T') m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) s * E2' s := fun s hs => by
    obtain ⟨e, -, hp, he⟩ := D.2.2.1 s hs
    rwa [hp.unique (h2'.2.2 s hs)] at he
  have re1 : ∀ s : ℂ, s.re < 0 → 1 < (1 - s).re := fun s hs => by simp; linarith
  have st := core A.1 B.1 C.1 D.1 h2.1 h2'.1 hF.1 (fun s hs => (hF.2.1 s hs).trans (eC s hs))
    (fun s hs => (hF.2.2 s hs).trans (eD _ (re1 s hs))) (fun s h0 h1 => A.2.2.2 Ψ hΨ sΨ s h0 h1)
    ⟨s0, by rw [hF.2.1 s0 hs0]; exact nz⟩
  obtain ⟨G, dG, g1, g2⟩ := glue (Gz := fun s => DoubleTateIntegral (IdelesUnitOutside T') m α β Φ s * E2 s)
    (Gd := fun s => DoubleTateIntegral (IdelesUnitOutside T') m β⁻¹ α⁻¹ (swappedFourierTransform Φ) (1 - s) * E2' (1 - s)) (A.1.mul h2.1.differentiableOn)
    ((refl_diff B.1).mul (refl_diff h2'.1.differentiableOn)) st
  refine ⟨G, fun a b => ?_, dG, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨c1, hc1⟩ := A.2.1 (1 / 2) (max b 1) one_half_pos
    obtain ⟨c2, hc2⟩ := B.2.1 (1 / 2) (max (1 - a) 1) one_half_pos
    obtain ⟨C1, N1, hC1⟩ := h2.2.1 (1 / 2) (max b 1)
    obtain ⟨C2, N2, hC2⟩ := h2'.2.1 (1 / 2) (max (1 - a) 1)
    refine ⟨|c1 * C1| + |c2 * C2|, N1 + N2, fun s ha hb => ?_⟩
    have hX : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    by_cases c : 1 / 2 ≤ s.re
    · rw [g1 s c, norm_mul]
      exact pb (norm_nonneg _) (norm_nonneg _) (hc1 s c (hb.trans (le_max_left _ _)))
        (hC1 s c (hb.trans (le_max_left _ _))) hX (abs_nonneg _)
    · have c' := not_le.1 c
      have r1 : 1 / 2 ≤ (1 - s).re := by simp; linarith
      have r2 : (1 - s).re ≤ max (1 - a) 1 := by simp; left; linarith
      have := hC2 (1 - s) r1 r2
      rw [g2 s c', norm_mul, add_comm (|c1 * C1|), add_comm N1]
      refine pb (norm_nonneg _) (norm_nonneg _) (hc2 _ r1 r2) ?_ hX (abs_nonneg _)
      simpa using this
  · rw [g1 s (by linarith)]; exact (eA s hs).symm
  · rw [g2 s (by linarith)]; exact (eB _ (re1 s hs)).symm
end CyclicBaseChange.E
end
end
