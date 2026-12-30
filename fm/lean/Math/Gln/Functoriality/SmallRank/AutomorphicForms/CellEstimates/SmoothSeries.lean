import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
noncomputable section
namespace CellEstimates
open Filter Topology

theorem series_local {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℕ) (g : ι → E → ℂ) (hd : ∀ i, ContDiff ℝ K (g i)) (x₀ : E)
    (v : ι → ℝ) (hv : Summable v)
    (hb : ∀ i, ∀ k ≤ K, ∀ x ∈ Metric.closedBall x₀ 2, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ v i) :
    ContDiffAt ℝ K (fun x => ∑' i, g i x) x₀ ∧
      ∀ k ≤ K, iteratedFDeriv ℝ k (fun x => ∑' i, g i x) x₀ = ∑' i, iteratedFDeriv ℝ k (g i) x₀ := by
  let χ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ K χ := χ.contDiff
  have hbd : ∀ j : ℕ, ∃ C : ℝ, j ≤ K → ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j => by
    by_cases hj : j ≤ K
    · obtain ⟨C, hC⟩ := (hχ.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)).bounded_above_of_compact_support
        (χ.hasCompactSupport.iteratedFDeriv j)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose C hC using hbd
  let G : ι → E → ℂ := fun i x => χ x • g i x
  have hG : ∀ i, ContDiff ℝ K (G i) := fun i => hχ.smul (hd i)
  let w : ℕ → ι → ℝ := fun k i => (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C j) * v i
  have hw : ∀ k : ℕ, (k : ℕ∞) ≤ (K : ℕ∞) → Summable (w k) := fun k _ => hv.mul_left _
  have hGb : ∀ (k : ℕ) i x, (k : ℕ∞) ≤ (K : ℕ∞) → ‖iteratedFDeriv ℝ k (G i) x‖ ≤ w k i := by
    intro k i x hk
    have hk' : k ≤ K := by exact_mod_cast hk
    refine (norm_iteratedFDeriv_smul_le hχ (hd i) x (n := k) (by exact_mod_cast hk')).trans ?_
    simp only [w, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ K := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hk'
    have hv0 : 0 ≤ v i := (norm_nonneg _).trans (hb i 0 (Nat.zero_le _) x₀ (by simp))
    have hC0 : 0 ≤ C j := (norm_nonneg _).trans (hC j hj' x)
    by_cases hx : x ∈ Metric.closedBall x₀ 2
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hC j hj' x) (Nat.cast_nonneg _))
        (hb i _ ((Nat.sub_le _ _).trans hk') x hx) (norm_nonneg _) (by positivity)
    · have : iteratedFDeriv ℝ j χ x = 0 := by
        by_contra h
        have := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := χ) j h
        rw [χ.tsupport_eq] at this
        exact hx this
      rw [this, norm_zero, mul_zero, zero_mul]; positivity
  have hone : ∀ᶠ x in 𝓝 x₀, χ x = 1 := χ.eventuallyEq_one
  have e1 : ∀ i, G i =ᶠ[𝓝 x₀] g i := fun i => hone.mono fun x hx => by simp [G, hx]
  have e2 : (fun x => ∑' i, G i x) =ᶠ[𝓝 x₀] fun x => ∑' i, g i x :=
    hone.mono fun x hx => by simp [G, hx]
  have h1 : ContDiff ℝ K fun x => ∑' i, G i x :=
    contDiff_tsum (N := (K : ℕ∞)) (by exact_mod_cast hG) hw hGb
  refine ⟨h1.contDiffAt.congr_of_eventuallyEq e2.symm, fun k hk => ?_⟩
  rw [← (e2.iteratedFDeriv ℝ k).self_of_nhds,
    iteratedFDeriv_tsum (N := (K : ℕ∞)) (by exact_mod_cast hG) hw hGb (by exact_mod_cast hk)]
  exact tsum_congr fun i => ((e1 i).iteratedFDeriv ℝ k).self_of_nhds

theorem series_smooth {ι E X P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [TopologicalSpace P] (K : ℕ) {sz : P → ℝ}
    (hsz : Continuous sz) (f : ι → E × X → P → ℂ) (hc : ∀ i, Continuous (Function.uncurry (f i)))
    (hd : ∀ i x₂ p, ContDiff ℝ K fun x₁ => f i (x₁, x₂) p)
    (hb : ∀ Λ : ℝ, 2 ≤ Λ → ∃ v : ι → ℝ, Summable v ∧ ∀ i, ∀ k ≤ K, ∀ (x : E × X) p, ‖x.1‖ ≤ Λ →
      sz p ≤ Λ → ‖iteratedFDeriv ℝ k (fun x₁ => f i (x₁, x.2) p) x.1‖ ≤ v i) :
    Continuous (Function.uncurry fun x p => ∑' i, f i x p) ∧
    (∀ x₂ p, ContDiff ℝ K fun x₁ => ∑' i, f i (x₁, x₂) p) ∧
    ∀ k ≤ K, ∀ (x : E × X) p, ∀ v : ι → ℝ, Summable v →
      (∀ i, ‖iteratedFDeriv ℝ k (fun x₁ => f i (x₁, x.2) p) x.1‖ ≤ v i) →
      ‖iteratedFDeriv ℝ k (fun x₁ => ∑' i, f i (x₁, x.2) p) x.1‖ ≤ ∑' i, v i := by
  have key : ∀ (x₀ : E) x₂ p, ContDiffAt ℝ K (fun x => ∑' i, f i (x, x₂) p) x₀ ∧
      ∀ k ≤ K, iteratedFDeriv ℝ k (fun x => ∑' i, f i (x, x₂) p) x₀ =
        ∑' i, iteratedFDeriv ℝ k (fun x => f i (x, x₂) p) x₀ := by
    intro x₀ x₂ p
    obtain ⟨v, hv, hb⟩ := hb (max (‖x₀‖ + 2) (sz p)) (le_max_of_le_left (by linarith [norm_nonneg x₀]))
    refine series_local K (fun i x => f i (x, x₂) p) (fun i => hd i x₂ p) x₀ v hv
      fun i k hk x hx => hb i k hk (x, x₂) p (le_max_of_le_left ?_) (le_max_right _ _)
    have := norm_le_norm_add_norm_sub' x x₀
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    linarith
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_,
    fun x₂ p => contDiff_iff_contDiffAt.2 fun x => (key x x₂ p).1, fun k hk x p v hv h => ?_⟩
  · set Λ := max 2 (max (‖z.1.1‖ + 1) (sz z.2 + 1))
    obtain ⟨v, hv, hb⟩ := hb Λ (le_max_left _ _)
    have hU : IsOpen {w : (E × X) × P | ‖w.1.1‖ < Λ ∧ sz w.2 < Λ} :=
      (isOpen_lt (f := fun w : (E × X) × P => ‖w.1.1‖) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun w : (E × X) × P => sz w.2) (by fun_prop) continuous_const)
    have := continuousOn_tsum (f := fun i => Function.uncurry (f i))
      (s := {w : (E × X) × P | ‖w.1.1‖ < Λ ∧ sz w.2 < Λ}) (fun i => (hc i).continuousOn) hv
      fun i w hw => by simpa [Function.uncurry] using hb i 0 (Nat.zero_le _) w.1 w.2 hw.1.le hw.2.le
    refine this.continuousAt (hU.mem_nhds ⟨?_, ?_⟩)
    · exact lt_max_of_lt_right (lt_max_of_lt_left (lt_add_one _))
    · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_add_one _))
  · rw [(key x.1 x.2 p).2 k hk]
    exact tsum_of_norm_bounded hv.hasSum h
end CellEstimates
end
end
section
noncomputable section
namespace CellEstimates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def DerivativesBoundedAt (K : ℕ) (x : E) (f : E → ℝ) (M : ℝ) : Prop :=
  ContDiff ℝ K f ∧ ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f x‖ ≤ M

theorem norm_iteratedFDeriv_lin (p : E →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) (x : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i p x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ p = fun _ => p := funext fun _ => p.fderiv
  rw [this]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hp
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

theorem DerivativesBoundedAt.lin (K : ℕ) (x : E) (p : E →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) : DerivativesBoundedAt K x p 1 :=
  ⟨p.contDiff, fun _ hi _ => norm_iteratedFDeriv_lin p hp x hi⟩

theorem DerivativesBoundedAt.quad (K : ℕ) {x : E} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hx : ‖x‖ ≤ Λ) (p q : E →L[ℝ] ℝ)
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : DerivativesBoundedAt K x (fun y => p y * q y) (2 ^ K * Λ) := by
  refine ⟨p.contDiff.mul q.contDiff, fun i hi hK => ?_⟩
  have h0 : ∀ p : E →L[ℝ] ℝ, ‖p‖ ≤ 1 → ∀ j, ‖iteratedFDeriv ℝ j p x‖ ≤ Λ := fun p hp j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero]
      exact (p.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hx)
    · exact (norm_iteratedFDeriv_lin p hp x hj).trans hΛ
  refine (norm_iteratedFDeriv_mul_le (N := i) p.contDiff q.contDiff x le_rfl).trans ?_
  have : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j p x‖ *
      ‖iteratedFDeriv ℝ (i - j) q x‖ ≤ (i.choose j : ℝ) * Λ := fun j _ => by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_iteratedFDeriv_lin q hq x hi)).trans
        (h0 p hp _)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_iteratedFDeriv_lin p hp x hj)).trans
        (h0 q hq _)
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  gcongr
  norm_num

theorem DerivativesBoundedAt.mono {K : ℕ} {x : E} {f : E → ℝ} {M M' : ℝ} (h : DerivativesBoundedAt K x f M) (hM : M ≤ M') :
    DerivativesBoundedAt K x f M' := ⟨h.1, fun i h1 h2 => (h.2 i h1 h2).trans hM⟩

theorem DerivativesBoundedAt.const_mul {K : ℕ} {x : E} {f : E → ℝ} {M a A : ℝ} (h : DerivativesBoundedAt K x f M) (ha : |a| ≤ A) :
    DerivativesBoundedAt K x (fun y => a * f y) (A * M) := by
  refine ⟨contDiff_const.mul h.1, fun i h1 h2 => ?_⟩
  have := iteratedFDeriv_const_smul_apply' (a := a) (x := x) (i := i)
    (h.1.of_le (by exact_mod_cast h2)).contDiffAt
  simp only [smul_eq_mul] at this
  rw [this, norm_smul]
  exact mul_le_mul ha (h.2 i h1 h2) (norm_nonneg _) ((abs_nonneg _).trans ha)

theorem DerivativesBoundedAt.add {K : ℕ} {x : E} {f g : E → ℝ} {M M' : ℝ} (h : DerivativesBoundedAt K x f M) (h' : DerivativesBoundedAt K x g M') :
    DerivativesBoundedAt K x (fun y => f y + g y) (M + M') := by
  refine ⟨h.1.add h'.1, fun i h1 h2 => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (h.1.of_le (by exact_mod_cast h2)).contDiffAt
    (h'.1.of_le (by exact_mod_cast h2)).contDiffAt]
  exact norm_add_le_of_le (h.2 i h1 h2) (h'.2 i h1 h2)

theorem DerivativesBoundedAt.sum {ι : Type} [Fintype ι] {K : ℕ} {x : E} {f : ι → E → ℝ} {M : ℝ}
    (h : ∀ j, DerivativesBoundedAt K x (f j) M) : DerivativesBoundedAt K x (fun y => ∑ j, f j y) (Fintype.card ι * M) := by
  refine ⟨ContDiff.sum fun j _ => (h j).1, fun i h1 h2 => ?_⟩
  have := iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.univ) (f := f) (i := i)
    fun j _ => (h j).1.of_le (by exact_mod_cast h2)
  rw [this]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (h j).2 i h1 h2).trans ?_)
  simp

theorem norm_iteratedFDeriv_exp_mul_I_mul (c : ℂ) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Complex.exp (t * Complex.I) * c) t‖ = ‖c‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have : iteratedDeriv i (fun t : ℝ => Complex.exp (t * Complex.I) * c) =
      fun t : ℝ => Complex.exp (t * Complex.I) * (Complex.I ^ i * c) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.mul_const
        (Complex.I ^ i * c)
      simp only [Complex.ofRealCLM_apply] at this
      rw [this.deriv]; simp; ring
  rw [this]
  simp [Complex.norm_exp_ofReal_mul_I]

theorem DerivativesBoundedAt.cis {K : ℕ} {x : E} {f : E → ℝ} {M : ℝ} (h : DerivativesBoundedAt K x f M) (hM : 1 ≤ M) {c : ℂ}
    (hc : ‖c‖ = 1) {k : ℕ} (hk : k ≤ K) :
    ‖iteratedFDeriv ℝ k (fun y => Complex.exp (f y * Complex.I) * c) x‖ ≤ K.factorial * M ^ K := by
  have hg : ContDiff ℝ K fun t : ℝ => Complex.exp (t * Complex.I) * c :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).mul contDiff_const
  refine (norm_iteratedFDeriv_comp_le hg h.1 (by exact_mod_cast hk) x (C := 1) (D := M)
    (fun i _ => by rw [norm_iteratedFDeriv_exp_mul_I_mul, hc]) fun i h1 h2 =>
      (h.2 i h1 (h2.trans hk)).trans (le_self_pow₀ hM (by omega))).trans ?_
  rw [mul_one]
  gcongr
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

def quad {K : Type} [Field K] (ι : F →+* K) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ)
    (x : Fin n → K) : K :=
  x ⬝ᵥ (β.map ι *ᵥ x) / (2 * (T : K) ^ 2) + x ⬝ᵥ (fun i => ι (y i)) / T

def phase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) (x : Rn S n) : ℂ :=
  (ψ.R (fun σ => quad σ β y T fun i => x.1 i σ)
    fun v => quad (FinitePlace.embedding v.1) β y T fun i => x.2 i v)⁻¹

omit [NumberField F] in
theorem quad_eq {K : Type} [Field K] (ι : F →+* K) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F)
    (T : ℕ) (x : Fin n → K) : quad ι β y T x =
      ∑ i, ∑ j, ι (β i j) / (2 * (T : K) ^ 2) * (x i * x j) + ∑ i, ι (y i) / T * x i := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div, Matrix.map_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_map {K : Type} [Field K] (ι : F →+* K) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F)
    (T : ℕ) (r : Fin n → F) :
    quad ι β y T (fun i => ι (r i)) = ι (r ⬝ᵥ (β *ᵥ r) / (2 * (T : F) ^ 2) + r ⬝ᵥ y / T) := by
  simp [quad, dotProduct, mulVec, map_ofNat]

theorem phase_emb (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ)
    (r : Fin n → F) :
    phase ψ β y T (emb S r) = ψ.f (r ⬝ᵥ (β *ᵥ r) / (2 * (T : F) ^ 2) + r ⬝ᵥ y / T) := by
  simp only [phase, Psi.f, emb, quad_map]

theorem norm_phase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ)
    (x : Rn S n) : ‖phase ψ β y T x‖ = 1 := by rw [phase, norm_inv, ψ.norm_R, inv_one]

theorem Psi.ψS_congr (ψ : Psi S) {a b : (v : S) → v.1.adicCompletion F}
    (h : ∀ v, ‖a v - b v‖ ≤ ψ.η) : ψ.ψS a = ψ.ψS b := by
  have := ψ.triv (a - b) h
  rw [← sub_add_cancel a b, AddChar.map_add_eq_mul, this, one_mul]

theorem Psi.continuous_ψS (ψ : Psi S) : Continuous ψ.ψS := by
  refine continuous_iff_continuousAt.2 fun b => continuousAt_const.congr (f := fun _ => ψ.ψS b) ?_
  filter_upwards [Metric.closedBall_mem_nhds b ψ.η_pos] with a ha
  refine (ψ.ψS_congr fun v => ?_).symm
  rw [Metric.mem_closedBall, dist_eq_norm] at ha
  exact (norm_le_pi_norm (a - b) v).trans ha

def realQuadraticPhase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) (x : Arch F n) : ℝ :=
  ∑ σ, (-(2 * Real.pi * ψ.α σ)) * quad σ β y T fun i => x i σ

theorem phase_eq (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) (x : Rn S n) :
    phase ψ β y T x = Complex.exp (realQuadraticPhase ψ β y T x.1 * Complex.I) *
      ((ψ.ψS fun v => quad (FinitePlace.embedding v.1) β y T fun i => x.2 i v)⁻¹ : Circle) := by
  rw [phase, Psi.R, mul_inv, ← Complex.exp_neg, Circle.coe_inv, realQuadraticPhase]
  congr 2
  simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  push_cast; ring

theorem contDiff_realQuadraticPhase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T K : ℕ) :
    ContDiff ℝ K (realQuadraticPhase ψ β y T) := by
  unfold realQuadraticPhase
  simp only [quad_eq]
  fun_prop

theorem continuous_phase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) :
    Continuous (phase ψ β y T) := by
  have h1 := (contDiff_realQuadraticPhase ψ β y T 0).continuous
  have h2 : Continuous fun x : Rn S n =>
      fun v : S => quad (FinitePlace.embedding v.1) β y T fun i => x.2 i v := by
    simp only [quad_eq]
    fun_prop
  have h3 := (ψ.continuous_ψS.comp h2).inv
  have : phase ψ β y T = fun x => _ := funext (phase_eq ψ β y T)
  rw [this]
  exact Continuous.mul (by fun_prop) (continuous_subtype_val.comp h3)

theorem contDiff_phase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T K : ℕ)
    (x₂ : Loc S n) : ContDiff ℝ K fun x₁ => phase ψ β y T (x₁, x₂) := by
  simp only [phase_eq]
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_realQuadraticPhase ψ β y T K)).mul
    contDiff_const).cexp).mul contDiff_const

def coord (i : Fin n) (σ : RPl F) : Arch F n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RPl F => ℝ) σ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => RPl F → ℝ) i)

theorem norm_coord (i : Fin n) (σ : RPl F) : ‖coord i σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (norm_le_pi_norm (x i) σ).trans (norm_le_pi_norm x i)

theorem phase_deriv (ψ : Psi S) (n K : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) (Λ B : ℝ), 1 ≤ Λ → 1 ≤ B →
      (∀ (σ : RPl F) i j, |σ (β i j)| / (T : ℝ) ^ 2 ≤ B) → (∀ (σ : RPl F) i, |σ (y i)| / T ≤ B) →
      ∀ k ≤ K, ∀ x : Rn S n, ‖x.1‖ ≤ Λ →
        ‖iteratedFDeriv ℝ k (fun x₁ => phase ψ β y T (x₁, x.2)) x.1‖ ≤ C * (Λ * B) ^ K := by
  set A : ℝ := Fintype.card (RPl F) * (2 * Real.pi * ‖ψ.α‖ * (n * (n * 2 ^ K) + n)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hf : (1 : ℝ) ≤ K.factorial := by exact_mod_cast K.factorial_pos
  refine ⟨K.factorial * (1 + A) ^ K, one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (by linarith)),
    fun β y T Λ B hΛ hB hβ hy k hk x hx => ?_⟩
  have hΛB : 1 ≤ Λ * B := one_le_mul_of_one_le_of_one_le hΛ hB
  have hq : ∀ σ : RPl F, DerivativesBoundedAt K x.1 (fun z : Arch F n => quad σ β y T fun i => z i σ)
      ((n * (n * 2 ^ K) + n) * (Λ * B)) := fun σ => by
    simp only [quad_eq]
    have h1 := DerivativesBoundedAt.sum fun i => DerivativesBoundedAt.sum fun j =>
      (DerivativesBoundedAt.quad K hΛ hx _ _ (norm_coord i σ) (norm_coord j σ)).const_mul
        (a := σ (β i j) / (2 * (T : ℝ) ^ 2)) (A := B) (by
          have := hβ σ i j
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ) ^ 2), mul_comm,
            ← div_div]
          linarith)
    have h2 := DerivativesBoundedAt.sum fun i => (DerivativesBoundedAt.lin K x.1 _ (norm_coord i σ)).const_mul
      (a := σ (y i) / T) (A := B) (by rw [abs_div, Nat.abs_cast]; exact hy σ i)
    refine (h1.add h2).mono ?_
    rw [Fintype.card_fin]
    have : (n : ℝ) * B ≤ n * (Λ * B) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hΛ) (Nat.cast_nonneg _)
    nlinarith
  have h3 : DerivativesBoundedAt K x.1 (realQuadraticPhase ψ β y T) ((1 + A) * (Λ * B)) := by
    refine (DerivativesBoundedAt.sum fun σ => (hq σ).const_mul (a := -(2 * Real.pi * ψ.α σ))
      (A := 2 * Real.pi * ‖ψ.α‖) ?_).mono ?_
    · rw [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ψ.α σ) Real.two_pi_pos.le
    · rw [hA]; nlinarith
  simp only [phase_eq]
  refine (h3.cis (one_le_mul_of_one_le_of_one_le (by linarith) hΛB) (Circle.norm_coe _) hk).trans_eq ?_
  rw [mul_pow, mul_assoc]

theorem phase_loc (ψ : Psi S) (n i₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F) (T : ℕ) (W : ℝ), IsPrimeToExceptionalSet S T → 0 < W →
      (∀ v ∈ S, ∀ i j, finitePlaceAbs₂ v (β i j) ≤ W) → (∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ W) →
      ∀ x₁, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
        (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C * W)⁻¹) →
        phase ψ β y T (x₁, x₂) = phase ψ β y T (x₁, x₂') := by
  obtain ⟨Q, hQ1, hQ, hQ2⟩ : ∃ Q : ℝ, 1 ≤ Q ∧ (∀ v : S, (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ ≤ Q) ∧
      ∀ v : S, (finitePlaceAbs₂ v.1 (2 : F))⁻¹ ≤ Q := by
    obtain ⟨Q₁, h₁⟩ := Finite.bddAbove_range fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀
    obtain ⟨Q₂, h₂⟩ := Finite.bddAbove_range fun v : S => (finitePlaceAbs₂ v.1 (2 : F))⁻¹
    exact ⟨max 1 (max Q₁ Q₂), le_max_left _ _,
      fun v => le_max_of_le_right (le_max_of_le_left (h₁ ⟨v, rfl⟩)),
      fun v => le_max_of_le_right (le_max_of_le_right (h₂ ⟨v, rfl⟩))⟩
  set A : ℝ := n * (n * (Q * (2 * Q))) + n with hA
  have hA0 : 0 ≤ A := by positivity
  have hη := ψ.η_pos
  refine ⟨1 + A / ψ.η, le_add_of_nonneg_right (by positivity),
    fun β y T W hT hW hβ hy x₁ x₂ h₂ x₂' h₂' hx => ?_⟩
  rw [phase_eq, phase_eq, ψ.ψS_congr]
  intro v
  set ι := FinitePlace.embedding (K := F) v.1
  set ε := ((1 + A / ψ.η) * W)⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT1 : ‖(T : v.1.adicCompletion F)‖ = 1 := by
    have := PrimeTo.absValue_eq_one_of_primeTo hT v.2
    rwa [finitePlaceAbs_eq_norm_embedding, RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at this
  have h2 : ‖(2 : v.1.adicCompletion F)‖⁻¹ ≤ Q := by
    have := hQ2 v
    rwa [finitePlaceAbs_eq_norm_embedding, map_ofNat] at this
  have e : (quad ι β y T fun i => x₂ i v) - (quad ι β y T fun i => x₂' i v) =
      ∑ i, ∑ j, ι (β i j) / (2 * (T : v.1.adicCompletion F) ^ 2) *
        ((x₂ i v - x₂' i v) * x₂ j v + x₂' i v * (x₂ j v - x₂' j v)) +
      ∑ i, ι (y i) / T * (x₂ i v - x₂' i v) := by
    rw [quad_eq, quad_eq, add_sub_add_comm]
    simp only [← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have b1 : ∀ i j, ‖ι (β i j) / (2 * (T : v.1.adicCompletion F) ^ 2) *
      ((x₂ i v - x₂' i v) * x₂ j v + x₂' i v * (x₂ j v - x₂' j v))‖ ≤ W * Q * (ε * Q + Q * ε) := by
    intro i j
    rw [norm_mul, norm_div, norm_mul, norm_pow, hT1, one_pow, mul_one, div_eq_mul_inv]
    refine mul_le_mul (mul_le_mul (finitePlaceAbs_eq_norm_embedding v.1 _ ▸ hβ v v.2 i j) h2 (by positivity) hW.le)
      (norm_add_le_of_le ?_ ?_) (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul (hx i v) ((h₂ j v).trans (hQ v)) (norm_nonneg _) hε0
    · rw [norm_mul]; exact mul_le_mul ((h₂' i v).trans (hQ v)) (hx j v) (norm_nonneg _) (by positivity)
  have b2 : ∀ i, ‖ι (y i) / T * (x₂ i v - x₂' i v)‖ ≤ W * ε := fun i => by
    rw [norm_mul, norm_div, hT1, div_one]
    exact mul_le_mul (finitePlaceAbs_eq_norm_embedding v.1 _ ▸ hy v v.2 i) (hx i v) (norm_nonneg _) hW.le
  simp only
  rw [e]
  refine (norm_add_le_of_le (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => b1 i j)
    (norm_sum_le_of_le _ fun i _ => b2 i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) * (n * (W * Q * (ε * Q + Q * ε))) + n * (W * ε) = A * (W * ε) := by rw [hA]; ring
  rw [this, hε, mul_inv, mul_left_comm W, mul_inv_cancel₀ hW.ne', mul_one, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hη.ne']
  linarith
end CellEstimates
end
end
section
noncomputable section
namespace CellEstimates
open Classical in
def truncatedCharacterSeries {ι Z P Ch : Type} (small : ι → Prop) (gh : ι → Ch → ℂ) (t : ι → P → ℂ) (ph : ι → Z → ℂ)
    (θ : Ch) (x : Z) (p : P) : ℂ := ∑' i, (if small i then gh i θ else 0) * t i p * ph i x

variable {ι E X P Ch : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iter_mul (K k : ℕ) (hk : k ≤ K) (f : E → ℂ) (hf : ContDiff ℝ K f) (a : ℂ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => a * f y) x‖ = ‖a‖ * ‖iteratedFDeriv ℝ k f x‖ := by
  have h : ContDiffAt ℝ k f x := (hf.of_le (by exact_mod_cast hk)).contDiffAt
  have := iteratedFDeriv_const_smul_apply (a := a) h
  have e : (fun y => a * f y) = a • f := rfl
  rw [e, this, norm_smul]

theorem gh_le_one {gh : Ch → ℂ} (h : ∀ Θ : Finset Ch, ∑ θ ∈ Θ, ‖gh θ‖ ≤ 1) (θ : Ch) :
    ‖gh θ‖ ≤ 1 := by simpa using h {θ}

open Classical in
theorem asm_term (K : ℕ) (small : ι → Prop) (gh : ι → Ch → ℂ) (t : ι → ℂ) (ph : ι → E → ℂ)
    (hd : ∀ i, ContDiff ℝ K (ph i)) (w : ι → ℝ) (k : ℕ) (hk : k ≤ K) (x : E)
    (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, (∃ θ, gh i θ ≠ 0) → ‖t i‖ * ‖iteratedFDeriv ℝ k (ph i) x‖ ≤ w i) (θ : Ch) (i : ι) :
    ‖iteratedFDeriv ℝ k (fun y => (if small i then gh i θ else 0) * t i * ph i y) x‖ ≤
      ‖gh i θ‖ * w i := by
  rw [norm_iter_mul K k hk _ (hd i), norm_mul, mul_assoc]
  by_cases h0 : gh i θ = 0
  · simp [h0]
  · split_ifs
    · exact mul_le_mul_of_nonneg_left (hw i ⟨θ, h0⟩) (norm_nonneg _)
    · simpa using mul_nonneg (norm_nonneg (gh i θ)) (hw0 i)

theorem asm_smooth [FiniteDimensional ℝ E] [TopologicalSpace X] [TopologicalSpace P] (K : ℕ)
    {sz : P → ℝ} (hsz : Continuous sz) (small : ι → Prop) (gh : ι → Ch → ℂ) (t : ι → P → ℂ)
    (ph : ι → E × X → ℂ) (B : ℝ → ℝ) (hg : ∀ i (Θ : Finset Ch), ∑ θ ∈ Θ, ‖gh i θ‖ ≤ 1)
    (ht : ∀ i, Continuous (t i)) (hc : ∀ i, Continuous (ph i))
    (hd : ∀ i x₂, ContDiff ℝ K fun x₁ => ph i (x₁, x₂))
    (hw : ∀ Λ p₀, 2 ≤ Λ → sz p₀ ≤ Λ → ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      ∑' i, w i ≤ B Λ ∧ ∀ i p, sz p ≤ Λ → (∃ θ, gh i θ ≠ 0) → ∀ k ≤ K, ∀ x : E × X, ‖x.1‖ ≤ Λ →
        ‖t i p‖ * ‖iteratedFDeriv ℝ k (fun x₁ => ph i (x₁, x.2)) x.1‖ ≤ w i) :
    (∀ θ, Continuous (Function.uncurry (truncatedCharacterSeries small gh t ph θ))) ∧
    (∀ θ x₂ p, ContDiff ℝ K fun x₁ => truncatedCharacterSeries small gh t ph θ (x₁, x₂) p) ∧
    ∀ (Θ : Finset Ch) Λ p, 2 ≤ Λ → sz p ≤ Λ → ∃ Bd : Ch → ℝ,
      (∀ θ, ∀ k ≤ K, ∀ x : E × X, ‖x.1‖ ≤ Λ →
        ‖iteratedFDeriv ℝ k (fun x₁ => truncatedCharacterSeries small gh t ph θ (x₁, x.2) p) x.1‖ ≤ Bd θ) ∧
      ∑ θ ∈ Θ, Bd θ ≤ B Λ := by
  classical
  have hs : ∀ {w : ι → ℝ}, (∀ i, 0 ≤ w i) → Summable w → ∀ θ, Summable fun i => ‖gh i θ‖ * w i :=
    fun {w} h0 h θ => h.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (h0 i)) fun i =>
      mul_le_of_le_one_left (h0 i) (gh_le_one (hg i) θ)
  have key := fun θ => series_smooth K hsz
    (fun i x p => (if small i then gh i θ else 0) * t i p * ph i x)
    (fun i => (continuous_const.mul ((ht i).comp continuous_snd)).mul ((hc i).comp continuous_fst))
    (fun i x₂ p => contDiff_const.mul (hd i x₂))
    (fun Λ hΛ => by
      by_cases h : ∃ p₀, sz p₀ ≤ Λ
      · obtain ⟨p₀, hp₀⟩ := h
        obtain ⟨w, h0, hsum, -, hw⟩ := hw Λ p₀ hΛ hp₀
        exact ⟨_, hs h0 hsum θ, fun i k hk x p hx hp =>
          asm_term K small gh (fun i => t i p) (fun i x₁ => ph i (x₁, x.2)) (fun i => hd i x.2) w k hk
            x.1 h0 (fun i hi => hw i p hp hi k hk x hx) θ i⟩
      · exact ⟨0, summable_zero, fun i k hk x p hx hp => (h ⟨p, hp⟩).elim⟩)
  refine ⟨fun θ => (key θ).1, fun θ => (key θ).2.1, fun Θ Λ p hΛ hp => ?_⟩
  obtain ⟨w, h0, hsum, hB, hw⟩ := hw Λ p hΛ hp
  refine ⟨fun θ => ∑' i, ‖gh i θ‖ * w i, fun θ k hk x hx => (key θ).2.2 k hk x p _ (hs h0 hsum θ)
    fun i => asm_term K small gh (fun i => t i p) (fun i x₁ => ph i (x₁, x.2)) (fun i => hd i x.2)
      w k hk x.1 h0 (fun i hi => hw i p hp hi k hk x hx) θ i, ?_⟩
  rw [← Summable.tsum_finsetSum fun θ _ => hs h0 hsum θ]
  refine le_trans (Summable.tsum_le_tsum (fun i => ?_) (summable_sum fun θ _ => hs h0 hsum θ) hsum) hB
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (h0 i) (hg i Θ)

theorem asm_tail {Z : Type} (small : ι → Prop) (gh : ι → Ch → ℂ) (t : ι → P → ℂ) (ph : ι → Z → ℂ)
    (hg : ∀ i (Θ : Finset Ch), ∑ θ ∈ Θ, ‖gh i θ‖ ≤ 1) (hph : ∀ i x, ‖ph i x‖ = 1)
    (Θ : Finset Ch) (χ : Ch → ℂ) (s : ι → ℂ) (x : Z) (p : P) (w : ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h0 : ∀ i, 0 ≤ w i) (hsum : Summable w)
    (hw : ∀ i, (∃ θ, gh i θ ≠ 0) → ‖t i p‖ ≤ w i ∧ (¬small i → ‖t i p‖ ≤ η * w i))
    (hs1 : ∀ i, ‖s i‖ ≤ 1) (hs0 : ∀ i, s i ≠ 0 → ∃ θ, gh i θ ≠ 0)
    (hs : ∀ i, small i → s i = ∑ θ ∈ Θ, χ θ * gh i θ) :
    ‖∑' i, t i p * ph i x * s i - ∑ θ ∈ Θ, χ θ * truncatedCharacterSeries small gh t ph θ x p‖ ≤ η * ∑' i, w i := by
  classical
  have h1 : ∀ θ, Summable fun i => (if small i then gh i θ else 0) * t i p * ph i x := fun θ => by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [norm_mul, norm_mul, hph, mul_one]
    by_cases h : gh i θ = 0
    · simpa [h] using h0 i
    · split_ifs
      · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (gh_le_one (hg i) θ)) (hw i ⟨θ, h⟩).1
      · simpa using h0 i
  have h2 : Summable fun i => t i p * ph i x * s i := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [norm_mul, norm_mul, hph, mul_one]
    by_cases h : s i = 0
    · simpa [h] using h0 i
    · exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hs1 i)) (hw i (hs0 i h)).1
  simp only [truncatedCharacterSeries, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun θ _ => (h1 θ).mul_left _,
    ← h2.tsum_sub (summable_sum fun θ _ => (h1 θ).mul_left _)]
  refine tsum_of_norm_bounded (hsum.mul_left η).hasSum fun i => ?_
  by_cases hi : small i
  · have : t i p * ph i x * s i -
        ∑ θ ∈ Θ, χ θ * ((if small i then gh i θ else 0) * t i p * ph i x) = 0 := by
      rw [hs i hi, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun θ _ => ?_
      rw [if_pos hi]; ring
    rw [this, norm_zero]; exact mul_nonneg hη (h0 i)
  · simp only [if_neg hi, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [norm_mul, norm_mul, hph, mul_one]
    by_cases h : s i = 0
    · simpa [h] using mul_nonneg hη (h0 i)
    · exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hs1 i)) ((hw i (hs0 i h)).2 hi)
end CellEstimates
end
end
