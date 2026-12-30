import Gln.GaussianModel.FormsAsCovers.Correspondence.PrimeMeans
noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory Polynomial
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z}

namespace Span
def act (z : Z) : Module.End ℂ (Z → ℂ) := LinearMap.funLeft ℂ ℂ (z * ·)

@[simp] theorem act_apply (z : Z) (f σ) : act z f σ = f (z * σ) := rfl

@[simp] theorem act_pow (z : Z) (j : ℕ) : act z ^ j = act (z ^ j) := by
  induction j with
  | zero => ext; simp
  | succ j ih => rw [pow_succ, ih]; ext; simp [pow_succ', mul_assoc]

theorem aeval_act (z : Z) (H : ℂ[X]) (f σ) : aeval (act z) H f σ = H.sum fun j c => c * f (z ^ j * σ) := by
  simp [aeval_endomorphism, Polynomial.sum]

def Kills (H : ℂ[X]) (θ : Z) (f : Z → ℂ) : Prop := ∀ a b, ∑ j ∈ H.support, H.coeff j * f (a * θ ^ j * b) = 0

theorem kills_iff {H : ℂ[X]} {z : Z} {f} : Kills H z f ↔ ∀ θ, IsConj z θ → ∀ σ, (H.sum fun j c => c * f (θ ^ j * σ)) = 0 := by
  refine ⟨fun h θ c σ => ?_, fun h a b => ?_⟩
  · obtain ⟨a, rfl⟩ := isConj_iff.1 c
    simp only [conj_pow]
    simpa [Polynomial.sum, mul_assoc] using h a (a⁻¹ * σ)
  · have := h _ (isConj_iff.2 ⟨a, rfl⟩) (a * b)
    simp only [conj_pow] at this
    simpa [Polynomial.sum, mul_assoc] using this

theorem Kills.aeval {H : ℂ[X]} {z : Z} {f} (h : Kills H z f) : aeval (act z) H f = 0 :=
  funext fun σ => (aeval_act ..).trans (kills_iff.1 h z (.refl z) σ)

theorem Kills.translate {H : ℂ[X]} {z : Z} {f} (h : Kills H z f) (x y : Z) : Kills H z fun σ => f (x * σ * y) :=
  fun a b => by simpa [mul_assoc] using h (x * a) (b * y)

variable (R Fr) in
def space : Submodule ℂ (Z → ℂ) where
  carrier := {f | Continuous f ∧ ∀ᶠ v in cofinite, Kills (R.h v) (Fr v) f}
  zero_mem' := ⟨continuous_const, by simp [Kills]⟩
  add_mem' f g := ⟨f.1.add g.1, (f.2.and g.2).mono fun v h a b => by simp [mul_add, Finset.sum_add_distrib, h.1 a b, h.2 a b]⟩
  smul_mem' c _ f := ⟨f.1.const_smul c, f.2.mono fun v h a b => by simp [mul_left_comm _ c, ← Finset.mul_sum, h a b]⟩

theorem translate_mem {f} (h : f ∈ space R Fr) (x y : Z) : (fun σ => f (x * σ * y)) ∈ space R Fr :=
  ⟨h.1.comp (by fun_prop), h.2.mono fun _ k => k.translate x y⟩

theorem act_mem {f} (h : f ∈ space R Fr) (x : Z) : act x f ∈ space R Fr := by
  convert translate_mem h x 1 using 1; ext; simp

theorem right_mem {f} (h : f ∈ space R Fr) (y : Z) : (fun σ => f (σ * y)) ∈ space R Fr := by simpa using translate_mem h 1 y

theorem aeval_mem {f} (h : f ∈ space R Fr) (z : Z) (H : ℂ[X]) : aeval (act z) H f ∈ space R Fr :=
  aeval_apply_smul_mem_of_le_comap h H _ fun _ k => act_mem k z

theorem holds_iff {f : Z → ℝ} : R.Holds Fr f ↔ (fun z => (f z : ℂ)) ∈ space R Fr :=
  ⟨fun h => ⟨Complex.continuous_ofReal.comp h.1, h.2.mono fun _ k => kills_iff.2 k⟩,
    fun h => ⟨Complex.continuous_re.comp h.1, h.2.mono fun _ k => kills_iff.1 k⟩⟩
end Span
open FormsAsCovers.Close.Span

namespace Recurrence
namespace Holds
variable {f g : Z → ℝ}

protected theorem zero : R.Holds Fr 0 := holds_iff.2 (space R Fr).zero_mem

protected theorem add (h : R.Holds Fr f) (k : R.Holds Fr g) : R.Holds Fr (f + g) := by
  rw [holds_iff] at *; convert add_mem h k using 1; ext; simp

protected theorem smul (h : R.Holds Fr f) (c : ℝ) : R.Holds Fr (c • f) := by
  rw [holds_iff] at *; convert Submodule.smul_mem _ (c : ℂ) h using 1; ext; simp

protected theorem neg (h : R.Holds Fr f) : R.Holds Fr (-f) := by simpa using h.smul (-1)

protected theorem sub (h : R.Holds Fr f) (k : R.Holds Fr g) : R.Holds Fr (f - g) := h.add k.neg

theorem left (h : R.Holds Fr f) (x : Z) : R.Holds Fr fun σ => f (x * σ) := holds_iff.2 (act_mem (holds_iff.1 h) x)

theorem right (h : R.Holds Fr f) (y : Z) : R.Holds Fr fun σ => f (σ * y) := holds_iff.2 (right_mem (holds_iff.1 h) y)
end Holds

theorem holds_comp (π : Z.Hom Y) {Fr' : DegOne F → Y} (k : ∀ᶠ v in cofinite, IsConj (π (Fr v)) (Fr' v)) {f : Y → ℝ} :
    R.Holds Fr (f ∘ π) ↔ R.Holds Fr' f := by
  rw [holds_iff, holds_iff]
  refine and_congr (π.isOpenQuotientMap.continuous_comp_iff (g := fun y => (f y : ℂ))) (eventually_congr (k.mono fun v c => ?_))
  trans Kills (R.h v) (π (Fr v)) fun y => f y
  · simp [Kills, π.surjective.forall]
  · rw [kills_iff, kills_iff]; exact forall_congr' fun θ => imp_congr_left ⟨c.symm.trans, c.trans⟩

variable (R Fr) in
def solutions : Submodule ℝ (Z → ℝ) := ⟨⟨⟨{f | R.Holds Fr f}, Holds.add⟩, Holds.zero⟩, fun c _ h => h.smul c⟩

@[simp] theorem mem_solutions {f} : f ∈ R.solutions Fr ↔ R.Holds Fr f := .rfl

theorem span_eq : Submodule.span ℝ {f | R.Holds Fr f} = R.solutions Fr := (R.solutions Fr).span_eq
end Recurrence

theorem Weights.recovers_comp {w : Weights} (π : Z.Hom Y) {f : Y → ℝ} : w.Recovers (f ∘ π) ↔ w.Recovers f := by
  simp [Weights.Recovers, π.surjective.forall]

theorem Weights.Recovers.integral_far {w : Weights} {f φ : Z → ℝ} (h : w.Recovers f) (c : Continuous f) (d : Continuous φ)
    (k : HasCompactSupport φ) (L : ℝ) : ∫ z, w.far L φ z * f z = ∫ z, φ z * f z := by
  have i (u : Z) : Integrable fun z => φ z * f (z * u) := Continuous.integrable_of_hasCompactSupport (by fun_prop) k.mul_right
  have e (u : Z) : ∫ z, Z.shift u φ z * f z = ∫ z, φ z * f (z * u) := by
    rw [← integral_mul_right_eq_self _ u]; simp [Flow.shift]
  have j (u : Z) : Integrable fun z => Z.shift u φ z * f z := by simpa [Flow.shift] using (i u).comp_mul_right u⁻¹
  conv_rhs => enter [2, z]; rw [← h L z]
  simp only [Weights.far, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm (φ _)]
  rw [integral_finsetSum _ fun _ _ => (j _).const_mul _, integral_finsetSum _ fun _ _ => (i _).const_mul _]
  simp only [integral_const_mul, e]

variable (Z) in
def lipschitzCompactSupport : Submodule ℝ (Z → ℝ) where
  carrier := {φ | (∃ K, LipschitzWith K φ) ∧ HasCompactSupport φ}
  zero_mem' := ⟨⟨0, .const 0⟩, .zero⟩
  add_mem' := fun ⟨⟨_, a⟩, b⟩ ⟨⟨_, c⟩, d⟩ => ⟨⟨_, a.add c⟩, b.add d⟩
  smul_mem' := fun c _ ⟨⟨_, a⟩, b⟩ => ⟨⟨_, (lipschitzWith_smul c).comp a⟩, b.mul_left (f := fun _ => c)⟩

theorem mem_lipschitzCompactSupport {φ : Z → ℝ} : φ ∈ lipschitzCompactSupport Z ↔ (∃ K, LipschitzWith K φ) ∧ HasCompactSupport φ := .rfl

namespace lipschitzCompactSupport
variable {φ : Z → ℝ} (h : φ ∈ lipschitzCompactSupport Z)
include h

protected theorem continuous : Continuous φ := h.1.choose_spec.continuous

theorem integrable {f : Z → ℝ} (i : LocallyIntegrable f) : Integrable fun z => φ z * f z := by
  simpa only [smul_eq_mul] using i.integrable_smul_left_of_hasCompactSupport (lipschitzCompactSupport.continuous h) h.2

theorem left (x : Z) : (fun z => φ (x * z)) ∈ lipschitzCompactSupport Z :=
  ⟨⟨_, h.1.choose_spec.comp (isometry_mul_left x).lipschitzWith⟩, h.2.comp_homeomorph (.mulLeft x)⟩

theorem shift (x : Z) : Z.shift x φ ∈ lipschitzCompactSupport Z :=
  ⟨⟨_, h.1.choose_spec.comp (isometry_mul_right x⁻¹).lipschitzWith⟩, h.2.comp_homeomorph (.mulRight x⁻¹)⟩

omit h in
theorem exists_bump {z : Z} {U} (n : U ∈ 𝓝 z) : ∃ φ ∈ lipschitzCompactSupport Z, (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ U ∧ ∫ x, φ x = 1 := by
  obtain ⟨r, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 n
  let φ (x : Z) := max (r - dist x z) 0
  have s : tsupport φ ⊆ Metric.closedBall z r :=
    closure_minimal (fun x m => le_of_lt (by simpa [φ] using m : dist x z < r)) Metric.isClosed_closedBall
  have m : φ ∈ lipschitzCompactSupport Z := ⟨⟨_, ((LipschitzWith.const r).sub (.dist_left z)).max_const 0⟩,
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure s⟩
  have q : 0 < ∫ x, φ x :=
    (lipschitzCompactSupport.continuous m).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) m.2 (fun _ => le_max_right ..) (by simpa [φ])
  exact ⟨(∫ x, φ x)⁻¹ • φ, Submodule.smul_mem _ _ m, fun _ => mul_nonneg (by positivity) (le_max_right ..),
    (tsupport_smul_subset_right (fun _ => (∫ x, φ x)⁻¹) φ).trans (s.trans sub), by simp [integral_const_mul, q.ne']⟩
end lipschitzCompactSupport

theorem IsChebotarev.eventually_meets (c : IsChebotarev Fr) {P : DegOne F → Prop} (h : ∀ᶠ v in cofinite, P v) {z : Z} {U} (n : U ∈ 𝓝 z) :
    ∀ᶠ x in atTop, ∃ v, P v ∧ ∃ y ∈ U, IsConj (Fr v) (Z.real x * y) := by
  obtain ⟨φ, m, -, s, i⟩ := lipschitzCompactSupport.exists_bump (inter_mem n (Z.continuous_pos.tendsto z (Ioi_mem_nhds (sub_one_lt _))))
  filter_upwards [(c.spreads (lipschitzCompactSupport.continuous m) m.2).eventually_ne (b₂ := 0) (by simp [i]),
    (eventually_cofinite.1 h).eventually_all.2 fun v _ => eventually_ge_atTop (Z.pos (Fr v) - Z.pos z + 1)] with x ne far
  obtain ⟨v, g, k⟩ : ∃ v g, φ (g * Fr v * g⁻¹ * (Z.real x)⁻¹) ≠ 0 := by
    by_contra! k; simp [mean, classMean, Flow.shift, k] at ne
  obtain ⟨a, b⟩ := s (subset_tsupport _ k)
  refine ⟨v, by_contra fun n => ?_, _, a, isConj_iff.2 ⟨g, by rw [Z.real_comm]; simp⟩⟩
  have := far v n
  simp at b; linarith
end FormsAsCovers.Close
