import Gln.GaussianModel.AllRanks.Laplacian.CompactifiedGroup
import Gln.GaussianModel.AllRanks.Laplacian.BandLimitedVectors

noncomputable section
namespace Grand.Laplace.Space
open Set Filter Topology Pointwise MeasureTheory

variable (Ω : Space)

def pull (γ : C(Ω.X, Ω.X)) : C(Ω.X, ℝ) →L[ℝ] C(Ω.X, ℝ) := ⟨⟨⟨(·.comp γ), fun _ _ => rfl⟩, fun _ _ => rfl⟩, ContinuousMap.continuous_precomp γ⟩

@[simp] theorem pull_apply (γ h x) : Ω.pull γ h x = h (γ x) := rfl

def ops : Subalgebra ℝ (C(Ω.X, ℝ) →L[ℝ] C(Ω.X, ℝ)) := .centralizer ℝ (Set.centralizer (range fun a => Ω.pull (Ω.shift a)))

def Op : Type := Ω.ops

instance : CommRing Ω.ops where
  mul_comm P Q := Subtype.ext <| Set.centralizer_centralizer_comm_of_comm (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; ext; simp [vadd_comm a]) _ P.2 _ Q.2

instance : CommRing Ω.Op := inferInstanceAs (CommRing Ω.ops)
instance : Algebra ℝ Ω.Op := inferInstanceAs (Algebra ℝ Ω.ops)

instance : Module Ω.Op C(Ω.X, ℝ) where
  smul P := P.1
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero P := map_zero P.1
  smul_add P := map_add P.1
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance : IsScalarTower ℝ Ω.Op C(Ω.X, ℝ) := ⟨fun _ _ _ => rfl⟩
instance : ContinuousConstSMul Ω.Op C(Ω.X, ℝ) := ⟨fun P => P.1.continuous⟩

def act : Ω.Op →ₗ[ℝ] C(Ω.X, ℝ) → C(Ω.X, ℝ) := ⟨⟨fun P h => P • h, fun _ _ => rfl⟩, fun _ _ => rfl⟩

instance : TopologicalSpace Ω.Op := .induced Ω.act inferInstance
instance : IsTopologicalAddGroup Ω.Op := isTopologicalAddGroup_induced Ω.act
instance : ContinuousSMul ℝ Ω.Op := continuousSMul_induced Ω.act

def T (a : Ω.A) : Ω.Op := ⟨Ω.pull (Ω.shift a), Set.subset_centralizer_centralizer ⟨a, rfl⟩⟩

def Mean (O : Set Ω.A) (S : Ω.Op) : Prop := S ∈ closure (convexHull ℝ (Ω.T '' O))

variable {Ω} {P Q S S' : Ω.Op} {O O' : Set Ω.A} {g h : C(Ω.X, ℝ)} {x : Ω.X} {r ε : ℝ} {I : Type*}

@[ext] theorem Op.ext (e : ∀ (h : C(Ω.X, ℝ)) x, (P • h) x = (Q • h) x) : P = Q := Subtype.ext (ContinuousLinearMap.ext fun h => ContinuousMap.ext (e h))

theorem Op.tendsto_iff {l : Filter I} {S : I → Ω.Op} : Tendsto S l (𝓝 P) ↔ ∀ h : C(Ω.X, ℝ), Tendsto (S · • h) l (𝓝 (P • h)) :=
  (IsInducing.induced Ω.act).tendsto_nhds_iff.trans tendsto_pi_nhds

@[fun_prop] theorem Op.continuous_smul [TopologicalSpace I] {S : I → Ω.Op} (c : Continuous S) (h : C(Ω.X, ℝ)) : Continuous (S · • h) :=
  continuous_iff_continuousAt.2 fun i => tendsto_iff.1 (c.tendsto i) h

instance : T2Space Ω.Op :=
  .of_injective_continuous (f := Ω.act) (fun _ _ e => Op.ext fun h => DFunLike.congr_fun (congrFun e h)) continuous_induced_dom

theorem Op.continuous_mul (Q : Ω.Op) : Continuous (· * Q) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_iff.2 fun h => tendsto_iff.1 tendsto_id (Q • h)

@[simp] theorem T_apply (a) (h : C(Ω.X, ℝ)) (x) : (Ω.T a • h) x = h (a +ᵥ x) := rfl
@[simp] theorem T_zero : Ω.T 0 = 1 := by ext; simp
theorem T_add (a b) : Ω.T (a + b) = Ω.T a * Ω.T b := by ext; simp [mul_smul, vadd_vadd, add_comm]

@[fun_prop] theorem continuous_T : Continuous Ω.T := continuous_induced_rng.2 <| continuous_pi fun h =>
  ContinuousMap.continuous_of_continuous_uncurry _ (h.continuous.comp continuous_vadd)

instance : Star Ω.Op := ⟨fun P => ⟨Ω.pull (Ω.scale (-1)) * P.1 * Ω.pull (Ω.scale (-1)), fun Q q => by
  set R := Ω.pull (Ω.scale (-1))
  have i (F) : R * (R * F) = F := by ext; simp [R]
  have j : R * R = 1 := i 1
  have k (a) : Ω.pull (Ω.shift a) = R * Ω.pull (Ω.shift (-a)) * R := by ext; simp [R]
  have := P.2 (R * Q * R) (by rintro _ ⟨a, rfl⟩; simpa [k a, mul_assoc, i] using congrArg (R * · * R) (q _ ⟨-a, rfl⟩))
  simpa [mul_assoc, i, j] using congrArg (R * · * R) this⟩⟩

theorem star_smul_eq (P : Ω.Op) (h : C(Ω.X, ℝ)) : star P • h = Ω.pull (Ω.scale (-1)) (P • Ω.pull (Ω.scale (-1)) h) := rfl

@[simp] theorem pull_neg_neg : Ω.pull (Ω.scale (-1)) (Ω.pull (Ω.scale (-1)) h) = h := by ext; simp

instance : StarRing Ω.Op where
  star_involutive P := by ext; simp [star_smul_eq]
  star_mul P Q := by rw [mul_comm]; ext; simp [star_smul_eq, mul_smul]
  star_add P Q := by ext; simp [star_smul_eq, add_smul]

instance : StarModule ℝ Ω.Op := ⟨fun c P => by ext; simp [star_smul_eq]⟩

instance : ContinuousStar Ω.Op :=
  ⟨continuous_induced_rng.2 <| continuous_pi fun h => (Ω.pull (Ω.scale (-1))).continuous.comp (Op.continuous_smul continuous_id (Ω.pull _ h))⟩

@[simp] theorem star_T (a) : star (Ω.T a) = Ω.T (-a) := by ext; simp [star_smul_eq]

theorem mean_T {a} (m : a ∈ O) : Ω.Mean O (Ω.T a) := subset_closure (subset_convexHull _ _ ⟨a, m, rfl⟩)
theorem mean_one (m : 0 ∈ O) : Ω.Mean O 1 := T_zero (Ω := Ω) ▸ mean_T m
theorem convex_mean : Convex ℝ {S | Ω.Mean O S} := (convex_convexHull ..).closure
theorem isClosed_mean : IsClosed {S | Ω.Mean O S} := isClosed_closure

namespace Mean

theorem mem {K : Set Ω.Op} (m : Ω.Mean O S) (c : IsClosed K) (v : Convex ℝ K) (t : ∀ a ∈ O, Ω.T a ∈ K) : S ∈ K :=
  closure_minimal (convexHull_min (image_subset_iff.2 t) v) c m

theorem smul_mem {K : Set C(Ω.X, ℝ)} (m : Ω.Mean O S) (c : IsClosed K) (v : Convex ℝ K) (t : ∀ a ∈ O, Ω.T a • h ∈ K) : S • h ∈ K :=
  m.mem (c.preimage (Op.continuous_smul continuous_id h)) (v.linear_preimage (LinearMap.proj h ∘ₗ Ω.act)) t

theorem mono (m : Ω.Mean O S) (l : O ⊆ O') : Ω.Mean O' S := m.mem isClosed_mean convex_mean fun _ i => mean_T (l i)

theorem univ (m : Ω.Mean O S) : Ω.Mean univ S := m.mono (subset_univ _)

theorem mul (m : Ω.Mean O S) (m' : Ω.Mean O' S') : Ω.Mean (O + O') (S * S') := by
  have k {O₁ S} (Q) (m : Ω.Mean O₁ S) (t : ∀ a ∈ O₁, Ω.Mean (O + O') (Q * Ω.T a)) : Ω.Mean (O + O') (S * Q) :=
    m.mem (isClosed_mean.preimage Q.continuous_mul) (convex_mean.linear_preimage (LinearMap.mulRight ℝ Q)) fun a i => by
      simpa [mul_comm] using t a i
  exact k _ m fun a i => k _ m' fun b j => T_add a b ▸ mean_T (add_mem_add i j)

theorem mul' (m : Ω.Mean O S) (m' : Ω.Mean O' S') : Ω.Mean .univ (S * S') := (m.mul m').univ

protected theorem star (m : Ω.Mean O S) : Ω.Mean (-O) (star S) :=
  m.mem (isClosed_mean.preimage continuous_star) (convex_mean.is_linear_preimage ⟨star_add, by simp⟩) fun a i => by
    simpa using mean_T (neg_mem_neg.2 i)

theorem apply_mem {K : Set ℝ} (m : Ω.Mean O S) (c : IsClosed K) (v : Convex ℝ K) (t : ∀ a ∈ O, h (a +ᵥ x) ∈ K) : (S • h) x ∈ K :=
  m.smul_mem (c.preimage (continuous_eval_const x)) (v.is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩) t

theorem le (m : Ω.Mean O S) (t : ∀ a ∈ O, h (a +ᵥ x) ≤ r) : (S • h) x ≤ r := m.apply_mem isClosed_Iic (convex_Iic r) t
theorem ge (m : Ω.Mean O S) (t : ∀ a ∈ O, r ≤ h (a +ᵥ x)) : r ≤ (S • h) x := m.apply_mem isClosed_Ici (convex_Ici r) t

theorem abs_sub_le (m : Ω.Mean O S) (t : ∀ a ∈ O, |h (a +ᵥ x) - r| ≤ ε) : |(S • h) x - r| ≤ ε :=
  m.apply_mem Metric.isClosed_closedBall (convex_closedBall r ε) t

theorem const (m : Ω.Mean O S) (r : ℝ) : S • ContinuousMap.const Ω.X r = .const _ r :=
  ContinuousMap.ext fun _ => (m.le (by simp)).antisymm (m.ge (by simp))

theorem apply_inf (m : Ω.Mean O S) (h : C(Ω.X, ℝ)) : (S • h) Ω.inf = h Ω.inf := (m.le (by simp)).antisymm (m.ge (by simp))

theorem norm_le (m : Ω.Mean O S) (h : C(Ω.X, ℝ)) : ‖S • h‖ ≤ ‖h‖ :=
  mem_closedBall_zero_iff.1 <| m.smul_mem Metric.isClosed_closedBall (convex_closedBall ..) fun _ _ =>
    mem_closedBall_zero_iff.2 ((ContinuousMap.norm_le_of_nonempty _).2 fun _ => h.norm_coe_le_norm _)

theorem le_smul (m : Ω.Mean O S) (l : ∀ x, g x ≤ h x) (x) : (S • g) x ≤ (S • h) x := by
  simpa [smul_sub] using m.le (h := g - h) (x := x) (r := 0) (by simp [l])

theorem approx (m : Ω.Mean O S) (F : List C(Ω.X, ℝ)) (p : 0 < ε) : ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℝ) (b : ι → Ω.A),
    (∀ i, 0 < m i) ∧ ∑ i, m i = 1 ∧ (∀ i, b i ∈ O) ∧ ∀ h ∈ F, ∀ x, |∑ i, m i * h (b i +ᵥ x) - (S • h) x| ≤ ε := by
  have : ∀ᶠ P in 𝓝 S, ∀ h ∈ F, ‖P • h - S • h‖ ≤ ε := F.finite_toSet.eventually_all.2 fun h _ =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (Op.tendsto_iff.1 tendsto_id h)).eventually_le_const p
  obtain ⟨P, n, c⟩ := mem_closure_iff_nhds.1 m _ this
  obtain ⟨ι, _, z, w, r, -, w0, w1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull c
  choose b o e using range_subset_iff.1 r
  exact ⟨ι, _, w, b, w0, w1, o, fun h i x => by simpa [Finset.sum_smul, ← e] using (ContinuousMap.norm_coe_le_norm _ x).trans (n h i)⟩

end Mean

theorem mean_near {N : Set Ω.Op} (n : N ∈ 𝓝 1) : ∃ O ∈ 𝓝 0, ∀ S, Ω.Mean O S → S ∈ N := by
  have : LocallyConvexSpace ℝ Ω.Op := .induced Ω.act
  obtain ⟨Z, z, c, s⟩ := exists_mem_nhds_isClosed_subset n
  obtain ⟨K, ⟨k, v⟩, l⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) _).mem_iff.1 z
  exact ⟨_, continuous_T.tendsto' 0 1 T_zero k, fun S m => s (closure_minimal l c (m.mem isClosed_closure v.closure fun _ i => subset_closure i))⟩

theorem exists_mean {l : Filter I} [l.NeBot] {S : I → Ω.Op} {f : C(Ω.X, ℝ) → C(Ω.X, ℝ)} (m : ∀ᶠ i in l, Ω.Mean O (S i))
    (t : ∀ h, Tendsto (S · • h) l (𝓝 (f h))) : ∃ P, Ω.Mean O P ∧ ∀ h, P • h = f h := by
  let L := (linearMapOfTendsto f (fun i => (S i).1.toLinearMap) (tendsto_pi_nhds.2 t)).mkContinuous 1 fun h =>
    le_of_tendsto (t h).norm (m.mono fun _ m => by simpa using m.norm_le h)
  let P : Ω.Op := ⟨L, fun Q q => ContinuousLinearMap.ext fun h => tendsto_nhds_unique ((Q.continuous.tendsto _).comp (t h))
    ((t (Q h)).congr fun i => (DFunLike.congr_fun ((S i).2 Q q) h).symm)⟩
  exact ⟨P, isClosed_mean.mem_of_tendsto (Op.tendsto_iff.2 t) m, fun _ => rfl⟩

theorem exists_mean_integral [MeasurableSpace I] {μ : Measure I} {κ : I → ℝ} {S : I → Ω.Op} (n : ∀ y, 0 ≤ κ y) (o : ∫ y, κ y ∂μ = 1)
    (m : ∀ y, κ y ≠ 0 → Ω.Mean O (S y)) (i : ∀ h : C(Ω.X, ℝ), Integrable (fun y => κ y • S y • h) μ) :
    ∃ P, Ω.Mean O P ∧ ∀ h : C(Ω.X, ℝ), P • h = ∫ y, κ y • S y • h ∂μ := by
  have k (p : Finset C(Ω.X, ℝ) × ℕ) : ∃ P, Ω.Mean O P ∧ ∀ h ∈ p.1, dist (P • h) (∫ y, κ y • S y • h ∂μ) ≤ 1 / (p.2 + 1) := by
    let L : Ω.Op →ₗ[ℝ] p.1 → C(Ω.X, ℝ) := LinearMap.funLeft ℝ _ (↑) ∘ₗ Ω.act
    have j : Integrable (fun y => κ y • L (S y)) μ := .of_eval fun h => i h
    obtain ⟨_, ⟨P, a, rfl⟩, b⟩ := Metric.mem_closure_iff.1 (integral_smul_mem isClosed_closure (convex_mean.linear_image L).closure n o j
      fun y e => subset_closure ⟨_, m y e, rfl⟩) (1 / (p.2 + 1)) (by positivity)
    exact ⟨P, a, fun h e => by
      rw [dist_comm]; exact le_trans (by rw [eval_integral fun h => j.eval h]; rfl) ((dist_le_pi_dist _ _ ⟨h, e⟩).trans b.le)⟩
  choose P a b using k
  refine exists_mean (l := atTop ×ˢ atTop) (.of_forall a) fun h => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  exact ((eventually_ge_atTop {h}).prod_inl _).mono fun p e => b p h (by simpa using e)

theorem le_of_pt {f f' : Ω.X → ℝ} (a : ∀ a, f (Ω.pt a) ≤ f' (Ω.pt a)) (i : f Ω.inf ≤ f' Ω.inf) (x) (c : Continuous f := by fun_prop)
    (c' : Continuous f' := by fun_prop) : f x ≤ f' x := by
  by_cases e : x = Ω.inf
  exacts [e ▸ i, of_pt (isClosed_le c c') univ_mem e fun b _ => a b]

end Grand.Laplace.Space
