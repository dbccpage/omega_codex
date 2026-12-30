import Gln.GaussianModel.AllRanks.Ball.Laplacian

noncomputable section
namespace Grand.Ball
open Filter Topology Set

theorem exists_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {C : Set E} (c : Convex ℝ C) {q : E → ℝ} {M : ℝ}
    (b : ∀ x ∈ C, |q x| ≤ M) (u : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ C, ∀ y ∈ C, q x + q y - 2 * q ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) ≤ δ → dist x y < ε)
    (F : Filter E) [F.NeBot] (m : C ∈ F) : ∃ z, ∀ S ∈ F, Convex ℝ S → z ∈ closure S := by
  let T := {t | ∀ S ∈ F, Convex ℝ S → ∃ x ∈ S, q x ≤ t}
  have hM : M ∈ T := fun S s _ => let ⟨x, h, k⟩ := F.nonempty_of_mem (inter_mem s m); ⟨x, h, (abs_le.1 (b x k)).2⟩
  have bd : BddBelow T := ⟨-M, fun t h => let ⟨x, k, l⟩ := h C m c; (abs_le.1 (b x k)).1.trans l⟩
  let G : Filter E :=
    { sets := {U | ∃ S ∈ F, Convex ℝ S ∧ ∃ t ∈ T, ∀ x ∈ S, q x ≤ t → x ∈ U}
      univ_sets := ⟨C, m, c, M, hM, by simp⟩
      sets_of_superset := fun ⟨S, s, k, t, h, l⟩ i => ⟨S, s, k, t, h, fun x a b => i (l x a b)⟩
      inter_sets := fun ⟨S, s, k, t, h, l⟩ ⟨S', s', k', t', h', l'⟩ => ⟨_, inter_mem s s', k.inter k', min t t', by
        rcases min_choice t t' with e | e <;> rwa [e], fun x a b => ⟨l x a.1 (le_min_iff.1 b).1, l' x a.2 (le_min_iff.1 b).2⟩⟩ }
  have nb : G.NeBot := forall_mem_nonempty_iff_neBot.1 fun U ⟨S, s, k, t, h, l⟩ => let ⟨x, a, b⟩ := h S s k; ⟨x, l x a b⟩
  obtain ⟨z, l⟩ := CompleteSpace.complete (f := G) <| Metric.cauchy_iff.2 ⟨nb, fun ε e => by
    obtain ⟨δ, d, h⟩ := u ε e
    obtain ⟨t, ht, lt⟩ := exists_lt_of_csInf_lt ⟨M, hM⟩ (lt_add_of_pos_right (sInf T) (half_pos d))
    have : ¬∀ S ∈ F, Convex ℝ S → ∃ x ∈ S, q x ≤ t - δ / 2 := fun h => by linarith [csInf_le bd h]
    push Not at this
    obtain ⟨S, s, k, l⟩ := this
    refine ⟨{x | x ∈ S ∩ C ∧ q x ≤ t}, ⟨_, inter_mem s m, k.inter c, t, ht, fun x a b => ⟨a, b⟩⟩, fun x a y b => h x a.1.2 y b.1.2 ?_⟩
    linarith [a.2, b.2, l _ (k a.1.1 b.1.1 (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num))]⟩
  exact ⟨z, fun S s k => mem_closure_of_tendsto (f := id) (b := G) l ⟨S, s, k, M, hM, fun x a _ => a⟩⟩

universe u

class Space (X : Type u) extends TopologicalSpace X, CompactSpace X, T2Space X where
  n : ℕ
  A : Type u
  [group : AddCommGroup A]
  [module : Module ℚ A]
  L : Laplacian n A X

attribute [instance_reducible, instance] Space.group Space.module
open Space (A L)

variable {X : Type u} [Space X]

variable (X) in
abbrev Meas := C(X, ℝ) →L[ℝ] ℝ

instance : NormedAddCommGroup (Meas X) := ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(X, ℝ)) (F := ℝ)
instance : NormedSpace ℝ (Meas X) := ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(X, ℝ)) (F := ℝ)

def pt (a : A X) : X := L.shift a L.zero
def dirac (x : X) : Meas X := ContinuousMap.evalCLM ℝ x
def pull (f : C(X, X)) : C(X, ℝ) →L[ℝ] C(X, ℝ) := ⟨⟨⟨(·.comp f), fun _ _ => rfl⟩, fun _ _ => rfl⟩, ContinuousMap.continuous_precomp f⟩

@[simp] theorem dirac_apply (x : X) (h) : dirac x h = h x := rfl
@[simp] theorem pull_apply (f : C(X, X)) (h x) : pull f h x = h (f x) := rfl
theorem shift_pt (a b : A X) : L.shift a (pt b) = pt (a + b) := (L.shift_add ..).symm
theorem denseRange_pt : DenseRange (pt (X := X)) := L.dense_shift

@[elab_as_elim] theorem pt_induction {p : X → Prop} (x : X) (c : IsClosed {x | p x}) (h : ∀ a, p (pt a)) : p x := denseRange_pt.induction_on x c h

theorem abs_le_norm (h : C(X, ℝ)) (x) : |h x| ≤ ‖h‖ := h.norm_coe_le_norm x

theorem norm_le {h : C(X, ℝ)} {t} (l : ∀ x, |h x| ≤ t) : ‖h‖ ≤ t := (h.norm_le ((abs_nonneg _).trans (l L.zero))).2 l

theorem norm_le_of_pt {h : C(X, ℝ)} {t} (l : ∀ a, |h (pt a)| ≤ t) : ‖h‖ ≤ t :=
  norm_le fun x => pt_induction x (isClosed_le (by fun_prop) continuous_const) l

theorem norm_pull_le (f : C(X, X)) (h) : ‖pull f h‖ ≤ ‖h‖ := norm_le fun _ => abs_le_norm h _

theorem abs_apply_le (σ : Meas X) {h t} (l : ‖h‖ ≤ t) : |σ h| ≤ ‖σ‖ * t := σ.le_opNorm_of_le l

inductive Mean : (C(X, ℝ) →L[ℝ] C(X, ℝ)) → Prop
  | shift (a) : Mean (pull (L.shift a))
  | neg {S} : Mean S → Mean (-S)
  | mix {S S'} {s t : ℝ} : Mean S → Mean S' → 0 ≤ s → 0 ≤ t → s + t = 1 → Mean (s • S + t • S')

theorem convex_mean : Convex ℝ {S | Mean (X := X) S} := fun _ a _ b _ _ => a.mix b

namespace Mean
variable {S : C(X, ℝ) →L[ℝ] C(X, ℝ)} {h z : C(X, ℝ)}

theorem le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Mean S) (Λ : C(X, ℝ) →ₗ[ℝ] E) {r} (l : ∀ a, ‖Λ (pull (L.shift a) h)‖ ≤ r) :
    ‖Λ (S h)‖ ≤ r := by
  induction m with
  | shift a => exact l a
  | neg _ i => simpa
  | mix _ _ s t e i j => simpa using convex_closedBall (0 : E) r (mem_closedBall_zero_iff.2 i) (mem_closedBall_zero_iff.2 j) s t e

theorem mem (m : Mean S) (d : h ∈ L.D) : S h ∈ L.D := by
  induction m with
  | shift a => exact L.shift_mem a d
  | neg _ i => exact L.D.neg_mem i
  | mix _ _ s t e i j => exact L.D.add_mem (L.D.smul_mem _ i) (L.D.smul_mem _ j)

theorem swap (m : Mean S) {Λ : Meas X} (e : ∀ a, z (pt a) = Λ (pull (L.shift a) h)) : Λ (S h) = S z L.zero := by
  induction m with
  | shift a => exact (e a).symm
  | neg _ i => simpa
  | mix _ _ s t e i j => simp [i, j]

end Mean

theorem Δ_pull {h : C(X, ℝ)} (d : h ∈ L.D) (a g) : L.Δ (pull (L.shift a) h) g = L.Δ h (pull (L.shift (-a)) g) := by
  rw [← L.Δ_shift a _ d]; congr 1; ext x; simp [← L.shift_add, L.shift_zero]

theorem norm_Δ_pull {h : C(X, ℝ)} (d : h ∈ L.D) (a) : ‖L.Δ (pull (L.shift a) h)‖ ≤ ‖L.Δ h‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => Δ_pull d a g ▸ abs_apply_le _ (norm_pull_le ..)

theorem exists_mean {σ : Meas X} (l : ‖σ‖ ≤ 1) (I : Finset C(X, ℝ)) {ε : ℝ} (e : 0 < ε) : ∃ S, Mean S ∧ ∀ h ∈ I, dist (σ h) (S h L.zero) < ε := by
  classical
  let F : (C(X, ℝ) →L[ℝ] C(X, ℝ)) →ₗ[ℝ] I → ℝ := ⟨⟨fun S i => S i L.zero, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  suffices (fun i : I => σ i) ∈ closure (F '' {S | Mean S}) by
    obtain ⟨_, ⟨S, m, rfl⟩, d⟩ := Metric.mem_closure_iff.1 this ε e
    exact ⟨S, m, fun h i => (dist_pi_lt_iff e).1 d ⟨h, i⟩⟩
  by_contra n
  obtain ⟨f, u, a, b⟩ := geometric_hahn_banach_closed_point (convex_mean.linear_image F).closure isClosed_closure n
  obtain ⟨h, k⟩ : ∃ h, ∀ Λ : Meas X, f (fun i => Λ i) = Λ h :=
    ⟨∑ i : I, f (fun j => if i = j then 1 else 0) • i.1, fun Λ => (f.toLinearMap.pi_apply_eq_sum_univ _).trans (by simp [mul_comm])⟩
  have key {S} (m : Mean S) : S h L.zero < u := (k ((dirac L.zero).comp S)).symm.trans_lt (a _ (subset_closure ⟨S, m, rfl⟩))
  have : ‖h‖ ≤ u := norm_le_of_pt fun a => abs_le'.2 ⟨(key (.shift a)).le, (key (Mean.shift a).neg).le⟩
  rw [k] at b
  nlinarith [(abs_le.1 (abs_apply_le σ this)).2, norm_nonneg h]

theorem sq_le_of_symm {D : Submodule ℝ C(X, ℝ)} {Δ : C(X, ℝ) →ₗ[ℝ] Meas X} (p : ∀ {h}, h ∈ D → 0 ≤ Δ h h) {g h} (a : g ∈ D) (b : h ∈ D)
    (s : Δ g h = Δ h g) : Δ g h ^ 2 ≤ Δ g g * Δ h h := by
  have := discrim_le_zero (a := Δ g g) (b := 2 * Δ g h) (c := Δ h h) fun t => (p (D.add_mem (D.smul_mem t a) b)).trans_eq (by simp [s]; ring)
  unfold discrim at this; linarith

theorem exists_conv_of_mem {σ : Meas X} (l : ‖σ‖ ≤ 1) {h : C(X, ℝ)} (d : h ∈ L.D) (v : h L.inf = 0) :
    ∃ z, ∀ (Λ : Meas X) (z' : C(X, ℝ)), (∀ a, z' (pt a) = Λ (pull (L.shift a) h)) → Λ z = σ z' := by
  classical
  choose S m near using fun i : Finset C(X, ℝ) × ℕ => exists_mean l i.1 (Nat.one_div_pos_of_nat (n := i.2))
  obtain ⟨z, k⟩ := exists_mem_closure (convex_mean.linear_image (ContinuousLinearMap.apply ℝ C(X, ℝ) h).toLinearMap) (q := fun g => L.Δ g g)
    (M := ‖L.Δ h‖ * ‖h‖) (by
      rintro _ ⟨S, m, rfl⟩
      exact (abs_apply_le _ (Mean.le m .id fun a => norm_pull_le ..)).trans (by gcongr; exact Mean.le m L.Δ (norm_Δ_pull d)))
    (fun ε e => by
      obtain ⟨C, u⟩ := (L (X := X)).unit
      obtain ⟨g, dg, -, u⟩ := u {h} (ε / 4) (by positivity)
      obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (a := (ε / 4) ^ 2) (by positivity) (2 * L.Δ g g)
      refine ⟨δ, p, ?_⟩
      rintro _ ⟨S, m : Mean S, rfl⟩ _ ⟨S', m' : Mean S', rfl⟩ le
      have key {S} (m : Mean S) (a) : |L.Δ g (pull (L.shift a) (S h)) - S h (pt a)| ≤ ε / 4 :=
        m.le ((L.Δ g).comp (pull (L.shift a)) - dirac (pt a)).toLinearMap fun b => by
          have : pull (L.shift a) (pull (L.shift b) h) = h.comp (L.shift (b + a)) := by ext; simp [L.shift_add]
          simpa [v, this, pt, L.shift_add] using u h (by simp) (b + a)
      have df := L.D.sub_mem (m.mem d) (m'.mem d)
      have en : L.Δ (S h - S' h) (S h - S' h) ≤ 2 * δ := by simp at le ⊢; linarith
      refine (dist_eq_norm (S h) (S' h)).trans_lt ((norm_le_of_pt (t := 3 * ε / 4) fun a => ?_).trans_lt (by linarith))
      have cs := sq_le_of_symm L.nonneg dg (L.shift_mem a df) (L.symm dg (L.shift_mem a df))
      rw [L.Δ_shift a _ df] at cs
      have : |L.Δ g (pull (L.shift a) (S h - S' h))| ≤ ε / 4 := abs_le_of_sq_le_sq (cs.trans (by nlinarith [L.nonneg dg])) (by positivity)
      have k := key m a; have k' := key m' a
      simp only [map_sub, ContinuousMap.sub_apply, abs_le] at this k k' ⊢
      constructor <;> linarith [this.1, this.2, k.1, k.2, k'.1, k'.2])
    (map (fun i => S i h) (atTop ×ˢ atTop)) (mem_map.2 (univ_mem' fun i => ⟨S i, m i, rfl⟩))
  refine ⟨z, fun Λ z' e => eq_of_forall_dist_le fun ε p => ?_⟩
  refine (Metric.isClosed_closedBall.preimage Λ.continuous).closure_subset (k _ (mem_map.2 ?_) ((convex_closedBall (σ z') ε).linear_preimage Λ.toLinearMap))
  filter_upwards [(eventually_ge_atTop ({z'} : Finset _)).prod_mk ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p)] with i ⟨a, b⟩
  simpa [(m i).swap e, dist_comm] using (near i z' (a (by simp))).le.trans b

theorem exists_conv (σ : Meas X) (h : C(X, ℝ)) : ∃ z : C(X, ℝ), ∀ a, z (pt a) = σ (pull (L.shift a) h) := by
  have key {h : C(X, ℝ)} (d : h ∈ L.D) : ∃ z : C(X, ℝ), ∀ a, z (pt a) = σ (pull (L.shift a) h) := by
    obtain ⟨c, p, l⟩ := exists_pos_mul_lt one_pos ‖σ‖
    obtain ⟨z, e⟩ := exists_conv_of_mem (σ := c • σ) (by rw [norm_smul, Real.norm_of_nonneg p.le]; linarith)
      (L.D.sub_mem d (L.D.smul_mem (h L.inf) L.one_mem)) (by simp)
    refine ⟨c⁻¹ • z + (h L.inf * σ 1) • 1, fun a => ?_⟩
    have := e (dirac (pt a)) (pull (L.shift a) h - h L.inf • 1) fun b => by simp [shift_pt, add_comm]
    simp only [dirac_apply] at this
    simp [this]; field_simp; ring
  obtain ⟨g, d, t⟩ := mem_closure_iff_seq_limit.1 (L.dense h)
  choose z e using fun i => key (d i)
  obtain ⟨b, -, l, s⟩ := cauchySeq_iff_le_tendsto_0.1 t.cauchySeq
  obtain ⟨w, k⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0 (s := z) (fun i => ‖σ‖ * b i)
    (fun i j N p q => (dist_eq_norm ..).trans_le <| norm_le_of_pt fun a => by
      simpa [e] using abs_apply_le σ ((norm_pull_le (L.shift a) (g i - g j)).trans (dist_eq_norm (g i) _ ▸ l i j N p q)))
    (by simpa using s.const_mul ‖σ‖)
  exact ⟨w, fun a => tendsto_nhds_unique (((dirac (pt a)).continuous.tendsto _).comp k)
    ((((σ.comp (pull (L.shift a))).continuous.tendsto _).comp t).congr fun i => (e i a).symm)⟩

theorem ext_pt {g h : C(X, ℝ)} (e : ∀ a, g (pt a) = h (pt a)) : g = h := ContinuousMap.ext fun x => pt_induction x (isClosed_eq g.2 h.2) e

variable (X) in
theorem exists_bilinear : ∃ c : Meas X →L[ℝ] C(X, ℝ) →L[ℝ] C(X, ℝ), ∀ σ h a, c σ h (pt a) = σ (pull (L.shift a) h) := by
  choose c e using exists_conv (X := X)
  exact ⟨(LinearMap.mk₂ ℝ c (fun _ _ _ => ext_pt (by simp [e])) (fun _ _ _ => ext_pt (by simp [e])) (fun _ _ _ => ext_pt (by simp [e]))
    fun _ _ _ => ext_pt (by simp [e])).mkContinuous₂ 1 fun σ h => norm_le_of_pt fun a => by simpa [e] using abs_apply_le σ (norm_pull_le ..), e⟩

def conv : Meas X →L[ℝ] C(X, ℝ) →L[ℝ] C(X, ℝ) := (exists_bilinear X).choose

theorem conv_pt (σ : Meas X) (h a) : conv σ h (pt a) = σ (pull (L.shift a) h) := (exists_bilinear X).choose_spec σ h a

theorem conv_swap (Λ σ : Meas X) (h) : Λ (conv σ h) = σ (conv Λ h) := by
  refine (L (X := X)).dense.induction (P := fun h => Λ (conv σ h) = σ (conv Λ h)) (fun h d => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) h
  obtain ⟨c, p, l⟩ := exists_pos_mul_lt one_pos ‖σ‖
  obtain ⟨z, e⟩ := exists_conv_of_mem (σ := c • σ) (by rw [norm_smul, Real.norm_of_nonneg p.le]; linarith)
    (L.D.sub_mem d (L.D.smul_mem (h L.inf) L.one_mem)) (by simp)
  obtain rfl : z = conv (c • σ) (h - h L.inf • 1) :=
    ext_pt fun a => (e (dirac (pt a)) _ fun b => by simp [shift_pt, add_comm]).trans (conv_pt ..).symm
  have one (σ : Meas X) : conv σ 1 = σ 1 • 1 := ext_pt fun a => (conv_pt ..).trans (mul_one _).symm
  have := e Λ _ (conv_pt Λ _)
  simp [one] at this
  linarith [this.resolve_right p.ne']

end Grand.Ball
