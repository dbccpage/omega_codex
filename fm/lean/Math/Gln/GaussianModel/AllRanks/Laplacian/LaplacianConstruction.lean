import Gln.GaussianModel.AllRanks.Laplacian.ExactPotentialsDense

noncomputable section
namespace Grand
open Set Filter Topology MeasureTheory

namespace CappedLatticeSystems
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {W : CappedLatticeSystems X} {h : C(X, ℝ)} {d : ℝ} {U : C(X, ℝ) → ℝ}

variable (W) in
def domain : Submodule ℝ C(X, ℝ) :=
  ⟨⟨⟨{h | ∃ d, W.Deg h d}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, _, deg_const 0⟩, fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩⟩

theorem Weight.mem_domain (u : W.Weight) : u.fn ∈ W.domain := ⟨_, deg_fn le_rfl⟩

theorem const_mem (r : ℝ) : .const X r ∈ W.domain := ⟨_, deg_const r⟩

theorem sup_mem [T2Space X] {g} (a : g ∈ W.domain) (b : h ∈ W.domain) : g ⊔ h ∈ W.domain := by
  convert add_mem (show (g - h) ⊔ 0 ∈ W.domain from (sub_mem a b).imp fun _ D => D.sup 0) b using 1
  ext; simp [← max_add_add_right]

variable [MeasurableSpace X] [W.ClosedPaths]

theorem Weight.upper_le_add (u : W.Weight) (f g : C(X, ℝ)) : u.upper f ≤ u.upper g + ‖f - g‖ * u.deg := by
  have l (x) : f x ≤ g x + ‖f - g‖ := sub_le_iff_le_add'.1 ((f - g).apply_le_norm x)
  obtain ⟨r, r0, e⟩ := exists_nonneg_add_of_le (ciSup_le fun x => (l x).trans (add_le_add (le_top g x) le_rfl))
  have i := u.intervalIntegrable_innerMass fun x => (⨆ x, g x) - g x
  have a := intervalIntegral.integral_mono r0 (i ..) intervalIntegrable_const fun _ => u.innerMass_le_deg _
  have b : ∫ t in r..r + 2 * ‖f‖, u.trap {x | t ≤ (⨆ x, g x) - g x} ≤ ∫ t in 0..2 * ‖f‖, u.trap {x | t ≤ (⨆ x, f x) - f x} := by
    nth_rw 1 [← add_zero r, ← intervalIntegral.integral_comp_add_left]
    simp only [← le_sub_iff_add_le' (a := r)]
    exact intervalIntegral.integral_mono (by positivity) (u.intervalIntegrable_innerMass ..) (u.intervalIntegrable_innerMass ..) fun t =>
      u.capturedWeight_mono fun x h => show t ≤ _ by linarith [h.out, l x]
  have c : ∫ t in r + 2 * ‖f‖..r + 2 * ‖f‖ + 2 * ‖g‖, u.trap {x | t ≤ (⨆ x, g x) - g x} ≤ 0 := by
    rw [intervalIntegral.integral_of_le (by simp)]
    exact setIntegral_nonpos measurableSet_Ioc fun t m =>
      (u.capturedWeight_mono fun x h => by linarith [h.out, l x, m.1, ciSup_le f.apply_le_norm, f.neg_norm_le_apply x]).trans u.innerMass_empty_nonpos
  have k := intervalIntegral.integral_mono_interval (a := 0) (b := 2 * ‖g‖) (d := r + 2 * ‖f‖ + 2 * ‖g‖) le_rfl (by positivity)
    (le_add_of_nonneg_left (by positivity)) (.of_forall fun _ => u.capturedWeight_nonneg _) (i ..)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 r) (i _ (r + _ + _)),
    ← intervalIntegral.integral_add_adjacent_intervals (i r (r + 2 * ‖f‖)) (i ..)] at k
  rw [intervalIntegral.integral_const, smul_eq_mul] at a
  rw [upper, upper]; linarith [congrArg (· * u.deg) e]

theorem Bound.bound_add_norm_sub (B : W.Bound d h U) (g) : W.Bound d h fun f => U g + 2 * d * ‖f - g‖ :=
  B.induction (P := fun d h U => W.Bound d h fun f => U g + 2 * d * ‖f - g‖) isClosed_bound fun u w d U e D l => bound_sub e D fun f => by
    have := w.upper_le_add (-f) (-g)
    rw [← neg_sub', norm_neg, deg_congr e] at this
    nlinarith [u.upper_le_add f g, l g, norm_nonneg (f - g)]

end CappedLatticeSystems

namespace Laplace.Setting
open Space CappedLatticeSystems Stage

variable (Ω : Setting)

def Exact (p : C(Ω.X, ℝ)) (μ : C(Ω.X, ℝ) →L[ℝ] ℝ) : Prop := ∃ d, Ω.W.Bound d p μ

theorem dense_domain : Dense (Ω.W.domain : Set C(Ω.X, ℝ)) := by
  refine dense_iff_closure_eq.2 (ContinuousMap.sublattice_closure_eq_top _ ⟨0, zero_mem Ω.W.domain⟩
    (fun f a g b => by simpa [neg_sup] using neg_mem (sup_mem (neg_mem a) (neg_mem b))) (fun f a g b => sup_mem a b) fun v x y => ?_)
  obtain rfl | n := eq_or_ne x y
  · exact ⟨_, const_mem (v x), rfl, rfl⟩
  obtain ⟨u, e⟩ := Ω.separates n
  exact ⟨_, add_mem (Ω.W.domain.smul_mem ((v x - v y) / (u x - u y)) (sub_mem u.mem_domain (const_mem (u y)))) (const_mem (v y)), by simp [sub_ne_zero.2 e]⟩

variable {Ω} {p g h : C(Ω.X, ℝ)} {μ ν : C(Ω.X, ℝ) →L[ℝ] ℝ} {d : ℝ} {U : C(Ω.X, ℝ) → ℝ}

theorem Exact.le (e : Ω.Exact p μ) (B : Ω.W.Bound d h U) : μ h ≤ U p := e.elim fun _ A => exact_le A (map_neg μ) B

theorem Exact.symm (a : Ω.Exact p μ) (b : Ω.Exact h ν) : μ h = ν p := (b.elim fun _ => a.le).antisymm (a.elim fun _ => b.le)

theorem Exact.mem (a : Ω.Exact p μ) : p ∈ Ω.W.domain := a.imp fun _ => Bound.deg

theorem exists_exact (m : h ∈ Ω.W.domain) : ∃ (p : ℕ → C(Ω.X, ℝ)) (μ : ℕ → C(Ω.X, ℝ) →L[ℝ] ℝ) (C : ℝ), Tendsto p atTop (𝓝 h) ∧
    (∀ n, Ω.Exact (p n) (μ n)) ∧ (∀ n, ‖μ n‖ ≤ C) ∧ ∀ n, 0 ≤ μ n (p n ⊔ 0) := by
  obtain ⟨d, D⟩ := m
  choose P p c b l using fun n : ℕ => exists_near (D.mono (le_max_left d 1)) (by positivity) (n.one_div_pos_of_nat (α := ℝ))
  refine ⟨fun n => p n - .const _ (-h Ω.inf), fun n => mass (P n), _, tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (by simp)
    (fun n => (congrArg norm (by ext; simp; ring)).trans_le (l n)) tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ?_, b, fun n => charge_nonneg (c n) _⟩
  exact (charge_bound (c n)).imp fun _ B => by simpa [sub_eq_add_neg, ← mass_apply] using B.add (deg_const (-h Ω.inf)).neg

theorem of_exact {Z : Set C(Ω.X, ℝ)} (c : IsClosed Z) (e : ∀ p μ, Ω.Exact p μ → p ∈ Z) (g) : g ∈ Z :=
  closure_minimal (fun _ m => let ⟨_, _, _, t, a, _⟩ := exists_exact m; c.mem_of_tendsto t (.of_forall fun n => e _ _ (a n))) c (Ω.dense_domain g)

theorem ext_exact (e : ∀ p κ, Ω.Exact p κ → μ p = ν p) : μ = ν := ContinuousLinearMap.ext (of_exact (isClosed_eq μ.continuous ν.continuous) e)

variable (Ω) in
theorem exists_laplacian : ∃ Δ : C(Ω.X, ℝ) →ₗ[ℝ] C(Ω.X, ℝ) →L[ℝ] ℝ, ∀ h ∈ Ω.W.domain, ∀ p μ, Ω.Exact p μ → Δ h p = μ h := by
  have (h : Ω.W.domain) : ∃ ν : C(Ω.X, ℝ) →L[ℝ] ℝ, ∀ p μ, Ω.Exact p μ → ν p = μ h := by
    obtain ⟨p, μ, C, t, e, b, -⟩ := exists_exact h.2
    obtain ⟨_, ⟨ν, -, rfl⟩, l⟩ := (ContinuousLinearMap.isCompact_image_coe_closedBall (0 : C(Ω.X, ℝ) →L[ℝ] ℝ) C).ultrafilter_le_nhds'
      ((Ultrafilter.of atTop).map fun n => ⇑(μ n)) (mem_map.2 (univ_mem' fun n => ⟨_, mem_closedBall_zero_iff.2 (b n), rfl⟩))
    exact ⟨ν, fun q κ a => tendsto_nhds_unique (tendsto_pi_nhds.1 l q)
      ((((κ.continuous.tendsto _).comp t).mono_left (Ultrafilter.of_le _)).congr fun n => a.symm (e n))⟩
  choose ν e using this
  obtain ⟨Δ, k⟩ := LinearMap.exists_extend (K := ℝ) (p := Ω.W.domain)
    ⟨⟨ν, fun _ _ => ext_exact fun p μ a => by simp [e _ p μ a]⟩, fun _ _ => ext_exact fun p μ a => by simp [e _ p μ a]⟩
  exact ⟨Δ, fun h m p μ a => (DFunLike.congr_fun (DFunLike.congr_fun k ⟨h, m⟩) p).trans (e _ p μ a)⟩

variable (Ω) in
def Δ : C(Ω.X, ℝ) →ₗ[ℝ] C(Ω.X, ℝ) →L[ℝ] ℝ := Ω.exists_laplacian.choose

theorem Exact.eq (e : Ω.Exact p μ) (m : h ∈ Ω.W.domain) : Ω.Δ h p = μ h := Ω.exists_laplacian.choose_spec h m p μ e

theorem Δ_le (B : Ω.W.Bound d h U) (g) : Ω.Δ h g ≤ U g := by
  simpa using of_exact (Z := {f | Ω.Δ h f ≤ U g + 2 * d * ‖f - g‖}) (isClosed_le (by fun_prop) (by fun_prop))
    (fun p μ e => (e.eq ⟨d, B.deg⟩).trans_le (e.le (B.bound_add_norm_sub g))) g

theorem norm_Δ (D : Ω.W.Deg h d) : ‖Ω.Δ h‖ ≤ 2 * d :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith [Bound.nonneg D]) fun g => abs_le'.2 ⟨Δ_le D g, by simpa using Δ_le D (-g)⟩

@[simp] theorem Δ_const (r : ℝ) : Ω.Δ (.const _ r) = 0 := 
  (ContinuousLinearMap.opNorm_zero_iff _).1 (((norm_Δ (deg_const r)).trans_eq (mul_zero 2)).antisymm (ContinuousLinearMap.opNorm_nonneg _))

theorem Δ_between {ε Z Z' s t} (b : Ω.W.Between ε Z Z' h) (l : ∀ x ∈ Z, s ≤ g x) (k : ∀ x ∈ Z', g x ≤ t) : s - t - 2 * ε * ‖g‖ ≤ Ω.Δ h g := by
  obtain ⟨U, B, H⟩ := b
  have := (Δ_le B (-g)).trans (H _ _ _ (fun x i => neg_le_neg (l x i)) fun x i => neg_le_neg (k x i))
  rw [map_neg, norm_neg] at this; linarith

theorem exists_tendsto (m : h ∈ Ω.W.domain) : ∃ (p : ℕ → C(Ω.X, ℝ)) (μ : ℕ → C(Ω.X, ℝ) →L[ℝ] ℝ), Tendsto p atTop (𝓝 h) ∧ (∀ n, Ω.Exact (p n) (μ n)) ∧
    (∀ n, 0 ≤ μ n (p n ⊔ 0)) ∧ ∀ f g, Tendsto f atTop (𝓝 g) → Tendsto (fun n => μ n (f n)) atTop (𝓝 (Ω.Δ h g)) := by
  obtain ⟨p, μ, C, t, e, b, pos⟩ := exists_exact m
  refine ⟨p, μ, t, e, pos, fun f g l => ?_⟩
  have q : Equicontinuous (DFunLike.coe ∘ μ) := ((NormedSpace.equicontinuous_TFAE μ).out 6 2).1 (by exact ⟨C, b⟩)
  have := of_exact (q.isClosed_setOfPred_tendsto (l := atTop) (Ω.Δ h).continuous)
    (fun q κ a => by rw [mem_ofPred, a.eq m]; exact ((κ.continuous.tendsto _).comp t).congr fun n => a.symm (e n)) g
  refine Tendsto.congr_dist this (squeeze_zero (g := fun n => C * ‖f n - g‖) (by simp) (fun n => ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 l).const_mul C))
  rw [dist_eq_norm', Function.comp_apply, ← map_sub]; exact (μ n).le_of_opNorm_le (b n) _

theorem Δ_symm (a : g ∈ Ω.W.domain) (b : h ∈ Ω.W.domain) : Ω.Δ g h = Ω.Δ h g := by
  obtain ⟨p, μ, t, e, -, l⟩ := exists_tendsto b
  exact tendsto_nhds_unique ((((Ω.Δ g).continuous.tendsto _).comp t).congr fun n => (e n).eq a) (l _ g tendsto_const_nhds)

theorem Δ_sup_nonneg (m : h ∈ Ω.W.domain) : 0 ≤ Ω.Δ h (h ⊔ 0) :=
  let ⟨_, _, t, _, pos, l⟩ := exists_tendsto m; ge_of_tendsto' (l _ _ (((continuous_sup_fn continuous_id 0).tendsto h).comp t)) pos

theorem Δ_nonneg (m : h ∈ Ω.W.domain) : 0 ≤ Ω.Δ h h := by
  have := Δ_sup_nonneg (sub_mem m (const_mem (-‖h‖)))
  rw [sup_eq_left.2 (ContinuousMap.le_def.2 fun x => sub_nonneg.2 (h.neg_norm_le_apply x))] at this
  simpa [Δ_symm m (const_mem _)] using this

theorem Δ_orth (m : h ∈ Ω.W.domain) : Ω.Δ (h ⊔ 0) (-h ⊔ 0) = 0 := by
  have a := sup_mem m (zero_mem _)
  have b := sup_mem (neg_mem m) (zero_mem _)
  refine le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) ?_
  · obtain ⟨c, c0, l⟩ := exists_pos_mul_lt p (Ω.Δ (-h ⊔ 0) (-h ⊔ 0))
    have := Δ_sup_nonneg (sub_mem (Ω.W.domain.smul_mem c b) a)
    rw [show (c • (-h ⊔ 0) - h ⊔ 0) ⊔ 0 = c • (-h ⊔ 0) by
      ext x; obtain q | q := le_total 0 (h x) <;> simp [q, mul_nonpos_iff, c0.le], map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left c0] at this
    simp at this; linarith
  have cont : Continuous fun c : ℝ => Ω.Δ (h ⊔ 0) ((-h - c • 1) ⊔ 0) := by fun_prop
  refine ge_of_tendsto ((cont.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Ioi 0) fun c (c0 : 0 < c) => ?_)
  have k := sup_mem (sub_mem (neg_mem m) (Ω.W.domain.smul_mem (x := 1) c (const_mem 1))) (zero_mem _)
  rw [Δ_symm a k]
  refine of_exact (Z := {p | ‖p - h‖ < c / 2 → 0 ≤ Ω.Δ ((-h - c • 1) ⊔ 0) (p ⊔ 0)})
    (isClosed_imp (isOpen_lt (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))) (fun p μ ⟨d, B⟩ n => ?_) h (by simpa)
  obtain ⟨V, B, e⟩ := B.pos (g := (-h - c • 1) ⊔ 0) le_sup_right (half_pos c0) fun x l => by
    have := ((p - h).apply_le_norm x).trans n.le
    simp at this ⊢; linarith
  simpa [e, Δ_symm k ⟨d, B.deg⟩] using Δ_le B (-((-h - c • 1) ⊔ 0))

theorem Δ_comp {γ γ' : C(Ω.X, Ω.X)} (r : Ω.W.Respects γ) (i : ∀ x, γ (γ' x) = x) (j : ∀ x, γ' (γ x) = x) (m : h ∈ Ω.W.domain) :
    h.comp γ ∈ Ω.W.domain ∧ ∀ g : C(Ω.X, ℝ), Ω.Δ (h.comp γ) (g.comp γ) = Ω.Δ h g := by
  have k : h.comp γ ∈ Ω.W.domain := m.imp fun _ D => (Bound.comp D r i j).deg
  refine ⟨k, DFunLike.congr_fun (ext_exact (μ := Ω.Δ (h.comp γ) ∘L Ω.pull γ) fun p μ e => ?_)⟩
  have : Ω.Exact (p.comp γ) (μ ∘L Ω.pull γ') := e.imp fun _ B => B.comp r i j
  exact (this.eq k).trans ((congrArg μ (by ext; simp [i])).trans (e.eq m).symm)

theorem Δ_shift (a) (m : h ∈ Ω.W.domain) :
    h.comp (Ω.shift a) ∈ Ω.W.domain ∧ ∀ g : C(Ω.X, ℝ), Ω.Δ (h.comp (Ω.shift a)) (g.comp (Ω.shift a)) = Ω.Δ h g :=
  Δ_comp (γ' := Ω.shift (-a)) (Ω.respects_shift a) (by simp) (by simp) m

theorem Δ_scale (k) (m : h ∈ Ω.W.domain) :
    h.comp (Ω.scale k) ∈ Ω.W.domain ∧ ∀ g : C(Ω.X, ℝ), Ω.Δ (h.comp (Ω.scale k)) (g.comp (Ω.scale k)) = Ω.Δ h g :=
  Δ_comp (γ' := Ω.scale k⁻¹) (Ω.respects_scale k) (by simp) (by simp) m

end Grand.Laplace.Setting
