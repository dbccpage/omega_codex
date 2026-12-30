import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Sen
open ProPGrothendieck.SenTheoryCharts

theorem le_of_le_max_mul {a b q : ℝ} (hb : 0 ≤ b) (hq : q < 1) (h : a ≤ max b (q * a)) : a ≤ b := by
  rcases le_max_iff.1 h with h | h
  · exact h
  · by_contra! hab
    nlinarith

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E]

section Ultrametric
variable {x y : E} {r : ℝ}

theorem norm_mul_le_left (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r :=
  (norm_mul_le_of_le hx hy).trans_eq (mul_one r)

theorem norm_mul_le_right (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r :=
  (norm_mul_le_of_le hx hy).trans_eq (one_mul r)

variable [IsUltrametricDist E]

theorem norm_sub_le_of_both (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_both hx (by rwa [norm_neg])

theorem norm_le_of_sub (hy : ‖y‖ ≤ r) (h : ‖x - y‖ ≤ r) : ‖x‖ ≤ r := by
  simpa using norm_add_le_of_both h hy

theorem exists_unit [CompleteSpace E] (h1 : ‖(1 : E)‖ ≤ 1) (hx : ‖x - 1‖ < 1) :
    ∃ d : Eˣ, d.1 = x ∧ ‖d.1‖ ≤ 1 ∧ ‖d⁻¹.1‖ ≤ 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : Eˣ, d.1 = x :=
    ⟨Units.oneSub (1 - x) (by rwa [norm_sub_rev]), sub_sub_cancel _ _⟩
  refine ⟨d, rfl, norm_le_of_sub h1 hx.le, le_of_le_max_mul zero_le_one hx ?_⟩
  calc ‖d⁻¹.1‖ = ‖1 - (d.1 - 1) * d⁻¹.1‖ := by simp [sub_mul]
    _ ≤ _ := norm_sub_le_of_both (le_max_of_le_left h1) (le_max_of_le_right (norm_mul_le _ _))

end Ultrametric

section Decompletion
variable [IsUltrametricDist E] (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) {K : Subgroup G} [K.Normal]
  {g : G} {c δ η : ℝ} (sl : KernelImageSplittingBound nb g (fixedSubringOfSubgroup E K : Set E) c)
include iso sl

theorem norm_le_of_eq_smul_sub {d z : E} (hd : d ∈ fixedSubringOfSubgroup E K) (hz : z = g • d - d) :
    ‖z‖ ≤ c ^ 2 * ‖g • z - z‖ := by
  have hzK : z ∈ fixedSubringOfSubgroup E K := hz ▸ sub_mem (smul_mem_fxr_of_normal K g d hd) hd
  obtain ⟨a, -, y, hy, ha, e, -, ny⟩ :=
    sl.1 (g • z - z) (sub_mem (smul_mem_fxr_of_normal K g z hzK) hzK) _ le_rfl
  obtain ⟨a', -, y', hy', ha', e', -, ny'⟩ := sl.1 y hy _ ny
  have h1 : g • (z - y) = z - y := sl.2 _ ((fixedSubringOfSubgroup E K).sub_mem hzK hy) (by
    rwa [show g • (z - y) - (z - y) = a by rw [smul_sub, sub_sub_sub_comm, e, add_sub_cancel_right]])
  have h2 : g • (d - y') = d - y' := sl.2 _ ((fixedSubringOfSubgroup E K).sub_mem hd hy') (by
    rw [show g • (d - y') - (d - y') = z - y + a' by rw [smul_sub, hz, e']; abel, smul_add, h1, ha'])
  rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hz] at h2
  rw [sq, mul_assoc]
  exact (congrArg norm h2).trans_le (norm_sub_le_of_both ((iso g y').trans_le ny') ny')

theorem norm_smul_sub_le {v₀ v d : E} (hd : d ∈ fixedSubringOfSubgroup E K) (hv₀ : g • v₀ = v₀) (hv : g • v = v)
    (nv₀ : ‖v₀ - 1‖ ≤ δ) (nv : ‖v - 1‖ ≤ δ) (hδ : c ^ 2 * δ < 1) (h : ‖v₀ * g • d - d * v‖ ≤ η) :
    ‖g • d - d‖ ≤ c ^ 2 * η := by
  have hη := (norm_nonneg _).trans h
  set z := g • d - d with hz
  have e : g • z - z =
      g • (v₀ * g • d - d * v) - (v₀ * g • d - d * v) + (z * (v - 1) - (v₀ - 1) * g • z) := by
    simp only [hz, smul_sub, smul_mul', hv₀, hv, mul_sub, sub_mul, mul_one, one_mul]
    abel
  have n : ‖g • z - z‖ ≤ max η (δ * ‖z‖) := e ▸ norm_add_le_of_both
    (le_max_of_le_left (norm_sub_le_of_both ((iso _ _).trans_le h) h))
    (le_max_of_le_right (norm_sub_le_of_both ((norm_mul_le_of_le le_rfl nv).trans_eq (mul_comm _ _))
      (norm_mul_le_of_le nv₀ (iso _ _).le)))
  refine le_of_le_max_mul (by positivity) hδ ((norm_le_of_eq_smul_sub iso sl hd hz).trans ?_)
  rw [mul_assoc, ← mul_max_of_nonneg _ _ (sq_nonneg c)]
  gcongr

variable [CompleteSpace E] [NormedAlgebra ℚ_[p] E] (h1 : ‖(1 : E)‖ ≤ 1) (hc : 1 ≤ c)
include h1 hc

theorem mul_eq_smul {v b : E} {a : ℚ_[p]} (hv : v ∈ fixedSubringOfSubgroup E K) (hb : b ∈ fixedSubringOfSubgroup E K) (hg : g • v = v)
    (nv : ‖v - 1‖ ≤ δ) (na : ‖a - 1‖ ≤ δ) (hδ : c ^ 2 * δ < 1) (h : v * g • b = a • b) :
    v * b = a • b := by
  have fixed (s : G) : s • a • (1 : E) = a • 1 := by rw [act_smul iso, smul_one]
  have n : ‖a • (1 : E) - 1‖ ≤ δ := calc
    _ = ‖a - 1‖ * ‖(1 : E)‖ := by rw [← norm_smul, sub_smul, one_smul]
    _ ≤ δ := (mul_le_of_le_one_right (norm_nonneg _) h1).trans na
  rwa [(dc_holds₂ G E h1 iso (fixedSubringOfSubgroup E K) g c δ (isClosed_fixedRing_of_isometry iso K) (smul_mem_fxr_of_normal K g) sl hc hδ).2 v hv (a • 1)
    ⟨trivial, fun s _ => fixed s⟩ b hb nv n hg (fixed g) (by rw [h, mul_smul_one])] at h

theorem norm_quadratic_le {w v₀ : E} {a : ℚ_[p]} (hw : w ∈ fixedSubringOfSubgroup E K) (hv₀ : g • v₀ = v₀)
    (nv₀ : ‖v₀ - 1‖ ≤ δ) (na : ‖a - 1‖ ≤ δ) (hδ : c ^ 2 * (c * δ) < 1) (nw : ‖w - v₀‖ ≤ η)
    (hη : η ≤ δ)
    (h : ∀ T : E, (∀ b ∈ fixedSubringOfSubgroup E K, ∀ k ≤ 1, w * g • b = a ^ k • b → T * b = 0) → T = 0) :
    ‖(v₀ - 1) * (v₀ - a • 1)‖ ≤ c ^ 2 * η := by
  have δ0 := (norm_nonneg _).trans na
  have c2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have δc : δ ≤ c * δ := le_mul_of_one_le_left δ0 hc
  have cδ : c * δ < 1 := (le_mul_of_one_le_left (δ0.trans δc) c2).trans_lt hδ
  have δ1 := δc.trans cδ.le
  have nw1 : ‖w - 1‖ ≤ δ := by simpa using norm_add_le_of_both (nw.trans hη) nv₀
  obtain ⟨d, hd, v, hv, nd, gv, e⟩ := (dc_holds₂ G E h1 iso (fixedSubringOfSubgroup E K) g c δ (isClosed_fixedRing_of_isometry iso K)
    (smul_mem_fxr_of_normal K g) sl hc (lt_of_le_of_lt (by gcongr) hδ)).1 w hw nw1
  obtain ⟨d, rfl, d1, d2⟩ := exists_unit h1 (nd.trans_lt cδ)
  have gd := (iso g _).trans_le d1
  have nv : ‖v - 1‖ ≤ c * δ := by
    rw [show v - 1 = d⁻¹.1 * ((w - 1) * g • d.1 + (g • (d.1 - 1) - (d.1 - 1))) by
      rw [Units.eq_inv_mul_iff_mul_eq, mul_sub, ← e, smul_sub, smul_one, sub_mul]; simp]
    exact norm_mul_le_right d2 (norm_add_le_of_both (norm_mul_le_left (nw1.trans δc) gd)
      (norm_sub_le_of_both ((iso _ _).trans_le nd) nd))
  have root : (v - 1) * (v - a • 1) = 0 := by
    refine d⁻¹.mul_left_eq_zero.1 (h _ fun b hb k hk eb => ?_)
    obtain ⟨b, rfl⟩ : ∃ b', d.1 * b' = b := ⟨_, d.mul_inv_cancel_left b⟩
    have hb' : b ∈ fixedSubringOfSubgroup E K := ⟨trivial, fun s hs => by
      simpa only [smul_mul', hd.2 s hs, Units.mul_right_inj] using hb.2 s hs⟩
    rw [smul_mul', ← mul_assoc, e, mul_assoc, ← mul_smul_comm (a ^ k), Units.mul_right_inj] at eb
    have := mul_eq_smul iso sl h1 hc hv hb' gv nv
      (le_trans (by interval_cases k <;> simpa) δc) hδ eb
    rw [mul_assoc, Units.inv_mul_cancel_left, mul_assoc]
    interval_cases k <;> simp [sub_mul, mul_sub, this]
  have nr : ‖v₀ * g • d.1 - d * v‖ ≤ η := by
    rw [← e, ← sub_mul]
    exact norm_mul_le_left (by rwa [norm_sub_rev]) gd
  have nt : ‖v₀ * d - d * v‖ ≤ c ^ 2 * η := by
    rw [show v₀ * d - d * v = v₀ * g • d.1 - d * v - v₀ * (g • d.1 - d) by rw [mul_sub]; abel]
    exact norm_sub_le_of_both (nr.trans (le_mul_of_one_le_left ((norm_nonneg _).trans nr) c2))
      (norm_mul_le_right (norm_le_of_sub h1 (nv₀.trans δ1))
        (norm_smul_sub_le iso sl hd hv₀ gv (nv₀.trans δc) nv hδ nr))
  have na1 : ‖a • (1 : E)‖ ≤ 1 := (norm_smul_le _ _).trans
    (mul_le_one₀ (norm_le_of_sub norm_one.le (na.trans δ1)) (norm_nonneg _) h1)
  have key : (v₀ - 1) * (v₀ - a • 1) * d = (v₀ - 1) * (v₀ * d - d * v) +
      (v₀ * d - d * v) * (v - a • 1) + d * ((v - 1) * (v - a • 1)) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, smul_sub]
    abel
  rw [root, mul_zero, add_zero, ← Units.eq_mul_inv_iff_mul_eq] at key
  exact key ▸ norm_mul_le_left (norm_add_le_of_both (norm_mul_le_right (nv₀.trans δ1) nt)
    (norm_mul_le_left nt (norm_sub_le_of_both (norm_le_of_sub h1 (nv.trans cδ.le)) na1))) d2

end Decompletion

def rebase (P : Eˣ) (u : G → E) (s : G) : E := P⁻¹.1 * (u s * s • P.1)

theorem rebase_mul_eq_iff [NormedAlgebra ℚ_[p] E] {P : Eˣ} {u : G → E} {s : G} {b : E} {a : ℚ_[p]} :
    rebase P u s * s • b = a • b ↔ u s * s • (P * b) = a • (P * b) := by
  rw [rebase, mul_assoc, Units.inv_mul_eq_iff_eq_mul, smul_mul', mul_assoc, mul_smul_comm a]

def HasTwoWeights [NormedAlgebra ℚ_[p] E] (χ : G →* ℤ_[p]ˣ) (u : G → E) : Prop :=
  ∀ T : E, (∀ b : E, ∀ k ≤ 1, (∀ s, u s * s • b = ((χ s : ℤ_[p]) : ℚ_[p])⁻¹ ^ k • b) → T * b = 0) →
    T = 0

variable {χ : G →* ℤ_[p]ˣ} {u : G → E}

theorem HasTwoWeights.rebase [NormedAlgebra ℚ_[p] E] (h : HasTwoWeights χ u) (P : Eˣ) :
    HasTwoWeights χ (rebase P u) := fun T hT =>
  P⁻¹.mul_left_eq_zero.1 <| h _ fun b k hk hb => (mul_assoc _ _ _).trans <| hT _ k hk fun s => by
    rw [rebase_mul_eq_iff, Units.mul_inv_cancel_left, hb]

variable [TopologicalSpace G]

structure IsCocycle (u : G → E) : Prop where
  continuous : Continuous u
  mul : ∀ s t, u (s * t) = u s * s • u t

theorem IsCocycle.rebase (hu : IsCocycle u) (o : TateSenOneVariable χ E) (P : Eˣ) : IsCocycle (rebase P u) where
  continuous := continuous_const.mul (hu.continuous.mul (o.con _))
  mul s t := by
    simp only [Sen.rebase, hu.mul, mul_smul, mul_assoc, ← smul_mul', Units.mul_inv_cancel_left]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsUltrametricDist E]
  [CompleteSpace E]

theorem IsCocycle.exists_descent (hu : IsCocycle u) (o : TateSenOneVariable χ E) {η : ℝ} (hη : p * η < 1)
    (h : ∀ s ∈ χ.ker, ‖u s - 1‖ ≤ η) :
    ∃ d : E, ‖d - 1‖ ≤ p * η ∧ ∀ s ∈ χ.ker, u s * s • d = d := by
  let B := Set.range fun N : OpenNormalSubgroup G => N.toSubgroup.subgroupOf χ.ker
  have finite (N : OpenNormalSubgroup G) : N.toSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let top : OpenNormalSubgroup G := ⟨⊤, (inferInstance : (⊤ : Subgroup G).Normal)⟩
  have basis : Ba B := by
    refine ⟨⟨_, top, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨N, rfl⟩
      exact ⟨inferInstance, inferInstance⟩
    · rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩
      exact ⟨_, ⟨N ⊓ N', rfl⟩, fun s hs => hs⟩
  have cont {f : G → E} (hf : Continuous f) : IsContinuousAtOne B fun s => f s := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (hf.continuousAt.eventually (Metric.closedBall_mem_nhds (f 1) hε))
    exact ⟨_, ⟨N, rfl⟩, fun s hs => mem_closedBall_iff_norm.1 (hN s hs)⟩
  have trace : ∀ N ∈ B, ∃ x : E, T1 ⊤ N x ∧ ‖x‖ ≤ p := by
    rintro _ ⟨N, rfl⟩
    obtain ⟨x, hx, nx⟩ := o.tr top N
    rw [show top.toSubgroup ⊓ χ.ker = χ.ker from top_inf_eq _] at hx
    have := Fintype.ofFinite (χ.ker ⧸ N.toSubgroup.subgroupOf χ.ker)
    have r := isCosetRepresentativeSystem_out χ.ker N.toSubgroup
    have r' : IsCosetRepresentativeSystem₂ ⊤ (N.toSubgroup.subgroupOf χ.ker)
        fun q : χ.ker ⧸ N.toSubgroup.subgroupOf χ.ker => q.out :=
      ⟨fun _ => trivial, fun s _ => r.2 s s.2⟩
    have fixed : ∀ s ∈ ⊤ ⊓ N.toSubgroup.subgroupOf χ.ker, s • x = x := fun s hs => hx.1 s ⟨s.2, hs.2⟩
    exact ⟨x, ⟨fixed, (trc_eq_sum_smul_of_representatives r' fixed).trans ((trc_eq_sum_smul_of_representatives r hx.1).symm.trans hx.2)⟩, nx⟩
  obtain ⟨d, nd, hd⟩ := ds_holds₂ χ.ker E o.one (fun s => o.iso s.1) ⊤ B p η (fun s => u s) basis
    (fun x => cont (o.con x)) trace (mod_cast (Fact.out : p.Prime).one_le) hη
    (fun s t => hu.mul s t) (cont hu.continuous) fun s => h s s.2
  exact ⟨d, nd, fun s hs => hd ⟨s, hs⟩ trivial⟩

theorem HasTwoWeights.norm_quadratic_le [NormedAlgebra ℚ_[p] E] (h : HasTwoWeights χ u)
    (hu : IsCocycle u) (o : TateSenOneVariable χ E) {g : G} {c δ η : ℝ} {v₀ : E}
    (sl : KernelImageSplittingBound nb g (FixedElements₂ χ.ker (Set.univ : Set E)) c) (hc : 1 ≤ c) (hv₀ : g • v₀ = v₀)
    (nv₀ : ‖v₀ - 1‖ ≤ δ) (nχ : ‖((χ g : ℤ_[p]) : ℚ_[p])⁻¹ - 1‖ ≤ δ) (hδ : c ^ 2 * (c * δ) < 1)
    (hη : p * η ≤ δ) (hK : ∀ s ∈ χ.ker, ‖u s - 1‖ ≤ η) (hg : ‖u g - v₀‖ ≤ η) :
    ‖(v₀ - 1) * (v₀ - ((χ g : ℤ_[p]) : ℚ_[p])⁻¹ • 1)‖ ≤ c ^ 2 * (p * η) := by
  have δ1 : δ < 1 := (le_mul_of_one_le_left ((norm_nonneg _).trans nχ)
    (one_le_pow₀ (n := 3) hc)).trans_lt (by linarith)
  obtain ⟨d, nd, hd⟩ := hu.exists_descent o (hη.trans_lt δ1) hK
  obtain ⟨d, rfl, d1, d2⟩ := exists_unit o.one (nd.trans_lt (hη.trans_lt δ1))
  have triv : ∀ s ∈ χ.ker, Sen.rebase d u s = 1 := fun s hs => by rw [Sen.rebase, hd s hs, d.inv_mul]
  have mul := (hu.rebase o d).mul
  have v1 := norm_le_of_sub o.one (nv₀.trans δ1.le)
  refine Sen.norm_quadratic_le o.iso (K := χ.ker) sl o.one hc (w := Sen.rebase d u g)
    ⟨trivial, fun s hs => ?_⟩ hv₀ nv₀ nχ hδ ?_ hη fun T hT => h.rebase d T fun b k hk hb =>
      hT b ⟨trivial, fun s hs => by simpa [triv s hs, MonoidHom.mem_ker.1 hs] using hb s⟩ k hk (hb g)
  · have := mul g (g⁻¹ * s * g)
    rwa [triv _ (χ.normal_ker.conj_mem' s hs g), smul_one, mul_one,
      show g * (g⁻¹ * s * g) = s * g by group, mul, triv s hs, one_mul] at this
  · rw [show Sen.rebase d u g - v₀ =
        d⁻¹.1 * ((u g - v₀) * g • d.1 + (v₀ * g • (d.1 - 1) - (d.1 - 1) * v₀)) by
      simp [Sen.rebase, smul_sub, mul_sub, sub_mul]]
    exact norm_mul_le_right d2 (norm_add_le_of_both (norm_mul_le_left (hg.trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans hg) (mod_cast (Fact.out : p.Prime).one_le)))
      ((o.iso _ _).trans_le d1))
      (norm_sub_le_of_both (norm_mul_le_right v1 ((o.iso _ _).trans_le nd)) (norm_mul_le_left nd v1)))

end MainClauses.AnabelianReciprocity.PadicSection.Point.Sen
