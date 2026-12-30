import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Tree
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Dihedral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology

section
variable {G A : Type} [Group G] [TopologicalSpace G] (Γ : Cut G)

structure IsVertexFunction [TopologicalSpace A] (ν : Γ.Vertex → G → A) : Prop where
  continuous : ∀ v, Continuous (ν v)
  mul_right : ∀ v g, ∀ d ∈ Γ.group v, ν v (g * d) = ν v g

def difference [Sub A] (ν : Γ.Vertex → G → A) (e : Γ.Edge) (g : G) : A :=
  ν (Γ.vertex (.inl (e, false))) (g * Γ.path e) - ν (Γ.vertex (.inl (e, true))) g

variable [IsTopologicalGroup G]

theorem conj_path_mem {e : Γ.Edge} {x : G} (h : x ∈ procyclicClosure (Γ.loop (.inl (e, true)))) :
    (Γ.path e)⁻¹ * x * Γ.path e ∈ Γ.group (Γ.vertex (.inl (e, false))) :=
  Tree.procyclicClosure_le_group Γ _ <| by
    simpa [Tree.cross] using (Tree.conj_cross_mem Γ (e := e) (s := true) (g := 1) (x := x)).2 (by simpa)

variable {Γ} in
theorem IsVertexFunction.difference_mul [TopologicalSpace A] [Sub A] {ν : Γ.Vertex → G → A}
    (h : IsVertexFunction Γ ν) (e : Γ.Edge) (g : G) {x : G}
    (hx : x ∈ procyclicClosure (Γ.loop (.inl (e, true)))) : difference Γ ν e (g * x) = difference Γ ν e g := by
  rw [difference, difference, h.2 _ _ x (Tree.procyclicClosure_le_group Γ _ hx),
    ← h.2 _ (g * Γ.path e) _ (conj_path_mem Γ hx)]
  simp [mul_assoc]

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem forall_of_isClopen (P : Γ.Vertex → G → Prop) (hP : ∀ v, IsClopen {g | P v g})
    (hv : ∀ v g, ∀ d ∈ Γ.group v, P v (g * d) ↔ P v g)
    (he : ∀ e g, P (Γ.vertex (.inl (e, false))) (g * Γ.path e) ↔ P (Γ.vertex (.inl (e, true))) g)
    {v w : Γ.Vertex} {g g' : G} (h : P v g) : P w g' := by
  classical
  have := Tree.connected Γ (fun v g => if P v g then (1 : ZMod 2) else 0)
    (fun v => (IsLocallyConstant.iff_continuous _).2
      (continuous_const.if (by simp [(hP v).frontier_eq]) continuous_const))
    (fun v g d hd => by simp only [hv v g d hd]) (by simp only [he, implies_true])
  simpa [h] using (this w g').trans (this v g).symm

theorem exists_flag [Nonempty Γ.Edge] (v : Γ.Vertex) : ∃ f, Γ.vertex f = v :=
  forall_of_isClopen Γ (fun v _ => ∃ f, Γ.vertex f = v) (fun _ => ⟨isClosed_const, isOpen_const⟩)
    (fun _ _ _ _ => .rfl) (fun _ _ => iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩) (g := 1) (g' := 1)
    ⟨.inl (Classical.arbitrary _, true), rfl⟩

theorem exists_vertexFunction {p : ℕ} [Fact p.Prime] (μ : Γ.Edge → G → ℤ_[p])
    (hμ : ∀ e, IsLocallyConstant (μ e)) (he : ∀ e g, μ e (g * Γ.loop (.inl (e, true))) = μ e g) :
    ∃ ν, IsVertexFunction Γ ν ∧ difference Γ ν = μ := by
  choose ν hc hv hd using fun n => Tree.acyclic Γ (fun e g => (μ e g).toZModPow n)
    (fun e => (hμ e).comp _) (by simp [he])
  choose x hx using fun v g => Weights.Dihedral.exists_padicInt (fun n => ν n v g - ν n Γ.root 1)
    fun m n h => by
      have := Tree.connected Γ
        (fun v g => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (ν n v g) - ν m v g)
        (fun v => ((hc n v).comp _).sub (hc m v)) (fun v g d h => by rw [hv _ _ _ _ h, hv _ _ _ _ h])
        (fun e g => by
          rw [hd, hd, map_add, ← PadicInt.zmod_cast_comp_toZModPow m n h]
          exact add_sub_add_right_eq_sub ..) v g
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
  refine ⟨x, ⟨fun v => Weights.Dihedral.continuous_of_toZModPow fun n => ?_, fun v g d h => ?_⟩, ?_⟩
  · simp only [hx]
    exact (hc n v).sub (.const _)
  · exact PadicInt.ext_of_toZModPow.1 fun n => by rw [hx, hx, hv _ _ _ _ h]
  · exact funext₂ fun e g => PadicInt.ext_of_toZModPow.1 fun n => by simp [difference, hx, hd]

namespace IsVertexFunction
variable {Γ} [NormedAddCommGroup A] [IsUltrametricDist A] {ν ν' : Γ.Vertex → G → A}
  (h : IsVertexFunction Γ ν)
include h

theorem norm_le (h' : IsVertexFunction Γ ν') {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ e g, ‖difference Γ ν e g - difference Γ ν' e g‖ ≤ ε) (v w : Γ.Vertex) (g g' : G) :
    ‖ν v g - ν' v g - (ν w g' - ν' w g')‖ ≤ ε := by
  refine mem_closedBall_iff_norm.1 <| forall_of_isClopen Γ
    (fun v g => ν v g - ν' v g ∈ Metric.closedBall (ν w g' - ν' w g') ε)
    (fun v => (IsUltrametricDist.isClopen_closedBall _ hε.ne').preimage ((h.1 v).sub (h'.1 v)))
    (fun v g d hd => by rw [h.2 _ _ _ hd, h'.2 _ _ _ hd]) (fun e g => ?_)
    (Metric.mem_closedBall_self hε.le)
  have := hd e g
  rw [difference, difference, sub_sub_sub_comm, ← mem_closedBall_iff_norm] at this
  rw [Metric.mem_closedBall_comm, ← IsUltrametricDist.closedBall_eq_of_mem this,
    Metric.mem_closedBall_comm]

theorem sub_eq (h' : IsVertexFunction Γ ν') (hd : ∀ e g, difference Γ ν e g = difference Γ ν' e g)
    (v w : Γ.Vertex) (g g' : G) : ν v g - ν' v g = ν w g' - ν' w g' :=
  eq_of_forall_dist_le fun ε hε =>
    (dist_eq_norm ..).trans_le (h.norm_le h' hε (by simp [hd, hε.le]) ..)

omit [IsUltrametricDist A] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem translate (m : G) : IsVertexFunction Γ fun v g => ν v (m * g) :=
  ⟨fun v => (h.1 v).comp (by fun_prop), fun v g d hd => by rw [← mul_assoc, h.2 _ _ _ hd]⟩

theorem shift {m : G} (hm : ∀ e g, difference Γ ν e (m * g) = difference Γ ν e g) (v : Γ.Vertex)
    (g : G) : ν v (m * g) = ν v g + (ν Γ.root m - ν Γ.root 1) := by
  rw [← sub_eq_iff_eq_add', (h.translate m).sub_eq h
    (fun e g => by rw [← hm e g]; simp [difference, mul_assoc]) v Γ.root g 1, mul_one]

end IsVertexFunction

variable {Γ}

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem adjacent (R : Γ.IsRigid) {x b g g' : G} {f} {v w : Γ.Vertex} (hx : x ≠ 1)
    (hf : b⁻¹ * x * b ∈ procyclicClosure (Γ.loop f)) (hv : g⁻¹ * x * g ∈ Γ.group v)
    (hw : g'⁻¹ * x * g' ∈ Γ.group w) : (v = w ∧ g⁻¹ * g' ∈ Γ.group v) ∨ ∃ e s a,
      v = Γ.vertex (.inl (e, s)) ∧ w = Γ.vertex (.inl (e, !s)) ∧ g⁻¹ * a ∈ Γ.group v ∧
      g'⁻¹ * (a * Tree.cross Γ e s) ∈ Γ.group w := by
  have ne (g : G) : g⁻¹ * x * g ≠ 1 := by simpa [mul_eq_one_iff_eq_inv] using hx
  have flag {g v} (h : g⁻¹ * x * g ∈ Γ.group v) :
      ∃ f a, Γ.vertex f = v ∧ g⁻¹ * a ∈ Γ.group v ∧ a⁻¹ * x * a ∈ procyclicClosure (Γ.loop f) := by
    have m : g⁻¹ * x * g ∈ procyclicClosure (g⁻¹ * b * Γ.loop f * (g⁻¹ * b)⁻¹) :=
      mem_procyclicClosure_conj.2 (by simpa [mul_assoc] using hf)
    obtain ⟨f', hv, d, hd, e⟩ := R.flag v f _ _ h (ne g) m
    rw [e, mem_procyclicClosure_conj] at m
    exact ⟨f', g * d, hv, by simpa, by simpa [mul_assoc] using m⟩
  have meet {a a' f f'} (h : a⁻¹ * x * a ∈ procyclicClosure (Γ.loop f))
      (h' : a'⁻¹ * x * a' ∈ procyclicClosure (Γ.loop f')) := R.malnormal f f' (a⁻¹ * a') _ h (ne a)
    (mem_procyclicClosure_conj.2 (by simpa [mul_assoc] using h'))
  obtain ⟨f, a, rfl, ha, h⟩ := flag hv
  obtain ⟨f', a', rfl, ha', h'⟩ := flag hw
  obtain rfl | ⟨e, s, rfl, rfl⟩ : f = f' ∨ ∃ e s, f = .inl (e, s) ∧ f' = .inl (e, !s) := by
    have := (meet h h').1
    clear * - this
    rcases f with ⟨e, _ | _⟩ | j <;> rcases f' with ⟨e', _ | _⟩ | j' <;> simp_all
  · refine .inl ⟨rfl, ?_⟩
    simpa [mul_assoc] using
      mul_mem (mul_mem ha (Tree.procyclicClosure_le_group Γ _ ((meet h h').2 rfl))) (inv_mem ha')
  · refine .inr ⟨e, s, a, rfl, rfl, ha, ?_⟩
    simpa [mul_assoc] using
      mul_mem ha' (Tree.procyclicClosure_le_group Γ _ ((meet h' ((Tree.conj_cross_mem Γ).2 h)).2 rfl))

theorem IsVertexFunction.exists_pullback [Nonempty Γ.Edge] [TopologicalSpace A] [AddCommGroup A]
    {ν : Γ.Vertex → G → A} (h : IsVertexFunction Γ ν) (R : Γ.IsRigid) {φ : MulAut G}
    (hφ : Continuous φ) (kept : Γ.IsKeptBy φ) : ∃ (w : Γ.Vertex → Γ.Vertex) (d : Γ.Vertex → G),
      IsVertexFunction Γ (fun v g => ν (w v) (φ g * d v)) ∧ ∀ e g, ∃ (s : SignType) (e' g' : _),
        difference Γ (fun v g => ν (w v) (φ g * d v)) e g = (s : ℤ) • difference Γ ν e' g' := by
  have (v : Γ.Vertex) : ∃ w d, ∀ x ∈ Γ.group v, d⁻¹ * φ x * d ∈ Γ.group w := by
    obtain ⟨f, rfl⟩ := exists_flag Γ v
    obtain ⟨f', d, h⟩ := kept f
    exact ⟨Γ.vertex f', d⁻¹, fun x hx => by simpa using (h x).1.1 hx⟩
  choose w d hw using this
  refine ⟨w, d, ⟨fun v => (h.1 _).comp (by fun_prop), fun v g x hx => ?_⟩, fun e g => ?_⟩
  · simpa [mul_assoc] using h.2 _ (φ g * d v) _ (hw v x hx)
  obtain ⟨y, hy, y1, -⟩ := R.exists_proP (.inl (e, true)) 2 Nat.prime_two
  obtain ⟨f, b, hf⟩ := kept (.inl (e, true))
  have same {v g g'} (m : g⁻¹ * g' ∈ Γ.group v) : ν v g = ν v g' := by simpa using (h.2 v g _ m).symm
  obtain ⟨hv, m⟩ | ⟨e', s, a, hv, hv', m, m'⟩ := adjacent R (x := φ (g * y * g⁻¹)) (f := f)
    (b := φ g * b⁻¹) (g := φ g * d (Γ.vertex (.inl (e, true))))
    (g' := φ (g * Γ.path e) * d (Γ.vertex (.inl (e, false)))) (v := w (Γ.vertex (.inl (e, true))))
    (w := w (Γ.vertex (.inl (e, false)))) (by simpa) (by simpa [mul_assoc] using (hf y).2.1 hy)
    (by simpa [mul_assoc] using hw _ _ (Tree.procyclicClosure_le_group Γ _ hy))
    (by simpa [mul_assoc] using hw _ _ (conj_path_mem Γ hy))
  · exact ⟨0, e, 1, by rw [difference, same m, hv]; simp⟩
  · rw [difference, same m, same m', hv, hv']
    cases s
    · exact ⟨-1, e', a * (Γ.path e')⁻¹, by simp [difference, Tree.cross]⟩
    · exact ⟨1, e', a, by simp [difference, Tree.cross]⟩

end

theorem IsVertexFunction.eventually_shift_eq {K : Type} [Field K] {X : Extension K} {Γ : Cut X.Δ}
    {p : ℕ} [Fact p.Prime] {ν : Γ.Vertex → X.Δ → ℤ_[p]} (h : IsVertexFunction Γ ν) (hΓ : X.Keeps Γ)
    (R : Γ.IsRigid) (hd : ∀ e, IsLocallyConstant (difference Γ ν e)) :
    ∀ᶠ σ : X.E in 𝓝 1, ∀ m a b, (∀ g, ν Γ.root (m * g) = ν Γ.root g + a) →
      (∀ g, ν Γ.root (MulAut.conjNormal σ m * g) = ν Γ.root g + b) → b = a := by
  have := hΓ.edge
  obtain ⟨N₀, hN₀⟩ := exists_openNormal (G := X.E) <| eventually_comap.1 <| (nhds_subtype _ _).ge
    (eventually_all.2 fun e => Tree.eventually_mul_eq (G := X.Δ) (hd e))
  let N := N₀.toSubgroup.subgroupOf X.Δ
  have : Finite (X.Δ ⧸ N) := N.quotient_finite_of_isOpen (N₀.isOpen.preimage continuous_subtype_val)
  have shift (σ : X.E) {m} (hm : m ∈ N) := h.shift (m := MulAut.conjNormal σ m) fun e g => by
    simpa [mul_assoc] using hN₀ _ (N₀.isNormal'.conj_mem' _ (N₀.isNormal'.conj_mem _ hm σ) g)
      (g⁻¹ * MulAut.conjNormal σ m * g) rfl e g
  choose w d hw value using fun σ => h.exists_pullback R (continuous_conjNormal σ) (hΓ.kept σ)
  let μ σ := difference Γ fun v g => ν (w σ v) (MulAut.conjNormal σ g * d σ v)
  let F (σ) (i : Γ.Edge × X.Δ ⧸ N) := μ σ i.1 i.2.out
  have hF σ e (g : X.Δ) : F σ (e, g) = μ σ e g := by
    obtain ⟨m, hm, e⟩ : ∃ m ∈ N, (g : X.Δ ⧸ N).out = m * g :=
      ⟨_, QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (g : X.Δ ⧸ N)), by simp⟩
    simp only [F, μ, e, difference, map_mul, mul_assoc, shift σ hm, add_sub_add_right_eq_sub]
  have finite : (Set.range F).Finite :=
    (Set.Finite.pi' fun _ => Set.finite_iUnion fun s : SignType => Set.finite_iUnion fun e =>
      ((hd e).comp ((s : ℤ) • ·)).range_finite).subset <| Set.range_subset_iff.2 fun σ i =>
        let ⟨s, e, g, h⟩ := value σ i.1 i.2.out; Set.mem_iUnion₂.2 ⟨s, e, g, h.symm⟩
  let c (σ : X.E) (m : N) := ν Γ.root (MulAut.conjNormal σ m.1)
  have factors : c.FactorsThrough F := fun σ τ e => funext fun m => by
    have := (hw σ).sub_eq (hw τ) (fun i g => (hF σ i g).symm.trans (e ▸ hF τ i g)) Γ.root Γ.root m 1
    simp only [shift _ m.2, map_one, one_mul] at this
    simp only [c]
    linear_combination this
  have hc : Continuous c := continuous_pi fun m => (h.1 _).comp
    (continuous_induced_rng.2 (by fun_prop : Continuous fun σ : X.E => σ * m.1.1 * σ⁻¹))
  filter_upwards [hc.continuousAt (x := 1) |>.eventually_mem <|
    (((finite.image (F.extend c 0)).sdiff (t := {c 1})).isClosed.compl_mem_nhds (by simp))]
    with σ hσ m a b ha hb
  have e : c σ = c 1 := by_contra fun e => hσ ⟨⟨_, ⟨σ, rfl⟩, factors.extend_apply _ _⟩, e⟩
  have pow {m a} (h : ∀ g, ν Γ.root (m * g) = ν Γ.root g + a) (n : ℕ) :
      ν Γ.root (m ^ n) = ν Γ.root 1 + n * a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', h, ih]; push_cast; ring
  simpa [c, pow ha, pow hb, N.index_ne_zero_of_finite] using congrFun e ⟨_, N.pow_index_mem m⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
