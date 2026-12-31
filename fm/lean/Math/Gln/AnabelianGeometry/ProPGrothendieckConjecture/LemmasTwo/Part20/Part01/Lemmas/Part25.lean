import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.PrimitiveKillsPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part39

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {G : CuspidalGraphOfGroups F k 0}
theorem locally_constant_eq_of_graph_connected {T : Type} (hC : G.Conn p) (b : Fin (G.r + 1) → F → T) (lc : ∀ v, IsLocallyConstant (b v)) (iv : ∀ v f, ∀ d ∈ G.D v, b v (f * d) = b v f)
    (ed : ∀ e f, b (G.vo e) (f * G.t e) = b (G.vt e) f) (v v' f f') : b v f = b v' f' := by
  by_contra n
  have := hC (fun w g => if b w g = b v f then 1 else 0) (fun w => (lc w).comp fun t => if t = b v f then 1 else 0) (fun w g d m => by simp only [iv w g d m]) (fun e g => by simp only [ed e g]) v v' f f'
  simp [Ne.symm n] at this
theorem edge_group_mem_both_vertex_groups {y : Fin 0 → F} (s : G.Str p y) (e : Fin k) {c : F} (h : c ∈ Cyc (G.c e)) : c ∈ G.D (G.vt e) ∧ (G.t e)⁻¹ * c * G.t e ∈ G.D (G.vo e) := by
  have cl : ∀ v, ∀ y ∈ G.D v, Cyc y ≤ G.D v := fun v y m => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) (s.1 v).1
  refine ⟨cl _ _ (G.hy _) h, cl _ ((G.t e)⁻¹ * G.c e * G.t e) ?_ (by simpa using conj_mem_cyc_conj_of_mem₂ (G.t e)⁻¹ h)⟩
  rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (s.2.1 e)]
  simpa [mul_assoc, CuspidalGraphOfGroups.vo] using G.hy (.inl (e, false))
variable {y : Fin 0 → F} {g₀ : ℕ} (gd : G.Good p y g₀) {O N : Subgroup F} {z : F} (oN : IsOpen (N : Set F)) (le : N ≤ O) (nm : ∀ y ∈ O, ∀ x ∈ N, y * x * y⁻¹ ∈ N) (zO : z ∈ O)
  (hz : ∀ i g, ∃ x ∈ N, g * (z * x) * g⁻¹ ∈ Cyc (G.c i))
include gd oN le nm zO hz
theorem form_conj_eq_of_vanish_on_vertex_groups {A : Type} [AddCommGroup A] (m : F → A) (ad : ∀ u ∈ N, ∀ v ∈ N, m (u * v) = m u + m v) (lc : ∀ᶠ u in 𝓝 (1 : F), m u = 0)
    (kl : ∀ B ∈ LayerVertexGroups G O, ∀ x ∈ B, m x = 0) (u : F) (hu : u ∈ N) : m (z * u * z⁻¹) = m u := by
  have m1 : m 1 = 0 := by simpa using ad 1 N.one_mem 1 N.one_mem
  choose μ μ1 μ2 using fun v => SO.FiniteOrbits₃.exists_locallyConstant_left_additive_right_invariant N (G.D v) m ad ((lc.and (oN.mem_nhds N.one_mem)).mono fun _ h => ⟨h.2, h.1⟩) fun g u hu h => kl _ ⟨v, g, rfl⟩ u ⟨le hu, V.xz_mem.2 h⟩
  have μr : ∀ v f, ∀ c ∈ G.D v, μ v (f * c) = μ v f := fun v f c h => by simpa [m1] using μ2 v 1 N.one_mem f c h
  have μl : ∀ v, ∀ u ∈ N, ∀ f, μ v (u * f) = m u + μ v f := fun v u h f => by simpa using μ2 v u h f 1 (G.D v).one_mem
  have key := locally_constant_eq_of_graph_connected gd.2.2.1 (fun v f => μ v (z * f) - μ v f) (fun v => ((μ1 v).comp_continuous (continuous_const_mul z)).sub (μ1 v)) (fun v f d h => by simp only [← mul_assoc, μr v _ d h]) fun e f => by
    obtain ⟨x, hx, hc⟩ := hz e f⁻¹
    obtain ⟨c1, c0⟩ := edge_group_mem_both_vertex_groups gd.1 e hc
    have a1 := μl (G.vt e) _ (nm z zO x hx) (z * f)
    have a2 := μl (G.vo e) _ (nm z zO x hx) (z * (f * G.t e))
    rw [show z * x * z⁻¹ * (z * f) = f * (f⁻¹ * (z * x) * f⁻¹⁻¹) by group, μr _ f _ c1] at a1
    rw [show z * x * z⁻¹ * (z * (f * G.t e)) = f * G.t e * ((G.t e)⁻¹ * (f⁻¹ * (z * x) * f⁻¹⁻¹) * G.t e) by group, μr _ (f * G.t e) _ c0] at a2
    rw [a1, a2]; abel
  have h1 := μl 0 _ (nm z zO u hu) z
  rw [show z * u * z⁻¹ * z = z * u by group] at h1
  have h2 := μl 0 u hu 1
  have h3 := key 0 0 u 1
  simp only [mul_one] at h2 h3
  rw [h1, h2] at h3
  calc m (z * u * z⁻¹) = (m (z * u * z⁻¹) + μ 0 z - (m u + μ 0 1)) - (μ 0 z - μ 0 1) + m u := by abel
    _ = m u := by rw [h3]; abel
theorem newForm_eq_zero_of_vanishes_layerVertexGroups (l : F → ℚ_[p]) (hl : IsZeroExtendedHom N l) (nw : ∀ x, ∑ i ∈ Finset.range p, l (z ^ i * x * (z ^ i)⁻¹) = 0) (kl : ∀ A ∈ LayerVertexGroups G O, ∀ x ∈ A, l x = 0) : l = 0 := by
  have l1 : l 1 = 0 := by simpa using hl.2.2 1 N.one_mem 1 N.one_mem
  have iv : ∀ x, l (z * x * z⁻¹) = l x := fun x => by
    by_cases hx : x ∈ N
    · by_contra n
      have hr : 0 < ‖-l (z * x * z⁻¹) + l x‖ := norm_pos_iff.2 fun h => n (neg_add_eq_zero.1 h)
      have := form_conj_eq_of_vanish_on_vertex_groups gd oN le nm zO hz (fun x => (QuotientAddGroup.mk (l x) : ℚ_[p] ⧸ (IsUltrametricDist.ball_openAddSubgroup ℚ_[p] hr).toAddSubgroup)) (fun u hu v hv => by rw [hl.2.2 u hu v hv]; rfl)
        (((hl.1.tendsto' 1 0 l1).eventually (Metric.ball_mem_nhds 0 hr)).mono fun u h => (QuotientAddGroup.eq_zero_iff _).2 h) (fun B hB x hx => by rw [kl B hB x hx]; rfl) x hx
      exact lt_irrefl _ (mem_ball_zero_iff.1 (QuotientAddGroup.eq.1 this))
    · rw [hl.2.1 _ hx, hl.2.1 _ fun h => hx (by simpa [mul_assoc] using nm z⁻¹ (O.inv_mem zO) _ h)]
  have pw : ∀ (i : ℕ) x, l (z ^ i * x * (z ^ i)⁻¹) = l x := fun i => i.rec (by simp) fun i h x => by
    rw [show z ^ (i + 1) * x * (z ^ (i + 1))⁻¹ = z * (z ^ i * x * (z ^ i)⁻¹) * z⁻¹ by rw [pow_succ']; group, iv, h]
  funext x
  have := nw x
  simp only [pw, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
