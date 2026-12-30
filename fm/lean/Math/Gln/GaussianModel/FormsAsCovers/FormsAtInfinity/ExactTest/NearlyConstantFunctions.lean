import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.LogLengthDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Grand.Limit hiding Tame
open Polar Filter Topology Metric
open FormsAsCovers.Infinity.Norm (Fibre Fn Setup Atlas)
open scoped Matrix ContDiff

variable {P : Type} [Divisors P] {Y : Tests.Space P} {n N : ℕ} (L : Labels n P) {x : Point n} {δ : ℝ} {R : Frame n}

variable (n) in
def origin : Invariants n := invar (((1 : Matrix (Fin n) (Fin n) ℂ), 0, 0) : Point n)

theorem close_iff : Close δ x ↔ dist (invar x) (origin n) ≤ δ := by rw [dist_eq_norm]; rfl

structure Lifted (N : ℕ) (κ : L.Cell) (R : Frame n) (δ : ℝ) (f : Invariants n → ℝ) (φ : P → ℝ) : Prop where
  eq {p x} : L.HasLabelModulo N κ p x → Close δ (R.map x) → φ p = f (invar (R.map x))
  zero {p} : φ p ≠ 0 → ∃ x, L.HasLabelModulo N κ p x ∧ Close δ (R.map x)

def Cuts (N : ℕ) (κ : L.Cell) (R : Frame n) (δ : ℝ) : Prop := ∀ f : Invariants n → ℝ, ContDiff ℝ 2 f → f.support ⊆ closedBall (origin n) δ →
  ∃ φ S, DominatedSizeLE (L.z * φ) S ∧ Lifted L N κ R δ f φ

theorem exists_cuts [NeZero n] : ∃ M₀ ≠ 0, ∀ᶠ δ in 𝓝 0, ∀ (R : Frame n) N κ, N ≠ 0 → M₀ * R.d ∣ N → Cuts L N κ R δ := by
  obtain ⟨ε, δ₀, pos, le, M, z, h⟩ := L.exists_cutoff
  refine ⟨M, z, (eventually_le_nhds pos).mono fun δ l R N κ z dvd f s sub => ?_⟩
  obtain ⟨C, h⟩ := h f s (.of_support_subset_isCompact (isCompact_closedBall ..) sub) fun x ne => close_iff.2 (le_trans (sub ne) l)
  obtain ⟨B, two, b⟩ := exists_le R
  obtain ⟨u, d, eq, zero⟩ := h (max B N) (le_max_of_le_left two) R N κ (b.mono (le_max_left ..)) z (le_max_right ..) dvd
  have val {p x} (on : L.HasLabelModulo N κ p x) (c : Close ε (R.map x)) : u p / L.z p = f (invar (R.map x)) := by rw [eq p x on c, mul_div_cancel_left₀ _ on.pos.ne']
  have ex {p} (ne : u p ≠ 0) := not_imp_comm.1 (zero p) ne
  refine ⟨fun p => u p / L.z p, max B N ^ C, ?_, fun on c => val on (c.trans (l.trans le)), fun ne => ?_⟩
  · convert d using 1
    exact funext fun p => mul_div_cancel_of_imp' (not_imp_not.1 fun ne => (ex ne).choose_spec.1.pos.ne')
  · obtain ⟨x, on, c⟩ := ex (div_ne_zero_iff.1 ne).1
    exact ⟨x, on, close_iff.2 (sub ((val on c).symm.trans_ne ne))⟩

def NearlyConvexOnPatch (N : ℕ) (κ : L.Cell) (R : Frame n) (δ : ℝ) (H : P → ℝ) : Prop := ∀ h : (Fin n → Fin n → ℂ) → ℝ, ContDiff ℝ 2 h → ∀ ε > (0 : ℝ),
  ∃ v, IsConvex v ∧ ∀ᶠ u in 𝓝 0, ∀ p x, L.HasLabelModulo N κ p x → Close δ (R.map x) → (invar (R.map x)).2 = u → v p = ε * H p + L.z p * h (R.map x).1

theorem exists_nearlyConvexOnPatch [NeZero n] : ∃ M₀ ≠ 0, ∀ᶠ δ in 𝓝 0, ∀ (R : Frame n) N κ, N ≠ 0 → M₀ * R.d ∣ N → ∀ᶠ H in large P, NearlyConvexOnPatch L N κ R δ H := by
  obtain ⟨ρ, K, M, h⟩ := exists_polarises n 2
  obtain ⟨δ₀, pos, inside⟩ := exists_close n h.pos
  refine ⟨M + 1, M.succ_ne_zero, (eventually_le_nhds pos).mono fun δ l R N κ z dvd => ?_⟩
  obtain ⟨B, two, b⟩ := exists_le R
  have lift {S f w} (c : LeafConvex (M + 1) S f) (k : HasWeight w f) :
      ∃ H, IsConvex H ∧ ∀ p x, L.HasLabelModulo N κ p x → Inside S (R.map x) → H p = L.z p * f (R.map x) :=
    ((L.convex M.succ_ne_zero c k).choose_spec B two R (L.key ((M + 1) * R.d) κ) b).imp fun H e =>
      ⟨e.1, fun p x on => let ⟨ν, a, k⟩ := on.mono dvd z; e.2.2 ν p x a k⟩
  obtain ⟨G, c, e⟩ := lift (h.convex _ M.le_succ) (weight_polar K)
  filter_upwards [eventually_above c] with H big f s ε pos
  obtain ⟨r, r0, d⟩ := h.label f s ε pos
  obtain ⟨v, c, e'⟩ := lift (w := ε * K) (d _ M.le_succ).1 fun c d e x ne => by simp only [weight_polar K c d e x ne]; simp only [rescale]; ring
  refine ⟨_, (big.const_mul pos.le).add c, ?_⟩
  filter_upwards [(Continuous.tendsto' (f := fun u : Fin n × Fin n → Fin n × Fin n → ℂ => n * √‖u‖) (by fun_prop) 0 0 (by simp)).eventually_le_const r0]
  rintro _ small p x on close rfl
  have i := inside _ (le_trans close l)
  rw [e p x on i, e' p x on fun c d one t => ⟨t, (i c d one t).2.1, (rho_le _).trans (by rwa [phase_invariant_invar c d one])⟩]; ring

theorem norm_sq_le [NeZero n] (x : Point n) : (‖x.2.1‖ * ‖x.2.2‖) ^ 2 ≤ ‖(invar x).2‖ := by
  obtain ⟨⟨i, a⟩, k, b⟩ := And.intro (Polar.exists_norm_eq x.2.1) (Polar.exists_norm_eq x.2.2)
  refine le_trans ?_ ((norm_le_pi_norm _ (i, k)).trans (norm_le_pi_norm (invar x).2 (i, k)))
  simp [invar, outerProductEntry, a, b, sq]

theorem isCompact_patch [NeZero n] (δ : ℝ) : IsCompact {x : Point n | ‖x.2.1‖ = 1 ∧ Close δ x} := by
  have := (contDiff_invar (n := n) (k := 0)).continuous
  refine isCompact_of_isClosed_isBounded ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (this.sub (continuous_const (y := origin n))).norm continuous_const))
    (isBounded_iff_forall_norm_le.2 ⟨δ + ‖origin n‖ + 1, fun x ⟨one, c⟩ => ?_⟩)
  have l : ‖invar x‖ ≤ δ + ‖origin n‖ := sub_le_iff_le_add.1 ((norm_sub_norm_le ..).trans c)
  have a := ((norm_sq_le x).trans (norm_snd_le _)).trans l
  have p := (norm_nonneg _).trans l
  have g : ‖x.1‖ ≤ δ + ‖origin n‖ := (pi_norm_le_iff_of_nonneg p).2 fun i => (pi_norm_le_iff_of_nonneg p).2 fun k =>
    ((norm_le_pi_norm (invar x).1 (i, k)).trans (norm_fst_le _)).trans l
  rw [one] at a
  exact norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, by nlinarith⟩⟩

variable {L} {F : Setup Y} {κ : L.Cell} (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (ez : F.z = L.z)
include hY ez

theorem Cuts.exists_bump (cuts : Cuts L N κ R δ) {v} (χ : ContDiffBump v) (l : χ.rOut + dist v (origin n) ≤ δ) :
    ∃ φ, Lifted L N κ R δ χ φ ∧ ∀ Z (U : Filter P) t, (∀ᶠ p in U, φ p = t) → Tendsto φ (F.near Z U) (𝓝 t) := by
  obtain ⟨φ, S, ⟨-, H, -, d⟩, h⟩ := cuts χ χ.contDiff (χ.support_eq ▸ ball_subset_closedBall.trans (closedBall_subset_closedBall' l))
  exact ⟨φ, h, fun Z U t e => Setup.tendsto_near (ez ▸ Tests.Space.Dominates.div (H := H) ⟨(hY _).2 d.1, (hY _).2 d.2⟩)
    (tendsto_const_nhds.congr' (EventuallyEq.symm e))⟩

theorem fades [NeZero n] {A : Atlas n F.toFibre} (lab : A.At = L.Lies N κ) (pos : 0 < δ) (cuts : Cuts L N κ R δ) (calm : NearlyConvexOnPatch L N κ R δ F.H)
    (mem : ∀ x, Close δ (R.map x) → x.2.1 ≠ 0 → x.2.2 ≠ 0 → x ∈ A.Ω) {f : Invariants n → ℝ} (sub : f.support ⊆ closedBall (origin n) (δ / 4))
    {c} (s : ContDiff ℝ 2 c) (far : ∀ᶠ u in 𝓝 0, ∀ x, (invar x).2 = u → f (invar x) = c x.1) {φ : F.coords} (h : Lifted L N κ R δ f φ) (Z) :
    A.TendsToConstantAtEscape Z φ := by
  intro U esc
  by_cases on : ∀ᶠ p in U, ∃ x, L.HasLabelModulo N κ p x ∧ Close (δ / 2) (R.map x)
  swap
  · let χ : ContDiffBump (origin n) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
    obtain ⟨ψ, l, t⟩ := cuts.exists_bump hY ez χ (by simp [χ, pos.le])
    have zero : ∀ᶠ p in U, ψ p = 0 := (Ultrafilter.eventually_not.2 on).mono fun p => not_imp_comm.1 fun ne =>
      (l.zero ne).imp fun x k => ⟨k.1, close_iff.2 (not_lt.1 fun lt => ne ((l.eq k.1 k.2).trans (χ.zero_of_le_dist lt.le)))⟩
    have k (p) : ψ p ≠ 1 → φ.1 p = 0 := not_imp_comm.1 fun ne =>
      let ⟨x, on, c⟩ := h.zero ne; (l.eq on c).trans (χ.one_of_mem_closedBall (sub ((h.eq on c).symm.trans_ne ne)))
    have e := ((t Z U 0 zero).eventually_ne zero_ne_one).mono k
    exact ⟨0, tendsto_const_nhds.congr' (zero.mono fun p z => (k p (by simp [z])).symm),
      Setup.flat_zero (e.mono fun p e => by simp [e]), Setup.flat_zero (e.mono fun p e => by simp [e])⟩
  have ex : ∀ᶠ p in U, ∃ y : Point n, (‖y.2.1‖ = 1 ∧ Close (δ / 2) y) ∧ A.At p (R.back y) ∧ ∃ x, L.HasLabelModulo N κ p x ∧ invar (R.map x) = invar y := by
    filter_upwards [on] with p ⟨x, on, c⟩
    have ne : (R.map x).2.1 ≠ 0 := fun z => on.ne (by rw [← R.back_map x]; simp only [Frame.back, move, z, Matrix.mulVec_zero])
    have one : ‖(‖(R.map x).2.1‖ : ℂ)⁻¹ * ‖(R.map x).2.1‖‖ = 1 := by simp [ne]
    have e := phase_invariant_invar _ _ one (R.map x)
    exact ⟨_, ⟨by simp [rescale, norm_smul, ne], by rwa [close_iff, e, ← close_iff]⟩,
      lab ▸ ⟨x, on, _, _, one, (move_rescale ..).trans (congrArg _ (R.back_map x))⟩, x, on, e.symm⟩
  obtain ⟨y, k⟩ := ex.choice
  obtain ⟨w, ⟨one, close⟩, (lim : Tendsto y U (𝓝 w))⟩ := (isCompact_patch (δ / 2)).ultrafilter_le_nhds' (U.map y) (k.mono fun _ k => k.1)
  have α : w.2.2 = 0 := by
    by_contra ne
    refine esc.2 (R.back w) (mem _ (by rw [R.map_back]; exact le_trans close (by linarith)) (fun z => ?_) fun z => ne ?_) fun O o => ?_
    · rw [← R.map_back w] at one; simp only [Frame.map, move, z, Matrix.mulVec_zero, norm_zero, zero_ne_one] at one
    · rw [← R.map_back w]; simp only [Frame.map, move, z, Matrix.zero_vecMul]
    · filter_upwards [k, ((moveContinuousLinearMap₂ R.h' ((R.d : ℂ)⁻¹ • complex R.γ')).continuous.tendsto w).comp lim o] with p k m using ⟨_, m, k.2.1⟩
  replace lim := ((contDiff_invar (k := 0)).continuous.tendsto w).comp lim
  rw [close_iff] at close
  have near {Q : Invariants n → Prop} (q : ∀ᶠ v in 𝓝 (invar w), Q v) :
      ∀ᶠ p in F.near Z U ⊔ U, ∃ x, L.HasLabelModulo N κ p x ∧ Close δ (R.map x) ∧ Q (invar (R.map x)) := by
    obtain ⟨r, r0, q⟩ := Metric.eventually_nhds_iff.1 q
    have p : 0 < min r (δ / 2) := by positivity
    let χ : ContDiffBump (invar w) := ⟨_, _, half_pos p, half_lt_self p⟩
    have le : χ.rOut + dist (invar w) (origin n) ≤ δ := by linarith [show χ.rOut ≤ δ / 2 from min_le_right ..]
    obtain ⟨ψ, l, t⟩ := cuts.exists_bump hY ez χ le
    have e : ∀ᶠ p in U, ψ p = 1 := by
      filter_upwards [k, lim.eventually (closedBall_mem_nhds _ χ.rIn_pos)] with p ⟨_, _, x, on, e⟩ (m : dist (invar (y p)) _ ≤ _)
      rw [l.eq on (close_iff.2 (by rw [e]; linarith [dist_triangle (invar (y p)) (invar w) (origin n), χ.rIn_lt_rOut])), e]
      exact χ.one_of_mem_closedBall m
    filter_upwards [eventually_sup.2 ⟨(t Z U 1 e).eventually_ne one_ne_zero, e.mono fun _ e => e.trans_ne one_ne_zero⟩] with p ne
    obtain ⟨x, on, c⟩ := l.zero ne
    exact ⟨x, on, c, q (not_le.1 fun le => ne ((l.eq on c).trans (χ.zero_of_le_dist ((min_le_left ..).trans le))))⟩
  have snd : Tendsto Prod.snd (𝓝 (invar w)) (𝓝 0) := continuous_snd.tendsto' _ _ (by ext; simp [invar, outerProductEntry, α])
  have flat {θ : ℝ → ℝ} (t : ContDiff ℝ 2 θ) : F.Semi (F.near Z U) fun p => F.z p * θ (φ.1 p) := fun ε pos => by
    obtain ⟨v, cv, e⟩ := calm _ (t.comp s) ε pos
    refine ⟨_, (near (snd.eventually (e.and far))).filter_mono le_sup_left, v, (hY _).2 cv, fun p ⟨x, on, c, a, b⟩ => ?_⟩
    simp [a p x on c rfl, h.eq on c, b _ rfl, ez]
  have both {θ : ℝ → ℝ} (t : ContDiff ℝ 2 θ) : F.Flat (F.near Z U) fun p => F.z p * θ (φ.1 p) :=
    ⟨flat t, (flat t.neg).congr (.of_forall fun _ => by simp)⟩
  refine ⟨c w.1, fun O o => ?_, (both (θ := (· - c w.1)) (by fun_prop)).congr (.of_forall fun _ => by simp),
    (both (θ := fun t => (t - c w.1) ^ 2) (by fun_prop)).congr (.of_forall fun _ => by simp)⟩
  have g : Tendsto (fun v : Invariants n => c fun i k => v.1 (i, k)) (𝓝 (invar w)) (𝓝 (c w.1)) := (s.continuous.comp (by fun_prop)).tendsto' _ _ rfl
  refine ((near ((snd.eventually far).and (g.eventually_mem o))).filter_mono le_sup_right).mono fun p ⟨x, on, c, a, b⟩ => ?_
  show φ.1 p ∈ O
  rw [h.eq on c, a _ rfl]; exact b

end FormsAsCovers.Infinity.Exact
