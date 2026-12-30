import Gln.GaussianModel.AllRanks.Base.CommonBase
import Gln.GaussianModel.AllRanks.Units.SmoothCells
import Gln.GaussianModel.AllRanks.Descent.Flow

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Base Descent

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [HasField n] [NeZero n] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Maass.Curve Ω (FarGroup n) P} {v : C.Var} {φ : Base.Flow v} {I : Type*} {l : Filter I} {T : I → Frame Ω (FarGroup n) P} {c t : ℝ}

variable (n) in
def Base.smooth : Set (Profile (FarGroup n)) := {ψ | Test.IsTest fun u => ψ (shift u)}

theorem Base.dense_smooth (ψ : Profile (FarGroup n)) (ε : ℝ) (p : 0 < ε) : ∃ χ ∈ smooth n, (ψ - χ).mass + (χ - ψ).mass ≤ ε :=
  let ⟨χ, l, t, m⟩ := Jets.exists_smooth_below ψ p
  ⟨χ, t, by rw [Divisor.mass_sub l, tsub_eq_zero_of_le l, Divisor.mass_zero]; linarith⟩

theorem Base.exists_of_dense [C.IsLine] {Q : Ω.Sub Unit → Prop} (h : ∀ X : Ω.Sub Unit, v.field X → ∀ ε > 0, ∃ Y, dist Y X ≤ ε ∧ Q Y) : ∃ E, Q E ∧ ¬v.const E := by
  obtain ⟨A, b, ne⟩ := exists_not_const v
  by_contra! k
  exact ne ((v.const.closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε p =>
    (h A b.1 _ (half_pos p)).imp fun Y y => ⟨k Y y.2, by linarith [y.1, dist_comm A Y]⟩))

theorem General.HasThetas.size_kernel {L : Lin} [World L] {H : General v L} {ρ} (h : H.HasThetas ρ) (free : Function.Injective fun g : FarGroup n => g • v.base)
    {ψ} (m : ψ ∈ Base.smooth n) (c w : ℝ) : ∃ s, ∀ t > 0, ∀ T, IsBase H c (t * w) l T → ∀ δ > 0, ∀ᶠ i in l,
      H.Size ((T i).K ((t • ψ).about v.base)) (t * s) δ ∧ H.Size ((T i).K ((t • ψ).about v.pt)) (t * s) δ := by
  obtain ⟨ψ', s, d, theta⟩ := h.smooth m
  obtain ⟨k, -, generic⟩ := h.shifts.size_generic
  refine ⟨max (6 * c * (s + w)) (6 * c * (k * s + w)), fun t p T b δ q => ?_⟩
  obtain ⟨F, div, size⟩ := theta t p
  replace d : Disjoint ((t • ψ).about v.base) ((t • ψ').about v.base) :=
    Jets.disjoint_of_free free (Divisor.disjoint_def.2 fun x => (Divisor.disjoint_def.1 d x).imp (by simp +contextual) (by simp +contextual))
  filter_upwards [b.size_K d div size q, generic b d div size q, b.frame] with i x y f
  exact ⟨(H.size_const (f.1.2 _) x).mono (by grw [← le_max_left]; linarith) le_rfl, y.mono (by grw [← le_max_right]; linarith) le_rfl⟩

namespace Base.View
variable (h : View φ)

theorem takes_after (f : φ.Pointed) (k : h.hom.Takes v.base h.var.base) (p : 0 < t) : (h.after p).Takes v.base h.var.base :=
  ⟨k.rational, fun A a => (k.val_eq _ ((φ.hom p).field a)).trans (congrArg _ ((f p).val_eq A a))⟩

theorem exists_frames (p : 0 < t) (m : ∀ᶠ i in l, T i ∈ v.frames) : ∃ U : I → _, ∀ᶠ i in l, h.Takes p (T i) (U i) := by
  have : Nonempty (Frame h.field (FarGroup n) h.Pt) := (h.var.wide 0).nonempty
  choose! U k using fun i => h.exists_frame (T := T i) p
  exact ⟨U, m.mono fun i m => ⟨(k i m).1, (k i m).2⟩⟩

variable {h} {ρ : Test (Fin n) ℝ → InvertibleMatrixClass h.L} (thetas : h.height.HasThetas ρ) (free : Function.Injective fun g : FarGroup n => g • h.var.base)
include thetas free

theorem IsBase.size_kernel (b : h.IsBase c l T) (m : ∀ᶠ i in l, T i ∈ v.frames) (f : φ.Pointed) (k : h.hom.Takes v.base h.var.base) {ψ} (x : ψ ∈ smooth n) :
    ∃ s, ∀ t > 0, ∀ δ > 0, ∀ᶠ i in l, h.height.Size (h.hom.emb (φ.emb t ((T i).K (ψ.about v.base)))) (t * s) δ ∧
      h.height.Size (h.hom.emb (φ.emb t ((T i).K (ψ.about v.pt)))) (t * s) δ := (thetas.size_kernel (l := l) free x c 1).imp fun s size t p δ q => by
  obtain ⟨U, u⟩ := h.exists_frames p m
  filter_upwards [size t p U ((mul_one t).symm ▸ b p u) δ q, u, m] with i size u m
  rwa [← level_profile p, ← u.2.K, ← ((h.takes_after f k p).maps m u.1 u.2).K] at size

theorem hasKernels [C.IsLine] (full : C.IsFull) (tame : ∀ X : Ω.Sub Unit, v.field X → ∀ ε > 0, ∃ Y s, dist Y X ≤ ε ∧ h.Tame Y s) : h.height.HasKernels (smooth n) := by
  obtain ⟨E, ⟨s, e⟩, ne⟩ := exists_of_dense (Q := fun Y => ∃ s, h.Tame Y s) fun X x ε p => let ⟨Y, s, d, t⟩ := tame X x ε p; ⟨Y, d, s, t⟩
  obtain ⟨l, le, _, base⟩ := exists_base (𝓗 := {h}) full (fun X x ε p => let ⟨Y, s, d, t⟩ := tame X x ε p; ⟨Y, t.1, d, by simpa using ⟨s, t⟩⟩) e.1 ne
  intro w w0 S sub
  choose! c size using fun ψ (m : ψ ∈ S) => thetas.size_kernel (l := l) free (sub m) (10000 * (1 + s / v.ht E)) w
  obtain ⟨M, large⟩ := (S.eventually_all.2 fun ψ _ => eventually_ge_atTop (c ψ)).exists
  refine ⟨M, fun t p δ q => ?_⟩
  obtain ⟨U, u⟩ := h.exists_frames (T := id) (mul_pos p w0) (Eventually.mono (le fresh_frame) fun _ => And.left)
  replace base := base h rfl s e _ u
  obtain ⟨i, f, size⟩ := (base.frame.and (S.eventually_all.2 fun ψ m => size ψ m t p U base δ q)).exists
  exact ⟨_, ⟨f.1, f.2.1, f.2.2⟩, fun ψ m => (size ψ m).imp (·.mono (by grw [large ψ m]) le_rfl) (·.mono (by grw [large ψ m]) le_rfl)⟩

end Base.View

theorem Lens.ready [C.IsLine] (h : Lens φ) (full : C.IsFull) (f : φ.Pointed) : h.Ready (smooth n) :=
  ⟨h.takes_after f h.takes, View.hasKernels h.thetas h.free full h.tame⟩

theorem Base.Flow.Generated.exists_base [C.IsLine] (gen : φ.Generated) (full : C.IsFull) (f : φ.Pointed) :
    ∃ l ≤ Base.fresh v, l.NeBot ∧ ∀ h : Lens φ, ∃ c, h.IsBase c l id := by
  have dense := gen.limit (𝓗 := {h | h.Ready (smooth n)}) dense_smooth (fun _ => id) full
  obtain ⟨E, ⟨b, tame⟩, ne⟩ := exists_of_dense (v := v) fun X x ε p => (dense X x ε p).imp fun _ => and_left_comm.1
  obtain ⟨l, le, z, base⟩ := Base.exists_base full dense b ne
  exact ⟨l, le, z, fun h => let ⟨_, t⟩ := tame _ (h.ready full f); ⟨_, base _ (h.ready full f) _ t⟩⟩

variable {τ : Scale} {L : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L}

variable (W n) in
theorem Sht.invariants_kernels : invariants (const W n) (model W n).kernels = ⊤ := by
  have h := isGeneric W n
  have le : consts W n ≤ invariants (const W n) (model W n).kernels := (SitedFieldEmbedding.range_le _).2 fun _ _ => invariants_const _ _
  have := h.range_emb_le ((rich_shtuka_constants W n).hasPackingsAndSwaps_of_le_of_le le (le_top.trans (le_baseConstants_of_swaps (swaps W n)))) le fun w p =>
    h.isModel.exists_frame_over h.isFull_line h.sameCounts_kernels (fun _ p => (exists_hasMany W n p).imp fun _ m => m h) hasSlabs_unitBox
      (fun K c ne => (ne (K.eq_bot_iff.2 fun _ m => eq_zero_of_bounded c (K.smul_mem · m))).elim) p
  rw [emb_model] at this
  exact top_unique fun _ _ X _ => this ((SitedFieldEmbedding.id _).range_self X)

theorem Descent.IsOver.generated {e : (Sht.line W n).Ext C} (h : IsOver e v) (base : v.base = e.pt 0) (le : (Sht.consts W n).image e.emb ≤ φ.neutral) : φ.Generated := by
  refine ⟨_, inferInstance, e.emb.comp (Sht.const W n), _, _, fun w E => e.emb ((Sht.model W n).kernels w E), fun _ _ X => le ⟨_, SitedFieldEmbedding.range_self _ X, rfl⟩, fun w => ?_,
    h.const_eq ▸ (SitedFieldEmbedding.range_le _).2 fun _ _ X => (invariants_emb e.emb).2 (Sht.invariants_kernels n W ▸ trivial)⟩
  obtain ⟨U, m, -, top, K⟩ := (Sht.isGeneric W n).isModel w
  refine ⟨_, e.frame U, ⟨h.frames U m, rfl, by simp [e.K_zero m, top]⟩, fun E => ?_⟩
  obtain ⟨ψ, rfl⟩ := Divisor.exists_about (E := E) (x := 0) fun u _ => ⟨shift u, add_zero u⟩
  exact ⟨ψ, trivial, true, by rw [Bool.cond_true, base, e.K_about m, K]⟩

end Grand
