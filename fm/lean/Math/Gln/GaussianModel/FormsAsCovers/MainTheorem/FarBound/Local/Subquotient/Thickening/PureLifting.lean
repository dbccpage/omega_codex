import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Axes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.GenericRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MonomialVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.TrimmedRay

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Asymptotics Diagonal
open Boxes (isConvex_add₂ isConvex_nsmul isConvex_congr Faithful)
open scoped ENNReal

variable {P I K Ψ J : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {a a₀ b L : P → ℝ}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable (X e L) in
structure IsAxial (a : P → ℝ) : Prop where
  convex : IsConvex L ∧ IsConvex a
  nonneg : 0 ≤ L
  large : IsLarge a
  room : IsConvex (a - (d + e) • L)
  axes : ∃ z : Fin (e + 1) → Subring.center X.self.Ring, (∀ i, (z i).1 ∈ X.self.all.sec L) ∧
    ∀ s ∈ X.self.all.sec ((e + 1) • L), ∃ b : _ → X.self.Ring, (∀ i, b i ∈ X.self.all.sec (e • L)) ∧ ∑ i, z i * b i = s
  volume : ∃ c > 0, ∀ n : ℕ, c * (n + e).choose e ≤ X.vol (a + n • L)

theorem tendsto_shifted {v : ℕ → ℝ} {r} (h : Tendsto (fun n => v n / (n + e).choose e) atTop (𝓝 r)) (k : ℕ) : Tendsto (fun n => v (n + k) / (n + e).choose e) atTop (𝓝 r) := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
  refine ih (v := (v <| · + 1)) ?_
  have := (h.mul ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).const_add 1)).comp (tendsto_add_atTop_nat 1)
  rw [add_zero, mul_one] at this
  refine this.congr fun n => ?_
  have x := Nat.choose_pos (e.le_add_left n); have y := Nat.choose_pos (e.le_add_left (n + 1)); have eq := Nat.choose_mul_succ_eq (n + e) e
  rw [add_right_comm, Nat.add_sub_cancel] at eq; rify at eq
  dsimp; push_cast; field_simp; linear_combination v (n + 1) * eq

theorem exists_isAxial {P₀ : Type} [Divisors P₀] (B : Fibration X) {X₀ : Summit.Model P₀ B.e} {pull} (f : X₀.Hom X pull) {u} (cv : IsConvex u) (pos : 0 ≤ pull u) {k : ℝ}
    (k0 : 0 < k) (big : B.Z ≤ k • pull u) : ∃ a, IsAxial B.e X (pull u) a := by
  obtain ⟨x, chart, mem, -⟩ := (f.under X.self).all.params cv
  obtain ⟨-, c, c0, low⟩ := Regular.exists_volume B
  have cL := f.isPull.convex cv; have cM : IsConvex (majorant : P → ℝ) := by simpa using FormsAsCovers.Summit.Diagonal.Pairing.convex_majorant (P := P) 1
  have cP : IsConvex (Regular.polar B) := (FormsAsCovers.Summit.Far.Regular.isBig_chart X _).1
  have ca := isConvex_add₂ (Boxes.isConvex_sup₂ (Boxes.isConvex_smul cP k⁻¹) convex_zero) (isConvex_nsmul cL (B.e + 1)); have rest := isConvex_add₂ cM (isConvex_nsmul cL (d + B.e))
  refine ⟨_, ⟨cL, isConvex_add₂ rest ca⟩, pos, ⟨1, one_pos, ?_⟩, isConvex_congr (isConvex_add₂ cM ca),
    ⟨fun i => ⟨_, (f.same X.self).central (x i)⟩, fun i => (f.same X.self).mem_sec (mem i), fun s m => by
      simpa using (f.same X.self).exists_sum chart convex_zero (s := s) (by rwa [zero_add])⟩, k⁻¹ ^ d * c, by positivity, fun n => ?_⟩
  · rw [one_smul]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (nsmul_nonneg pos _)) (add_nonneg le_sup_right (nsmul_nonneg pos _))
  have cZ := isConvex_add₂ cP (B.isConvex_Z (n + B.e))
  have := low 1 (n + B.e)
  simp only [Nat.cast_one, one_pow, mul_one, one_mul, one_smul] at this
  grw [add_assoc, ← Regular.vol_le_add (isConvex_add₂ ca (isConvex_nsmul cL n)) rest, Nat.choose_le_pow, Nat.cast_pow, mul_assoc, this, ← X.vol_smul cZ (inv_pos.2 k0).le]
  refine Free.vol_mono X (Boxes.isConvex_smul cZ _) (isConvex_add₂ ca (isConvex_nsmul cL n)) fun p => ?_
  have u := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ k0).2 (big p)) (n + B.e).cast_nonneg; have v := pos p
  have := le_max_left (k⁻¹ * Regular.polar B p) 0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul] at v ⊢; simp only [nsmul_eq_mul]; push_cast at u ⊢; linarith

namespace IsAxial
variable (h : IsAxial e X L a₀)
include h

section
variable {A : Native X} {Γ : (P → ℝ) → A.Sub} {ρ : ℝ} (free : Boxes.IsFree A Γ ρ) (M : A.Limit) [Faithful M]
include free

theorem exists_spreads : ∃ z : Fin (e + 1) → Subring.center X.self.flat.Fn, (∀ i, (z i).1 ∈ X.self.wide.sec L) ∧
    ∀ ⦃a⦄, IsConvex a → Spreads 𝔤 (M.w <| z ·) fun n => M.hull (Γ a₀) (a + n • L) := by
  obtain ⟨z, mem, sum⟩ := h.axes
  refine ⟨fun i => ⟨mk₃ fun _ => X.self.fn (z i), Subring.mem_center_iff.2 (fun s => by
    obtain ⟨s, rfl⟩ := mk₃_surjective s
    rw [← map_mul, ← map_mul]; exact congrArg _ (funext fun q => Subring.mem_center_iff.1 (FormsAsCovers.Summit.Diagonal.PartialClassEmbedding.fn_central (z i)) (s q)))⟩, (X.self.steady_mem <| mem ·), fun a cv =>
    ⟨fun i n => LatticeTranslates.spanned_keeps (by rw [succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact X.self.steady_mem (mem i)), fun n => ?_⟩⟩
  have convex (n : ℕ) := isConvex_add₂ cv (isConvex_nsmul h.convex.1 n)
  have step := (free.spreads (a := a₀ + a) h.convex.1 (isConvex_congr (isConvex_add₂ h.room cv)) mem sum).gen n
  have back : 𝔤 (M.lim (Γ (a₀ + (a + n • L)))) (M.hull (Γ a₀) (a + n • L)) = 0 := by
    have := Gauge.swap 𝔤 (X := M.lim (Γ (a₀ + (a + n • L)))) (Y := M.hull (Γ a₀) (a + n • L)) bot_le bot_le
    rwa [free.hull_le M h.convex.2 (convex n), free.size_hull M h.convex.2 h.large (convex n), free.size_lim M (isConvex_add₂ h.convex.2 (convex n)), ENNReal.add_left_inj (by simp)] at this
  simp only [add_assoc, ← Finset.sup_univ_eq_iSup] at step
  refine le_antisymm ?_ bot_le
  grw [Gauge.triangle, free.hull_le M h.convex.2 (convex _), zero_add, Gauge.triangle, (M.gauge ..).trans step.le, zero_add, Finset.apply_sup_eq_sup_comp M.lim M.sup M.bot, Gauge.finsetSup_le]
  refine (Finset.sum_eq_zero fun i _ => le_antisymm ?_ bot_le).le
  rw [Function.comp_apply, ← M.map]
  exact (Gauge.anti_right _ (le_iSup _ i)).trans ((Gauge.map_le ..).trans back.le)

include M in
theorem exists_density (cv : IsConvex a) : ∃ r > 0, Tendsto (fun n : ℕ => X.vol (a₀ + (a + n • L)) / (n + e).choose e) atTop (𝓝 r) := by
  obtain ⟨⟨z, -, spreads⟩, c, c0, low⟩ := And.intro (h.exists_spreads free M) h.volume
  have pos n : (0 : ℝ) < (n + e).choose e := Nat.cast_pos.2 (Nat.choose_pos (e.le_add_left n))
  replace low (n : ℕ) : c ≤ X.vol (a₀ + (a + n • L)) / (n + e).choose e :=
    (le_div_iff₀ (pos n)).2 ((low n).trans (add_left_comm a .. ▸ FormsAsCovers.Summit.Far.Regular.vol_le_add (isConvex_add₂ h.convex.2 (isConvex_nsmul h.convex.1 n)) cv))
  refine ⟨_, c0.trans_le (le_ciInf low), tendsto_atTop_ciInf (fun m n le => ?_) ⟨c, Set.forall_mem_range.2 low⟩⟩
  have := (spreads cv).antitone (S := ⊥) (fun i _ => ((z i).2.comm _).map M.w) (fun _ _ => bot_le) le
  simp only [Pi.bot_apply, free.size_hull M h.convex.2 h.large (isConvex_add₂ cv (isConvex_nsmul h.convex.1 _)), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (pos _), mul_div_assoc] at this
  exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg free.pos.le (c0.le.trans (low m)))).1 this) free.pos

end

variable [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype J] {B : Degrees K Ψ} {R : Subring Ψ} {l : Filter I} {A : I → Native X} {Γ : ∀ i, (P → ℝ) → (A i).Sub} {ρ : I → ℝ}
  {M : ∀ i, (A i).Limit} [∀ i, Faithful (M i)] {φ : ∀ i, Ψ →+* Module.End (M i).R (M i).N}

set_option maxHeartbeats 800000 in
theorem tendsto_lifts (free : ∀ i, Boxes.IsFree (A i) (Γ i) (ρ i)) (tame : B.IsTame R) (acts : ∀ i s, φ i s ∈ Set.range (M i).w)
    (full : ∀ i k, φ i (emb K Ψ k) ∈ (M i).w '' X.self.wideSec 0) (base : ∀ c, ∃ k : ℕ, ∀ i, ∀ s ∈ B.sec c, φ i s ∈ (M i).w '' X.self.wideSec (k • L))
    {a : J → P → ℝ} (ca : ∀ j, IsConvex (a j)) (cb : IsConvex b) {f : J → ∀ i, Module.End (M i).R (M i).N} (linear : ∀ j i, f j i ∈ Set.range (M i).w)
    {E F : I → P → ℝ} {n : I → ℕ} (deep : Tendsto n l atTop)
    (near : ∀ i, E i ∈ Set.Icc (n i • L) ((n i + 1) • L) ∧ E i ≤ F i ∧ ∃ k : ℕ, F i ≤ k • L) {m} (bounded : ∀ᶠ i in l, 𝔤 ((M i).hull (Γ i a₀) (b + E i)) ⊥ ≤ .ofReal m) (k : J) :
    letI W i D := word 𝔤 (φ i) R ((M i).hull (Γ i a₀) D); letI S i := ⨆ j ≠ k, (W i (a j + F i)).map (f j i)
    (∀ j i D, 𝔤 (W i (a j + D)) ⊥ ≠ ∞ → (W i (a j + D)).map (f j i) ≤ W i (b + D)) →
      Tendsto (fun i => 𝔤 (W i (a k + F i) ⊓ (S i ⊔ W i (b + E i)).comap (f k i)) ((S i).comap (f k i) ⊔ W i (a k + E i))) l (𝓝 0) := fun into => by
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty I
  · exact tendsto_of_isEmpty
  let Λ i := (M i).hull (Γ i a₀); let v a (n : ℕ) := X.vol (a₀ + (a + n • L))
  have pos n : (0 : ℝ) < (n + e).choose e := Nat.cast_pos.2 (Nat.choose_pos (e.le_add_left n))
  have mono i : Monotone (Λ i) := LatticeTranslates.spanned_mono
  have up (a) {m n : ℕ} (le : m ≤ n) : a + m • L ≤ a + n • L := add_le_add le_rfl (nsmul_le_nsmul_left h.nonneg le)
  have size i {a} (cv : IsConvex a) (n : ℕ) : 𝔤 (Λ i (a + n • L)) ⊥ = .ofReal (ρ i * v a n) := (free i).size_hull (M i) h.convex.2 h.large (isConvex_add₂ cv (isConvex_nsmul h.convex.1 n))
  have gap i {a} (cv : IsConvex a) (n k : ℕ) : 𝔤 (Λ i (a + (n + k) • L)) (Λ i (a + n • L)) ≤ .ofReal (ρ i * (v a (n + k) - v a n)) :=
    ENNReal.le_of_add_le_add_right ((size i cv n).trans_ne (by simp)) <| by
      grw [Gauge.add_of_le _ (mono i (up a (n.le_add_right k))) bot_le, size i cv, size i cv, ← ENNReal.ofReal_add_le, ← mul_add, sub_add_cancel]
  choose w base using base
  have spread i c {D D'} (le : D + w c • L ≤ D') : times (φ i) (B.sec c) (Λ i D) ≤ Λ i D' := iSup₂_le fun s m =>
    let ⟨_, x, e⟩ := base c i s m; e ▸ (Submodule.map_le_iff_le_comap.2 (LatticeTranslates.spanned_keeps (by rwa [add_sub_cancel_left]))).trans (mono i le)
  obtain ⟨r, r0, dense⟩ := h.exists_density (free i₀) (M i₀) cb
  have small {u : ℕ → ℝ} (z : Tendsto (fun n => u n / (n + e).choose e) atTop (𝓝 0)) : Tendsto (fun i => ENNReal.ofReal (ρ i * u (n i))) l (𝓝 0) := by
    refine tendsto_nhds_bot_mono (by simpa only [zero_div, abs_zero, mul_zero, ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal (((z.div dense r0.ne').abs.const_mul (m ⊔ 0)).comp deep) :
      Tendsto (fun i => ENNReal.ofReal ((m ⊔ 0) * |u (n i) / (n i + e).choose e / (v b (n i) / (n i + e).choose e)|)) l (𝓝 0)) ?_
    filter_upwards [bounded, deep.eventually (dense.eventually_const_lt r0)] with i le p
    replace p : 0 < v b (n i) := (div_pos_iff_of_pos_right (pos _)).1 p
    replace le := le_sup_iff.2 (ENNReal.ofReal_le_ofReal_iff'.1 ((size i cb _).ge.trans ((Gauge.mono_left _ (mono i (add_le_add le_rfl (near i).1.1))).trans le)))
    grw [div_div_div_cancel_right₀ (pos _).ne', ← le, abs_div, abs_of_pos p, mul_assoc, mul_div_cancel₀ _ p.ne', ← le_abs_self]; exact (free i).pos.le
  have thick : B.IsDeep l (fun _ => 𝔤) φ fun i => Λ i (b + (n i + 1) • L) :=
    have grows k := small (u := fun n => v b (n + 1 + k) - v b (n + 1)) (by simpa only [sub_div, sub_self, Nat.add_assoc] using (tendsto_shifted dense (1 + k)).sub (tendsto_shifted dense 1))
    ⟨fun i k _ => let ⟨_, x, e⟩ := full i k; show Λ i _ ≤ (Λ i _).comap (φ i (emb K Ψ k)) from e ▸ LatticeTranslates.spanned_keeps (by rwa [sub_self]), ⟨1 + m.toNNReal, by
      filter_upwards [bounded, (small (u := fun n => v b (n + 1) - v b n) (by simpa only [sub_div, sub_self] using (tendsto_shifted dense 1).sub dense)).eventually_le_const one_pos] with i x y
      exact (Gauge.triangle ..).trans (add_le_add ((gap i cb (n i) 1).trans y) ((Gauge.mono_left _ (mono i (add_le_add le_rfl (near i).1.1))).trans x))⟩,
      fun c => tendsto_nhds_bot_mono' (grows (w c)) fun i => (Gauge.mono_left _ (spread i c (le_of_eq (by module)))).trans (gap i cb (n i + 1) (w c))⟩
  have lim := (thick.tendsto tame).add (small (u := fun n => v b (n + 1) - r * (n + e).choose e)
    (by simpa only [sub_div, mul_div_cancel_right₀ _ (pos _).ne', sub_self] using (tendsto_shifted dense 1).sub_const r))
  rw [add_zero] at lim
  refine tendsto_nhds_bot_mono' lim fun i => ?_
  obtain ⟨⟨z, mem, spreads⟩, ⟨lo, hi⟩, le, q, top⟩ := And.intro (h.exists_spreads (free i) (M i)) (near i)
  have limit {u : ℕ → ℝ} {r} (t : Tendsto (fun n => u n / (n + e).choose e) atTop (𝓝 r)) :
      Tendsto (fun n => ENNReal.ofReal (ρ i * u n) / (n + e).choose e) atTop (𝓝 (.ofReal (ρ i * r))) :=
    (ENNReal.tendsto_ofReal (t.const_mul _)).congr fun n => by rw [mul_div, ENNReal.ofReal_div_of_pos (pos n), ENNReal.ofReal_natCast]
  have finite j (p : ℕ) : 𝔤 (word 𝔤 (φ i) R (Λ i (a j + p • L))) ⊥ ≠ ∞ := by
    obtain ⟨c, l⟩ := tame 2 ENNReal.one_lt_two
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ((size i (ca j) (p + w c)).trans_ne (by simp))
      (Gauge.mono_left _ (spread i c (le_of_eq (by module)))))) ((Gauge.closure_left ..).trans_le (l _ _ _))
  have key := solutions_lift (G := 𝔤) (φ := φ i) (fun j _ => ((z j).2.comm _).map (M i).w) tame (f := (f · i)) (Y := fun p => Λ i (b + (p + 1) • L))
    (U := fun j p => Λ i (a j + p • L)) (U' := fun j p => Λ i (a j + p • L + (F i - n i • L)))
    (fun j s => let ⟨_, e⟩ := acts i s; e ▸ ((z j).2.comm _).map (M i).w) (fun j p => let ⟨_, e⟩ := linear j i; e ▸ (((z p).2.comm _).map (M i).w).symm)
    (fun j => ⟨spreads (ca j), (size i (ca j) 0).trans_ne (by simp), fun p _ => LatticeTranslates.spanned_keeps (by convert mem p using 2; module),
      fun _ => mono i (le_add_of_nonneg_right (sub_nonneg.2 (lo.trans le))), fun c => by
        obtain ⟨r, -, dense⟩ := h.exists_density (free i) (M i) (ca j)
        have := limit (u := fun p => v (a j) (p + (q + w c)) - v (a j) p) (r := 0) (by simpa only [sub_div, sub_self] using (tendsto_shifted dense (q + w c)).sub dense)
        rw [mul_zero, ENNReal.ofReal_zero] at this
        refine tendsto_nhds_bot_mono' this fun p => ENNReal.div_le_div_right ((Gauge.mono_left _ (spread i c ?_)).trans (gap i (ca j) ..)) _
        grw [sub_le_self _ (nsmul_nonneg h.nonneg _), top]; exact le_of_eq (by module)⟩)
    (by simpa only [succ_nsmul', add_assoc] using spreads (isConvex_add₂ cb h.convex.1)) (fun j p => (into j i _ (finite j p)).trans (word_mono le_rfl (mono i (up b p.le_succ))))
    ((limit (tendsto_shifted dense 1)).congr fun p => by rw [size i cb]) (n i) k
  simp only [add_add_sub_cancel] at key
  refine (Gauge.mono _ (inf_le_inf_left _ (Submodule.comap_mono (sup_le_sup_left (word_mono le_rfl (mono i (add_le_add le_rfl hi))) _)))
    (sup_le_sup_left (word_mono le_rfl (mono i (add_le_add le_rfl lo))) _)).trans (ENNReal.le_of_add_le_add_right (by finiteness) (key.trans ?_))
  grw [Gauge.triangle _ _ (Λ i (b + (n i + 1) • L)) ⊥, add_assoc, size i cb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (pos _).le, ← ENNReal.ofReal_add_le, mul_assoc, ← mul_add, sub_add_cancel]

end IsAxial

end FormsAsCovers.Summit.Far.Subquotient₃
