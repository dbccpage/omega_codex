import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.QuotientAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ScalarShifts

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D R : P → ℝ} {ε : ℝ}

local notation "𝔽" => X.self.Fn

theorem HasFewFunctions.exists_generators {K F : Type} [OpField K] [OpField F] [Consts K F] {t : Set F} {n : ℕ} (h : HasFewFunctions K 0 n t) (f : t.Finite) :
    ∃ v : Fin n → F, span Kᵐᵒᵖ (range v) = span _ t := by
  obtain ⟨-, y, z, l⟩ := h
  have : IsLat K (span Kᵐᵒᵖ t) := Saturated.isLat_of_fg (by simpa using Free.saturated_ideal (K := K) (0 : F)) (Submodule.fg_span f)
  obtain ⟨ι, null⟩ := Model.exists_embedding (K := K) (M := span Kᵐᵒᵖ t) (n := n) (by simpa [Rk.top_bot_subtype, norm_le_zero_iff.1 z] using l)
  obtain ⟨T, e⟩ := exists_through' (A := ⊤) ι .id fun _ _ z => QuaternionForms.saturated_bot null z
  refine ⟨fun j => T (Pi.single j 1), le_antisymm (span_le.2 (range_subset_iff.2 fun _ => Subtype.prop _)) fun x m => (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨(op <| ι ⟨x, m⟩ ·), .trans ?_ (congrArg Subtype.val (e ⟨x, m⟩ trivial))⟩⟩
  simp only [← Submodule.coe_smul, ← map_smul, ← Submodule.coe_sum, ← map_sum, ← Pi.single_smul, op_smul_eq_mul, one_mul, Finset.univ_sum_single]

theorem tendsto_embed {α : Type} {l : Filter α} {a : α → X.F} (c : IsConvex D) :
    Tendsto (X.self.embed <| a ·) l (X.self.nearby D) ↔ ∀ ε > 0, ∀ᶠ i in l, X.IsSystem ε D {a i} :=
  ⟨fun h _ p => (h.eventually (Over.nearby_cleared c (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p)).mono fun _ h => ⟨finite_singleton _, by rwa [image_singleton]⟩,
    fun h => (Over.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (h ε p).mono fun _ h => h.isNearly rfl⟩

theorem tendsto_of_levels {a : ℕ → X.F} (c : IsConvex D) (h : ∀ n : ℕ, X.IsSystem (1 / (n + 1)) D {a n}) : Tendsto (X.self.embed <| a ·) atTop (X.self.nearby D) :=
  (tendsto_embed c).2 fun _ p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n l => (h n).mono l

theorem exists_closed (c : IsConvex D) (p : 0 < ε) : ∃ δ > 0, ∀ (k : X.k) ⦃a b⦄ ⦃q : X.Fˣ⦄, X.IsSystem δ D {a} → X.IsSystem δ D {b} → X.IsSystem δ 0 {q.1} →
    X.IsSystem ε D {(a + emb X.k X.F k * b) * q⁻¹.1} := by
  by_contra! no
  choose k a b q x y z out using fun n => no _ (Nat.one_div_pos_of_nat (n := n))
  have const := tendsto_of_levels (a := (emb X.k X.F <| -k ·)) convex_zero fun n => (isSystem_one Nat.one_div_pos_of_nat).of_span (finite_singleton _)
    (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨op (-k n), one_mul _⟩))
  have := Over.nearby_mul c convex_zero (Over.nearby_sub c (tendsto_of_levels c x) (zero_add D ▸ Over.nearby_mul convex_zero c const (tendsto_of_levels c y)))
    (Over.nearby_inv (b := fun n => X.self.embed (q n)⁻¹.1) (tendsto_of_levels convex_zero z) (by simp [← map_mul]))
  exact not_exists.2 out ((tendsto_embed c).1 ((add_zero D ▸ this).congr fun _ => by simp [-map_units_inv]) ε p).exists

theorem exists_ruzsa (c : IsConvex D) (big : X.IsBig R) : ∃ n : ℕ, ∀ ε > 0, ∀ᶠ V in X.systems D, ∀ η > 0, ∃ (z : X.Fˣ) (v : Fin n → X.F) (y : X.F),
    X.IsSystem η R {z.1} ∧ (∀ j, v j ∈ span X.kᵐᵒᵖ V) ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ V, ∃ b : Fin n → X.F, (∀ j, X.IsSystem η R {b j}) ∧ y ∣ ev z.1 * od a - ∑ j, od (v j) * b j := by
  obtain ⟨⟨Q, q⟩, ⟨T, t⟩, n, large⟩ := And.intro (X.exists_near c) (And.intro (X.exists_near big.1) (exists_nat_gt (4 * (X.vol (D + R) + 2) / (X.vol R / 2))))
  rw [div_lt_iff₀ (half_pos big.3)] at large
  refine ⟨n, fun ε p => ?_⟩
  obtain ⟨θ, z, l⟩ := exists_between (lt_min (by positivity : 0 < ε / 5) one_pos)
  rw [lt_min_iff] at l
  filter_upwards [systems_defect q t big.3 z, systems_finite D] with V h f η η0
  obtain ⟨δ, δ0, divide⟩ := exists_closed big.1 (X := X) η0
  obtain ⟨i, h, few, rich, sys⟩ := (h.and (((q.add t).eventually_few_tailChartSectionSet z).and ((t.eventually_le_excess_tailChartSectionSet (half_pos big.3) (half_lt_self big.3) (ε := 1 / 4) (by simp)).and
    (tendsto_systems.1 t.tendsto_pad δ δ0)))).exists
  have κ0 := tailChartUnit_pos (X := X) i
  obtain ⟨pos, y, ny, rank⟩ := ((few.of (.move odd ((X.chart i.1).variety.finite_pad ..))).close (.of_excess κ0.le h)).of (.comm sys.1 f)
  obtain ⟨u, fu, sub, size, k, _, mem, ⟨σ, rfl⟩, w, nw, cover⟩ := exists_unit_cover (s := n) sys.1 f finite_empty pos ((Rk.anti_right le_sup_right).trans rank)
    (mul_pos κ0 (half_pos big.3)) (by linarith) (by nlinarith) z
  obtain ⟨⟨w₁, l₁, l₂, n₁⟩, v, spans⟩ := And.intro (exists_ideal_sup X.k y (ev (emb X.k X.F k) * y)) (size.exists_generators fu)
  obtain ⟨w₂, l₃, l₄, n₂⟩ := exists_ideal_sup X.k w₁ w
  set A := X.tailChartSectionSet T i ∪ (emb X.k X.F k * ·) '' X.tailChartSectionSet T i
  have narrow {N k s} (h : X.IsSystem δ R N) (m : s ∈ span X.kᵐᵒᵖ (N ∪ (emb X.k X.F k * ·) '' N)) : X.IsSystem η R {s} := by
    rw [Submodule.span_union, span_lmul] at m
    obtain ⟨a, x, _, ⟨b, y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    simpa using! divide k (q := 1) (h.of_span (finite_singleton a) (singleton_subset_iff.2 x)) (h.of_span (finite_singleton b) (singleton_subset_iff.2 y)) (isSystem_one δ0)
  refine ⟨σ, v, w₂, narrow sys mem, fun j => span_le.2 sub (spans.le (subset_span ⟨j, rfl⟩)), by linarith [rank_mul_le_right (ev (emb X.k X.F k)) y], fun a m => ?_⟩
  obtain ⟨s, m, e⟩ := mem_share.1 (sup_le (sup_le_sup_left ((sup_le l₁ l₂).trans l₃) _) (le_sup_of_le_right l₄) (cover a m))
  have le : span X.kᵐᵒᵖ (tens A (range v)) ≤ ⨆ j ∈ Finset.univ, (span _ (ev '' A)).map (lmul X.k (od (v j))) := span_le.2 (tens_subset.2 fun a m =>
    forall_mem_range.2 fun j => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j) ⟨_, subset_span ⟨a, m, rfl⟩, (commute_evenEmbedding_oddEmbedding ..).symm⟩))
  obtain ⟨x, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 (le (span_le.2 (tens_subset_span subset_span (by simp [spans])) m))
  choose b m eq using (x · |>.2)
  exact ⟨b, fun j => narrow (k := ev k) (sys.move even) (by simpa only [A, image_union, image_image, map_mul, map_ev] using! m j), by simpa only [← eq] using! e⟩

variable (𝒰 : Subring X.F)

def IsInSubringUpToUnit (a : X.F) : Prop := (∀ γ : 𝔖, γ • a = a) ∧ ∀ ε > 0, ∃ q : X.Fˣ, X.IsSystem ε 0 {q.1} ∧ a * q ∈ 𝒰

variable {𝒰} (const : ∀ c, emb X.k X.F c ∈ 𝒰) (copy : ∀ γ : 𝔖, ∀ a ∈ 𝒰, γ • a ∈ 𝒰)

theorem exists_together {ι : Type} (M : Set ι) (f : M.Finite) (z : 0 ≤ D) (p : 0 < ε) :
    ∃ δ > 0, ∀ a : ι → X.F, (∀ i ∈ M, X.IsSystem δ D {a i}) → X.IsSystem ε D (a '' M) := (exists_pos_mul_lt p M.ncard).imp fun δ ⟨pos, l⟩ => ⟨pos, fun a h =>
  M.eq_empty_or_nonempty.elim (fun e => ((isSystem_one p).mono le_rfl z).subset (by simp [e]))
    fun ne => (isSystem_of_all (f.image a) (ne.image a) (forall_mem_image.2 h)).mono (by grw [ncard_image_le f, l])⟩

include const copy

theorem exists_uncovered (c : IsConvex D) (big : X.IsBig R) : ∃ n : ℕ, ∀ ε > 0, ∀ᶠ M in X.systems D, (∀ a ∈ M, IsInSubringUpToUnit 𝒰 a) → ∃ (z : X.Fˣ) (v : Fin n → 𝒰),
    X.IsSystem ε R {z.1} ∧ (∀ j, X.IsSystem ε D {(v j).1}) ∧ ∀ s ∈ span X.kᵐᵒᵖ M, ∃ b : Fin n → X.F, (∀ j, X.IsSystem ε R {b j}) ∧ ‖z * s - ∑ j, v j * b j‖ ≤ ε := by
  refine (exists_ruzsa c big).imp fun n h ε p => ?_
  obtain ⟨θ, θ0, h⟩ := (hasBasis_systems D).eventually_iff.1 ((h ε p).and (eventually_isSystem D p))
  filter_upwards [eventually_isSystem D (half_pos θ0)] with M sys scalar
  obtain ⟨⟨α, α0, first⟩, β, β0, second⟩ := And.intro (exists_together (X := X) M sys.1 le_rfl (half_pos θ0)) (exists_together (X := X) M sys.1 big.2 p)
  obtain ⟨δ, δ0, divide⟩ := exists_closed (X := X) big.1 β0
  choose! q narrow mem using fun a m => (scalar a m).2 _ (lt_min α0 δ0)
  have fix {a} (m : a ∈ M) : ev a = a ∧ od a = a := ⟨(scalar a m).1 _, (scalar a m).1 _⟩
  have sub : (fun a => od (a * q a)) '' M ⊆ tens M ((q · |>.1) '' M) := image_subset_iff.2 fun a m => mem_tens.2 ⟨a, m, _, ⟨a, m, rfl⟩, by simp [fix m]⟩
  obtain ⟨cover, all⟩ := h (((sys.tens (first _ fun a m => (narrow a m).mono (min_le_left ..))).subset sub).mono (add_halves θ).le (add_zero D).le)
  obtain ⟨z, v, y, sz, mv, ny, cover⟩ := cover _ (lt_min p δ0)
  choose! b sb dvd using fun a m => cover _ ⟨a, m, rfl⟩
  let r (a) : X.Fˣ := .map (od.comp (od : X.F →+* X.F)).toMonoidHom (q a)
  refine ⟨.map (ev : X.F →+* X.F).toMonoidHom z, fun j => ⟨od (v j), copy _ _ (Submodule.span_induction (forall_mem_image.2 fun a m => copy _ _ (mem a m)) (zero_mem _)
    (fun _ _ _ _ => add_mem) (fun _ _ _ m => mul_mem m (const _)) (mv j))⟩, ((sz.move even).subset image_singleton.ge).mono (min_le_left ..),
    fun j => ((all.of_span (finite_singleton _) (singleton_subset_iff.2 (mv j))).move odd).subset (image_singleton (f := move odd) (a := v j)).ge, fun s m => ?_⟩
  obtain ⟨x, m, e⟩ : ∃ x : Fin n → X.F, (∀ j, x j ∈ span X.kᵐᵒᵖ ((fun a => b a j * (r a)⁻¹.1) '' M)) ∧ ev z.1 * s - ∑ j, od (v j) * x j ∈ ideal X.k y := by
    refine Submodule.span_induction (fun a m => ⟨_, fun j => subset_span ⟨a, m, rfl⟩, ?_⟩) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨x, a, b⟩ ⟨w, c, d⟩ => ⟨x + w, fun j => add_mem (a j) (c j), by simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem b d⟩)
      (fun k _ _ ⟨x, a, b⟩ => ⟨(k • x ·), fun j => Submodule.smul_mem _ k (a j), by simpa only [smul_eq, sub_mul, Finset.sum_mul, mul_assoc] using Submodule.smul_mem _ k b⟩) m
    have : od (od (a * q a)) * (r a)⁻¹.1 = a := by simp only [map_mul, fix m]; exact (r a).mul_inv_cancel_right a
    simpa only [sub_mul, Finset.sum_mul, mul_assoc, this] using! (dvd a m).mul_right (r a)⁻¹.1
  refine ⟨x, fun j => (second _ fun a m => ?_).of_span (finite_singleton _) (singleton_subset_iff.2 (m j)), (norm_le_of_dvd e).trans ny⟩
  have := (sb a m j).mono (min_le_right ..)
  simpa only [map_zero, zero_mul, add_zero] using divide 0 (q := r a) this this (((((narrow a m).move odd).move odd).subset (by simp only [image_singleton]; rfl)).mono (min_le_right ..))

theorem exists_sum_sections_eq_unit_mul {M : ℕ × ℕ → Set X.F} (c : IsConvex D) (big : X.IsBig R) (lim : Tendsto M iteratedPairUltrafilter (X.systems D)) (scalar : ∀ i, ∀ a ∈ M i, IsInSubringUpToUnit 𝒰 a) :
    ∃ z ∈ secs X R, IsUnit z ∧ ∃ (n : ℕ) (v : Fin n → ℕ × ℕ → 𝒰), (∀ j, mk₂ (v j · |>.1) ∈ secs X D) ∧ ∀ s : ℕ × ℕ → X.F, (∀ i, s i ∈ span X.kᵐᵒᵖ (M i)) →
      ∃ b : Fin n → 𝔽, (∀ j, b j ∈ secs X R) ∧ ∑ j, mk₂ (v j · |>.1) * b j = z * mk₂ s := by
  obtain ⟨n, h⟩ := exists_uncovered const copy c big
  obtain ⟨x, lim⟩ := @Free.exists_tendsto (ℕ × ℕ) ℝ (fun i => {p : ℝ × X.Fˣ × (Fin n → 𝒰) // p.1 < 1 → X.IsSystem p.1 R {p.2.1.1} ∧ (∀ j, X.IsSystem p.1 D {(p.2.2 j).1}) ∧
      ∀ s ∈ span X.kᵐᵒᵖ (M i), ∃ b : Fin n → X.F, (∀ j, X.IsSystem p.1 R {b j}) ∧ ‖p.2.1 * s - ∑ j, p.2.2 j * b j‖ ≤ p.1}) (fun _ => ⟨1, by simp⟩) iteratedPairUltrafilter _ (𝓝 0) _
    (fun _ p => p.1.1) fun _ m => let ⟨ε, p, m⟩ := Eventually.exists_gt m; (lim.eventually (h ε p)).mono fun i h => let ⟨z, v, h⟩ := h (scalar i); ⟨⟨(ε, z, v), fun _ => h⟩, m⟩
  have good := (lim.eventually_lt_const one_pos).mono (x · |>.2)
  have mem {D} {a : ℕ × ℕ → X.F} (c : IsConvex D) (h : ∀ᶠ i in iteratedPairUltrafilter, X.IsSystem (x i).1.1 D {a i}) : mk₂ a ∈ secs X D :=
    (mk_mem_secs_iff_tendsto c).2 (tendsto_systems.2 fun _ p => (h.and (lim.eventually_le_const p)).mono fun _ h => h.1.mono h.2)
  refine ⟨_, mem big.1 (good.mono fun _ h => h.1), (Pi.isUnit_iff.2 fun i => (x i).1.2.1.isUnit).map mk₂, n, fun j i => (x i).1.2.2 j,
    fun j => mem c (good.mono fun _ h => h.2.1 j), fun s m => ?_⟩
  obtain ⟨b, h⟩ := (good.mono fun i h => h.2.2 _ (m i)).choice
  refine ⟨fun j => mk₂ (b · j), fun j => mem big.1 (h.mono fun _ h => h.1 j), .symm ?_⟩
  simp only [← map_mul, ← map_sum]
  exact mk₂_eq_iff.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.mono fun _ h => by simpa using h.2) lim)

end FormsAsCovers.Summit.Diagonal.Seeds
