import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TrimmedRays

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal.Seeds Model
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D E : P → ℝ} {δ ε : ℝ} {N : Set X.F}

theorem isSystem_lmul {q} (h : X.IsSystem ε D {q}) (k : X.IsSystem δ E N) : X.IsSystem (ε + δ) (D + E) ((q * ·) '' N) := by
  obtain ⟨⟨σ, s, y, ls, ny, a⟩, τ, t, z, lt, nz, b⟩ := And.intro (h.2.exists_moved even) (k.2.exists_moved odd)
  obtain ⟨α, m, u⟩ := mem_share.1 (a _ ⟨q, rfl, rfl⟩)
  obtain ⟨w, i, j, nw⟩ := exists_ideal_sup X.self.C y (α * z)
  refine ⟨k.1.image _, ev σ * od τ, add_smul ε δ X.first ▸ Over.mul_mem_sections_add (Over.move_mem_sections_of_mem _ s) (Over.move_mem_sections_of_mem _ t), w, ?_, by linarith [rank_mul_le_right α z], ?_⟩
  · rw [(evenEmbedding_apart_oddEmbedding σ τ).rank_mul, norm_hom, norm_hom]; nlinarith [rank_le_one σ, rank_le_one τ]
  rintro _ ⟨_, ⟨r, n, rfl⟩, rfl⟩
  obtain ⟨β, n, v⟩ := mem_share.1 (b _ ⟨r, n, rfl⟩)
  refine mem_share.2 ⟨α * β, Over.IsCleared.sections_le_of_le (le_of_eq (by module)) (Over.mul_mem_sections_add m n), ?_⟩
  convert dvd_add (i (u.mul_right (ev (X.self.embed r) * od (od τ)))) (j (mul_dvd_mul_left α v)) using 1
  simp only [map_mul]
  rw [(commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm, sub_mul, mul_sub]; exact (sub_add_sub_cancel ..).symm

theorem eventually_narrow (c : IsConvex D) (p : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ N in X.systems (t • D), X.IsSystem ε 0 N := by
  have u := X.isBig_first.smul p
  obtain ⟨⟨η, η0, clear⟩, M, M0, le⟩ := And.intro (X.self.exists_cleared u.1 u.1 u.3 (half_pos p)) (X.exists_le_weak c)
  obtain ⟨δ, gap, δ0 : 0 < δ⟩ := ((Free.eventually_gap X.self u.1 (half_pos η0)).and eventually_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (div_pos δ0 M0)] with t ⟨z, lt⟩
  replace c := Divisors.smul_mem z.le c
  filter_upwards [systems_near c u.1 (lt_min (half_pos p) (half_pos η0)), systems_finite _] with N ⟨s, w, nw, d, h⟩ f
  have := f.fintype
  replace gap := gap _ (Divisors.add_mem c u.1) fun x => by
    have := X.weak_pos x
    grw [← (lt_div_iff₀ M0).1 lt, mul_assoc, ← le, ← le_abs_self]; exact (add_comm ..).le
  refine ⟨f, ((clear s ((Rk.triangle ..).trans ((add_le_add h gap).trans ?_))).congr (nw.le.trans (min_le_left ..))
    (forall_mem_image.2 fun a m => ⟨_, mem_range_self (f := (X.self.fn <| s ·)) ⟨a, m⟩, d ⟨a, m⟩⟩)).weaken (add_halves ε).le le_rfl (zero_add _).ge⟩
  grw [min_le_right, ← ENNReal.ofReal_add (half_pos η0).le (half_pos η0).le, add_halves]

theorem eventually_inv (p : 0 < ε) : ∀ᶠ N in X.systems 0, ∀ u : X.Fˣ, {u.1} = N → X.IsSystem ε 0 {u⁻¹.1} := by
  have lim : Tendsto (fun u : X.Fˣ => X.self.embed u.1) ((X.systems 0).comap fun u : X.Fˣ => {u.1}) (X.self.nearby 0) :=
    (Over.hasBasis_nearby 0).tendsto_right_iff.2 fun ε p => ((eventually_isSystem 0 p).comap _).mono fun u h => by
      obtain ⟨T, -, count, lies⟩ := (OpField.lies (X.self.embed u.1)).exists_countable
      obtain ⟨_, ⟨τ, m, rfl⟩, off, y, large, small, h⟩ := h.2.fresh (h.1.image _).countable count
      obtain ⟨_, ⟨β, k, rfl⟩, w, e⟩ := mem_share.1 (h _ ⟨_, rfl, rfl⟩)
      rw [(off.apart lies disjoint_compl_left).commute.eq] at e
      exact ⟨τ, m, β, k, large, (congrArg _ e).trans_le ((rank_mul_le_left ..).trans small)⟩
  exact eventually_comap.1 <| ((Over.nearby_inv (b := fun u => X.self.embed u⁻¹.1) lim (by simp only [← map_mul]; simpa using tendsto_const_nhds)).eventually
    (Over.nearby_cleared (Near.zero (X := X)).1 (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p)).mono fun u h => ⟨finite_singleton _, by rwa [image_singleton]⟩

variable (X) in
theorem exists_narrow (p : 0 < ε) : ∃ δ > 0, ∀ ⦃A⦄, Shaped δ 0 A → ∃ N, X.IsSystem ε 0 N ∧ Under X.k 0 A N ∧ Under X.k 0 N A := by
  obtain ⟨η, η0, inv⟩ := (hasBasis_systems 0).eventually_iff.1 (eventually_inv (X := X) (half_pos p))
  obtain ⟨δ, δ0, l⟩ := exists_between (show 0 < min (η / 2) (ε / 6) by positivity)
  rw [lt_min_iff] at l
  refine ⟨δ, δ0, ?_⟩
  rintro _ ⟨R, q, g, ann, r, s, rfl⟩
  obtain ⟨c, nc, u, e⟩ := exists_isUnit_add X.k g
  replace inv := inv (((s.union (isSystem_one δ0)).of_span (finite_singleton u.1) (singleton_subset_iff.2 <| e ▸ add_mem (subset_span (.inl rfl))
    (by simpa using Submodule.smul_mem _ (MulOpposite.op c) (subset_span (s := {g} ∪ 1) (.inr rfl))))).mono (show δ + δ ≤ η by linarith)) u rfl
  let k := 1 - g * u⁻¹.1
  have eq : q * k = q := by simp [k, mul_sub, ← mul_assoc, ann.zero]
  obtain ⟨⟨z, ker⟩, a, b, one⟩ := And.intro (exists_ker k) ann.one
  have zero : k * g = 0 := norm_le_zero_iff.1 <| by
    have : ‖k‖ ≤ ‖c‖ := by
      rw [show k = emb X.k X.F c * u⁻¹.1 by simp [k, eq_sub_of_add_eq' e.symm, sub_mul]]
      exact (rank_mul_le_left ..).trans (norm_hom (emb X.k X.F).toRingHom c).le
    linarith [ker.norm_mul (ann.iff.1 (by rw [← eq, mul_assoc, ker.zero, mul_zero])), ker.norm]
  refine ⟨(k * ·) '' R, ((r.union ((isSystem_lmul s (isSystem_lmul inv r)).mono le_rfl (by simp))).of_span (r.1.image _) (image_subset_iff.2 fun x m => ?_)).mono
    (by linarith), ?_, ?_⟩
  · rw [mem_preimage, sub_mul, one_mul, mul_assoc]; exact sub_mem (subset_span (.inl m)) (subset_span (.inr ⟨_, ⟨x, m, rfl⟩, rfl⟩))
  · simpa only [image_image, ← mul_assoc, eq] using Under.lmul (K := X.k) q ((k * ·) '' R)
  have : k * a * q = k := by simpa [mul_add, ← mul_assoc, zero] using congrArg (k * ·) one
  simpa only [image_image, ← mul_assoc, this] using Under.lmul (K := X.k) (k * a) ((q * ·) '' R)

end FormsAsCovers.Summit.Far.Regular
