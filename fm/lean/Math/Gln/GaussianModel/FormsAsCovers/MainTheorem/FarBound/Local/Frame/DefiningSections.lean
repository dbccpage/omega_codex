import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.RuleSequences
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.ClearedDenominators

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Hall.Pad (PointEvaluationData)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D' : P → ℝ} {T Z : Set Site} {κ δ : ℝ} {N N' : Set X.F}

local notation "𝔽" => X.self.Fn

variable (X) in
abbrev ground : X.k →+* 𝔽 := X.self.embed.toRingHom.comp (emb X.k X.F).toRingHom

variable (X) in
abbrev sectionsOnSites (Z : Set Site) (D : P → ℝ) : Set 𝔽 := {s | s ∈ secs X D ∧ Lies Z s}

theorem exists_clear_off (h : X.IsSystem κ D N) (c : IsConvex D) (p : 0 < κ) (t : T.Countable) (l : ∀ a ∈ N, Lies Tᶜ a) {U} (u : Set.Countable U) :
    ∃ σ ∈ sectionsOnSites X (T ∪ U)ᶜ (κ • X.first), IsUnit σ ∧ ∃ y : 𝔽, ‖y‖ ≤ 2 * κ ∧ ∀ a ∈ N, ∃ b ∈ sectionsOnSites X Tᶜ (D + κ • X.first), y ∣ σ * X.self.embed a - b := by
  have big := X.isBig_first.smul p
  have := h.1.to_subtype
  obtain ⟨σ, m, off, y, small, h⟩ := h.2.exists_unit big.1 big.2 (Divisors.add_mem c big.1) (h.1.image _).countable (t.union u)
  choose b k d using fun a : N => h _ ⟨a, a.2, rfl⟩
  obtain ⟨γ, fix, on⟩ := (show Lies Tᶜ (σ.1, fun a : N => a.1) from lies_prod.2 ⟨off.mono (by simp), lies_pi.2 fun a => l a a.2⟩).exists_copy t (Nominal.lies b)
  refine ⟨σ, ⟨m, off⟩, σ.isUnit, γ • y, by rwa [rank_smul], fun a m => ⟨_, ⟨smul_mem_sections₃ γ (k ⟨a, m⟩), on.apply _⟩, ?_⟩⟩
  simpa only [MulSemiringAction.toRingHom_apply, smul_sub, smul_mul', ← map_smul, show γ • σ.1 = σ from congr($fix.1), show γ • a = a from congr($fix.2 ⟨a, m⟩)] using
    map_dvd (MulSemiringAction.toRingHom 𝔖 𝔽 γ) (d ⟨a, m⟩)

theorem tie_sectionsOnSites_compl {s : X.F} (d : PointEvaluationData (emb X.k X.F).toRingHom T δ s N N') (on : Lies T s) (h : X.IsSystem κ D N) (h' : X.IsSystem κ D' N') (c : IsConvex D) (c' : IsConvex D')
    (p : 0 < κ) (t : T.Countable) (l : ∀ a ∈ N ∪ N', Lies Tᶜ a) :
    Nonempty (PointEvaluationData (ground X) T (δ + 8 * κ) (X.self.embed s) (sectionsOnSites X Tᶜ (κ • X.first + (D + κ • X.first))) (sectionsOnSites X Tᶜ (κ • X.first + (D' + κ • X.first)))) := by
  obtain ⟨σ, mσ, uσ, y, ny, h⟩ := exists_clear_off h c p t (l · <| .inl ·) countable_empty
  obtain ⟨U, cU, lies⟩ := exists_lies σ
  obtain ⟨τ, mτ, uτ, z, nz, h'⟩ := exists_clear_off h' c' p t (l · <| .inr ·) cU
  obtain ⟨w, w₁, w₂, small⟩ := exists_gcd (τ * y) (σ * z)
  have x : Lies Tᶜ σ := mσ.2.mono (by simp)
  have x' : Lies Tᶜ τ := mτ.2.mono (by simp)
  refine d.move X.self.embed.toRingHom (y := w) (uτ.mul uσ) (commute_of_lies (X.self.embed.lies_iff.2 on) ((lying 𝔽 Tᶜ).mul_mem x' x)) (fun a m => ?_) (fun a m => ?_)
    (by linarith [rank_mul_le_right τ y, rank_mul_le_right σ z])
  · obtain ⟨b, m, d⟩ := h a m
    exact ⟨τ * b, ⟨mul_mem_sections₂ mτ.1 m.1, (lying 𝔽 Tᶜ).mul_mem x' m.2⟩, (Dvd.intro _ w₁).trans (by rw [mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ d)⟩
  · obtain ⟨b, m, d⟩ := h' a m
    exact ⟨σ * b, ⟨mul_mem_sections₂ mσ.1 m.1, (lying 𝔽 Tᶜ).mul_mem x m.2⟩, (Dvd.intro _ w₂).trans
      (by rw [← (commute_of_lies lies (mτ.2.mono (by simp))).eq, mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ d)⟩

theorem tie_sort_sites {s σ α : 𝔽} {A B E A' B' ε} (d : PointEvaluationData (ground X) T δ s (sectionsOnSites X Tᶜ A) (sectionsOnSites X Tᶜ B)) (t : T.Countable) (on : Lies (T ∩ Zᶜ) s) (z : ¬Z.Countable)
    (z' : ¬Zᶜ.Countable) (m : σ ∈ sectionsOnSites X Z E) (near : δ + ‖α - σ * s‖ ≤ ε) (a : A ≤ A') (b : E + B ≤ B') : Nonempty (PointEvaluationData (ground X) Zᶜ ε α (sectionsOnSites X Z A') (sectionsOnSites X Z B')) := by
  have := d.fintype; have := d.points
  obtain ⟨V, off, cV, l⟩ := Lies.exists_countable (show Lies Tᶜ (d.α, d.β, d.a, d.b) by simpa only [lies_prod, lies_pi] using ⟨(d.α_mem · |>.2), (d.β_mem · |>.2), d.lies_a, d.lies_b⟩)
  simp only [lies_prod, lies_pi] at l
  obtain ⟨γ, fix, x, y⟩ : ∃ γ : 𝔖, (∀ t ∈ T ∩ Zᶜ, γ t = t) ∧ γ '' T ⊆ Zᶜ ∧ γ '' V ⊆ Z := by
    obtain ⟨g, fix, into⟩ := Grand.Transport.exists_perm_into (t.mono (inter_subset_left (t := Zᶜ))) t z'
    obtain ⟨h, fix', into'⟩ := Grand.Transport.exists_perm_into (t.image g) (cV.image g) z
    refine ⟨h * g, fun t m => (fix' _ ⟨t, m.1, rfl⟩).trans (fix t m), image_subset_iff.2 fun t m => mem_of_eq_of_mem (s := Zᶜ) (fix' _ ⟨t, m, rfl⟩) ?_,
      image_subset_iff.2 fun t m => (into' ⟨g t, ⟨⟨t, m, rfl⟩, off m ∘ g.injective.mem_set_image.1⟩, rfl⟩).1⟩
    by_cases k : t ∈ T ∩ Zᶜ
    exacts [(fix t k).symm ▸ k.2, (into ⟨t, ⟨m, k⟩, rfl⟩).1]
  have eq (x : d.ι → X.k) : (∀ k, ∑ i ∈ d.fintype.elems, (γ • d.s₀ k * γ • d.a k i - γ • d.b k i) * γ • x i = 0) ↔ ∀ k, ∑ i ∈ d.fintype.elems, (d.s₀ k * d.a k i - d.b k i) * x i = 0 := by
    simp only [← smul_mul', ← smul_sub, ← Finset.smul_sum, smul_eq_zero_iff_eq]
  have copy (x) : ground X (γ • x) = γ • ground X x := map_smul (X.self.embed.comp (emb X.k X.F)) γ x
  refine ⟨{ d with
    α := γ • d.α, β := (σ * γ • d.β ·), s₀ := γ • d.s₀, a := γ • d.a, b := γ • d.b
    α_mem i := ⟨sections_mono₂ a (smul_mem_sections₃ γ (d.α_mem i).1), ((l.1 i).image γ).mono y⟩
    β_mem i := ⟨sections_mono₂ b (mul_mem_sections₂ m.1 (smul_mem_sections₃ γ (d.β_mem i).1)), (lying 𝔽 Z).mul_mem m.2 (((l.2.1 i).image γ).mono y)⟩
    lies_s k := ((d.lies_s k).image γ).mono x
    lies_a k i := ((l.2.2.1 k i).image γ).mono (by rwa [compl_compl])
    lies_b k i := ((l.2.2.2 k i).image γ).mono (by rwa [compl_compl])
    small := ?_, large := ?_ }⟩
  · obtain ⟨y, small, h⟩ := d.small
    obtain ⟨w, w₁, w₂, le⟩ := exists_gcd (σ * γ • y) (α - σ * s)
    refine ⟨w, by linarith [rank_mul_le_right σ (γ • y), rank_smul γ y], (MulAction.surjective γ).forall.2 fun x e => ?_⟩
    convert dvd_add ((Dvd.intro _ w₁).trans (mul_dvd_mul_left σ (map_dvd (MulSemiringAction.toRingHom 𝔖 𝔽 γ) (h x ((eq x).1 e)))))
      ((Dvd.intro _ w₂).mul_right (∑ i ∈ d.fintype.elems, γ • d.α i * γ • ground X (x i))) using 1
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib
    simp only [Pi.smul_apply, copy, MulSemiringAction.toRingHom_apply, smul_mul', smul_sub, on.fixed fix, mul_sub, sub_mul, mul_assoc]; abel
  obtain ⟨x, e, large⟩ := d.large
  replace large := large.trans' (sub_le_sub_left ((le_add_of_nonneg_right (norm_nonneg _)).trans near) 1)
  exact ⟨γ • x, (eq x).2 e, by simpa only [Pi.smul_apply, copy, ← smul_mul', ← Finset.smul_sum, rank_smul] using large⟩

theorem eventually_exists_comparison (c : IsConvex D) (p : 0 < κ) (z : 0 < δ) : ∀ᶠ N in X.systems D, ∀ s ∈ N, ∃ T : Set Site, T.Countable ∧ Lies T s ∧ ∃ θ ≤ κ, ∃ ε ≤ δ,
    Nonempty (PointEvaluationData (ground X) T ε (X.self.embed s) (sectionsOnSites X Tᶜ (θ • X.first + (κ • X.first + θ • X.first))) (sectionsOnSites X Tᶜ (θ • X.first + (D + κ • X.first + θ • X.first)))) := by
  have big := X.isBig_first.smul p
  have cE := Divisors.add_mem c big.1
  have vol := Free.vol_nonneg X cE
  obtain ⟨⟨Q, q⟩, R, r⟩ := And.intro (X.exists_near c) (X.exists_near big.1)
  obtain ⟨θ, θ0, tie⟩ := Hall.Pad.exists_tie_of_rich X.k X.F (C := 2 * (X.vol (D + κ • X.first) + 1)) (by positivity) (half_pos big.3) (half_pos z)
  obtain ⟨η, η0, l₁, l₂, l₃, l₄⟩ : ∃ η > 0, η ≤ κ ∧ η ≤ δ / 16 ∧ η ≤ 1 ∧ η ≤ θ / 4 := ⟨min κ (min (δ / 16) (min 1 (θ / 4))), by positivity, by simp⟩
  filter_upwards [Model.systems_defect q r big.3 θ0] with N h s m
  obtain ⟨i, near, few, rich, sys, sys'⟩ := (h.and (((q.add r).eventually_few_tailChartSectionSet η0).and ((r.eventually_le_excess_tailChartSectionSet (half_pos big.3) (half_lt_self big.3) (half_pos (half_pos z))).and
    ((Model.tendsto_systems.1 r.tendsto_pad η η0).and (Model.tendsto_systems.1 (q.add r).tendsto_pad η η0))))).exists
  obtain ⟨⟨T₀, c₀, tie⟩, T, cT, on⟩ := And.intro (tie s) (exists_lies s)
  obtain ⟨γ, e, off⟩ : ∃ γ : 𝔖, γ • ev s = s ∧ ∀ a ∈ X.tailChartSectionSet R i ∪ X.tailChartSectionSet (Q + R) i, Lies (T₀ ∪ T)ᶜ (γ • od a) := by
    obtain ⟨g, (e : ev s = _)⟩ := exists_move_eq even s
    obtain ⟨V, cV, l⟩ := exists_lies_all (sys.1.union sys'.1).countable
    obtain ⟨h, fix, into⟩ := Grand.Transport.exists_perm_into (O := (g '' (T₀ ∪ T))ᶜ) (cT.image even) (cV.image odd) fun k => sites_large (by simpa using k.union ((c₀.union cT).image g))
    refine ⟨g⁻¹ * h, by rw [mul_smul, show h • ev s = ev s from (lies_move even on).fixed fix, e, inv_smul_smul], fun a m => ((lies_move odd (l a m)).image _).mono ?_⟩
    exact image_subset_iff.2 fun t m k => (into ⟨t, ⟨m, fun k => disjoint_left.1 disjoint_halves (image_subset_range _ _ k) (image_subset_range _ _ m)⟩, rfl⟩).1 ⟨_, k, by simp⟩
  have system {D N} (h : X.IsSystem η D N) : X.IsSystem η D (insert 0 ((γ • ·) '' (od '' N))) :=
    ((h.move odd).copy γ).of_span (((h.1.image _).image _).insert 0) (insert_subset (zero_mem (Submodule.span _ _)) Submodule.subset_span)
  replace off : ∀ a ∈ (γ • ·) '' (od '' X.tailChartSectionSet R i) ∪ (γ • ·) '' (od '' X.tailChartSectionSet (Q + R) i), Lies (T₀ ∪ T)ᶜ a := by simpa only [← image_union, forall_mem_image] using off
  have unit := X.tailChartUnit_pos i
  obtain ⟨d⟩ := tie _ subset_union_left (c₀.union cT) (X.tailChartUnit i) (Nat.one_le_cast.2 ((X.chart i.1).variety.κ_pos _)) _ _ ((sys.1.image od).image (γ • ·)) ((sys'.1.image od).image (γ • ·)) off
    (lt_of_le_of_lt (excess_mono le_rfl (by rintro _ ⟨_, ⟨_, ⟨a, k, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, mul_mem_tens m k, by simp only [smul_mul', e]⟩) le_rfl) ((excess_copy γ ..).trans_lt near))
    (((few.of ((Under.copy γ _).left (.move odd sys'.1))).excess_le (by positivity)).trans_lt (by nth_grw 1 [l₃]; grw [l₄]; field_simp; linarith))
    (rich.trans (by rw [← excess_move odd (S := X.tailChartSectionSet R i) sys.1 finite_empty, ← excess_copy γ]; simp only [image_empty]; rfl))
  exact ⟨_, c₀.union cT, on.mono subset_union_right, η, l₁, _, by linarith, tie_sectionsOnSites_compl d (on.mono subset_union_right) (system sys) (system sys') big.1 cE η0 (c₀.union cT)
    (by rw [← insert_union_distrib]; exact forall_mem_insert.2 ⟨.of_fixed smul_zero, off⟩)⟩

theorem exists_tie_sectionsOnSites {α} (m : α ∈ fixedElements X Z) (z : ¬Z.Countable) (z' : ¬Zᶜ.Countable) : ∃ D, IsConvex D ∧ ∀ κ > (0 : ℝ), ∀ δ > 0, ∀ᶠ j in tripleUltrafilter,
    Nonempty (PointEvaluationData (ground X) Zᶜ δ (α j) (sectionsOnSites X Z (κ • X.first)) (sectionsOnSites X Z (D + κ • X.first))) := by
  obtain ⟨-, σ, ⟨E, cE, mσ⟩, s, ⟨D, cD, ms⟩, on, off, e⟩ := m
  obtain ⟨a, rfl, lies⟩ : ∃ a : ℕ × ℕ → X.F, mk₂ a = s ∧ Lies Zᶜ a := by
    obtain ⟨a, rfl⟩ := mk₂_surjective s
    obtain ⟨⟨R, sub, cR, l⟩, V, cV, k⟩ := And.intro off.exists_countable (exists_lies a)
    obtain ⟨γ, fix, into⟩ := Grand.Transport.exists_perm_into cR cV z'
    exact ⟨γ • a, (smul_mk₂ ..).symm.trans (l.fixed fix), (k.image γ).mono (image_subset_iff.2 fun t m =>
      (em (t ∈ R)).elim (fun h => mem_of_eq_of_mem (s := Zᶜ) (fix t h) (sub h)) fun h => (into ⟨t, ⟨m, h⟩, rfl⟩).1)⟩
  refine ⟨_, Divisors.add_mem cE cD, fun κ p δ q => ?_⟩
  rw [diagonalUltrapowerEmbedding_mk, ← map_mul, UltraPower.mk_eq_mk] at e
  filter_upwards [e.eventually_le_const (half_pos q), (((mk_mem_secs_iff_tendsto cD).1 ms).comp tendsto_outer).eventually (eventually_exists_comparison cD (div_pos p three_pos) (half_pos q))] with j near h
  obtain ⟨T, cT, l, θ, le, ε, small, ⟨d⟩⟩ := h _ rfl
  exact tie_sort_sites d cT (X.self.embed.lies_iff.2 (l.inter (lies.apply _))) z z' ⟨mσ j, on j⟩ ((add_le_add small near).trans (add_halves δ).le)
    (by grw [first_mono X le]; exact le_of_eq (by module)) (by grw [first_mono X le]; exact le_of_eq (by module))

theorem tie_of_row_equations {s : 𝔽} {A B} (d : PointEvaluationData (ground X) T δ s A B) : letI := d.fintype; letI := d.points
    ∃ (g : d.ι → d.κ → X.k) (y : 𝔽), ‖y‖ ≤ δ ∧
      ∀ i, y ∣ s * d.α i - d.β i - ∑ k, (∑ l, (s * d.α l - d.β l) * ground X (g l k)) * ground X (d.s₀ k * d.a k i - d.b k i) := by
  classical
  let := d.fintype; let := d.points
  let r : Matrix d.κ d.ι X.k := .of fun k i => d.s₀ k * d.a k i - d.b k i
  obtain ⟨⟨y, l, small⟩, g, e, -⟩ := And.intro d.small (QuaternionForms.Mx.regular r)
  let Q : Matrix d.ι d.ι X.k := 1 - g * r
  have zero : r * Q = 0 := by simp [Q, Matrix.mul_sub, ← Matrix.mul_assoc, e]
  refine ⟨g, y, l, fun i => (small (Q · i) fun k => congr($zero k i)).trans (dvd_of_eq ?_)⟩
  simp only [Q, Matrix.sub_apply, map_sub (ground X) _ ((g * r) _ _), mul_sub _ _ (ground X ((g * r) _ _)), Finset.sum_sub_distrib]
  refine congrArg₂ _ (by simp [Matrix.one_apply, apply_ite]) ?_
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end FormsAsCovers.Summit.Far
