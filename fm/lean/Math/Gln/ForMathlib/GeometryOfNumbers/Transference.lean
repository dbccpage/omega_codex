import Gln.ForMathlib.GeometryOfNumbers.Minkowski

open Finset Module Submodule Matrix
open scoped RealInnerProductSpace

local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

universe u

namespace AddSubgroup

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : AddSubgroup E}
  {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (spans : span ℝ (L : Set E) = ⊤) (hm : finrank ℝ E = m)
include hρ spans hm

theorem exists_inner_eq_one_mul_norm_le_one [NeZero m]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m ^ 2 * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ 𝐙 := by
  have one_le : (1 : ℝ) ≤ m := mod_cast NeZero.one_le
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  have : IsZLattice ℝ L.toIntSubmodule := ⟨spans⟩
  obtain ⟨b, span_eq⟩ : ∃ b : Basis (Fin m) ℝ E, span ℤ (.range b) = L.toIntSubmodule :=
    ⟨_, (finBasisOfFinrankEq ℤ _ ((ZLattice.rank ℝ _).trans hm)).ofZLatticeBasis_span ℝ _⟩
  let f := b.equivFun.symm
  let G := gram ℝ b
  have posDef : G.PosDef := posDef_gram_of_linearIndependent b.linearIndependent
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := by
    simpa [f] using star_dotProduct_gram_mulVec b x y
  have mem_iff (z) : (∃ x : Fin m → ℤ, f ((↑) ∘ x) = z) ↔ z ∈ L := by
    simpa [f, mem_span_range_iff_exists_fun, Int.cast_smul_eq_zsmul] using! congr(z ∈ $span_eq)
  have large (x : Fin m → ℤ) (ne : x ≠ 0) : m * (2 * (m * ρ ^ 2)) ≤ (↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x := by
    have le := long (f ((↑) ∘ x)) ((mem_iff _).1 ⟨x, rfl⟩) (by simpa [funext_iff] using ne)
    grw [inner_eq, real_inner_self_eq_norm_sq, ← le, ← le_self_pow₀ one_le two_ne_zero]
    linarith [sq_nonneg (m * ρ)]
  obtain ⟨x, u, one, short⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (R := m * ρ ^ 2) (by positivity) (by simpa using large)
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y : Fin m → ℤ) : ⟪a, f ((↑) ∘ y)⟫ = (x ⬝ᵥ y : ℤ) := by simp [product, dotProduct]
  have sq_le : ‖a‖ ^ 2 ≤ ρ⁻¹ ^ 2 := by
    grw [← real_inner_self_eq_norm_sq, product, short]
    simp [field]
  refine ⟨a, _, (mem_iff _).1 ⟨u, rfl⟩, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [le_of_sq_le_sq sq_le (by positivity), mul_inv_cancel₀ hρ.ne']
  · obtain ⟨y, rfl⟩ := (mem_iff z).2 hz
    simp [integer]

theorem exists_norm_sub_le {M : ℝ} (hM : 2 * m ^ 2 * ρ ≤ M) {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) → ⟪c, y⟫ ∈ 𝐙) : ∃ z ∈ L, ‖y - z‖ ≤ m * M := by
  induction m generalizing E with
  | zero => exact ⟨0, zero_mem L, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have project {a v : E} (hv : v ∈ L) (one : ⟪a, v⟫ = 1) (hπ : ∀ c, ⟪a, c⟫ = 0 → ρ * ‖c‖ ≤ m →
      (∀ z ∈ L, ⟪c, z - ⟪a, z⟫ • v⟫ ∈ 𝐙) → ⟪c, y - ⟪a, y⟫ • v⟫ ∈ 𝐙)
      (rounding : ∀ z ∈ L, ∃ k : ℤ, |⟪a, y - z⟫ - k| * ‖v‖ ≤ M) :
      ∃ z ∈ L, ‖y - z‖ ≤ (m + 1) * M := by
    let U := (innerₗ E a).ker
    let π := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict U
        (by simp [U, inner_sub_right, inner_smul_right, one])
    have onto : π.range = ⊤ :=
      top_unique fun x _ ↦ ⟨x, Subtype.ext (sub_eq_self.2 (smul_eq_zero_of_left x.2 v))⟩
    have image_spans : span ℝ (π '' L) = ⊤ := by simp [span_image, spans, onto]
    have rank : finrank ℝ U + 1 = finrank ℝ E :=
      Dual.finrank_ker_add_one_of_ne_zero fun zero ↦ by simpa [one] using congr($zero v)
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ : ∃ z ∈ L.map π.toAddMonoidHom, ‖π y - z‖ ≤ m * M :=
      ih image_spans (by omega) (by grw [← hM, ← m.le_add_right 1]) fun c le integer ↦
        hπ c c.2 le fun z hz ↦ integer _ ⟨z, hz, rfl⟩
    replace near : ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m * M := (congrArg norm (π.map_sub y z)).trans_le near
    obtain ⟨k, hk⟩ := rounding z hz
    refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
    calc _ = ‖y - z - ⟪a, y - z⟫ • v + (⟪a, y - z⟫ - k) • v‖ := by
          simp [sub_smul, Int.cast_smul_eq_zsmul, ← sub_sub]
      _ ≤ _ := by grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, hk, add_one_mul]
  rw [Nat.cast_succ] at hy ⊢
  by_cases! long : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < M
  ·
    obtain ⟨v, hv, ne, short⟩ := long
    have rounding (t : ℝ) : |t - round t| * ‖v‖ ≤ M := by
      grw [abs_sub_round]
      linarith [norm_nonneg v]
    refine project (a := ⟪v, v⟫⁻¹ • v) hv (by simp [inner_smul_left, ne]) (fun c zero le ↦ ?_)
      fun z _ ↦ ⟨_, rounding _⟩
    replace zero : ⟪c, v⟫ = 0 := by simpa [inner_smul_left, ne, real_inner_comm v] using zero
    simpa [inner_sub_right, inner_smul_right, zero] using hy c (by linarith)
  obtain ⟨a, v, hv, one, short, integer⟩ :=
    exists_inner_eq_one_mul_norm_le_one hρ spans hm fun z hz ne ↦ hM.trans (long z hz ne)
  have value : ⟪a, y⟫ ∈ 𝐙 := hy a (short.trans (by simp)) integer
  have nonneg : 0 ≤ M := hM.trans' (by positivity)
  refine project hv one (fun c _ le c_integer ↦ ?_) fun z hz ↦
    (sub_mem value (integer z hz)).imp fun k hk ↦ by simp [inner_sub_right, ← hk, nonneg]
  let k := round ⟪c, v⟫
  let d := c - (⟪c, v⟫ - k) • a
  have d_eq (x) : ⟪d, x⟫ = ⟪c, x - ⟪a, x⟫ • v⟫ + k • ⟪a, x⟫ := by
    simpa [d, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right] using by ring
  have d_le : ρ * ‖d‖ ≤ m + 1 := by
    grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
    linarith
  have d_value : ⟪d, y⟫ ∈ 𝐙 :=
    hy d d_le fun z hz ↦ d_eq z ▸ add_mem (c_integer z hz) (zsmul_mem (integer z hz) k)
  rwa [d_eq, add_mem_cancel_right (zsmul_mem value k)] at d_value

end AddSubgroup

theorem AddMonoidHom.mem_closure_of_dual {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : G →+ E) {D ρ : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hρ : 0 < ρ) {g : G}
    (dual : ∀ c, ρ * ‖c‖ ≤ D → (∀ h, ⟪c, f h⟫ ∈ 𝐙) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D * (2 * D ^ 2 * ρ))} := by
  set μ := D * (2 * D ^ 2 * ρ)
  set S := AddSubgroup.closure {h | ‖f h‖ ≤ 3 * μ}
  have pos : 0 < μ := by positivity
  let W := span ℝ (.range f)
  let j := f.codRestrict W fun h ↦ subset_span ⟨h, rfl⟩
  have spans : span ℝ (j.range : Set W) = ⊤ := (span_range_subtype_eq_top_iff W _).2 rfl
  have rank_le : finrank ℝ W ≤ D := by grw [W.finrank_le, hD]
  have near (r : ℝ) : ∃ h, dist (r • f g) (f h) ≤ μ := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := j.range.exists_norm_sub_le hρ spans rfl le_rfl
      (y := r • j g) fun c short integer ↦ by
        simp [inner_smul_right, j, dual c (short.trans rank_le) fun h ↦ integer _ ⟨h, rfl⟩]
    exact ⟨h, (dist_eq_norm ..).trans_le (near.trans (by grw [rank_le, rank_le]))⟩
  choose h near using near
  have same {a b} (le : dist (f a) (f b) ≤ 3 * μ) : (a : G ⧸ S) = b :=
    QuotientAddGroup.eq_iff_sub_mem.2 <|
      AddSubgroup.subset_closure (by simpa [dist_eq_norm] using le)
  have constant : IsLocallyConstant fun r ↦ (h r : G ⧸ S) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r ↦ ?_
    have close : ∀ᶠ r' : ℝ in nhds r, dist (r' • f g) (r • f g) < μ :=
      Metric.tendsto_nhds.1 (Continuous.tendsto (by fun_prop) r) μ pos
    filter_upwards [close] with r' lt
    exact same <| calc dist (f (h r')) (f (h r))
      _ ≤ μ + (μ + μ) := by grw [dist_triangle4_left (r' • f g) (r • f g), lt, near, near]
      _ = 3 * μ := by ring
  exact (QuotientAddGroup.eq_zero_iff g).1 <| calc (g : G ⧸ S)
    _ = h 1 := same (by simpa using (near 1).trans (by linarith))
    _ = h 0 := constant.apply_eq_of_preconnectedSpace 1 0
    _ = (0 : G) := same (by simpa using (near 0).trans (by linarith))

theorem AddMonoidHom.exists_norm_sub_add_intCast_le {G ι : Type} [AddCommGroup G]
    [Fintype ι] (φ : G →+ ι → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, ρ * |l i| ≤ Fintype.card ι) → (∀ g, (↑) ∘ l ⬝ᵥ φ g ∈ 𝐙) →
      (↑) ∘ l ⬝ᵥ y ∈ 𝐙) :
    ∃ (g : G) (a : ι → ℤ), ‖y - (φ g + (↑) ∘ a)‖ ≤ 4 * Fintype.card ι ^ 3 * ρ := by
  classical
  let L := (φ.coprod ((Int.castAddHom ℝ).compLeft ι)).range.comap
      (WithLp.addEquiv 2 _).toAddMonoidHom
  have unit (i) : PiLp.basisFun 2 ℝ ι i ∈ L :=
    ⟨(0, Pi.single i 1), by simp [funext_iff, Pi.single_apply, PiLp.basisFun_apply]⟩
  have dual (c) (short : ρ * ‖c‖ ≤ Fintype.card ι)
      (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) : ⟪c, .toLp 2 y⟫ ∈ 𝐙 := by
    choose l hl using fun i ↦ integer _ (unit i)
    replace hl (i) : c i = l i := by simpa [PiLp.basisFun_apply, PiLp.inner_apply] using (hl i).symm
    have value (z) : ⟪c, z⟫ = (↑) ∘ l ⬝ᵥ z := by simp [PiLp.inner_apply, hl, dotProduct, mul_comm]
    have entry_le (i) : |(l i : ℝ)| ≤ ‖c‖ := hl i ▸ PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy l (fun
      i ↦ by grw [Int.cast_abs, entry_le, short]) fun g ↦ integer (.toLp 2 (φ g)) ⟨(g, 0), by simp⟩
  have spans : span ℝ (L : Set (EuclideanSpace ℝ ι)) = ⊤ :=
    (eq_top_iff_forall_basis_mem _).2 fun i ↦ subset_span (unit i)
  obtain ⟨⟨_⟩, ⟨⟨g, a⟩, rfl⟩, near⟩ : ∃ z ∈ L, ‖.toLp 2 y - z‖ ≤
      Fintype.card ι * (4 * Fintype.card ι ^ 2 * ρ) :=
    L.exists_norm_sub_le hρ spans finrank_euclideanSpace (by gcongr; norm_num) dual
  refine ⟨g, a, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
  exact ((PiLp.norm_apply_le _ i).trans near).trans_eq (by ring)
