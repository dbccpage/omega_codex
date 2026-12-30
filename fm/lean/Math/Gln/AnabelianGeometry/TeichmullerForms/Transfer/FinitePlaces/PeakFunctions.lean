import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.NoetherChart
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Extension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Filter
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ m : ℕ} {v : AbsoluteValue Qbar ℝ} (C : Coordinates W d)

abbrev monomials : Set W := insert 1 (Set.range C.x)

theorem mem_integers_of_dominated (hv : IsAbove v ℓ) {f : W} (h : Dominated v (monomials C ^ m) 1 f) :
    f ∈ integers v C.x :=
  have := (Nonarch.dominated_iff C hv).1 h
  (mem_integers_iff C hv).2 ⟨(mem_regular_iff C).2 ⟨m, this.1⟩, this.2⟩

theorem mem_regular_of_dominated {f : W} {c : ℝ} (h : Dominated v (monomials C ^ m) c f) : f ∈ regular C.x :=
  (mem_regular_iff C).2 ⟨m, h.mem_sections trivial⟩

theorem trace_polynomial_mul (Q : MvPolynomial (Fin d) Qbar) (b : W) :
    trace C.x (MvPolynomial.aeval C.x Q * b) = MvPolynomial.aeval C.x Q * trace C.x b := by
  have h : MvPolynomial.aeval C.x Q ∈ IntermediateField.adjoin Qbar (Set.range C.x) :=
    IntermediateField.algebra_adjoin_le_adjoin _ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)
  exact congrArg Subtype.val ((Algebra.trace (IntermediateField.adjoin Qbar (Set.range C.x)) W).map_smul ⟨_, h⟩ b)

theorem exists_polynomial_eq_trace {δ b : W} (hδ : δ ∈ traceDual C.x) (hb : b ∈ regular C.x) :
    ∃ Q : MvPolynomial (Fin d) Qbar, MvPolynomial.aeval C.x Q = trace C.x (b * δ) := by
  simp only [traceDual, Submodule.mem_iInf, Algebra.adjoin_range_eq_range_aeval] at hδ
  exact hδ b hb

variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω] [IsAlgClosure W Ω]
  [Algebra.EssFiniteType Qbar W] {Δ : W} {a B : ℝ} {z : Point W}

omit [Algebra.EssFiniteType Qbar W] in
theorem value_different_mul (hΔ : InDifferent C.x Δ) (hx : ∀ i, C.x i ∈ z.ring) (hz : z Δ ≠ 0) {δ : W}
    (hδ : δ ∈ traceDual C.x) : z (Δ * δ) = z Δ * z δ := by
  refine z.value_mul (z.mem_of_value_ne_zero hz) ?_
  simpa [z.ne_zero_of_value_ne_zero hz] using z.div_mem (mem_regular.1 (hΔ.mul_mem C hδ) z hx) hz

variable (hv : IsAbove v ℓ) (hΔ : InDifferent C.x Δ) (ha : Dominated v (monomials C ^ m) a Δ)
  (hB : TraceBound v C.x Ω B)
include hv hΔ ha hB

omit [IsAlgClosure W Ω] in
theorem eventually_dominated (j : ℕ) : ∀ᶠ ρ in traces v C.x Ω j,
    ρ 1 ∈ traceDual C.x ∧ Dominated v (monomials C ^ (m + (j + 1))) (a * B) (Δ * ρ 1) := by
  filter_upwards [hB j, (eventually_mem_traceDual C hv (u := (1 : Ω)) (one_mem _)).filter_mono
    (inf_le_left (b := ofDegree C.x Ω j)), (eventually_poleLE (Ω := Ω) C j).filter_mono
    (inf_le_right (a := bounded v C.x Ω))] with ρ h₁ h₂ h₃
  obtain ⟨h₄, h₅⟩ := (Nonarch.dominated_iff C hv).1 ha
  refine ⟨h₂, (Nonarch.dominated_iff C hv).2 ⟨h₃ m Δ h₄ (hΔ.mul_mem C h₂), fun w hw => ?_⟩⟩
  rw [map_mul]
  exact mul_le_mul (h₅ w hw) (h₁ w hw) (w.nonneg _) ha.nonneg

theorem exists_fibre_function (hz : InPolydisc v C.x 1 z) (hzΔ : z Δ ≠ 0) {π : Qbar} (hπ : v π < 1) :
    ∃ f, Dominated v (monomials C ^ (m + 1)) (a * B) f ∧ z f = z Δ * π ∧ ∀ z' : Point W,
      (∀ i, C.x i ∈ z'.ring) → (∀ i, z' (C.x i) = z (C.x i)) → z' Δ ≠ 0 →
        ∀ b ∈ regular C.x, z b ≠ z' b → z' f = 0 := by
  classical
  let j := IsScalarTower.toAlgHom Qbar W Ω
  obtain ⟨y, hy⟩ := Point.comap_surjective j z
  have hval (b : W) : y (algebraMap W Ω b) = z b := hy ▸ (y.value_comap j b).symm
  have hx (i) := (hz i).1
  have hreg {b : W} (hb : b ∈ regular C.x) : b ∈ z.ring := mem_regular.1 hb z hx
  obtain ⟨n, g, hg, hgen⟩ := exists_generators C
  obtain ⟨ρ, hρ, hδ, hd⟩ := ((frequently_evaluation C hv (z := y)
    (fun i => ⟨by subst hy; exact hx i, by simpa [hval] using (hz i).2⟩)
    (Finset.univ.image fun k => algebraMap W Ω (g k)) (Finset.forall_mem_image.2 fun k _ =>
      mem_regular.2 fun y' hy' => mem_regular.1 (hg k) (y'.comap j) hy') hπ).and_eventually
    (eventually_dominated C hv hΔ ha hB 0)).exists
  have htr (k) : trace C.x (g k * ρ 1) ∈ z.ring := by
    obtain ⟨Q, hQ⟩ := exists_polynomial_eq_trace C hδ (hg k)
    exact hQ ▸ z.aeval_mem hx Q
  have hres (b) (hb : b ∈ regular C.x) : z (trace C.x (b * ρ 1)) = π * z b := by
    obtain ⟨Q, rfl⟩ := hgen b hb
    simp only [Finset.sum_mul, mul_assoc, map_sum, trace_polynomial_mul]
    rw [z.value_sum _ fun k _ => mul_mem (z.aeval_mem hx _) (htr k),
      z.value_sum _ fun k _ => mul_mem (z.aeval_mem hx _) (hreg (hg k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hρ _ (Finset.mem_image_of_mem _ hk)
    rw [hval, hval, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at this
    rw [z.value_mul (z.aeval_mem hx _) (htr k), z.value_mul (z.aeval_mem hx _) (hreg (hg k)), this]
    ring
  refine ⟨_, hd, ?_, fun z' hx' hxx hzΔ' b hb hne => ?_⟩
  · obtain ⟨e, he, h₁, h₂, -⟩ := hΔ.exists_idempotent C hx hzΔ
    rw [value_different_mul C hΔ hx hzΔ hδ, ← h₂ _ hδ, hres e he, h₁, mul_one]
  obtain ⟨e, he, -, h₂, h₃⟩ := hΔ.exists_idempotent C hx' hzΔ'
  obtain ⟨c, hc, hsum⟩ := h₃ b hb
  have hsub (i) := sub_mem (hx i) (z.algebraMap_mem (z' (C.x i)))
  have he₀ : z e * (z b - z' b) = 0 := by
    rw [← z.value_algebraMap (z' b), ← z.value_sub (hreg hb) (z.algebraMap_mem _),
      ← z.value_mul (hreg he) (sub_mem (hreg hb) (z.algebraMap_mem _)), hsum,
      z.value_sum _ fun i _ => mul_mem (hreg (hc i)) (hsub i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [z.value_mul (hreg (hc i)) (hsub i), z.value_sub (hx i) (z.algebraMap_mem _)]
    simp [hxx]
  obtain ⟨Q, hQ⟩ := exists_polynomial_eq_trace C hδ he
  rw [value_different_mul C hΔ hx' hzΔ' hδ, ← h₂ _ hδ, ← hQ, z'.value_aeval hx', funext hxx,
    ← z.value_aeval hx, hQ, hres e he, (mul_eq_zero.1 he₀).resolve_right (sub_ne_zero.2 hne)]
  simp

theorem exists_peak_function (hz : InPolydisc v C.x 1 z) (hzΔ : z Δ ≠ 0) {y : Fin d → W}
    (hy : ∀ i, y i ∈ integers v C.x) {G : W} {k : ℕ} (hk : 0 < k) (hG : Dominated v (monomials C ^ k) 1 G)
    {c : ℝ} (hc : c ^ k < v (z G) * v (z (C.jacobian y)) ^ k) {ι : Type} [Finite ι] (z' : ι → Point W)
    (ε : ι → ℝ) (h : ∀ i, z' i Δ ≠ 0 ∧ ∃ R r η : ℝ, 1 ≤ R ∧ InPolydisc v C.x R (z' i) ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ b n, Δ ^ n * b ∈ regular C.x → HasRadius C (v ∘ z' i) r b) ∧ 0 ≤ η ∧
      (∀ α, v (z' i (taylorCoeff C α G)) * r ^ α.degree ≤ η ^ k) ∧ R ^ (2 * d) * η < ε i * r ^ d) :
    ∃ f, Dominated v (monomials C ^ (m + 2)) (a * B) f ∧ v (z Δ) * c ≤ v (z f) ∧
      ∀ i, v (z' i f) ≤ v (z' i Δ) * ε i := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed W
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap W Ω G) hk
  obtain ⟨C', hC', -⟩ := exists_coordinates_extend C Ω
  have hGr := mem_regular_of_dominated C hG
  have hdu : Dominated v (monomials C' ^ 1) 1 u := by
    rw [pow_one]
    refine Dominated.of_pow (isLinearSystem_monomials (Z := ⊤) C' fun _ => trivial) zero_le_one hk.ne' ?_
    have := (dominated_comap_iff (IsScalarTower.toAlgHom Qbar W Ω)).2 hG
    rw [Set.image_pow, Set.image_insert_eq, ← Set.range_comp, map_one] at this
    rwa [one_pow, hu, monomials, hC']
  have hsmall (i) : ∀ᶠ ρ in traces v C.x Ω 0, v (z' i (ρ u)) ≤ ε i := by
    obtain ⟨h₀, R, r, η, hR, hz', hr, hr₁, hrad, hη, hGη, hε⟩ := h i
    exact eventually_value_le C hv hR hz' hΔ h₀ hr hr₁ hrad hGr hk hu hη hGη hε
  obtain ⟨ρ, h₁, h₂, h₃⟩ := ((frequently_peak C hv hz hΔ hzΔ hy hGr hk hu hc).and_eventually
    (((tendsto_comp_mulLeft C (m := 1) (hC' ▸ mem_integers_of_dominated C' hv hdu)
      (hC' ▸ ((Nonarch.dominated_iff C' hv).1 hdu).1) 0).eventually
      (eventually_dominated C hv hΔ ha hB 1)).and (eventually_all.2 hsmall))).exists
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h₂
  refine ⟨_, h₂.2, ?_, fun i => ?_⟩
  · rw [value_different_mul C hΔ (fun i => (hz i).1) hzΔ h₂.1, map_mul]
    gcongr
  · obtain ⟨h₀, R, r, η, -, hz', -⟩ := h i
    rw [value_different_mul C hΔ (fun i => (hz' i).1) h₀ h₂.1, map_mul]
    gcongr
    exact h₃ i

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
