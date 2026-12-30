import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Different
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Lifting
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.ChangeOfCoordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter Lifting

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω] [IsAlgClosure W Ω]
  [Algebra.EssFiniteType Qbar W]
variable (C : Coordinates W d)

namespace Lifting

variable (v Ω) in
theorem exists_conjugates : ∃ (ι : Type) (_ : Fintype ι)
    (σ : ι → Ω →ₐ[IntermediateField.adjoin Qbar (Set.range C.x)] Ω),
    (∀ b, algebraMap W Ω (trace C.x b) = ∑ i, σ i (algebraMap W Ω b)) ∧
      ∀ i, ∀ s ∈ integers v (algebraMap W Ω ∘ C.x), σ i s ∈ integers v (algebraMap W Ω ∘ C.x) := by
  have := finiteDimensional C
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  let E := IntermediateField.adjoin Qbar (Set.range C.x)
  choose σ hσ using IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := E) (L := W) (M := Ω) (E := Ω)
  refine ⟨_, inferInstance, σ, fun b => (trace_eq_sum_embeddings (K := E) Ω (x := b)).trans
    (Finset.sum_congr rfl fun i _ => (DFunLike.congr_fun (hσ i) b).symm), fun i s => ?_⟩
  refine integer_map ((σ i).restrictScalars Qbar) fun j => ?_
  convert integer_var (v := v) (algebraMap W Ω ∘ C.x) j using 1
  exact (σ i).commutes ⟨C.x j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

theorem exists_localiser (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) :
    ∃ e ∈ regular C.x, z e = 1 ∧ ∀ b ∈ regular C.x, v (z (trace C.x (e * b))) ≤ v (z b) := by
  classical
  obtain ⟨ι, _, σ, hσ, hint⟩ := exists_conjugates v (AlgebraicClosure W) C
  obtain ⟨z', hz', hzz⟩ := exists_point_above (AlgebraicClosure W) hz
  let f i := ((σ i).restrictScalars Qbar).comp (IsScalarTower.toAlgHom Qbar W (AlgebraicClosure W))
  have hf i : regular C.x ≤ (z'.comap (f i)).subalgebra := fun b hb =>
    ring_of_regular (W := AlgebraicClosure W) hz'
      (regular_map hv (f i) (fun j => hint i _ (integer_algebraMap (integer_var C.x j))) hb)
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ : regular C.x →ₐ[Qbar] Qbar, ∀ b, χ b = z b :=
    ⟨z.eval _ fun _ => ring_of_regular hz, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ι → regular C.x →ₐ[Qbar] Qbar, ∀ b, z (trace C.x b.1) = ∑ i, χ i b :=
    ⟨fun i => Point.eval _ _ (hf i), fun b => by
      rw [← hzz, hσ]
      exact (z'.value_sum _ fun i _ => hf i b.2).trans (by simp)⟩
  have key i : ∃ e, χ₀ e = 1 ∧ (χ i = χ₀ ∨ χ i e = 0) := by
    by_cases h : χ i = χ₀
    · exact ⟨1, map_one _, .inl h⟩
    obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 h
    exact ⟨(χ₀ b - χ i b)⁻¹ • (b - algebraMap _ _ (χ i b)), by simp [sub_ne_zero.2 hb.symm],
      .inr (by simp)⟩
  choose e he he' using key
  refine ⟨_, (∏ i, e i).2, by rw [← hχ₀]; simp [he], fun b hb => ?_⟩
  lift b to regular C.x using hb
  rw [← Subalgebra.coe_mul, hχ, ← hχ₀]
  refine abs_sum_le hv (v.nonneg _) fun i => ?_
  obtain h | h := he' i
  · simp [h, he]
  · rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h]
    simp

theorem frequently_large (hv : IsAbove v ℓ) {z : Point Ω} (hz : InPolydisc v (algebraMap W Ω ∘ C.x) 1 z)
    {b g : Ω} (hb : b ∈ regular (algebraMap W Ω ∘ C.x)) (hg : g ∈ integers v (algebraMap W Ω ∘ C.x))
    (hg₀ : g ≠ 0) {c : ℝ} (hc : 0 < c) (hcb : c < v (z b)) : ∀ᶠ m in atTop, ∀ γ : Ω, γ ^ m = g →
      ∃ᶠ ρ in bounded v C.x Ω, c < v (z (algebraMap W Ω (trace C.x (ρ (γ * b))))) := by
  have near {a a' : Qbar} (h : v (a - a') ≤ c) (h' : c < v a) : c < v a' := by
    by_contra! h₁
    exact h'.not_ge (by simpa using (hv.isNonarchimedean _ _).trans (max_le h h₁))
  obtain ⟨a, ha, hab⟩ := exists_smul_mem_integers hv hb
  obtain ⟨z', hz', hg', hx, hb'⟩ := exists_general_near C hv hz hg₀ {b} (by simpa)
    (lt_min hc (mul_pos (v.pos ha) hc))
  have h₁ : c < v (z' b) := near (v.map_sub _ _ ▸ (hb' b (by simp)).trans (min_le_left _ _)) hcb
  obtain ⟨π, hπc, hπ⟩ := hv.exists_btwn (div_nonneg hc.le (v.nonneg _)) ((div_lt_one (hc.trans h₁)).2 h₁)
  filter_upwards [eventually_gt_atTop 0, eventually_lt_root hg' hπ] with m hm h γ hγ
  obtain ⟨h₀, hπ'⟩ := h γ hγ
  have hγ₁ := integer_of_pow hm (hγ ▸ hg)
  refine (((lift_evaluation C hv hz' {γ * b} (by simpa using mul_mem (mem_regular_of_mem_integers hγ₁) hb)
    hπ').filter_mono inf_le_left).and_eventually (eventually_polynomial (mul_mem hγ₁ hab))).mono
    fun ρ ⟨h, hρ⟩ => near (a := z' (algebraMap W Ω (trace C.x (ρ (γ * b))))) ?_ ?_
  · have := value_sub_le hv C (z := z.comap (IsScalarTower.toAlgHom Qbar W Ω))
      (z' := z'.comap (IsScalarTower.toAlgHom Qbar W Ω)) (fun i => by simpa using hz i)
      (fun i => by simpa using hz' i) (mul_pos (v.pos ha) hc).le
      (fun i => by simpa using (hx i).trans (min_le_right _ _)) hρ
    rw [mul_smul_comm, ρ.map_smul_of_tower, map_smul, Point.value_smul, Point.value_smul, ← mul_sub,
      map_mul] at this
    simpa using le_of_mul_le_mul_left this (v.pos ha)
  · rwa [h _ (by simp), z'.value_mul (z'.mem_of_value_ne_zero h₀) (ring_of_regular hz' hb), ← mul_assoc,
      div_mul_cancel₀ _ h₀, map_mul, ← div_lt_iff₀ (hc.trans h₁)]

theorem frequently_retraction (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {g : Ω}
    (hg : g ∈ regular (algebraMap W Ω ∘ C.x)) (hg₀ : g ≠ 0) {π : Qbar} (hπ : v π < 1) :
    ∀ᶠ m in atTop, ∀ γ : Ω, γ ^ m = g →
      ∃ᶠ ρ in bounded v C.x Ω, trace C.x (ρ γ) = algebraMap Qbar W π := by
  obtain ⟨z₁, hz₁, -⟩ := exists_point_above Ω hz
  obtain ⟨z', hz', hg', -⟩ := exists_general_near C hv hz₁ hg₀ ∅ (by simp) one_pos
  obtain ⟨C', hC, -⟩ := exists_coordinates_extend C Ω
  obtain ⟨M, hM⟩ := (hC ▸ mem_regular_iff C' (b := g)).1 hg
  filter_upwards [eventually_gt_atTop M, eventually_lt_root hg' hπ] with m hm h γ hγ
  obtain ⟨h₀, hπ'⟩ := h γ hγ
  subst hγ
  have hm₀ : 0 < m := by omega
  refine (((lift_evaluation C hv hz' {γ} (by simpa using regular_of_pow hm₀ hg) hπ').and_eventually
    (mem_inf_of_right (mem_iInf_of_mem γ (mem_iInf_of_mem m (mem_iInf_of_mem M (mem_iInf_of_mem hm₀
      (mem_iInf_of_mem hM (mem_principal_self _)))))))).filter_mono inf_le_left).mono ?_
  rintro ρ ⟨h, Q, hQ, hρ⟩
  rw [Nat.div_eq_of_lt hm, Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hQ
  rw [hQ, MvPolynomial.aeval_C] at hρ
  specialize h γ (by simp)
  rw [← hρ, ← IsScalarTower.algebraMap_apply, z'.value_algebraMap, div_mul_cancel₀ _ h₀] at h
  rw [← hρ, h]

variable (v Ω) in
def stableTraces (x : Fin d → W) : Submodule (integers v x) W where
  carrier := {δ | ∀ g ∈ integers v (algebraMap W Ω ∘ x), g ≠ 0 → ∀ᶠ m : ℕ in atTop, ∀ γ : Ω, γ ^ m = g →
    ∃ᶠ ρ : Ω →ₗ[W] W in bounded v x Ω, ρ γ = δ}
  zero_mem' _ _ _ := .of_forall fun _ _ _ =>
    (tendsto_bounded_of (l := pure ()) (f := 0) (by simp)).frequently (.of_forall fun _ => rfl)
  add_mem' ha hb g hg hg₀ := by
    filter_upwards [ha g hg hg₀, hb g hg hg₀] with m ha hb γ hγ
    refine Tendsto.frequently_map (fun ρ : _ × _ => ρ.1 + ρ.2) (tendsto_bounded_of fun s hs => ?_)
      (fun ρ h => by simp [h]) (frequently_prod_and.2 ⟨ha γ hγ, hb γ hγ⟩)
    filter_upwards [(eventually_polynomial hs).prod_mk (eventually_polynomial hs)] with ρ h
    simpa using add_mem h.1 h.2
  smul_mem' b _ ha g hg hg₀ := (ha g hg hg₀).mono fun _ h γ hγ =>
    (tendsto_integer_smul b.2).frequently ((h γ hγ).mono fun _ h => congrArg (b.1 * ·) h)

theorem const_mem_stableTraces (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {π : Qbar}
    (hπ : v π < 1) : algebraMap Qbar W π ∈ stableTraces v Ω C.x := by
  classical
  intro g hg hg₀
  obtain ⟨ι, _, σ, hσ, hint⟩ := exists_conjugates v Ω C
  filter_upwards [eventually_gt_atTop 0, frequently_retraction C hv hz (g := ∏ i, σ i g)
    (mem_regular_of_mem_integers (prod_mem fun i _ => hint i g hg))
    (Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hg₀) hπ] with m hm h γ hγ
  have key (ρ : Ω →ₗ[W] W) : ∃ ρ' : Ω →ₗ[W] W, ∀ s,
      trace C.x (ρ' s) = trace C.x (ρ (∑ i, (∏ j ∈ Finset.univ.erase i, σ j γ) * σ i s)) :=
    (exists_trace_eq C (Algebra.trace _ W ∘ₗ ρ.restrictScalars _ ∘ₗ
      ∑ i, LinearMap.mulLeft _ (∏ j ∈ Finset.univ.erase i, σ j γ) ∘ₗ (σ i).toLinearMap)).imp
      fun ρ' h s => by rw [h]; simp [trace_eq]
  choose Φ hΦ using key
  refine Tendsto.frequently_map Φ (tendsto_bounded_of fun s hs => ?_)
    (fun ρ hρ => eq_of_trace_eq C fun b => ?_) (h (∏ i, σ i γ) (by simp [← hγ, Finset.prod_pow]))
  · simp only [hΦ]
    exact eventually_polynomial (sum_mem fun i _ =>
      mul_mem (prod_mem fun j _ => hint j γ (integer_of_pow hm (hγ ▸ hg))) (hint i s hs))
  · have : ∑ i, (∏ j ∈ Finset.univ.erase i, σ j γ) * σ i (algebraMap W Ω b * γ) =
        algebraMap W Ω (trace C.x b) * ∏ i, σ i γ := by
      rw [hσ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [map_mul, mul_left_comm, Finset.prod_erase_mul _ _ hi]
    rw [← apply_mul, hΦ, this, apply_mul, trace_rational_mul (e := trace C.x b) (Subtype.property _), hρ,
      mul_comm b, trace_rational_mul (IntermediateField.algebraMap_mem _ π), mul_comm]

theorem kaehler_mem_stableTraces (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {κ : W}
    (hκ : κ ∈ Submodule.span (integers v C.x) (C.jacobian '' {y | ∀ i, y i ∈ integers v C.x}))
    {π : Qbar} (hπ : v π < 1) : π • κ ∈ stableTraces v Ω C.x := by
  rw [Algebra.smul_def, mul_comm]
  refine (Submodule.span_le (p := (stableTraces v Ω C.x).comap
    (LinearMap.mulRight _ (algebraMap Qbar W π)))).2 ?_ hκ
  rintro _ ⟨y, hy, rfl⟩
  refine jacobian_induction Ω C hv (fun C' h g hg hg₀ => ?_) (fun _ _ => Submodule.sub_mem _) hy
  filter_upwards [const_mem_stableTraces C' hv (fun i => value_integer hv C hz (h.mem i)) hπ g
    (integer_trans (fun i => integer_algebraMap (h.mem' i)) hg) hg₀] with m hm γ hγ
  exact h.tendsto.frequently ((hm γ hγ).mono fun ρ h => congrArg (C.jacobian C'.x * ·) h)

theorem pow_mul_jacobian_mem {Δ : W} (hΔ : InDifferent C.x Δ) {y : Fin d → W}
    (hy : ∀ i, y i ∈ integers v C.x) : Δ ^ d * C.jacobian y ∈ regular C.x := by
  have := Matrix.det_smul (Matrix.of fun i j => C.D i (y j)) Δ
  rw [Fintype.card_fin] at this
  rw [Coordinates.jacobian, ← this, Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _)
    (prod_mem fun j _ => hΔ.mul_deriv_mem C (mem_regular_of_mem_integers (hy j)) _)

theorem SameModel.frequently_large (hv : IsAbove v ℓ) {C' : Coordinates W d} (h : SameModel v Ω C C')
    {z : Point W} (hz : InPolydisc v C.x 1 z) {z' : Point Ω}
    (hz' : InPolydisc v (algebraMap W Ω ∘ C'.x) 1 z') (hzz : ∀ b, z' (algebraMap W Ω b) = z b) {Δ : W}
    (hΔ : InDifferent C.x Δ) (hzΔ : z Δ ≠ 0) {u g : Ω} (hu : u ∈ regular (algebraMap W Ω ∘ C.x))
    (hg : g ∈ integers v (algebraMap W Ω ∘ C.x)) (hg₀ : g ≠ 0) {c : ℝ} (hc : 0 < c)
    (hcu : c < v (z' u) * v (z (C.jacobian C'.x))) : ∀ᶠ m in atTop, ∀ γ : Ω, γ ^ m = g →
      ∃ᶠ ρ in bounded v C.x Ω, c < v (z (ρ (γ * u))) := by
  have hz₁ : InPolydisc v C'.x 1 z := fun i => value_integer hv C hz (h.mem i)
  have hreg {b} (hb : b ∈ regular C.x) : b ∈ regular C'.x := regular_map hv (.id Qbar W) h.mem' hb
  have hu' : u ∈ regular (algebraMap W Ω ∘ C'.x) :=
    regular_map hv (.id Qbar Ω) (fun i => integer_algebraMap (h.mem' i)) hu
  have hΔ₀ : z (Δ ^ (d + 1)) ≠ 0 := by simpa using hzΔ
  have hval {b} (hb : Δ ^ (d + 1) * b ∈ regular C.x) : z (Δ ^ (d + 1) * b) = z (Δ ^ (d + 1)) * z b :=
    z.value_mul (z.mem_of_value_ne_zero hΔ₀) <| by
      simpa only [mul_div_cancel_left₀ _ (z.ne_zero_of_value_ne_zero hΔ₀)] using
        z.div_mem (ring_of_regular hz hb) hΔ₀
  have hJ : Δ ^ (d + 1) * C.jacobian C'.x ∈ regular C.x := by
    rw [pow_succ', mul_assoc]
    exact mul_mem (hΔ.mem_regular C) (pow_mul_jacobian_mem C hΔ h.mem)
  obtain ⟨e, he, he₁, hloc⟩ := exists_localiser C' hv hz₁
  have hb := regular_algebraMap (Ω := Ω) hv (mul_mem he (hreg hJ))
  filter_upwards [eventually_gt_atTop 0, Lifting.frequently_large C' hv hz' (mul_mem hb hu')
    (integer_trans (fun i => integer_algebraMap (h.mem' i)) hg) hg₀ (mul_pos (v.pos hΔ₀) hc) (by
      rw [z'.value_mul (ring_of_regular hz' hb) (ring_of_regular hz' hu'), hzz,
        z.value_mul (ring_of_regular hz₁ he) (ring_of_regular hz hJ), he₁, one_mul, hval hJ, map_mul,
        map_mul, mul_assoc, mul_comm _ (v (z' u))]
      exact mul_lt_mul_of_pos_left hcu (v.pos hΔ₀))] with m hm H γ hγ
  refine h.tendsto.frequently (((H γ hγ).and_eventually (h.tendsto.eventually (eventually_mem_traceDual C hv
    (mul_mem (mem_regular_of_mem_integers (integer_of_pow hm (hγ ▸ hg))) hu)))).mono fun ρ ⟨h₁, h₂⟩ => ?_)
  have h₃ : Δ ^ (d + 1) * (C.jacobian C'.x * ρ (γ * u)) ∈ regular C.x := by
    rw [pow_succ, mul_assoc]
    exact mul_mem (pow_mem (hΔ.mem_regular C) d) (hΔ.mul_mem C h₂)
  rw [hzz, mul_left_comm γ, apply_mul, mul_assoc, mul_assoc] at h₁
  have := h₁.trans_le (hloc _ (hreg h₃))
  rw [hval h₃, map_mul] at this
  exact lt_of_mul_lt_mul_left this (v.nonneg _)

end Lifting

theorem frequently_evaluation (hv : IsAbove v ℓ) {z : Point Ω}
    (hz : InPolydisc v (algebraMap W Ω ∘ C.x) 1 z) (B : Finset Ω)
    (hB : ∀ b ∈ B, b ∈ regular (algebraMap W Ω ∘ C.x)) {π : Qbar} (hπ : v π < 1) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ b ∈ B, z (algebraMap W Ω (trace C.x (ρ b))) = π * z b :=
  lift_evaluation C hv hz B hB hπ

theorem frequently_peak (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {Δ : W}
    (hΔ : InDifferent C.x Δ) (hzΔ : z Δ ≠ 0) {y : Fin d → W} (hy : ∀ i, y i ∈ integers v C.x) {G : W}
    (hG : G ∈ regular C.x) {u : Ω} {m : ℕ} (hm : 0 < m) (hu : u ^ m = algebraMap W Ω G) {c : ℝ}
    (hc : c ^ m < v (z G) * v (z (C.jacobian y)) ^ m) :
    ∃ᶠ ρ in traces v C.x Ω 0, c ≤ v (z (ρ u)) := by
  obtain ⟨z', hz', hzz⟩ := exists_point_above Ω hz
  obtain hc₀ | hc₀ := le_total c 0
  · exact (lift_evaluation C hv hz' ∅ (by simp) (π := 0) (by simp)).mono fun _ _ => hc₀.trans (v.nonneg _)
  have hu₁ := regular_of_pow hm (hu ▸ regular_algebraMap (Ω := Ω) hv hG)
  rw [← hzz G, ← hu, z'.value_pow, map_pow, ← mul_pow] at hc
  obtain ⟨a, hca, ha⟩ := hv.exists_btwn hc₀ (lt_of_pow_lt_pow_left₀ m (by positivity) hc)
  obtain ⟨C', h, ha'⟩ : ∃ C', SameModel v Ω C C' ∧ v a < v (z' u) * v (z (C.jacobian C'.x)) := by
    by_contra! H
    refine ha.not_ge (jacobian_induction Ω C hv (P := fun J => J ∈ z.ring ∧ v (z' u) * v (z J) ≤ v a)
      (fun C' h => ⟨?_, H C' h⟩) (fun J J' h h' => ⟨sub_mem h.1 h'.1, ?_⟩) hy).2
    · have h₀ : z (Δ ^ d) ≠ 0 := by simp [hzΔ]
      simpa only [mul_div_cancel_left₀ _ (z.ne_zero_of_value_ne_zero h₀)] using
        z.div_mem (ring_of_regular hz (pow_mul_jacobian_mem C hΔ h.mem)) h₀
    · rw [z.value_sub h.1 h'.1, ← map_mul, sub_eq_add_neg, mul_add]
      exact (hv.isNonarchimedean _ _).trans (by simpa using ⟨h.2, h'.2⟩)
  obtain ⟨e, he, -, hres, -⟩ := hΔ.exists_idempotent C (fun i => (hz i).1) hzΔ
  refine ((lower_degree C hv hz (ψ := fun _ : Unit => a) (fun _ => mul_mem (regular_algebraMap hv he) hu₁)
    fun g hg hg₀ => ?_).and_eventually ((eventually_mem_traceDual C hv hu₁).filter_mono inf_le_left)).mono
    fun ρ ⟨h₁, h₂⟩ => by rw [← hres _ h₂, ← apply_mul, h₁ ()]; exact hca.le
  filter_upwards [eventually_gt_atTop 0, h.frequently_large C hv hz (z' := z') (fun i =>
    ⟨ring_of_regular hz' (mem_regular_of_mem_integers (integer_algebraMap (h.mem i))),
      (congrArg v (hzz _)).trans_le (value_integer hv C hz (h.mem i)).2⟩) hzz hΔ hzΔ hu₁ hg hg₀
    (hc₀.trans_lt hca) ha'] with n hn H γ hγ
  have key (b : Qbar) : ∃ t, v t ≤ 1 ∧ (v a < v b → t * b = a) := by
    by_cases h : v a < v b
    · exact ⟨a / b, by rw [map_div₀]; exact div_le_one_of_le₀ h.le (v.nonneg _),
        fun _ => div_mul_cancel₀ _ (v.pos_iff.1 ((v.nonneg _).trans_lt h))⟩
    · exact ⟨0, by simp [h]⟩
  choose t ht ht' using key
  refine Tendsto.frequently_map (fun ρ : Ω →ₗ[W] W => t (z (ρ (γ * u))) • ρ)
    (tendsto_bounded_of fun s hs => (eventually_polynomial hs).mono fun ρ h => ?_) (fun ρ h _ => ?_)
    ((H γ hγ).and_eventually (eventually_mem_traceDual C hv
      (mul_mem (mem_regular_of_mem_integers (integer_of_pow hn (hγ ▸ hg))) hu₁))) <;>
    rw [LinearMap.smul_apply, map_smul]
  · rw [Algebra.smul_def]
    exact mul_mem (const_mem_polynomials (ht _)) h
  · rw [z.value_smul, mul_left_comm γ, apply_mul, hres _ h.2, ht' _ h.1]

theorem frequently_kaehler (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {κ : W}
    (hκ : κ ∈ Submodule.span (integers v C.x) (C.jacobian '' {y | ∀ i, y i ∈ integers v C.x}))
    {π : Qbar} (hπ : v π < 1) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ b ∈ regular C.x, z (trace C.x (b * (ρ 1 - π • κ))) = 0 := by
  have H := kaehler_mem_stableTraces (Ω := Ω) C hv hz hκ hπ
  generalize π • κ = δ at H
  have hdual := eventually_mem_traceDual C hv (u := (1 : Ω)) (one_mem _)
  have hδ : δ ∈ traceDual C.x := by
    obtain ⟨m, hm⟩ := (H 1 (one_mem _) one_ne_zero).exists
    obtain ⟨ρ, rfl, h⟩ := ((hm 1 (one_pow m)).and_eventually hdual).exists
    exact h
  obtain ⟨n, s, hs, hgen⟩ := exists_generators C
  have hring {δ} (h : δ ∈ traceDual C.x) (k) : trace C.x (s k * δ) ∈ z.ring :=
    Algebra.adjoin_le (S := z.subalgebra) (Set.range_subset_iff.2 fun i => (hz i).1)
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h (s k)) (hs k))
  refine ((lower_degree C hv hz (ψ := fun k => z (trace C.x (s k * δ)))
    (fun k => regular_algebraMap hv (hs k)) fun g hg hg₀ => (H g hg hg₀).mono fun m h γ hγ =>
      (h γ hγ).mono fun ρ h k => by rw [mul_comm, apply_mul, h]).and_eventually
    (hdual.filter_mono inf_le_left)).mono fun ρ ⟨h₁, h₂⟩ b hb => ?_
  obtain ⟨Q, rfl⟩ := hgen b hb
  have hQ := z.aeval_mem fun i => (hz i).1
  simp only [Finset.sum_mul, map_sum, mul_assoc, trace_rational_mul (aeval_rational C.x _)]
  rw [z.value_sum _ fun k _ => mul_mem (hQ _) (hring (sub_mem h₂ hδ) k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [z.value_mul (hQ _) (hring (sub_mem h₂ hδ) k), mul_sub, map_sub, z.value_sub (hring h₂ k) (hring hδ k),
    ← apply_mul, mul_one, h₁, sub_self, mul_zero]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
