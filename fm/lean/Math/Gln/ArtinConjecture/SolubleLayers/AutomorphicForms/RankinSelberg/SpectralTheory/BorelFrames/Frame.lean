import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.X.A12.Tr
open Submodule
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem measurable_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (B : X → Submodule ℂ E)
    {Γ : Set (X × E)} (hΓ : IsSigmaCompact Γ) (h : ∀ x c, c ∈ B x ↔ c = 0 ∨ (x, c) ∈ Γ) (e f : E) :
    Measurable fun x => inner ℂ e ((B x).starProjection f) := by
  obtain ⟨K, hK, rfl⟩ := hΓ
  have d (e : E) : Measurable fun x => ‖(B x)ᗮ.starProjection e‖ := measurable_of_Iic fun a => by
    have key (x) : ‖(B x)ᗮ.starProjection e‖ ≤ a ↔ ∃ c ∈ B x, ‖e - c‖ ≤ a := by
      rw [starProjection_orthogonal_val]
      refine ⟨fun k => ⟨_, starProjection_apply_mem _ _, k⟩, fun ⟨c, m, k⟩ => ?_⟩
      rw [starProjection_minimal]
      exact ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨c, m⟩ k
    refine ((MeasurableSet.const (‖e‖ ≤ a)).union (.iUnion fun n => (((hK n).inter_right
      (isClosed_le (f := fun z : X × E => ‖e - z.2‖) (by fun_prop) (continuous_const (y := a)))).image continuous_fst).measurableSet)).congr ?_
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, key, h, exists_eq_or_imp, sub_zero, Set.mem_union, Set.mem_iUnion]
    exact or_congr_right ⟨fun ⟨n, z, m, e⟩ => e ▸ ⟨z.2, ⟨n, m.1⟩, m.2⟩, fun ⟨c, ⟨n, m⟩, k⟩ => ⟨n, _, ⟨m, k⟩, rfl⟩⟩
  have : Measurable fun x => inner ℂ ((B x)ᗮ.starProjection e) ((B x)ᗮ.starProjection f) := by
    simp only [inner_eq_sum_norm_sq_div_four, ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add, ← ContinuousLinearMap.map_sub]
    have s (e : E) := ((RCLike.measurable_ofReal (𝕜 := ℂ)).comp (d e)).pow_const 2
    exact (((s _).sub (s _)).add (((s _).sub (s _)).mul_const _)).div_const _
  convert this.const_sub (inner ℂ e f) using 2 with x
  rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 (starProjection_apply_mem _ f), starProjection_orthogonal_val,
    inner_sub_right, sub_sub_cancel]

theorem frames {ι : Type} [Fintype ι] {Γ : Set (X × (ι → ℂ))} (hΓ : IsSigmaCompact Γ)
    (h : ∀ z ∈ Γ, ∃ A : Submodule ℂ (ι → ℂ), ∀ c, (z.1, c) ∈ Γ ↔ c ∈ A) :
    ∃ (n : ℕ) (m : Fin n → X → ι → ℂ), (∀ i j, Measurable (m i · j) ∧ ∃ M, ∀ x, ‖m i x j‖ ≤ M) ∧
      ∀ x (A : Submodule ℂ (ι → ℂ)), (∀ c, (x, c) ∈ Γ ↔ c ∈ A) → span ℂ (Set.range (m · x)) = A := by
  classical
  have ex (x) : ∃ A : Submodule ℂ (ι → ℂ), ∀ c, c ∈ A ↔ c = 0 ∨ (x, c) ∈ Γ := by
    by_cases! e : ∃ c, (x, c) ∈ Γ
    · exact (h _ e.choose_spec).imp fun A k c => by simp +contextual [k c]
    · exact ⟨⊥, by simp [e]⟩
  choose A hA using ex
  let L := EuclideanSpace.equiv ι ℂ
  let B x := (A x).comap L.toLinearMap
  let b := stdOrthonormalBasis ℂ (EuclideanSpace ℂ ι)
  refine ⟨_, fun i x => L ((B x).starProjection (b i)), fun i j => ⟨?_, ‖b i‖, fun x =>
    (PiLp.norm_apply_le _ j).trans ((B x).norm_starProjection_apply_le _)⟩, fun x A' k => ?_⟩
  · have := measurable_proj B (hΓ.image ((Homeomorph.refl X).prodCongr L.toHomeomorph).symm.continuous)
      (fun x c => (hA x (L c)).trans (by rw [L.map_eq_zero_iff, Homeomorph.image_symm]; rfl)) (.single j 1) (b i)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at this
    exact this
  · change span ℂ (Set.range ((L.toLinearMap ∘ₗ (B x).starProjection.toLinearMap) ∘ b.toBasis)) = _
    rw [Set.range_comp, span_image, b.toBasis.span_eq, Submodule.map_top, LinearMap.range_comp, range_starProjection,
      map_comap_eq_of_surjective L.surjective]
    ext c; simp +contextual [hA, k]

theorem exists_height {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P : Subgroup G) {U : Subgroup G}
    (hU : IsCompact (U : Set G)) {χ : G → ℝ} (cont : Continuous χ) (pos : ∀ p ∈ P, 0 < χ p)
    (mul : ∀ p ∈ P, ∀ q ∈ P, χ (p * q) = χ p * χ q) :
    ∃ h : G → ℝ, ∀ g, 0 < h g ∧ (∀ u ∈ U, h (g * u) = h g) ∧ ∀ p ∈ P, h (p * g) = χ p * h g := by
  have one : χ 1 = 1 := (mul_eq_left₀ (pos 1 P.one_mem).ne').1 (by rw [← mul _ P.one_mem _ P.one_mem, mul_one])
  have le {a b g u v} (ha : a ∈ P) (hb : b ∈ P) (hu : u ∈ U) (hv : v ∈ U) (e : a * g * u = b * g * v) : χ a ≤ χ b := by
    have m := mul_mem (inv_mem hb) ha
    have cj : b⁻¹ * a = g * (v * u⁻¹) * g⁻¹ := by rw [eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq e)]; group
    have pw (n : ℕ) : χ ((b⁻¹ * a) ^ n) = χ (b⁻¹ * a) ^ n := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ, mul _ (pow_mem m n) _ m, ih, pow_succ]
    obtain ⟨C, hC⟩ := hU.bddAbove_image (f := fun u => χ (g * u * g⁻¹)) (by fun_prop)
    rw [← mul_inv_cancel_left b a, mul _ hb _ m]
    refine mul_le_of_le_one_right (pos b hb).le (not_lt.1 fun k => ?_)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C k
    rw [← pw, cj, conj_pow] at hn
    exact hn.not_ge (hC ⟨_, pow_mem (U.mul_mem hv (inv_mem hu)) n, rfl⟩)
  choose a v ha hv e using CompatibilityTheory.DoubleCoset.mk_out_eq_mul P U
  have key {p u} (g) (hp : p ∈ P) (hu : u ∈ U) : (χ (a (p * g * u)))⁻¹ = χ p * (χ (a g))⁻¹ := by
    have k : a g * g * v g = a (p * g * u) * p * g * (u * v (p * g * u)) := by
      rw [← e, (CompatibilityTheory.DoubleCoset.eq P U g _).2 ⟨p, hp, u, hu, rfl⟩, e]; group
    rw [(le (ha _) (mul_mem (ha _) hp) (hv _) (mul_mem hu (hv _)) k).antisymm
      (le (mul_mem (ha _) hp) (ha _) (mul_mem hu (hv _)) (hv _) k.symm), mul _ (ha _) _ hp, mul_inv_rev, mul_inv_cancel_left₀ (pos p hp).ne']
  exact ⟨fun g => (χ (a g))⁻¹, fun g => ⟨inv_pos.2 (pos _ (ha g)), fun u hu => by simpa [one] using key g P.one_mem hu,
    fun p hp => by simpa using key g hp U.one_mem⟩⟩

end ArtinSoluble.X.A12.Tr
