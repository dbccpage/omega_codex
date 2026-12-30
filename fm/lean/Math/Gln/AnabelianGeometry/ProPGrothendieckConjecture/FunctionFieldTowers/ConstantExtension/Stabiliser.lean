import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.LinearCombinations

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField

section
variable {k k' K U Q : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Field U] [Algebra k' U] [Group Q]

theorem mem_adjoin_image_fixedField_of_fixed {ι : k →+* k'} {J : K →+* U} (H : Cx ι J) (af : Q →* RingAut K) (bf : Q →* RingAut U)
    (h1 : ∀ d c, bf d (algebraMap k' U c) = algebraMap k' U c) (h2 : ∀ d z, J (af d z) = bf d (J z)) (V : Subgroup Q)
    (u : U) (hu : u ∈ Algebra.adjoin k' (Set.range J)) (hV : ∀ d ∈ V, bf d u = u) : u ∈ adjoin k' (J '' fx k af V) := by
  obtain ⟨B, β, hi, hr⟩ := exists_constantCombination_coords_mem_of_mem_adjoin H
  obtain ⟨f, -, rfl⟩ := hr ⊤ u (by simpa using hu)
  rw [constantCombination_sum]
  refine sum_mem fun b _ => mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨f b, subset_adjoin _ _ ?_, rfl⟩)
  intro d hd
  have := hi ((constantCombination_map J β (af d).toRingHom (bf d).toRingHom (h1 d) (h2 d) f).trans (hV d hd))
  exact DFunLike.congr_fun this b

theorem map_mem_adjoin_range_of_equivariant {J : K →+* U} (af : Q →* RingAut K) (bf : Q →* RingAut U)
    (h1 : ∀ d c, bf d (algebraMap k' U c) = algebraMap k' U c) (h2 : ∀ d z, J (af d z) = bf d (J z)) (d : Q)
    (u : U) (hu : u ∈ Algebra.adjoin k' (Set.range J)) : bf d u ∈ Algebra.adjoin k' (Set.range J) := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨_, h2 d z⟩
  | algebraMap c => rw [h1]; exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

def ringAutStabilizer (bf : Q →* RingAut U) (y : U) : Subgroup Q where
  carrier := {d | bf d y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show bf (a * b) y = y
    rw [map_mul]
    exact (congrArg (bf a) hb).trans ha
  inv_mem' := fun {a} ha => by
    show bf a⁻¹ y = y
    rw [map_inv]
    exact (RingEquiv.symm_apply_eq (bf a)).2 (Eq.symm ha)
end

variable (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

theorem constantExtension_fixedField_of_finite_orbits (h : FiniteOrbitsTranscendenceOne k Q) (h' : FiniteOrbitsTranscendenceOne k' Q) : ConstantExtensionFixedField k k' Q := by
  classical
  intro ι K U _ _ _ _ J H af bf hl h1 h2
  have hL : ProfiniteSurfaceGroupLocal.Lin k' bf := by
    refine ⟨h1, fun y => ?_⟩
    have hy : y ∈ adjoin k' (Set.range J) := H.gen ▸ mem_top
    have two : ∀ x y z : U, IsOpen {d | bf d x = x} → IsOpen {d | bf d y = y} →
        (∀ d, bf d x = x → bf d y = y → bf d z = z) → IsOpen {d | bf d z = z} := fun x y z hx hy hz =>
      Subgroup.isOpen_mono (H₁ := ringAutStabilizer bf x ⊓ ringAutStabilizer bf y) (H₂ := ringAutStabilizer bf z) (fun d hd => hz d hd.1 hd.2) (hx.inter hy)
    induction hy using adjoin_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      simpa only [← h2, J.injective.eq_iff] using hl.2 z
    | algebraMap c => simp [h1]
    | add x y _ _ hx hy => exact two x y _ hx hy fun d a b => by rw [map_add, a, b]
    | inv x _ hx => exact two x x _ hx hx fun d a _ => by rw [map_inv₀, a]
    | mul x y _ _ hx hy => exact two x y _ hx hy fun d a b => by rw [map_mul, a, b]
  refine ⟨hL, fun V => le_antisymm (adjoin_le_iff.2 fun y hy => ?_) (adjoin.mono _ _ _ ?_)⟩
  · obtain ⟨u, hu, v, hv, e⟩ := mem_adjoin_iff_div.1 (show y ∈ adjoin k' (Set.range J) from H.gen ▸ mem_top)
    by_cases h0 : v = 0
    · rw [h0, div_zero] at e
      exact e ▸ zero_mem (adjoin k' (J '' fx k af V))
    have hf := (h' U bf hL).1 v
    have hvO : v ∈ hf.toFinset := hf.mem_toFinset.2 ⟨1, by simp⟩
    have hA : ∀ x ∈ hf.toFinset, x ∈ Algebra.adjoin k' (Set.range J) := fun x hx => by
      obtain ⟨d, rfl⟩ := hf.mem_toFinset.1 hx
      exact map_mem_adjoin_range_of_equivariant af bf h1 h2 d v hv
    have hw0 : ∏ x ∈ hf.toFinset, x ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => by
      obtain ⟨d, rfl⟩ := hf.mem_toFinset.1 hx
      simpa using h0
    have hw : ∀ d, bf d (∏ x ∈ hf.toFinset, x) = ∏ x ∈ hf.toFinset, x := fun d => by
      rw [map_prod]
      refine Finset.prod_equiv (bf d).toEquiv (fun x => ?_) fun x _ => rfl
      simp only [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨d * c, by simp only [map_mul]; rfl⟩
      · rintro ⟨c, hc⟩
        refine ⟨d⁻¹ * c, (bf d).injective (Eq.trans ?_ hc)⟩
        show (bf d * bf (d⁻¹ * c)) v = _
        rw [← map_mul, mul_inv_cancel_left]
    have hyw : y * ∏ x ∈ hf.toFinset, x ∈ Algebra.adjoin k' (Set.range J) := by
      rw [← Finset.mul_prod_erase _ _ hvO, e, ← mul_assoc, div_mul_cancel₀ _ h0]
      exact mul_mem hu (prod_mem fun x hx => hA x (Finset.mem_of_mem_erase hx))
    have := div_mem (mem_adjoin_image_fixedField_of_fixed H af bf h1 h2 V _ hyw fun d hd => by rw [map_mul, hw, hy d hd])
      (mem_adjoin_image_fixedField_of_fixed H af bf h1 h2 V _ (prod_mem hA) fun d _ => hw d)
    rwa [mul_div_cancel_right₀ _ hw0] at this
  · rintro _ ⟨z, hz, rfl⟩ d hd
    rw [← h2, ((h K af hl).2.1 V z).1 hz d hd]
end ProPGrothendieck
