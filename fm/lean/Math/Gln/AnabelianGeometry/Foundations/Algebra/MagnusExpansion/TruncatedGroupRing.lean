import Gln.AnabelianGeometry.Foundations.Algebra.MagnusExpansion.GradedMonoid
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.IteratedDifferences
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation PadicSections.G.GradedMonoid₂ PadicSections.G.AugmentationDecomposition
namespace PadicSections.G.TruncatedGroupRing
variable {O : Type} [CommRing O] {M ι : Type} [Monoid M] {len : M → ℕ} {X : ι → M} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
theorem id1 (t : MonoidAlgebra O Γ) {y : MonoidAlgebra O Γ} (hy : y ∈ AugmentationPower O (of O Γ).toHomUnits 1) :
    t * y ∈ AugmentationPower O (of O Γ).toHomUnits 1 ∧ y * t ∈ AugmentationPower O (of O Γ).toHomUnits 1 := by
  induction t using induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | single g c =>
    have h1 := gen_mem (O := O) (of O Γ).toHomUnits g
    have h2 : AugmentationPower O (of O Γ).toHomUnits 2 ≤ AugmentationPower O (of O Γ).toHomUnits 1 := IteratedDifferences.succ_le 0
    rw [← mul_one c, ← smul_single', smul_mul_assoc, mul_smul_comm]
    refine ⟨Submodule.smul_mem _ _ ?_, Submodule.smul_mem _ _ ?_⟩
    · simpa [sub_mul] using add_mem (h2 (mul_mem2 h1 hy)) hy
    · simpa [mul_sub] using add_mem (h2 (mul_mem2 hy h1)) hy
theorem mul_mem_augmentation_filtration (k : ℕ) (t : MonoidAlgebra O Γ) {y : MonoidAlgebra O Γ} (hy : y ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1)) :
    t * y ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1) ∧ y * t ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1) := by
  constructor
  · rw [AugmentationPower, pow_succ'] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
    rw [← mul_assoc, add_comm]
    exact IteratedDifferences.mulI (id1 t (by rwa [AugmentationPower, pow_one])).1 hb
  · rw [AugmentationPower, pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
    rw [mul_assoc]
    exact IteratedDifferences.mulI ha (id1 t (by rwa [AugmentationPower, pow_one])).2
theorem exists_sub_mem_augmentation_pow (x : ι → Γ) (hx : Subgroup.closure (Set.range x) = ⊤) (ψ : T →ₐ[O] MonoidAlgebra O Γ) (Y : ι → T)
    (hψ : ∀ i, ψ (Y i) = single (x i) 1 - 1) (k : ℕ) (u : MonoidAlgebra O Γ) : ∃ a, u - ψ a ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1) := by
  have hm : ∀ u v : MonoidAlgebra O Γ, (∃ a, u - ψ a ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1)) → (∃ a, v - ψ a ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1)) →
      ∃ a, u * v - ψ a ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1) := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by simpa [mul_sub, sub_mul] using add_mem (mul_mem_augmentation_filtration k u hb).1 (mul_mem_augmentation_filtration k (ψ b) ha).2⟩
  induction u using induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by convert add_mem ha hb using 1; rw [map_add]; abel⟩
  | single g c =>
    suffices h : ∃ a, single g 1 - ψ a ∈ AugmentationPower O (of O Γ).toHomUnits (k + 1) by
      obtain ⟨a, ha⟩ := h
      exact ⟨c • a, by simpa [smul_sub] using Submodule.smul_mem _ c ha⟩
    have hg : g ∈ Subgroup.closure (Set.range x) := hx ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction'' with
    | one => exact ⟨1, by simp [one_def]⟩
    | mem g hg => obtain ⟨i, rfl⟩ := hg; exact ⟨Y i + 1, by simp [hψ]⟩
    | inv_mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      refine ⟨∑ j ∈ Finset.range (k + 1), (-Y i) ^ j, ?_⟩
      have h1 := (mul_mem_augmentation_filtration k (single (x i)⁻¹ 1) (IteratedDifferences.pow_mem_augmentationPower (neg_mem (gen_mem (O := O) (of O Γ).toHomUnits (x i))) (k + 1))).1
      have h2 := congrArg (single (x i)⁻¹ (1 : O) * ·) (mul_neg_geom_sum (1 - single (x i) (1 : O)) (k + 1))
      simp only [sub_sub_cancel, ← mul_assoc, single_mul_single, inv_mul_cancel, mul_one, ← one_def, one_mul, mul_sub] at h2
      simpa [hψ, h2] using h1
    | mul a b _ _ ha hb => simpa [single_mul_single] using hm _ _ ha hb
theorem tg2 [IsDomain O] [Finite ι] (h : Gd len X) {n : ℕ} (hn : 2 ≤ n) (π : MonoidAlgebra O M →ₐ[O] T) (hs : Function.Surjective π)
    (hk : LinearMap.ker π.toLinearMap = F O len (Sk n)) (m : Γ →* Tˣ) (x : ι → Γ) (hx : ∀ i, (m (x i) : T) = 1 + π (single (X i) 1))
    (hc : Subgroup.closure (Set.range x) = ⊤) (φ : M →* MonoidAlgebra O Γ) (hφ : ∀ i, φ (X i) = single (x i) 1 - 1) : IsTruncatedGroupRing O m n := by
  let ψ := MonoidAlgebra.lift O _ M φ
  have hψ : ∀ w, ψ (single w 1) = φ w := fun w => by simp [ψ]
  have h0 : ∀ a, monoidAlgebraLiftUnits O m (ψ a) = π a := by
    have : ∀ w, monoidAlgebraLiftUnits O m (φ w) = π (single w 1) := fun w => by
      induction w using h.ind with
      | h1 => simp [← one_def]
      | h2 i v ih => rw [← mul_one (1 : O), ← single_mul_single, map_mul, map_mul, map_mul, ih, hφ]; simp [hx]
    intro a
    induction a using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single w c => rw [← mul_one c, ← smul_single', map_smul, map_smul, map_smul, hψ, this]
  have h1 : (F O len (Sk 1)).map ψ.toLinearMap ≤ AugmentationPower O (of O Γ).toHomUnits 1 := by
    rw [Submodule.map_le_iff_le_comap]
    refine F_le fun w hw => ?_
    obtain ⟨i, v, rfl, -⟩ := h.pos hw.1
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, hψ, map_mul, hφ]
    exact (id1 _ (gen_mem (O := O) (of O Γ).toHomUnits (x i))).2
  have h2 : (F O len (Sk n)).map ψ.toLinearMap ≤ AugmentationPower O (of O Γ).toHomUnits n := by
    rw [← h.pow, Submodule.map_pow]
    rw [AugmentationPower, pow_one] at h1
    exact pow_le_pow_left' h1 n
  have h3 : AugmentationPower O m 1 = (F O len (Sk 1)).map π.toLinearMap := by
    apply le_antisymm
    · have hl : ∀ t, ∀ y ∈ (F O len (Sk 1)).map π.toLinearMap, t * y ∈ (F O len (Sk 1)).map π.toLinearMap := by
        rintro t _ ⟨y, hy, rfl⟩
        obtain ⟨t, rfl⟩ := hs t
        exact ⟨t * y, F_mul (S := Set.univ) (S' := Sk 1) (U := Sk 1) h.1 (fun a _ b hb => ⟨by have := hb.1; omega, by omega⟩) (Submodule.mul_mem_mul (F_univ t) hy), by simp⟩
      rw [AugmentationPower, pow_one, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      have hg : g ∈ Subgroup.closure (Set.range x) := hc ▸ Subgroup.mem_top g
      rw [SetLike.mem_coe]
      generalize hS : (F O len (Sk 1)).map π.toLinearMap = S at *
      induction hg using Subgroup.closure_induction with
      | one => simp
      | mem g hg => obtain ⟨i, rfl⟩ := hg; subst hS; exact ⟨_, mem_F (w := X i) ⟨(h.2.1 i).ge, by omega⟩, by simp [hx]⟩
      | inv g _ hg => simpa [mul_sub] using neg_mem (hl ((m g)⁻¹ : Tˣ) _ hg)
      | mul a b _ _ ha hb => simpa [mul_sub] using add_mem (hl (m a) _ hb) ha
    · rintro _ ⟨a, ha, rfl⟩
      rw [← map_of]
      exact ⟨_, h1 ⟨a, ha, rfl⟩, h0 a⟩
  have h4 : ∀ u ∈ AugmentationPower O (of O Γ).toHomUnits n, monoidAlgebraLiftUnits O m u = 0 := fun u hu => by
    have : monoidAlgebraLiftUnits O m u ∈ AugmentationPower O m n := by rw [← map_of]; exact ⟨u, hu, rfl⟩
    rw [AugmentationPower, pow_one] at h3
    rw [AugmentationPower, h3, ← Submodule.map_pow, h.pow, ← hk] at this
    obtain ⟨a, ha, e⟩ := this
    exact e.symm.trans ha
  refine tg h hn π hs hk m x hx h3 (fun t => ?_) fun u => ⟨fun hu => ?_, fun hu => by rw [mp_eq, h4 u hu]⟩
  · obtain ⟨a, rfl⟩ := hs t
    exact ⟨ψ a, by rw [mp_eq, h0]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha⟩ := exists_sub_mem_augmentation_pow x hc ψ (fun i => single (X i) 1) (fun i => by rw [hψ, hφ]) k u
    have := h4 _ ha
    rw [map_sub, ← mp_eq, hu, zero_sub, neg_eq_zero, h0] at this
    have h5 : ψ a ∈ _ := h2 ⟨a, hk ▸ this, rfl⟩
    simpa using add_mem ha h5
end PadicSections.G.TruncatedGroupRing
