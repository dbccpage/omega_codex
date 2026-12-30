import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

private theorem valuation_uniformizer_zpow_anti {k F : Type u} [Field k] [Field F] [Algebra k F]
    (V : HPlace k F) {t : F} (ht : IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = m + j := ⟨(n - m).toNat, by omega⟩
  rw [hj, zpow_add₀ (Voc_unif_ne_zero V ht), zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le j)

private theorem repartitionSpace_mono_of_le {k F : Type u} [Field k] [Field F] [Algebra k F]
    {D D' : HDiv k F} (h : D' ≤ D) : RrA D' ≤ RrA D := by
  intro a ha V t ht
  exact (ha V t ht).trans (valuation_uniformizer_zpow_anti V ht (by have := Finsupp.le_def.1 h V; omega))

private theorem mem_weilDifferential_of_le {k F : Type u} [Field k] [Field F] [Algebra k F]
    {D D' : HDiv k F} (h : D' ≤ D) {ω : Module.Dual k (RepartitionSpace k F)} (hω : ω ∈ WeilDifferentialsOfDivisor D) :
    ω ∈ WeilDifferentialsOfDivisor D' := by
  intro a ha
  rcases ha with ha | ha
  · exact hω a (Or.inl (repartitionSpace_mono_of_le h ha))
  · exact hω a (Or.inr ha)

private theorem repartitionDualSmul_zero_eq_zero {k F : Type u} [Field k] [Field F] [Algebra k F]
    (ω : Module.Dual k (RepartitionSpace k F)) : RepartitionDualSmul 0 ω = 0 :=
  LinearMap.ext fun a => by simp [repartitionDualSmul_apply]

theorem weilDifferential_serre_duality (h4 : WeilDifferentialSmulMem.{u}) (h4a : FunctionalActionModule.{u}) (h6 : WeilDifferentialsProportional.{u}) :
    WeilDifferentialSerreDuality.{u} := by
  unfold WeilDifferentialSmulMem at h4
  unfold FunctionalActionModule at h4a
  unfold WeilDifferentialsProportional at h6
  unfold WeilDifferentialSerreDuality
  intro k F _ _ _ hB g hg ω K hω hK D _
  have hωK : ω ∈ WeilDifferentialsOfDivisor K := (hK K).2 le_rfl
  have hmap : ∀ f ∈ LSp (K - D), RepartitionDualSmul f ω ∈ WeilDifferentialsOfDivisor D := fun f hf => by
    have := h4 k F K (K - D) f ω hf hωK
    rwa [sub_sub_cancel] at this
  let φ : LSp (K - D) →ₗ[k] WeilDifferentialsOfDivisor D :=
    { toFun := fun f => ⟨RepartitionDualSmul f.1 ω, hmap f.1 f.2⟩
      map_add' := fun f f' => Subtype.ext (h4a k F f.1 f'.1 0 ω ω).2.2.1
      map_smul' := fun c f => by
        apply Subtype.ext
        change RepartitionDualSmul (c • (f : F)) ω = c • RepartitionDualSmul (f : F) ω
        rw [Algebra.smul_def, (h4a k F _ f.1 c ω ω).2.1,
          (h4a k F (algebraMap k F c) 1 c (RepartitionDualSmul f.1 ω) ω).2.2.2.2.1] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hne
    have hf0 : (f : F) ≠ 0 := fun h => hne (Subtype.ext h)
    exact hω ((h4a k F f.1 1 1 ω ω).2.2.2.2.2.2 hf0 (congrArg Subtype.val hf))
  have hsurj : Function.Surjective φ := by
    rintro ⟨ω', hω'⟩
    have hωm : ω ∈ WeilDifferentialsOfDivisor (D ⊓ K) := (hK _).2 inf_le_right
    have hω'm : ω' ∈ WeilDifferentialsOfDivisor (D ⊓ K) := mem_weilDifferential_of_le inf_le_left hω'
    obtain ⟨f, rfl⟩ := h6 k F hB g hg (D ⊓ K) ω ω' hωm hω'm hω
    by_cases hf : f = 0
    · subst hf
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext (repartitionDualSmul_zero_eq_zero ω).symm
    · obtain ⟨E, hE⟩ := hB.2.1 f hf
      have hinv : f⁻¹ ∈ LSp E := Submodule.subset_span (show InL E f⁻¹ from fun V t ht =>
        le_of_eq (by rw [map_inv₀, hE V t ht, zpow_neg]))
      have h1 := h4 k F D E f⁻¹ _ hinv hω'
      rw [← (h4a k F f⁻¹ f 1 ω ω).2.1, inv_mul_cancel₀ hf, (h4a k F 1 1 1 ω ω).1] at h1
      have hle : D - E ≤ K := (hK _).1 h1
      refine ⟨⟨f, Submodule.subset_span (show InL (K - D) f from fun V t ht => ?_)⟩, rfl⟩
      rw [hE V t ht]
      apply valuation_uniformizer_zpow_anti V ht
      have := Finsupp.le_def.1 hle V
      simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
      omega
  exact ((LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq).symm

end K
end PadicSections
