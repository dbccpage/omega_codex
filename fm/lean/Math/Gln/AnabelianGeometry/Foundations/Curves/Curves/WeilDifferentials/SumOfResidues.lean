import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.ResidueStatements

universe u

namespace PadicSections
namespace K

open B

open Classical

private theorem valuation_uniformizer_zpow_le_of_le₂ {k F : Type u} [Field k] [Field F] [Algebra k F]
    (V : HPlace k F) {t : F} (ht : IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m := by
  have h0 := Voc_unif_ne_zero V ht
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = m + j := ⟨(n - m).toNat, by omega⟩
  rw [hj, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le j)

private theorem support_residue_smul_subset_union {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hK1a : ResidueZeroOfRegular.{u}) (hb : FunctionFieldBasicFacts k F)
    (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k) (hr : ∀ V, PadicSections.V.IsResidueMapAt V (r V))
    (η : KaehlerDifferential k F) (K : HDiv k F) (hη : ∀ E : HDiv k F, O.FormIn E η ↔ -K ≤ E)
    (D : HDiv k F) (a : HPlace k F → F) (ha : a ∈ RrA D) :
    (Function.support fun V => r V (a V • η)) ⊆ (↑D.support ∪ ↑K.support : Set (HPlace k F)) := by
  classical
  intro V hV
  by_contra hn
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hn
  apply hV
  refine hK1a k F hb V (r V) (hr V) η K hη (a V) fun t ht => ?_
  have h2 : V.1.valuation (a V) ≤ V.1.valuation t ^ (-(D V)) := ha V t ht
  simp only [hn.1, hn.2, neg_zero, zpow_zero] at h2 ⊢
  exact h2

private theorem finsum_residue_update {k F : Type u} [Field k] [Field F] [Algebra k F]
    (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k) (η : KaehlerDifferential k F)
    (V : HPlace k F) (f : F) :
    ∑ᶠ W, r W ((Function.update (0 : HPlace k F → F) V f) W • η) = r V (f • η) := by
  classical
  rw [finsum_eq_single _ V]
  · simp
  · intro W hW
    simp [Function.update_of_ne hW]

private theorem update_zero_mem_repartitions {k F : Type u} [Field k] [Field F] [Algebra k F]
    (K D : HDiv k F) (V : HPlace k F) (f : F)
    (hf : ∀ t : F, IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(K V) - 1))
    (hD : K V + 1 ≤ D V) :
    Function.update (0 : HPlace k F → F) V f ∈ RrA D := by
  classical
  intro W t ht
  by_cases hW : W = V
  · subst hW
    simp only [Function.update_self]
    exact (hf t ht).trans (valuation_uniformizer_zpow_le_of_le₂ W ht (by omega))
  · simp [Function.update_of_ne hW]

theorem residueSum_weilDifferential (hK1a : ResidueZeroOfRegular.{u}) (hK1b : ExistsResidueOne.{u}) (hR0 : RepartitionMemSomeBound.{u}) :
    ResidueSumWeilDifferential.{u} := by
  intro k F _ _ _ _ hb h1 r hr hsum η K hη
  have hfin : ∀ a : RepartitionSpace k F,
      (Function.support fun V => r V ((a : HPlace k F → F) V • η)).Finite := by
    intro a
    obtain ⟨D, hD⟩ := hR0 k F hb a a.2
    exact (D.support.finite_toSet.union K.support.finite_toSet).subset
      (support_residue_smul_subset_union hK1a hb r hr η K hη D a hD)
  let ρ : Module.Dual k (RepartitionSpace k F) :=
    { toFun := fun a => ∑ᶠ V, r V ((a : HPlace k F → F) V • η)
      map_add' := fun a b => by
        rw [← finsum_add_distrib (hfin a) (hfin b)]
        refine finsum_congr fun V => ?_
        simp [add_smul]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_finsum]
        refine finsum_congr fun V => ?_
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        simp [smul_assoc] }
  have hρ : ∀ a : RepartitionSpace k F, ρ a = ∑ᶠ V, r V ((a : HPlace k F → F) V • η) := fun _ => rfl
  have hspan : ∀ (D : HDiv k F) (b : HPlace k F → F), b ∈ RrA D → b ∈ RepartitionSpace k F :=
    fun D b hb' => Submodule.subset_span (Set.mem_iUnion.2 ⟨D, hb'⟩)
  have norms_le_uniformBound : ∀ (D : HDiv k F) (V : HPlace k F), K V + 1 ≤ D V →
      ∃ b : RepartitionSpace k F, (b : HPlace k F → F) ∈ RrA D ∧ ρ b = 1 := by
    intro D V hV
    obtain ⟨f, hf, hf1⟩ := hK1b k F hb h1 V (r V) (hr V) η K hη
    have hm := update_zero_mem_repartitions K D V f hf hV
    exact ⟨⟨_, hspan D _ hm⟩, hm, by rw [hρ]; exact (finsum_residue_update r η V f).trans hf1⟩
  refine ⟨ρ, ?_, fun D => ⟨fun hD => ?_, fun hDK => ?_⟩⟩
  · have : Infinite (HPlace k F) := hb.2.2.2.1
    obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
    obtain ⟨b, -, hb1⟩ := norms_le_uniformBound (K + Finsupp.single V 1) V (by simp)
    intro h0
    rw [h0] at hb1
    exact zero_ne_one hb1
  · by_contra hDK
    rw [Finsupp.le_def] at hDK
    simp only [not_forall, not_le] at hDK
    obtain ⟨V, hV⟩ := hDK
    obtain ⟨b, hbD, hb1⟩ := norms_le_uniformBound D V (by omega)
    have h0 : ρ b = 0 := hD b (Or.inl hbD)
    rw [h0] at hb1
    exact zero_ne_one hb1
  · intro a ha
    rcases ha with ha | ⟨f, hf⟩
    · rw [hρ]
      refine finsum_eq_zero_of_forall_eq_zero fun V => ?_
      refine hK1a k F hb V (r V) (hr V) η K hη _ fun t ht => ?_
      have h2 : V.1.valuation ((a : HPlace k F → F) V) ≤ V.1.valuation t ^ (-(D V)) := ha V t ht
      exact h2.trans (valuation_uniformizer_zpow_le_of_le₂ V ht (by have := Finsupp.le_def.1 hDK V; omega))
    · rw [hρ, hf]
      exact (hsum (f • η)).2

end K
end PadicSections
