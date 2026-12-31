import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.FixedPlacesBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem inL_push_map (β : ConstantPreservingAut₃ k F) {D : HDiv k F} {f : F} (hf : InL D f) :
    InL (HDiv.push β D) (β.σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push β V = W := ⟨_, HPlace.push_inv β W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff, map_zpow₀, RingEquiv.symm_apply_apply, map_zpow₀]
  exact hf V _ (IsUnif.of_push β V ht)

theorem divisor_push_inv_push₄ (β : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAut₃.inv β) (HDiv.push β D) = D := by
  ext V
  conv_lhs => rw [← HPlace.inv_push β V]
  rw [HDiv.push_apply, HDiv.push_apply]

theorem inv_map_algebraMap_of_fixes_constants (β : ConstantPreservingAut₃ k F) (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c)
    (c : k) : (ConstantPreservingAut₃.inv β).σ (algebraMap k F c) = algebraMap k F c := by
  change β.σ.symm (algebraMap k F c) = algebraMap k F c
  rw [RingEquiv.symm_apply_eq, hβ c]

theorem finrank_riemannRochSpace_le_push_of_fixes_constants (β : ConstantPreservingAut₃ k F) (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c)
    {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F) :
    Module.finrank k (LSp D) ≤ Module.finrank k (LSp (HDiv.push β D)) := by
  let e : F ≃ₗ[k] F := (AlgEquiv.ofRingEquiv (f := β.σ) hβ).toLinearEquiv
  have hmap : (LSp D).map (e : F →ₗ[k] F) ≤ LSp (HDiv.push β D) := by
    rw [LSp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact mem_of_InL (inL_push_map β hf)
  have := (hg.1 (HDiv.push β D)).1
  rw [← LinearEquiv.finrank_map_eq e]
  exact Submodule.finrank_mono hmap

theorem finrank_riemannRochSpace_push_of_fixes_constants (β : ConstantPreservingAut₃ k F) (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F c)
    {g : ℤ} (hg : IsGenus k F g) (D : HDiv k F) :
    Module.finrank k (LSp (HDiv.push β D)) = Module.finrank k (LSp D) := by
  refine le_antisymm ?_ (finrank_riemannRochSpace_le_push_of_fixes_constants β hβ hg D)
  have := finrank_riemannRochSpace_le_push_of_fixes_constants (ConstantPreservingAut₃.inv β) (inv_map_algebraMap_of_fixes_constants β hβ) hg (HDiv.push β D)
  rwa [divisor_push_inv_push₄] at this

theorem divisor_deg_eq_sum_of_place_deg_one₂ (hdeg : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) :
    HDiv.deg E = E.sum (fun _ a => a) := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [hdeg V]; simp

theorem divisor_deg_push_of_place_deg_one (hdeg : ∀ V : HPlace k F, V.deg = 1) (β : ConstantPreservingAut₃ k F) (E : HDiv k F) :
    HDiv.deg (HDiv.push β E) = HDiv.deg E := by
  rw [divisor_deg_eq_sum_of_place_deg_one₂ hdeg, divisor_deg_eq_sum_of_place_deg_one₂ hdeg]
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ (hdeg : ∀ V : HPlace k F, V.deg = 1) {E : HDiv k F} (hE : 0 ≤ E)
    (h0 : HDiv.deg E = 0) : E = 0 := by
  rw [divisor_deg_eq_sum_of_place_deg_one₂ hdeg, Finsupp.sum] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => by simpa using hE V)).1 h0
  ext V
  by_contra hV
  exact (Finsupp.mem_support_iff.1 (Finsupp.mem_support_iff.2 hV)) (h V (Finsupp.mem_support_iff.2 hV))

end

theorem autInvariantCanonicalClass_of_riemannRoch (hB : CurveBasicProperties.{u}) (hRR : RiemannRochAlgClosed.{u}) : AutInvariantCanonicalClass.{u} := by
  intro k F _ _ _ _ hF g hg
  obtain ⟨-, hu, hdiv, hL0, -, -, -⟩ := hB k F hF
  have hdeg : ∀ V : HPlace k F, V.deg = 1 := CPDeg1_all k F hF
  have hdp : PrincipalDivisorDegreeZero₄.{u} := principalDegreeZeroOfBaseFacts_holds hB hRR
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [hL0, hd0] at this
    omega
  obtain ⟨K, hK⟩ := hRR k F hF g.toNat (by rwa [Int.toNat_of_nonneg hg0])
  have hK' : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g := fun D => by
    have := hK D
    rwa [Int.toNat_of_nonneg hg0] at this
  have h0 := hK' 0
  have hKK := hK' K
  rw [sub_zero, hL0, hd0] at h0
  rw [sub_self, hL0] at hKK
  refine ⟨K, by omega, ?_⟩
  intro β hβ
  have hKp := hK' (HDiv.push β K)
  rw [finrank_riemannRochSpace_push_of_fixes_constants β hβ hg, divisor_deg_push_of_place_deg_one hdeg] at hKp
  have hl1 : Module.finrank k (LSp (K - HDiv.push β K)) = 1 := by omega
  have hne : LSp (K - HDiv.push β K) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hl1
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨X, hX⟩ := hdiv f hf0
  have hXle := le_of_InL hu hX (inL_of_mem_LSp₂ hf)
  have hdX : HDiv.deg X = 0 := hdp k F hF X ⟨f, hf0, hX⟩
  have hdsum : HDiv.deg (X + (K - HDiv.push β K)) = 0 := by
    have e : HDiv.deg (X + (K - HDiv.push β K)) = degHom k F (X + (K - HDiv.push β K)) := rfl
    rw [e, map_add, map_sub]
    change HDiv.deg X + (HDiv.deg K - HDiv.deg (HDiv.push β K)) = 0
    rw [divisor_deg_push_of_place_deg_one hdeg, hdX]
    ring
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ hdeg hXle hdsum
  have e : HDiv.push β K - K = X := by
    rw [← neg_sub]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  rw [e]
  exact ⟨f, hf0, hX⟩

end O
end PadicSections
