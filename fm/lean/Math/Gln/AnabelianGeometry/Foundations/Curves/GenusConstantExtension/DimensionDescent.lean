import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.RiemannRochSpaceIntegral
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.SpecialisationIntegral
import Gln.AnabelianGeometry.Foundations.Parts.Const02
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.IntegralEquation

noncomputable section

namespace PadicSections
namespace G

open TensorProduct PadicSections.B PadicSections.V

theorem finrank_riemannRochSpace_descent {k Om L F : Type} [Field k] [IsAlgClosed k] [Field Om]
    [Algebra k Om] [Field L] [Algebra k L] [Field F]
    [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    (hunifL : ∀ V : HPlace k L, ∃ t : L, IsUnif V t)
    (hunifF : ∀ V : HPlace Om F, ∃ t : F, IsUnif V t) {x : L} (hx0 : x ≠ 0)
    {DL : HDiv k L} (hDL : IsDivOf k L x DL) {DF : HDiv Om F}
    (hDF : IsDivOf Om F (algebraMap L F x) DF) (m : ℕ)
    [FiniteDimensional k (LSp ((m : ℤ) • PoleDivisorPart DL))]
    [FiniteDimensional Om (LSp ((m : ℤ) • PoleDivisorPart DF))] :
    Module.finrank Om (LSp ((m : ℤ) • PoleDivisorPart DF)) ≤
      Module.finrank k (LSp ((m : ℤ) • PoleDivisorPart DL)) := by
  classical
  have hxF : algebraMap L F x ≠ 0 := (map_ne_zero _).2 hx0
  obtain ⟨SF, hSF⟩ : ∃ S, S = LSp ((m : ℤ) • PoleDivisorPart DF) := ⟨_, rfl⟩
  obtain ⟨SL, hSL⟩ : ∃ S, S = LSp ((m : ℤ) • PoleDivisorPart DL) := ⟨_, rfl⟩
  rw [← hSF, ← hSL]
  have : FiniteDimensional Om SF := by rw [hSF]; infer_instance
  have : FiniteDimensional k SL := by rw [hSL]; infer_instance
  set S := Algebra.adjoin Om (Set.range (algebraMap L F))
  let f := Module.finBasis Om SF
  have hfi : ∀ i, (f i : F) ≠ 0 := fun i h => f.ne_zero i (Subtype.ext h)
  have hdiv : ∀ i, ∃ a ∈ S, ∃ b ∈ S, (f i : F) = a / b := fun i =>
    IntermediateField.mem_adjoin_iff_div.1 (by rw [htop]; trivial)
  choose a ha b hb hab using hdiv
  have hb0 : ∀ i, b i ≠ 0 := fun i h => hfi i (by rw [hab i, h, div_zero])
  set q := ∏ i, b i
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hb0 i)
  have hqS : q ∈ S := Subalgebra.prod_mem _ (fun i _ => hb i)
  have hp : ∀ i, (f i : F) * q ∈ S := by
    intro i
    have e1 : (f i : F) * b i = a i := by rw [hab i, div_mul_cancel₀ _ (hb0 i)]
    have e2 : q = b i * ∏ j ∈ Finset.univ.erase i, b j :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
    rw [e2, ← mul_assoc, e1]
    exact Subalgebra.mul_mem _ (ha i) (Subalgebra.prod_mem _ (fun j _ => hb j))
  have hint : ∀ i, IsIntegral (Algebra.adjoin Om ({algebraMap L F x} : Set F)) (f i : F) ∧
      IsIntegral (Algebra.adjoin Om ({algebraMap L F x⁻¹} : Set F))
        ((f i : F) * (algebraMap L F x⁻¹) ^ m) := by
    intro i
    have := (mem_riemannRochSpace_poleDivisor_iff_isIntegral hunifF hxF hDF m (f i : F)).1 (by rw [← hSF]; exact (f i).2)
    rw [map_inv₀]; exact this
  have h1 := fun i => exists_monic_relation_specialisesIntoAdjoin (k := k) x (hint i).1
  choose A1 N1 e1 he1 hr1 using h1
  have h2 := fun i => exists_monic_relation_specialisesIntoAdjoin (k := k) x⁻¹ (hint i).2
  choose A2 N2 e2 he2 hr2 using h2
  have h3 := fun i => exists_finset_mem_range_tensorMulMap (k := k) (hp i)
  choose Ap hAp using h3
  obtain ⟨Aq, hAq⟩ := exists_finset_mem_range_tensorMulMap (k := k) hqS
  set A0 : Finset Om := Aq ∪ Finset.univ.biUnion (fun i => A1 i ∪ A2 i ∪ Ap i)
  obtain ⟨R0, hR0⟩ : ∃ R : Subalgebra k Om, R = Algebra.adjoin k (A0 : Set Om) := ⟨_, rfl⟩
  have hs1 : ∀ i, Algebra.adjoin k (A1 i : Set Om) ≤ R0 := fun i => by
    rw [hR0]; apply Algebra.adjoin_mono; intro z hz; simp only [A0, Finset.coe_union,
      Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_union,
      Set.mem_iUnion]; exact Or.inr ⟨i, Or.inl (Or.inl hz)⟩
  have hs2 : ∀ i, Algebra.adjoin k (A2 i : Set Om) ≤ R0 := fun i => by
    rw [hR0]; apply Algebra.adjoin_mono; intro z hz; simp only [A0, Finset.coe_union,
      Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_union,
      Set.mem_iUnion]; exact Or.inr ⟨i, Or.inl (Or.inr hz)⟩
  have hsp : ∀ i, Algebra.adjoin k (Ap i : Set Om) ≤ R0 := fun i => by
    rw [hR0]; apply Algebra.adjoin_mono; intro z hz; simp only [A0, Finset.coe_union,
      Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_union,
      Set.mem_iUnion]; exact Or.inr ⟨i, Or.inr hz⟩
  have hsq : Algebra.adjoin k (Aq : Set Om) ≤ R0 := by
    rw [hR0]; apply Algebra.adjoin_mono; intro z hz; simp only [A0, Finset.coe_union,
      Set.mem_union]; exact Or.inl hz
  have htp : ∀ i, ∃ t : R0 ⊗[k] L, TensorMulMap (F := F) R0 t = (f i : F) * q :=
    fun i => tensorMulMap_range_mono (hsp i) (hAp i)
  choose tp htp using htp
  obtain ⟨tq, htq0'⟩ := tensorMulMap_range_mono hsq hAq
  have htq : TensorMulMap (F := F) R0 tq = q := htq0'
  have hg1 := fun i n => specialisesIntoAdjoin_mono (hs1 i) (he1 i n)
  choose c1 hc1 hc1s using hg1
  have hg2 := fun i n => specialisesIntoAdjoin_mono (hs2 i) (he2 i n)
  choose c2 hc2 hc2s using hg2
  have hinj := tensorMulMap_injective (L := L) (F := F) R0 hli
  have hind : LinearIndependent Om (fun i => TensorMulMap (F := F) R0 (tp i)) := by
    simp only [htp]
    have h0 : LinearIndependent Om (fun i => (f i : F)) :=
      f.linearIndependent.map' SF.subtype (Submodule.ker_subtype SF)
    have hker : LinearMap.ker (LinearMap.mulRight Om q) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro u v huv; exact mul_right_cancel₀ hq0 huv
    exact h0.map' _ hker
  have htq0 : tq ≠ 0 := fun h => hq0 (by rw [← htq, h, map_zero])
  obtain ⟨φ, hφind, hφq⟩ := exists_specialisation_linearIndependent R0 A0 (le_of_eq hR0) tp hind tq htq0
  set z : Fin (Module.finrank Om SF) → L := fun i =>
    TensorSpecialisation φ (tp i) / TensorSpecialisation φ tq
  have hz1 : ∀ i, IsIntegral (Algebra.adjoin k ({x} : Set L)) (z i) := by
    intro i
    refine specialisation_isIntegral_of_injective R0 hinj φ x (f i : F) (tp i) tq (by rw [htq, htp]) hφq (c1 i)
      (fun n => hc1s i n φ) ?_
    simp only [hc1]; exact hr1 i
  have hz2 : ∀ i, IsIntegral (Algebra.adjoin k ({x⁻¹} : Set L)) (z i * x⁻¹ ^ m) := by
    intro i
    have := specialisation_isIntegral_of_injective R0 hinj φ x⁻¹ ((f i : F) * (algebraMap L F x⁻¹) ^ m)
      (tp i * ((1 : R0) ⊗ₜ x⁻¹) ^ m) tq (by
        rw [map_mul, map_pow, htq, htp, tensorMulMap_tmul]
        simp only [OneMemClass.coe_one, map_one, one_mul]
        ring) hφq (c2 i) (fun n => hc2s i n φ) (by simp only [hc2]; exact hr2 i)
    rw [map_mul, map_pow, tensorSpecialisation_tmul, map_one, one_smul] at this
    simp only [z]; rw [div_mul_eq_mul_div]; exact this
  have hzmem : ∀ i, z i ∈ SL := fun i => by
    rw [hSL]; exact (mem_riemannRochSpace_poleDivisor_iff_isIntegral hunifL hx0 hDL m (z i)).2 ⟨hz1 i, hz2 i⟩
  have hzind : LinearIndependent k z := by
    have hker : LinearMap.ker (LinearMap.mulRight k (TensorSpecialisation φ tq)⁻¹) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro u v huv
      exact mul_right_cancel₀ (inv_ne_zero hφq) huv
    have := hφind.map' _ hker
    have e : z = ⇑(LinearMap.mulRight k (TensorSpecialisation φ tq)⁻¹) ∘
        (fun i => TensorSpecialisation φ (tp i)) := by
      funext i; simp [z, div_eq_mul_inv]
    rw [e]; exact this
  let v : Fin (Module.finrank Om SF) → SL := fun i => ⟨z i, hzmem i⟩
  have hv : LinearIndependent k v := LinearIndependent.of_comp SL.subtype hzind
  simpa using hv.fintype_card_le_finrank

end G
end PadicSections
