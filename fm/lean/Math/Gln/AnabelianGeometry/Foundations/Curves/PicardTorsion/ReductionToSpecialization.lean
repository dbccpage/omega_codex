import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Descent
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Count
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PicardReductionToSpecialisation

open B UltralimitFunctionField

def Spec : Prop :=
  ∀ (ka L : Type) [Field ka] [Field L] [Algebra ka L] (p : ℕ),
    IsAlgClosed ka → Countable ka → p.Prime → CharP ka p → B.IsFunField ka L →
    ∃ (U : Ultrafilter ℕ) (k Li : ℕ → Type) (_ : ∀ i, Field (k i)) (_ : ∀ i, Field (Li i))
      (_ : ∀ i, Algebra (k i) (Li i)) (g' : ℤ) (ψ : ka →+* UP U k) (j : L →+* UP U Li),
      (U : Filter ℕ) ≤ Filter.cofinite ∧ Std (k := k) (L := Li) g' ∧ (∀ i, V.IsAlgebraicOverFiniteField (k i)) ∧
      (∀ i, CharP (k i) p) ∧
      (∀ c, j (algebraMap ka L c) = algebraMap (UP U k) (UP U Li) (ψ c)) ∧
      (∀ f, j f ∈ BoundedDegreeClasses (k := k) (L := Li) U) ∧
      (∀ x ∈ BoundedDegreeClasses (k := k) (L := Li) U, x ∈ IntermediateField.adjoin (UP U k) (Set.range j)) ∧
      ∃ t : L, Transcendental (UP U k) (j t)

theorem unc (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) (k : ℕ → Type)
    [∀ i, Field (k i)] [∀ i, Infinite (k i)] : Uncountable (UP U k) := by
  by_contra h
  rw [not_uncountable_iff] at h
  obtain ⟨f, hf⟩ := exists_surjective_nat (UP U k)
  choose c hc using fun n => Ideal.Quotient.mk_surjective (f n)
  obtain ⟨z, -, hz⟩ := infiniteSetAvoidance_U8 U hU k (fun _ => Set.univ) (fun N => by
    refine Filter.Eventually.of_forall fun i => ?_
    rw [Set.encard_eq_top_iff.2 Set.infinite_univ]
    exact le_top) c
  obtain ⟨n, hn⟩ := hf (mk U z)
  apply hz n
  rw [← LimitDivisorLift.mk_eq_iff]
  exact hn.symm.trans (hc n).symm

theorem genus_uniq {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ} (h : IsGenus K F g)
    (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

end PicardReductionToSpecialisation
end G
end PadicSections

namespace PadicSections
namespace G
namespace PicardReductionToSpecialisation

open B UltralimitFunctionField

theorem reduce (hS : Spec) : UltralimitFunctionField.PicAny := by
  intro ka L _ _ _ p l g hka hcnt hp hchar hl hlp hL hg
  obtain ⟨U, k, Li, _, _, _, g', ψ, j, hU, hstd, hfb, hchk, hj1, hj2, hj3, t, ht⟩ :=
    hS ka L p hka hcnt hp hchar hL
  obtain ⟨S, pl, hSe, hA2, hA3, -, hU5, hU5h⟩ := ultralimit_function_field_picard U g' hstd
  haveI : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hstd i).1)
  haveI : ∀ i, Infinite (k i) := fun i => by haveI := (hstd i).1; infer_instance
  have hunc : Uncountable (UP U k) := unc U hU k
  letI : Algebra ka (UP U k) := ψ.toAlgebra
  have hjS : ∀ f, j f ∈ S := fun f => by
    rw [← SetLike.mem_coe, hSe]; exact hj2 f
  letI : Algebra L S := (j.codRestrict S hjS).toAlgebra
  letI : Algebra ka S := ((algebraMap (UP U k) S).comp ψ).toAlgebra
  haveI : IsScalarTower ka (UP U k) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ka L S := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (hj1 c).symm
  have htop : IntermediateField.adjoin (UP U k) (Set.range (algebraMap L S)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : UP U Li) ∈ IntermediateField.adjoin (UP U k) (Set.range j) :=
      hj3 x (by rw [← hSe]; exact x.2)
    have himg : (S.val : S →ₐ[UP U k] UP U Li) '' Set.range (algebraMap L S) = Set.range j := by
      ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, rfl⟩
      · rintro ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, rfl⟩
    rw [← himg, ← IntermediateField.adjoin_map, IntermediateField.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  have htS : Transcendental (UP U k) (algebraMap L S t) := fun h => ht (h.algHom S.val)
  have hM : IsModel ka (UP U k) L S := ⟨hka, inferInstance, hL, hA2.1, htop, t, htS⟩
  have hC1 := place_extension_of_linearDisjoint (linearIndependent_algebraMap_model hM) hM
  choose e he using fun x => (hC1.1 x).exists
  have hgS : IsGenus (UP U k) S g :=
    ((finrank_and_genus_eq_of_constant_extension (k1 := ka) (KK := UP U k) (F1 := L) (F := S) hM e he).2 g).1 hg
  have hgg : g = g' := genus_uniq hgS hA2.2
  have hg0 : 0 ≤ g := PadicSections.Y.genus_nonneg_of_isAlgClosed₃ hL hg
  have hPS : PicHyp (UP U k) S := hU5h hstd hfb hSe hA3
  obtain ⟨hPL, hcard⟩ := PicardTorsionDescent.descent hM hcnt hunc g hg hPS
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hcnt_i : ∀ i, Nat.card (Pic0Tors (k i) (Li i) l) = l ^ (2 * g.toNat) := fun i => by
    haveI := (hstd i).1
    have hgi : IsGenus (k i) (Li i) ((g.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hg0, hgg]; exact (hstd i).2.2
    have hl0 : (l : k i) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff (k i) p] at h0
      exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h0).symm
    exact (PadicSections.K.picTorsionCardOverPrimeClosure_holds (k i) (Li i) (Or.inr (hfb i)) (hstd i).2.1 g.toNat hgi l hl1 hl0).2
  refine ⟨hPL, ?_⟩
  rw [hcard l hl1]
  exact (hU5 hstd hSe hA3 l hl1).2 _ (Filter.Eventually.of_forall hcnt_i)

end PicardReductionToSpecialisation
end G
end PadicSections
