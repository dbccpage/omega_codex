import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Span

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

def toFrobeniusTwist {L : Type} (y : L) : FrobeniusTwistSynonym L := y

theorem finrank_mul_card_le_mul_finrank {K L : Type} [Field K] [Field L] [Algebra K L] (p e : ℕ) [ExpChar L p]
    [FiniteDimensional K L] (S : IntermediateField K L) [FiniteDimensional K S]
    {m : ℕ} (u : Fin m → L) (hu : ∀ j, u j ∈ S)
    (hsp : ∀ x ∈ S, ∃ w : Fin m → L, x = ∑ j, w j ^ p ^ e * u j)
    {ι : Type} [Fintype ι] (M : ι → K)
    (hM : ∀ r : ι → K, ∑ a, r a ^ p ^ e * M a = 0 → r = 0) :
    Module.finrank K S * Fintype.card ι ≤ m * Module.finrank K L := by
  classical
  let fK : K →+* FrobeniusTwistSynonym L := (iterateFrobenius L p e).comp (algebraMap K L)
  letI : Algebra K (FrobeniusTwistSynonym L) := fK.toAlgebra
  let v := Module.finBasis K L
  let b := Module.finBasis K S
  let F : ι × Fin (Module.finrank K S) → FrobeniusTwistSynonym L :=
    fun x => toFrobeniusTwist (algebraMap K L (M x.1) * (b x.2 : L))
  have hli : LinearIndependent K F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb := b.linearIndependent.map' S.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hc2 : (∑ x, (algebraMap K L (c x) ^ p ^ e *
        (algebraMap K L (M x.1) * (b x.2 : L)) : L)) = 0 := hc
    have hc' : ∑ s, (∑ a, c (a, s) ^ p ^ e * M a) • (b s : L) = 0 := by
      rw [← hc2, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_pow]
      ring
    have hz := Fintype.linearIndependent_iff.mp hb _ hc'
    rintro ⟨a, s⟩
    exact congrFun (hM (fun a => c (a, s)) (hz s)) a
  let w : Finset (FrobeniusTwistSynonym L) := Finset.univ.image
    (fun x : Fin (Module.finrank K L) × Fin m => toFrobeniusTwist (v x.1 ^ p ^ e * u x.2))
  have hspan : Set.range F ≤ Submodule.span K (w : Set (FrobeniusTwistSynonym L)) := by
    rintro _ ⟨x, rfl⟩
    have hxS : (algebraMap K L (M x.1) * (b x.2 : L)) ∈ S :=
      S.mul_mem (S.algebraMap_mem _) (b x.2).2
    obtain ⟨W, hW⟩ := hsp _ hxS
    have hexp : F x = ∑ j, ∑ i, (v.repr (W j) i) • toFrobeniusTwist (v i ^ p ^ e * u j) := by
      show (algebraMap K L (M x.1) * (b x.2 : L) : L) =
        (∑ j, ∑ i, (algebraMap K L (v.repr (W j) i) ^ p ^ e * (v i ^ p ^ e * u j)) : L)
      rw [hW]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← v.sum_repr (W j)]
      rw [sum_pow_char_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_pow]
      ring
    rw [hexp]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have h1 := linearIndependent_le_span' F hli (w : Set (FrobeniusTwistSynonym L)) hspan
  have h2 : Fintype.card (ι × Fin (Module.finrank K S)) ≤ Fintype.card (w : Set (FrobeniusTwistSynonym L)) := by
    rw [Cardinal.mk_fintype] at h1
    exact_mod_cast h1
  have h3 : Fintype.card (w : Set (FrobeniusTwistSynonym L)) ≤ Module.finrank K L * m := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    refine Finset.card_image_le.trans ?_
    simp
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  calc Module.finrank K S * Fintype.card ι = Fintype.card ι * Module.finrank K S := mul_comm _ _
    _ ≤ Module.finrank K L * m := h2.trans h3
    _ = m * Module.finrank K L := mul_comm _ _

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
