import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.ConstantCompositum

noncomputable section

namespace PadicSections
namespace G
namespace CompositumPlaceCompat

open B HR AffineCurveCorrespondences ConstantCompositumTower

variable {K : Type} [Field K] (p : ℕ)

theorem range_eq (F : IntermediateField K (HE.Cl K)) :
    (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K)).fieldRange = Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) := by
  ext x; rw [RingHom.mem_fieldRange]; constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem alg (F : IntermediateField K (HE.Cl K)) : Algebra.IsAlgebraic (CompositumWithConstants₂ p F) (HE.Cl K) := by
  constructor
  intro x
  obtain ⟨q, hq0, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  let f : K →+* CompositumWithConstants₂ p F :=
    { toFun := fun k => ⟨algebraMap K (HE.Cl K) k, Subfield.subset_closure (Or.inl (F.algebraMap_mem k))⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  refine ⟨q.map f, (Polynomial.map_ne_zero_iff f.injective).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hqx
  have e : (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K)).comp f = algebraMap K (HE.Cl K) := RingHom.ext fun _ => rfl
  rw [e]; exact hqx

end CompositumPlaceCompat
end G
end PadicSections

namespace PadicSections
namespace G
namespace CompositumPlaceCompat

open B HR AffineCurveCorrespondences ConstantCompositumTower

variable {K : Type} [Field K] (p : ℕ)

def incl (F : IntermediateField K (HE.Cl K)) : F →+* CompositumWithConstants₂ p F where
  toFun x := ⟨x, Subfield.subset_closure (Or.inl x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem comap_F (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) :
    w.comap (algebraMap F (HE.Cl K)) = (w.comap (algebraMap (CompositumWithConstants₂ p F) (HE.Cl K))).comap (incl p F) := by
  ext x; rfl

theorem compat (F : IntermediateField K (HE.Cl K)) (c : kF (K := K) p) :
    algebraMap (CompositumWithConstants₂ p F) (HE.Cl K) (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p F) c) = (c : HE.Cl K) := by
  rw [Subfield.algebraMap_ofSubfield, algebra_constants_compositum, RingHom.algebraMap_toAlgebra, Subfield.coe_subtype]
  exact (RingHom.codRestrict_apply (kF (K := K) p).subtype (CompositumWithConstants₂ p F) (fun x => constantField_le_compositum p F x.2) c).trans rfl

theorem pl (X : Cv K) (w : ValuationSubring (HE.Cl K)) (V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F))
    (hw : w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1) : V ∈ PlacesOverExcludedSet p X ↔ ¬ Gd X.F X.S w := by
  constructor
  · rintro ⟨w', hw', hS⟩ ⟨-, hn⟩
    apply hn
    rw [comap_F, hw, ← hw', ← comap_F]; exact hS
  · intro h
    have hne : w ≠ ⊤ := by
      rintro rfl
      apply V.2.2
      rw [← hw]; ext x; simp
    refine ⟨w, hw, ?_⟩
    by_contra hc
    exact h ⟨hne, hc⟩

end CompositumPlaceCompat
end G
end PadicSections
