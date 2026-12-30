import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.RingHomExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.ClosedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.Irreducibility

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
noncomputable section

theorem sa_one {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra (RatFunc k) Ω]
    [Algebra.IsAlgebraic (RatFunc k) Ω] (t : Ω) : ∃ C : Finset k, ∀ A : Subring k, (C : Set k) ⊆ A →
    ∀ (L : Type) [Field L] (φ : A →+* L), ∃ (d : A[X]) (G : A[X][X]), d.map φ ≠ 0 ∧ G.Monic ∧
      Irreducible (G.map (mapRingHom φ)) ∧ G.natDegree = (minpoly (RatFunc k) t).natDegree ∧
      G.eval₂ (((algebraMap (RatFunc k) Ω).comp (algebraMap k[X] (RatFunc k))).comp (mapRingHom A.subtype))
        (algebraMap (RatFunc k) Ω (algebraMap k[X] (RatFunc k) (d.map A.subtype)) * t) = 0 := by
  classical
  let _ : Algebra k[X] Ω := ((algebraMap (RatFunc k) Ω).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  have : IsScalarTower k[X] (RatFunc k) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsAlgebraic k[X] t :=
    (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2 (Algebra.IsAlgebraic.isAlgebraic t)
  obtain ⟨d, hd, h2⟩ := h1.exists_integral_multiple
  rw [Algebra.smul_def] at h2
  have hm := minpoly.monic h2
  have h3 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) h2
  have hirr : Irreducible (minpoly k[X] (algebraMap k[X] Ω d * t)) := by
    rw [hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k), ← h3]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  obtain ⟨C1, hC1⟩ := irreducible_map_of_specialization _ hm hirr
  obtain ⟨C2, hC2⟩ := sa_coeffs (minpoly k[X] (algebraMap k[X] Ω d * t))
  obtain ⟨C3, hC3⟩ := sa_coeffs (C d)
  refine ⟨insert d.leadingCoeff⁻¹ (C1 ∪ C2 ∪ C3), fun A hA L _ φ => ?_⟩
  simp only [Finset.coe_insert, Finset.coe_union, Set.insert_subset_iff, Set.union_subset_iff] at hA
  obtain ⟨a0, ⟨a1, a2⟩, a3⟩ := hA
  obtain ⟨d0, rfl⟩ := sa_poly A d fun j => by simpa using hC3 A a3 0 j
  obtain ⟨G0, e1, e2, e3⟩ := exists_monic_bivariate_lift_subring A _ hm (hC2 A a2)
  refine ⟨d0, G0, fun h => ?_, e3, hC1 A a1 L φ G0 e1, ?_, ?_⟩
  · have h4 : d0.coeff (d0.map A.subtype).natDegree * ⟨_, a0⟩ = 1 := Subtype.ext (by
      have h5 := mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hd)
      nth_rewrite 1 [← coeff_natDegree, coeff_map] at h5
      exact h5)
    have h6 := congrArg φ h4
    rw [map_mul, ← coeff_map, h, coeff_zero, zero_mul, map_one] at h6
    exact zero_ne_one h6
  · rw [e2, ← hm.natDegree_map (algebraMap k[X] (RatFunc k)), ← h3]
    exact sa_deg (RatFunc.algebraMap_ne_zero hd) t
  · rw [← eval₂_map, e1]
    exact minpoly.aeval k[X] _

theorem sp : DegreePreservingSpecialization := by
  intro k _ _ _ Ω _ _ _ T
  classical
  choose C1 hC1 using fun t : Ω => sa_one (k := k) t
  choose! c hc using fun (t : Ω) (h : ∃ c : k, t = algebraMap (RatFunc k) Ω (RatFunc.C c)) => h
  obtain ⟨l, hl, ⟨φ⟩⟩ := exists_ringHom_closure_algClosure_primeField (T.biUnion C1 ∪ T.image c)
  set A := Subring.closure ((T.biUnion C1 ∪ T.image c : Finset k) : Set k)
  let ι : A[X] →+* Ω :=
    ((algebraMap (RatFunc k) Ω).comp (algebraMap k[X] (RatFunc k))).comp (mapRingHom A.subtype)
  let κ : (Fb l)[X] →+* AlgebraicClosure (RatFunc (Fb l)) :=
    (algebraMap (RatFunc (Fb l)) _).comp (algebraMap (Fb l)[X] (RatFunc (Fb l)))
  have hκ : Function.Injective κ := (algebraMap (RatFunc (Fb l)) _).injective.comp (IsFractionRing.injective _ _)
  let _ : Algebra A[X] Ω := ι.toAlgebra
  have hι : Function.Injective (algebraMap A[X] Ω) :=
    ((algebraMap (RatFunc k) Ω).injective.comp (IsFractionRing.injective k[X] (RatFunc k))).comp
      (map_injective _ A.subtype_injective)
  obtain ⟨S, Φ, h1, h2⟩ := sa_ext hι (κ.comp (mapRingHom φ))
  have h1' : ∀ (r : A[X]) (y : S), (y : Ω) = ι r → Φ y = κ (r.map φ) := fun r y h => by
    obtain ⟨h3, h4⟩ := h1 r
    exact (congrArg Φ (Subtype.ext h)).trans h4
  refine ⟨l, hl, S, Φ, ?_, fun t ht => ?_⟩
  · have e : ι X = algebraMap (RatFunc k) Ω RatFunc.X := by simp [ι]
    exact ⟨e ▸ (h1 X).1, (h1' X _ e.symm).trans (by simp [κ])⟩
  obtain ⟨d, G, g1, g2, g3, g4, g5⟩ := hC1 t A (fun x hx => Subring.subset_closure (by
    simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
    exact Or.inl ⟨t, ht, hx⟩)) (Fb l) φ
  have hts : t ∈ S := h2 t d (fun h => g1 (hκ (h.trans (map_zero κ).symm))) ⟨G, g2, g5⟩
  refine ⟨hts, ?_, fun h => ?_⟩
  · let ι' : A[X] →+* S := ι.codRestrict S fun r => (h1 r).1
    have e1 : G.eval₂ ι' (ι' d * ⟨t, hts⟩) = 0 := by
      apply S.subtype_injective
      rw [hom_eval₂, map_zero]
      exact g5
    have e2 := congrArg Φ e1
    have e3 : Φ.comp ι' = κ.comp (mapRingHom φ) := RingHom.ext fun r => h1' r _ rfl
    rw [hom_eval₂, map_zero, map_mul, e3, h1' d _ rfl, ← eval₂_map, ← eval₂_map] at e2
    have gm := g2.map (mapRingHom φ)
    have e4 := minpoly.eq_of_irreducible_of_monic
      ((gm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc (Fb l))).1 g3) e2 (gm.map _)
    rw [← g4, ← sa_deg (RatFunc.algebraMap_ne_zero g1)]
    refine (congrArg natDegree e4).symm.trans ?_
    rw [gm.natDegree_map, g2.natDegree_map]
  · have hA : c t ∈ A := Subring.subset_closure (by
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union]
      exact Or.inr ⟨t, ht, rfl⟩)
    refine ⟨φ ⟨_, hA⟩, (h1' (C ⟨_, hA⟩) _ ?_).trans (by simp [κ])⟩
    exact (hc t h).trans (by simp [ι])

end
end AbsoluteGrothendieck.ClassGroupPTorsion
