import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem in_not_mem {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) (r : RatFunc k) : algebraMap (RatFunc k) F r ≠ y := by
  intro h; apply hQ r
  apply (algebraMap (RatFunc k) F).injective
  rw [map_pow, h, hy]

theorem in_minpoly {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) :
    minpoly (RatFunc k) y = Polynomial.X ^ 2 - Polynomial.C Q := by
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have hm : (Polynomial.X ^ 2 - Polynomial.C Q : Polynomial (RatFunc k)).Monic :=
    Polynomial.monic_X_pow_sub_C Q (by norm_num)
  have hroot : Polynomial.aeval y (Polynomial.X ^ 2 - Polynomial.C Q) = 0 := by simp [hy]
  have hdvd := minpoly.dvd (RatFunc k) y hroot
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm hdvd ?_).symm
  rw [Polynomial.natDegree_X_pow_sub_C]
  have h1 := minpoly.natDegree_pos hint
  have h2 : (minpoly (RatFunc k) y).natDegree ≠ 1 := by
    intro h
    obtain ⟨r, hr⟩ := (minpoly.natDegree_eq_one_iff).1 h
    exact in_not_mem hy hQ r hr
  omega

theorem in_finrank {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) (htop : (RatFunc k)⟮y⟯ = ⊤) :
    Module.finrank (RatFunc k) F = 2 := by
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint,
    in_minpoly hy hQ, Polynomial.natDegree_X_pow_sub_C]

theorem in_phi {y : F} {Q : RatFunc k} (hy : y ^ 2 = algebraMap (RatFunc k) F Q)
    (hQ : ∀ r : RatFunc k, r ^ 2 ≠ Q) (htop : (RatFunc k)⟮y⟯ = ⊤) :
    ∃ φ : F →ₐ[RatFunc k] F, Function.Bijective φ ∧ φ y = -y := by
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  let pb := IntermediateField.adjoin.powerBasis hint
  have hroot : Polynomial.aeval (-y) (minpoly (RatFunc k) pb.gen) = 0 := by
    rw [show pb.gen = IntermediateField.AdjoinSimple.gen (RatFunc k) y from rfl,
      IntermediateField.minpoly_gen, in_minpoly hy hQ]
    simp [hy]
  let ψ : (RatFunc k)⟮y⟯ →ₐ[RatFunc k] F := pb.lift (-y) hroot
  let φ : F →ₐ[RatFunc k] F := ψ.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := RatFunc k) (E := F)).symm.toAlgHom)
  refine ⟨φ, AlgHom.bijective φ, ?_⟩
  have h1 : (IntermediateField.equivOfEq htop).symm
      ((IntermediateField.topEquiv (F := RatFunc k) (E := F)).symm y) = pb.gen := Subtype.ext rfl
  change ψ ((IntermediateField.equivOfEq htop).symm
    ((IntermediateField.topEquiv (F := RatFunc k) (E := F)).symm y)) = -y
  rw [h1]; exact pb.lift_gen _ _

theorem in_conj {φ : F →ₐ[RatFunc k] F} (hφ : Function.Bijective φ) (V : Place k F) :
    ∃ W : Place k F, ∀ z, z ∈ W.1 ↔ φ z ∈ V.1 := by
  refine ⟨⟨V.1.comap φ.toRingHom, fun c => ?_, fun h => ?_⟩, fun z => ValuationSubring.mem_comap⟩
  · rw [ValuationSubring.mem_comap]
    have : φ.toRingHom (algebraMap k F c) = algebraMap k F c := by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) F c]; exact φ.commutes _
    rw [this]; exact V.2.1 c
  · apply V.2.2
    rw [eq_top_iff]; intro z _
    obtain ⟨w, rfl⟩ := hφ.2 z
    have : w ∈ V.1.comap φ.toRingHom := by rw [h]; exact ValuationSubring.mem_top w
    exact ValuationSubring.mem_comap.1 this

theorem in_conj_over {φ : F →ₐ[RatFunc k] F} {V W : Place k F} (hW : ∀ z, z ∈ W.1 ↔ φ z ∈ V.1) :
    W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) := by
  ext r; simp only [ValuationSubring.mem_comap, hW, φ.commutes]

theorem in_one_le_iff (V : Place k F) {z : F} (hz : z ≠ 0) : 1 ≤ ord V z ↔ z ∈ V.1 ∧ z⁻¹ ∉ V.1 := by
  rw [mem_iff_ord, mem_iff_ord, ord_inv]; omega

theorem in_fund_le {V' : Place k F} {V : Place k (RatFunc k)}
    (h : V'.1.comap (algebraMap (RatFunc k) F) = V.1) {t : RatFunc k} (ht : IsUnif V t) :
    1 ≤ ord V' (algebraMap (RatFunc k) F t) ∧
      ord V' (algebraMap (RatFunc k) F t) ≤ Module.finrank (RatFunc k) F := by
  obtain ⟨hfin, h1, hsum⟩ := (fund (k := k) (F := RatFunc k) F).2 V t ht
  refine ⟨h1 V' h, ?_⟩
  rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.single_le_sum (f := fun V'' => ord V'' (algebraMap (RatFunc k) F t))
    (fun V'' hV'' => by have := h1 V'' ((Set.Finite.mem_toFinset hfin).1 hV''); omega)
    ((Set.Finite.mem_toFinset hfin).2 h)

theorem in_fund_two {V' W : Place k F} {V : Place k (RatFunc k)}
    (h : V'.1.comap (algebraMap (RatFunc k) F) = V.1) (hW : W.1.comap (algebraMap (RatFunc k) F) = V.1)
    (hne : V' ≠ W) {t : RatFunc k} (ht : IsUnif V t) :
    ord V' (algebraMap (RatFunc k) F t) + ord W (algebraMap (RatFunc k) F t) ≤
      Module.finrank (RatFunc k) F := by
  classical
  obtain ⟨hfin, h1, hsum⟩ := (fund (k := k) (F := RatFunc k) F).2 V t ht
  rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine le_trans (le_of_eq (Finset.sum_pair (f := fun V'' : Place k F => ord V'' (algebraMap (RatFunc k) F t)) hne).symm) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Set.Finite.mem_toFinset hfin).2 h
    · exact (Set.Finite.mem_toFinset hfin).2 hW
  · intro x hx _
    have := h1 x ((Set.Finite.mem_toFinset hfin).1 hx); omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
