import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Unitarity
import Mathlib.FieldTheory.KummerExtension
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k K : Fld} [NumberField k] [NumberField K]
theorem eulerFactor_fibre_eq_prod_pairs (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ K) (A : Isob K) (v : AutomorphicTensorProduct.Pl k)
    (hv : ∀ w ∈ ov h v, ∀ π ∈ A, ((uu π).loc w).Sph) (s : ℂ) :
    ((∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A w) ((satI A w).map (starRingEnd ℂ))))).eval
      ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ = ∏ w ∈ ov h v, ∏ p : A.toEnumFinset × A.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) w) (sa hG (NormalisedDualForm p.2.1.1) w) ((SymplecticTransfer.qv w : ℂ) ^ (-(s + yy p.1.1.1 + yy p.2.1.1))))⁻¹ := by
  rw [Polynomial.eval_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hu : und h w = v := mem_placesOver₇.1 hw
  rw [Polynomial.expand_eval, Finset.prod_inv_distrib, Fintype.prod_prod_type, ← eval_eulerFactor_isobaric_conj hG hE A w (hv w hw) s,
    residueCard_eq_pow_inertiaDeg₂ h w, hu, cpow_pow _ (by linarith [one_lt_residueCard₁₁ v]) _ _]
theorem mem_enum (A : Isob K) (π : CF K) (hπ : π ∈ A) : ((π, 0) : CF K × ℕ) ∈ A.toEnumFinset := by
  rw [Multiset.mem_toEnumFinset]; exact Multiset.count_pos.2 hπ
theorem regroup (h : k ≤ K) (S : Finset (AutomorphicTensorProduct.Pl k)) (F : AutomorphicTensorProduct.Pl K → ℂ) (a : ℂ)
    (hF : HasProd (fun w : {w // w ∉ S.biUnion (ov h)} => F w.1) a) :
    HasProd (fun v : {v // v ∉ S} => ∏ w ∈ ov h v, F w) a := by
  have hmem : ∀ w, w ∉ S.biUnion (ov h) ↔ und h w ∉ S := fun w => by
    simp only [Finset.mem_biUnion, mem_placesOver₇, not_exists, not_and]
    exact ⟨fun h' e => h' _ e rfl, fun h' v hv e => h' (e ▸ hv)⟩
  exact hasProd_fib (und h) (ov h) (fun w v => mem_placesOver₇) (· ∉ S) F a
    ((Equiv.subtypeEquivRight hmem).symm.hasProd_iff.2 hF)
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
set_option maxHeartbeats 1000000 in
theorem isobaricUnitarityOverExtension_of_bounds (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) : IsobaricUnitarityOverExtension := by
  intro k K _ _ h A J _ q hEq hC
  by_contra hne
  have gS : ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  obtain ⟨w0, hw0, hw0'⟩ := (gS.and hC).exists
  have hsum := sum_y hG hE A w0 hw0 hw0'
  have hneg : ∃ i : A.toEnumFinset, yy i.1.1 < 0 := by
    by_contra hc
    push Not at hc
    apply hne
    intro π hπ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _))).1 hsum
      ⟨(π, 0), mem_enum A π hπ⟩ (Finset.mem_univ _)
    have hy : yy π = 0 := by
      rcases mul_eq_zero.1 hz with e | e
      · exact e
      · exact absurd (by exact_mod_cast e) π.2.ne'
    rw [f_eq π, hy, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary π
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : A.toEnumFinset => yy i.1.1) ⟨i0, Finset.mem_univ _⟩
  have hm : yy is.1.1 < 0 := lt_of_le_of_lt (hmin i0 (Finset.mem_univ _)) hi0
  have hy : ∀ i : A.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  set s0 : ℝ := 1 - 2 * yy is.1.1 with hs0
  have hB' : {w | ¬ ∀ π ∈ A, ((uu π).loc w).Sph}.Finite := Filter.eventually_cofinite.1 gS
  let Bk : Set (AutomorphicTensorProduct.Pl k) := ({v | ¬ (∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w)
      (eulerPolynomial₂ (tens (satI A w) ((satI A w).map (starRingEnd ℂ)))) = ∏ j, (q j).eul v)} ∪
    und h '' {w | ¬ ∀ π ∈ A, ((uu π).loc w).Sph}) ∪
    ⋃ j, und (q j).le '' {w | ¬(((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph)}
  have hBk : Bk.Finite := ((Filter.eventually_cofinite.1 hEq).union (hB'.image _)).union
    (Set.finite_iUnion fun j => (bad_fin hG (q j)).image _)
  let S := hBk.toFinset
  let S'' : Finset (AutomorphicTensorProduct.Pl K) := S.biUnion (ov h)
  have hmem : ∀ w, w ∉ S'' ↔ und h w ∉ S := fun w => by
    simp only [S'', Finset.mem_biUnion, mem_placesOver₇, not_exists, not_and]
    exact ⟨fun h' e => h' _ e rfl, fun h' v hv e => h' (e ▸ hv)⟩
  have hgood : ∀ w, und h w ∉ S → ∀ π ∈ A, ((uu π).loc w).Sph := fun w hw => by
    by_contra hc; exact hw (hBk.mem_toFinset.2 (Or.inl (Or.inr ⟨w, hc, rfl⟩)))
  have hSq : ∀ j w, und (q j).le w ∉ S → ((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph := fun j w hw => by
    by_contra hc; exact hw (hBk.mem_toFinset.2 (Or.inr (Set.mem_iUnion.2 ⟨j, w, hc, rfl⟩)))
  have hSe : ∀ v ∉ S, ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w)
      (eulerPolynomial₂ (tens (satI A w) ((satI A w).map (starRingEnd ℂ)))) = ∏ j, (q j).eul v := fun v hv => by
    by_contra hc; exact hv (hBk.mem_toFinset.2 (Or.inl (Or.inl hc)))
  have mI : ∀ i : A.toEnumFinset, i.1.1 ∈ A := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : A.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S'' (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w (hgood w ((hmem w).1 hw) _ (mI i))).1
  have sD : ∀ j : A.toEnumFinset, RankinSelbergTheory.Sat (uu j.1.1).dual S'' (sa hG (NormalisedDualForm j.1.1)) := fun j w hw =>
    (sa_spec hG (NormalisedDualForm j.1.1) w (sat_dual hG hE _ j.1.1.2 (unitaryNormalisation_unitary _) w (hgood w ((hmem w).1 hw) _ (mI j))).1).1
  choose hh c1 n1 H1 using fun p : A.toEnumFinset × A.toEnumFinset =>
    partOrd hP (uu p.1.1.1) (uu p.2.1.1).dual S'' _ _ p.1.1.1.2 p.2.1.1.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p.1) (sD p.2)
      ((s0 + yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; linarith [hy p.1, hy p.2])
  choose hq c2 n2 H2 using fun j => partial_euler_product_pole_order hP hG (q j) S (hSq j) ((s0 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; linarith)
  have key := ord_eq s0 (fun s => ∏ p, hh p (s + yy p.1.1.1 + yy p.2.1.1)) (fun s => ∏ j, hq j s)
    (tendsto_finsetProd _ fun p _ => (c1 p).comp_of_eq (by fun_prop) (by push_cast; ring))
    (tendsto_finsetProd _ fun j _ => c2 j)
    (Finset.prod_ne_zero_iff.2 fun p _ => by
      have := n1 p; push_cast at this; exact this)
    (Finset.prod_ne_zero_iff.2 fun j _ => n2 j)
    (∑ p : A.toEnumFinset × A.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 + yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ))
    (∑ j, od (q j).a.f (q j).b.f ((s0 : ℝ) : ℂ)) fun s hs => ?_
  · have hj0 : ∑ j, od (q j).a.f (q j).b.f ((s0 : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun j _ => poleOrder_eq_zero_of_re_ne_one _ _ _ (by simp only [Complex.ofReal_re]; linarith)
    rw [hj0, Finset.sum_eq_zero_iff] at key
    have := key (is, is) (Finset.mem_univ _)
    have e : ((s0 + yy is.1.1 + yy is.1.1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by congr 1; rw [hs0]; ring
    simp only at this
    rw [e, od_uu_dual_one_eq_one] at this
    exact one_ne_zero this
  · have hs' : ∀ p : A.toEnumFinset × A.toEnumFinset, 1 < ((s : ℂ) + yy p.1.1.1 + yy p.2.1.1).re := fun p => by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith [hy p.1, hy p.2]
    have L := hasProd_prod (s := Finset.univ) fun p _ => H1 p _ (hs' p)
    have L2 := regroup h S (fun w => ∏ p : A.toEnumFinset × A.toEnumFinset,
      (RankinSelbergTheory.eul (sa hG (U p.1.1.1) w) (sa hG (NormalisedDualForm p.2.1.1) w) ((SymplecticTransfer.qv w : ℂ) ^ (-((s : ℂ) + yy p.1.1.1 + yy p.2.1.1))))⁻¹) _ L
    have R := hasProd_prod (s := Finset.univ) fun j _ => H2 j s (by simpa using (show 1 < s by linarith))
    have E : (fun v : {v // v ∉ S} => ∏ w ∈ ov h v, ∏ p : A.toEnumFinset × A.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) w) (sa hG (NormalisedDualForm p.2.1.1) w) ((SymplecticTransfer.qv w : ℂ) ^ (-((s : ℂ) + yy p.1.1.1 + yy p.2.1.1))))⁻¹) =
        fun v : {v // v ∉ S} => ∏ j, (((q j).eul v).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [← eulerFactor_fibre_eq_prod_pairs hG hE h A v.1 (fun w hw => hgood w (by rw [mem_placesOver₇.1 hw]; exact v.2)) _, hSe v.1 v.2,
        Polynomial.eval_prod, Finset.prod_inv_distrib]
    rw [E] at L2
    have U := L2.unique R
    have ed : ∀ p : A.toEnumFinset × A.toEnumFinset,
        (s : ℂ) + yy p.1.1.1 + yy p.2.1.1 - ((s0 + yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ) = (s : ℂ) - (s0 : ℂ) := fun p => by
      push_cast; ring
    simp only [ed] at U
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at U
    exact U
theorem isobaricUnitarityCriterion_of_bounds (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) : IsobaricUnitarityCriterion := by
  intro k _ A J _ q hEq hC
  refine isobaricUnitarityOverExtension_of_bounds hP hG hE k k (le_refl k) A J q (hEq.mono fun v hv => ?_) hC
  rw [placesOver_refl_eq_singleton, Finset.prod_singleton, fd_rfl, Polynomial.expand_one]; exact hv
end BaseChangeAndInduction.UnitarityOfLifts
namespace BaseChangeAndInduction
theorem isobaricUnitarityOverExtension_of_exponentBounds (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) : IsobaricUnitarityOverExtension := UnitarityOfLifts.isobaricUnitarityOverExtension_of_bounds hP hG hE
theorem isobaricUnitarityCriterion_of_exponentBounds (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) : IsobaricUnitarityCriterion := UnitarityOfLifts.isobaricUnitarityCriterion_of_bounds hP hG hE
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem prim_prod {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (y : ℂ) :
    ∏ i ∈ Finset.range d, (1 - ζ ^ i * y) = 1 - y ^ d := by
  have := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hd (rfl : y ^ d = y ^ d))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
    Polynomial.eval_prod] at this
  exact this.symm
theorem inert_id {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (S T : Multiset ℂ) :
    Polynomial.expand ℂ d (eulerPolynomial₂ (tens (S.map (· ^ d)) (T.map (· ^ d)))) =
      ∏ j ∈ Finset.range d, eulerPolynomial₂ (tens S (T.map (· * ζ ^ j))) := by
  apply Polynomial.funext; intro x
  rw [Polynomial.expand_eval, Polynomial.eval_prod]
  simp only [eulerPoly_tensor, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  conv_rhs => rw [Finset.prod_eq_multiset_prod, Multiset.prod_map_prod_map]
  congr 1; refine Multiset.map_congr rfl fun a _ => ?_
  conv_rhs => rw [Multiset.prod_map_prod_map]
  congr 1; refine Multiset.map_congr rfl fun b _ => ?_
  rw [← Finset.prod_eq_multiset_prod]
  have e : ∀ j, 1 - a * (b * ζ ^ j) * x = 1 - ζ ^ j * (a * b * x) := fun j => by ring
  simp only [e]
  rw [prim_prod hζ hd]; ring
end BaseChangeAndInduction.UnitarityOfLifts
end
end
