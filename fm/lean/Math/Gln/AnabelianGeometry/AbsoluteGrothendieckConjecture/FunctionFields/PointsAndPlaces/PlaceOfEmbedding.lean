import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces.PlacesOverPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem pt_iota_X (hι : IsConstExt k k' ι) :
    ι (algebraMap (RatFunc k) F RatFunc.X) = algebraMap (RatFunc k') F' RatFunc.X := by
  rw [hι.base]
  congr 1
  rw [constExt_eq_ratMap_thm]
  simp [ratMap, RatFunc.num_X, RatFunc.denom_X]

theorem pt_wd (hι : IsConstExt k k' ι) (φ : F →ₐ[k] k') {n : ℕ} (d : Fin n → k') (g : Fin n → F)
    (h : ∑ j, algebraMap k' F' (d j) * ι (g j) = 0) : ∑ j, d j * φ (g j) = 0 := by
  let W : Submodule k k' := Submodule.span k (Set.range d)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range d)
  let b := Module.finBasis k W
  have hdW : ∀ j, d j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hd : ∀ j, d j = ∑ i, algebraMap k k' (b.repr ⟨d j, hdW j⟩ i) * (b i : k') := by
    intro j
    have e1 := congrArg Subtype.val (b.sum_repr ⟨d j, hdW j⟩)
    calc d j = ((⟨d j, hdW j⟩ : W) : k') := rfl
      _ = ((∑ i, b.repr ⟨d j, hdW j⟩ i • b i : W) : k') := e1.symm
      _ = ∑ i, algebraMap k k' (b.repr ⟨d j, hdW j⟩ i) * (b i : k') := by
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, Algebra.smul_def]
  let f : Fin (Module.finrank k W) → F := fun i => ∑ j, algebraMap k F (b.repr ⟨d j, hdW j⟩ i) * g j
  have h1 : ∑ j, algebraMap k' F' (d j) * ι (g j) = ∑ i, algebraMap k' F' (b i : k') * ι (f i) := by
    simp only [f, map_sum, isConstExt_map_algebraMap_mul hι, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hd j]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  have hli : LinearIndependent k (fun i => (b i : k')) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hz := indep_over hι (disj_basis hι) _ (fun i => (b i : k')) f hli (h1 ▸ h)
  have h2 : ∑ j, d j * φ (g j) = ∑ i, (b i : k') * φ (f i) := by
    simp only [f, map_sum, map_mul, AlgHom.commutes, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hd j]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2]
  simp [hz]

variable (k') in
def pt_Rep (ι : F →+* F') (z : F') : Prop :=
  ∃ p : (Σ n : ℕ, (Fin n → k') × (Fin n → F)), z = ∑ j, algebraMap k' F' (p.2.1 j) * ι (p.2.2 j)

open Classical in
def pt_Phi (φ : F →ₐ[k] k') (ι : F →+* F') (z : F') : k' :=
  if h : pt_Rep k' ι z then ∑ j, h.choose.2.1 j * φ (h.choose.2.2 j) else 0

theorem pt_Phi_eq (hι : IsConstExt k k' ι) (φ : F →ₐ[k] k') {n : ℕ} (d : Fin n → k') (g : Fin n → F) :
    pt_Phi φ ι (∑ j, algebraMap k' F' (d j) * ι (g j)) = ∑ j, d j * φ (g j) := by
  have hr : pt_Rep k' ι (∑ j, algebraMap k' F' (d j) * ι (g j)) := ⟨⟨n, d, g⟩, rfl⟩
  rw [pt_Phi, dif_pos hr]
  have hp := hr.choose_spec
  have := pt_wd hι φ (Fin.append hr.choose.2.1 (fun j => -d j)) (Fin.append hr.choose.2.2 g) (by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← hp]
    exact add_neg_cancel _)
  rw [Fin.sum_univ_add] at this
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

theorem pt_prod_sum {R : Type} [CommRing R] {n m : ℕ} (a : Fin n → R) (b : Fin m → R) :
    (∑ i, a i) * (∑ j, b j) =
      ∑ q : Fin (n * m), a (finProdFinEquiv.symm q).1 * b (finProdFinEquiv.symm q).2 := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by simp)

theorem pt_rep_mul {n m : ℕ} (d : Fin n → k') (g : Fin n → F) (e : Fin m → k') (h : Fin m → F) :
    (∑ i, algebraMap k' F' (d i) * ι (g i)) * (∑ j, algebraMap k' F' (e j) * ι (h j)) =
      ∑ q : Fin (n * m), algebraMap k' F' (d (finProdFinEquiv.symm q).1 * e (finProdFinEquiv.symm q).2) *
        ι (g (finProdFinEquiv.symm q).1 * h (finProdFinEquiv.symm q).2) := by
  rw [pt_prod_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_mul]
  ring

variable (k') in
def pt_A (ι : F →+* F') : Subring F' where
  carrier := {z | pt_Rep k' ι z}
  mul_mem' := by
    rintro _ _ ⟨⟨n, d, g⟩, rfl⟩ ⟨⟨m, e, h⟩, rfl⟩
    exact ⟨⟨n * m, _, _⟩, pt_rep_mul d g e h⟩
  one_mem' := ⟨⟨1, fun _ => 1, fun _ => 1⟩, by simp⟩
  add_mem' := by
    rintro _ _ ⟨⟨n, d, g⟩, rfl⟩ ⟨⟨m, e, h⟩, rfl⟩
    refine ⟨⟨n + m, Fin.append d e, Fin.append g h⟩, ?_⟩
    simp only
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  zero_mem' := ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp⟩
  neg_mem' := by
    rintro _ ⟨⟨n, d, g⟩, rfl⟩
    refine ⟨⟨n, fun j => -d j, g⟩, ?_⟩
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]

def embeddingEvalRingHom (hι : IsConstExt k k' ι) (φ : F →ₐ[k] k') : pt_A k' ι →+* k' where
  toFun z := pt_Phi φ ι z.1
  map_one' := by
    have e : ((1 : pt_A k' ι) : F') = ∑ j : Fin 1, algebraMap k' F' ((fun _ => 1) j) * ι ((fun _ => 1) j) := by
      simp
    rw [e, pt_Phi_eq hι]
    simp
  map_mul' z w := by
    obtain ⟨⟨n, d, g⟩, hz⟩ := z.2
    obtain ⟨⟨m, e, h⟩, hw⟩ := w.2
    simp only [Subring.coe_mul]
    rw [hz, hw, pt_rep_mul, pt_Phi_eq hι, pt_Phi_eq hι, pt_Phi_eq hι, pt_prod_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul]
    ring
  map_zero' := by
    have e : ((0 : pt_A k' ι) : F') = ∑ j : Fin 0, algebraMap k' F' (Fin.elim0 j) * ι (Fin.elim0 j) := by
      simp
    rw [e, pt_Phi_eq hι]
    simp
  map_add' z w := by
    obtain ⟨⟨n, d, g⟩, hz⟩ := z.2
    obtain ⟨⟨m, e, h⟩, hw⟩ := w.2
    simp only [Subring.coe_add]
    have ee : (∑ i, algebraMap k' F' (d i) * ι (g i)) + (∑ j, algebraMap k' F' (e j) * ι (h j)) =
        ∑ q, algebraMap k' F' (Fin.append d e q) * ι (Fin.append g h q) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    rw [hz, hw, ee, pt_Phi_eq hι, pt_Phi_eq hι, pt_Phi_eq hι, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem pt_mem_A (a : F) (c : k') :
    ι a - algebraMap k' F' c ∈ pt_A k' ι := by
  refine ⟨⟨2, ![1, -c], ![a, 1]⟩, ?_⟩
  simp [Fin.sum_univ_two]
  ring

theorem embeddingEvalRingHom_sub_eq_zero (hι : IsConstExt k k' ι) (φ : F →ₐ[k] k') (a : F) :
    embeddingEvalRingHom hι φ ⟨ι a - algebraMap k' F' (φ a), pt_mem_A a (φ a)⟩ = 0 := by
  show pt_Phi φ ι (ι a - algebraMap k' F' (φ a)) = 0
  have e : ι a - algebraMap k' F' (φ a) =
      ∑ j : Fin 2, algebraMap k' F' (![1, -φ a] j) * ι (![a, 1] j) := by
    simp [Fin.sum_univ_two]
    ring
  rw [e, pt_Phi_eq hι]
  simp [Fin.sum_univ_two]

theorem pt_exists (hι : IsConstExt k k' ι) (φ : F →ₐ[k] k') : ∃ V' : Place k' F', IsVal ι V' φ := by
  let I : Ideal (pt_A k' ι) := RingHom.ker (embeddingEvalRingHom hι φ)
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : pt_A k' ι) ∈ I := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hval : ∀ a : F, B.valuation (ι a - algebraMap k' F' (φ a)) < 1 := by
    intro a
    exact (ValuationSubring.mem_nonunits_iff _).1
      (hnon ⟨⟨_, pt_mem_A a (φ a)⟩, (RingHom.mem_ker).2 (embeddingEvalRingHom_sub_eq_zero hι φ a), rfl⟩)
  have hk' : ∀ c : k', algebraMap k' F' c ∈ B := by
    intro c
    apply hAB
    refine ⟨⟨1, fun _ => c, fun _ => 1⟩, ?_⟩
    simp
  have hne : B ≠ ⊤ := by
    intro hB
    set z := ι (algebraMap (RatFunc k) F RatFunc.X) - algebraMap k' F' (φ (algebraMap (RatFunc k) F RatFunc.X))
    have hz0 : z ≠ 0 := by
      simp only [z, pt_iota_X hι, IsScalarTower.algebraMap_apply k' (RatFunc k') F']
      rw [← map_sub, Ne, map_eq_zero_iff _ (algebraMap (RatFunc k') F').injective, ← RatFunc.algebraMap_X,
        IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k'), Polynomial.algebraMap_eq, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
    have := (ext_val_lt_one_iff B hz0).1 (hval _)
    exact this (hB ▸ ValuationSubring.mem_top _)
  exact ⟨⟨B, hk', hne⟩, hval⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
