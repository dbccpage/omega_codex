import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.Arcs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open PowerSeries Matrix
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
def fmI : Submodule ℚ_[p] (MonoidAlgebra ℚ_[p] X.Q) := .span _ (Set.range fun q => MonoidAlgebra.of ℚ_[p] X.Q q - 1)
theorem of_sub_one_mem_augmentationSpan (q) : MonoidAlgebra.of ℚ_[p] X.Q q - 1 ∈ fmI X := Submodule.subset_span ⟨q, rfl⟩
theorem top_eq_span_range_monoidAlgebra_of : (⊤ : Submodule ℚ_[p] (MonoidAlgebra ℚ_[p] X.Q)) = .span _ (Set.range (MonoidAlgebra.of ℚ_[p] X.Q)) := top_le_iff.1 (fun a _ => by
  induction a using MonoidAlgebra.induction_on with
  | of q => exact Submodule.subset_span ⟨q, rfl⟩
  | add a b i j => exact add_mem (i trivial) (j trivial)
  | smul c a i => exact Submodule.smul_mem _ c (i trivial)) |>.symm
theorem submodule_le_mul_top (S : Submodule ℚ_[p] (MonoidAlgebra ℚ_[p] X.Q)) : S ≤ S * ⊤ := fun a m => mul_one a ▸ Submodule.mul_mem_mul m trivial
theorem top_mul_augmentation_pow_le (j) : ⊤ * fmI X ^ j ≤ fmI X ^ j * ⊤ := by
  rcases j with _ | j
  · simp
  refine .trans ?_ (submodule_le_mul_top X _)
  rw [pow_succ', ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [top_eq_span_range_monoidAlgebra_of, fmI, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  show _ ∈ fmI X
  convert sub_mem (of_sub_one_mem_augmentationSpan X (x * y)) (of_sub_one_mem_augmentationSpan X x) using 1
  rw [map_mul]
  noncomm_ring
def augmentationPowerFiltration : descendingRingFiltration (MonoidAlgebra ℚ_[p] X.Q) where
  F j := (fmI X ^ j * ⊤).toAddSubgroup
  top := by simp
  mul {i j a b} s t := (show fmI X ^ i * ⊤ * (fmI X ^ j * ⊤) ≤ fmI X ^ (i + j) * ⊤ by
    rw [pow_add, mul_assoc, mul_assoc, ← mul_assoc ⊤]
    refine mul_le_mul_right ((mul_le_mul_left (top_mul_augmentation_pow_le X j) _).trans ?_) _
    rw [mul_assoc]
    exact mul_le_mul_right le_top _) (Submodule.mul_mem_mul s t)
  anti {i j a} h s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_assoc] at s
    exact mul_le_mul_right (α := Submodule ℚ_[p] _) le_top _ s
theorem of_sub_one_mem_augmentationPowerFiltration (q) : MonoidAlgebra.of ℚ_[p] X.Q q - 1 ∈ (augmentationPowerFiltration X).F 1 := submodule_le_mul_top X _ ((pow_one (fmI X)).ge (of_sub_one_mem_augmentationSpan X q))
theorem sum_smul_eq_zero_of_mem_augmentationPower {c} {f : X.F} (h : IsKilledByAugmentationPower ⊤ c f) {a} (m : a ∈ (augmentationPowerFiltration X).F c) : (a.coeff.sum fun q c => c • f q) = 0 := by
  let L := Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p] (S := ℚ_[p]) (M := X.Q)).toLinearMap
  have d : ∀ (l : List X.Q) y, IteratedDifference₂ l f y = L ((l.reverse.map fun q => MonoidAlgebra.of ℚ_[p] X.Q q - 1).prod * MonoidAlgebra.of ℚ_[p] X.Q y) := fun l => by
    induction l with
    | nil => simp [IteratedDifference₂, L]
    | cons x l i =>
      intro y
      show IteratedDifference₂ l f (x * y) - IteratedDifference₂ l f y = _
      rw [i, i, ← map_sub, List.reverse_cons, List.map_append, List.prod_append, map_mul, List.map_singleton, List.prod_singleton]
      congr 1
      noncomm_ring
  refine (show fmI X ^ c * ⊤ ≤ LinearMap.ker L from ?_) m
  rw [top_eq_span_range_monoidAlgebra_of, fmI, Submodule.span_pow, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, u, _, ⟨y, rfl⟩, rfl⟩
  obtain ⟨v, rfl⟩ := Set.mem_pow.1 u
  choose w e using fun i => (v i).2
  have := d (List.ofFn w).reverse y
  rw [h.2 _ (by simp) fun _ _ => trivial, List.reverse_reverse, List.map_ofFn] at this
  rw [← funext e]
  exact this.symm
theorem lift_surfaceRelation_mem_augmentationPower_succ {c} {t : GeneratorFreeAlgebra X} (h : t ∈ HomogeneousFreeAlgebraPart X c) (o : t ∈ SurfaceRelationIdeal X) : FreeAlgebra.lift ℚ_[p] (fun k => MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1) t ∈ (augmentationPowerFiltration X).F (c + 1) := by
  set θ := FreeAlgebra.lift ℚ_[p] fun k => MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1
  let ψ := FreeAlgebra.lift ℚ_[p] fun k => PowerSeries.X * C (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)
  have e : ∀ j, ∀ u ∈ HomogeneousFreeAlgebraPart X j, ∀ i, coeff i (ψ u) = if i = j then θ u else 0 := fun j u m i => by
    rw [gc_hom (fun s => (commute_X s).symm) _ m, show FreeAlgebra.lift ℚ_[p] _ = AlgHom.comp ⟨C, fun _ => algebraMap_apply.symm⟩ θ from FreeAlgebra.hom_ext (funext fun k => by simp [θ]),
      (commute_X_pow _ j).symm.eq]
    exact (coeff_C_mul _ _ _).trans (by rw [coeff_X_pow, mul_boole]; rfl)
  have mul : ∀ {r s} {u v : GeneratorFreeAlgebra X}, (∀ j, coeff j (ψ u) ∈ (augmentationPowerFiltration X).F (j + r)) → (∀ j, coeff j (ψ v) ∈ (augmentationPowerFiltration X).F (j + s)) → ∀ j, coeff j (ψ (u * v)) ∈ (augmentationPowerFiltration X).F (j + (r + s)) :=
    fun a b j => by
      rw [map_mul, coeff_mul]
      exact sum_mem fun x m => (augmentationPowerFiltration X).anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 m; omega) ((augmentationPowerFiltration X).mul (a _) (b _))
  have a : ∀ u j, coeff j (ψ u) ∈ (augmentationPowerFiltration X).F (j + 0) := fun u => by
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      intro j
      rw [e 0 _ (Submodule.algebraMap_mem r)]
      split_ifs with w
      exacts [(augmentationPowerFiltration X).anti w.le ((augmentationPowerFiltration X).top _), zero_mem _]
    | grade1 k =>
      intro j
      rw [e 1 _ ((pow_one (Submodule.span _ _)).ge (Submodule.subset_span ⟨k, rfl⟩)), FreeAlgebra.lift_ι_apply]
      split_ifs with w
      exacts [w ▸ of_sub_one_mem_augmentationPowerFiltration X _, zero_mem _]
    | mul u v i j => exact mul (r := 0) (s := 0) i j
    | add u v i j => exact fun k => by rw [map_add, map_add]; exact add_mem (i k) (j k)
  have b : ∀ j, coeff j (ψ t) ∈ (augmentationPowerFiltration X).F (j + 1) := by
    clear h
    induction o using TwoSidedIdeal.span_induction with
    | mem u m =>
      intro j
      rw [m, e 2 _ (mu_iota_mem_hd_two X)]
      split_ifs with w
      swap
      · exact zero_mem _
      have := neg_mem ((augmentationPowerFiltration X).rel (e := 1) (u := 1) (u' := (MonoidAlgebra.of ℚ_[p] X.Q).toHomUnits ∘ X.z) fun k => ⟨by simp, of_sub_one_mem_augmentationPowerFiltration X _, of_sub_one_mem_augmentationPowerFiltration X _⟩)
      rw [Function.comp_assoc, Function.comp_assoc, ← ProSigmaSurfaceGroups.map_surfaceRel, show rel (X.z ∘ .inl) (X.z ∘ .inr) = 1 from X.sf.2.1, map_one] at this
      subst w
      refine (congrArg (· ∈ (augmentationPowerFiltration X).F 3) ?_).mpr this
      simp only [rel, mu, map_sum, map_sub, map_mul, θ, FreeAlgebra.lift_ι_apply, Function.comp, Pi.one_apply, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow,
        sub_self, Units.val_one, Finset.sum_const_zero, sub_zero, zero_sub, neg_neg, MonoidHom.coe_toHomUnits]
      exact Finset.sum_congr rfl fun _ _ => by noncomm_ring
    | zero => simp
    | add u v _ _ i j => exact fun k => by rw [map_add, map_add]; exact add_mem (i k) (j k)
    | neg u _ i => exact fun k => by rw [map_neg, map_neg]; exact neg_mem (i k)
    | left_absorb u v _ i => exact mul (r := 0) (s := 1) (a u) i
    | right_absorb u v _ i => exact mul (r := 1) (s := 0) i (a u)
  simpa only [e c t h, if_true] using b c
theorem gradedRingOneRelation_of (rp : FamiliesDerivationsFromGenerators) : GradedRingOneRelation := fun p _ X m δ h => by
  refine ⟨fun s i => ?_, fun o f l i => .trans (by simp [ev]) (sum_smul_eq_zero_of_mem_augmentationPower X l (lift_surfaceRelation_mem_augmentationPower_succ X (h i) (o i))).symm⟩
  obtain ⟨d, α, f, z, k⟩ := exists_arc_detecting_surfaceRelationIdeal rp X (m + 1)
  refine k _ (h i) (Matrix.ext fun a b => ?_)
  obtain ⟨u, v⟩ := gc_fam α (fun k l I => (f k l I).1) z a b (m + 1)
  exact ((if_pos rfl).symm.trans (v _ le_rfl _ (h i)).symm).trans ((s _ u i).symm.trans (by simp [ev]))
theorem gradedRingOneRelation_of_of (_ : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) : GradedRingOneRelation := gradedRingOneRelation_of rp
end ProPGrothendieck.SurfaceGroupOuterActions.A
