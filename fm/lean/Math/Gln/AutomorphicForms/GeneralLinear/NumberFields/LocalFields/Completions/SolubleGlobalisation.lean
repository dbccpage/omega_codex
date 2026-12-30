import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.SolubleGaloisGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.PadicEmbeddings

open NumberField Filter RamanujanSelberg Polynomial IntermediateField
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local
namespace SolubleGlobalisation

section
variable {k K C : Type} [Field k] [Field K] [Field C] [Algebra k K] [Algebra K C] [Algebra k C] [IsScalarTower k K C] (D : IntermediateField K C) (N : IntermediateField k C) [Normal k N]
def image : Subgroup Gal(N/k) := D.fixingSubgroup.map ((AlgEquiv.restrictNormalHom N).comp (AlgEquiv.restrictScalarsHom k))
variable {D N}
theorem lift (g : image D N) : ∃ h ∈ D.fixingSubgroup, ∀ x : N, (g.1 x : C) = h x :=
  have ⟨h, m, e⟩ := g.2; ⟨h, m, fun x => e ▸ (h.restrictScalars k).restrictNormal_commutes N x⟩
theorem down {h} (m : h ∈ D.fixingSubgroup) : ∃ g : image D N, ∀ x : N, (g.1 x : C) = h x :=
  ⟨⟨_, h, m, rfl⟩, fun x => (h.restrictScalars k).restrictNormal_commutes N x⟩
theorem mem_of_fixed [IsGalois K C] {x : C} (h : ∀ g ∈ D.fixingSubgroup, g x = x) : x ∈ D :=
  InfiniteGalois.fixedField_fixingSubgroup D ▸ fun g => h g g.2
end

theorem radical {K C : Type} [Field K] [Field C] [Algebra K C] [CharZero C] [IsAlgClosed C] [IsGalois K C]
    (sol : ∀ L : IntermediateField K C, FiniteDimensional K L → Group.IsSolvable Gal(L/K))
    (D : IntermediateField K C) (rad : ∀ x, ∀ n ≠ 0, x ^ n ∈ D → x ∈ D) (α : C) : α ∈ D := by
  let L := FiniteGaloisIntermediateField.adjoin K {α}
  have := sol L inferInstance
  rcases subsingleton_or_nontrivial (image D L.toIntermediateField) with _ | _
  · refine mem_of_fixed fun h m => ?_
    obtain ⟨g, e⟩ := down (N := L.toIntermediateField) m
    rw [Subsingleton.elim g 1] at e
    exact (e ⟨α, FiniteGaloisIntermediateField.subset_adjoin K {α} rfl⟩).symm
  obtain ⟨a, -, ha⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial (image D L.toIntermediateField))
  obtain ⟨χ₀, h₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization (image D L.toIntermediateField)) C
    (a := Abelianization.of a) fun e => ha ((QuotientGroup.eq_one_iff a).1 e)
  let χ := (Units.coeHom C).comp (χ₀.comp Abelianization.of)
  have n0 : Nat.card (image D L.toIntermediateField) ≠ 0 := Nat.card_pos.ne'
  have hn (g) : χ g ^ Nat.card (image D L.toIntermediateField) = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have li := (linearIndependent_monoidHom L C).comp (fun g : image D L.toIntermediateField => (L.val.comp g.1.toAlgHom : L →* C))
    fun g g' e => Subtype.ext (AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun e x))
  obtain ⟨x, hx⟩ : ∃ x : L, ∑ g, χ g⁻¹ * g.1 x ≠ 0 := by
    by_contra! z
    simpa using Fintype.linearIndependent_iff.1 li (fun g => χ g⁻¹) (funext fun x => by simpa using z x) 1
  have eig (h) (m : h ∈ D.fixingSubgroup) (b : image D L.toIntermediateField) (e : ∀ x : L, (b.1 x : C) = h x) : h (∑ g, χ g⁻¹ * g.1 x) = χ b * ∑ g, χ g⁻¹ * g.1 x := by
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun g => ?_
    rw [map_mul, ← e, show h (χ g⁻¹) = χ g⁻¹ from m ⟨_, rad _ _ n0 (hn _ ▸ one_mem D)⟩, Equiv.coe_mulLeft, mul_inv_rev, map_mul χ, ← mul_assoc, mul_left_comm, ← map_mul χ b]
    simp
  have hy := rad _ _ n0 (mem_of_fixed (D := D) fun h m => by
    obtain ⟨b, e⟩ := down (N := L.toIntermediateField) m
    rw [map_pow, eig h m b e, mul_pow, hn, one_mul])
  obtain ⟨h, m, e⟩ := lift a
  exact (h₀ (Units.ext ((mul_eq_right₀ hx).1 ((eig h m a e).symm.trans (m ⟨_, hy⟩))))).elim

variable {p : Nat.Primes}
def hull (E : IntermediateField ℚ (PadicAlgCl p)) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  E.toSubfield.topologicalClosure.toIntermediateField fun x => (Padic.denseRange_ratCast p).induction_on x
    (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => subset_closure (by simp)

theorem dense : Dense (solvableByRad ℚ (PadicAlgCl p) : Set (PadicAlgCl p)) :=
  radical (s_soluble p) (hull (solvableByRad ℚ _)) fun x n n0 h => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨ω, m, hω⟩ := Metric.mem_closure_iff.1 h _ (pow_pos hε n)
    by_contra! far
    have s := IsAlgClosed.splits (X ^ n - C ω)
    have := Multiset.prod_map_le_prod_map₀ (s := nthRoots n ω) (fun _ => ε) (fun a => ‖x - a‖) (fun _ _ => hε.le) fun a ha =>
      dist_eq_norm x a ▸ far a (solvableByRad.rad_mem n0 (((mem_nthRoots n0.bot_lt).1 ha).symm ▸ m))
    have e := congrArg normHom (s.eval_eq_prod_roots_of_monic (monic_X_pow_sub_C ω n0) x)
    rw [map_multiset_prod, Multiset.map_map] at e
    rw [Multiset.map_const', Multiset.prod_replicate, nthRoots, ← s.natDegree_eq_card_roots, natDegree_X_pow_sub_C] at this
    exact (this.trans e.ge).not_gt (by simpa [dist_eq_norm] using hω)

variable (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
theorem cover : ∃ N : IntermediateField ℚ (PadicAlgCl p), FiniteDimensional ℚ N ∧ IsGalois ℚ N ∧ Group.IsSolvable Gal(N/ℚ) ∧ F ≤ hull N := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] F
  have e : ℚ_[p]⟮α.1⟯ = F := by rw [← lift_adjoin_simple, hα, IntermediateField.lift_top]
  have i (x : PadicAlgCl p) : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 α.1, ∀ x ∈ (minpoly ℚ_[p] α.1).rootSet (PadicAlgCl p), α.1 ≠ x → ‖α.1 - y‖ < ‖α.1 - x‖ :=
    (eventually_all_finite (rootSet_finite _ _)).2 fun x _ => eventually_imp_distrib_left.2 fun h =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero] using h)
  obtain ⟨ω, m, hω⟩ := dense.inter_nhds_nonempty this
  have kr := IsKrasner.krasner (Algebra.IsSeparable.isSeparable ℚ_[p] α.1) (IsAlgClosed.splits _) (i ω) fun x h => hω x ((isConjRoot_iff_mem_minpoly_rootSet (i _)).1 h)
  have j := isIntegral_of_mem_solvableByRad m
  have sp := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ ω).map (algebraMap ℚ (PadicAlgCl p))))
  have := isSolvable_gal_minpoly m
  refine ⟨adjoin ℚ ((minpoly ℚ ω).rootSet _), IsSplittingField.finiteDimensional _ (minpoly ℚ ω), IsGalois.of_separable_splitting_field (minpoly.irreducible j).separable,
    Group.isSolvable_of_isSolvable_injective (G' := (minpoly ℚ ω).Gal) (f := (IsSplittingField.algEquiv _ (minpoly ℚ ω)).autCongr.toMonoidHom) (MulEquiv.injective _), ?_⟩
  rw [← e, adjoin_simple_le_iff]
  exact adjoin_simple_le_iff.2 (subset_closure (subset_adjoin _ _ ((isConjRoot_iff_mem_minpoly_rootSet j).1 rfl))) kr

omit [FiniteDimensional ℚ_[p] F] in
theorem average {N : IntermediateField ℚ (PadicAlgCl p)} [FiniteDimensional ℚ N] [Normal ℚ N] (h : F ≤ hull N) {x} (hx : x ∈ F) :
    x ∈ closure (Set.range fun y : fixedField (image F N) => (y.1 : PadicAlgCl p)) := by
  choose l m e using lift (D := F) (N := N)
  have c0 : (Fintype.card (image F N) : PadicAlgCl p) ≠ 0 := by simp
  have : x = (∑ g, l g x) / Fintype.card (image F N) := by
    rw [Finset.sum_congr rfl fun g _ => show l g x = x from m g ⟨x, hx⟩, eq_div_iff c0]; simp [mul_comm]
  rw [this]
  refine map_mem_closure (f := fun x => (∑ g, l g x) / Fintype.card (image F N))
    ((continuous_finsetSum _ fun g _ => (AddMonoidHomClass.isometry_of_norm _ (QuaternionForms.PadicAbsoluteGaloisGroup.norm_apply (l g))).continuous).div_const _) (h hx) fun y hy => ?_
  refine ⟨⟨(∑ g : image F N, g.1 ⟨y, hy⟩) / Fintype.card (image F N), fun b => ?_⟩, by simp [e]⟩
  change b.1 _ = _
  rw [map_div₀, map_natCast, map_sum]
  exact congrArg (· / _) (Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun g => rfl)
end SolubleGlobalisation
open SolubleGlobalisation

theorem s_everyField : St_everyField := fun p F _ => by
  obtain ⟨N, _, _, s, h⟩ := cover F
  have : NumberField N := ⟨⟩
  let t := (algebraMap N (PadicAlgCl p)).comp (algebraMap (fixedField (image F N)) N)
  have m (y) : t y ∈ F := mem_of_fixed fun g hg => have ⟨b, e⟩ := down (N := N) hg; (e y).symm.trans (congrArg Subtype.val (y.2 b))
  obtain ⟨v, hv⟩ := PlaceOfEmbedding₆.place t
  obtain ⟨ι, i, e, r⟩ := extend hv F m
  refine ⟨_, _, inferInstance, v, ι, i, r.trans (subset_antisymm (closure_minimal (Set.range_subset_iff.2 m) F.toSubmodule.closed_of_finiteDimensional) fun x => average F h),
    place i.continuous fun _ => rfl, N, _, inferInstance, inferInstance, inferInstance, s⟩

end GeneralLinearForms.LocalBijection
