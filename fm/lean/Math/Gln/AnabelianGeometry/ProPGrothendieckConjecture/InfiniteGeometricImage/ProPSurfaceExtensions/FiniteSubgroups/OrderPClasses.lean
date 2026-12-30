import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.CosetClassFiniteness

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [FirstCountableTopology B] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {j : Y.Q →* B}
theorem finite_orderP_classes_coset (ci : InfiniteIndexClosedSubgroups) (sd : SubgroupCohomologyStatement) (pr : ProP p B) (cj : Continuous j) (ij : Function.Injective j) (oj : IsOpen (j.range : Set B)) [nj : j.range.Normal]
    (α : B →* Multiplicative ℤ_[p]) (cα : Continuous α) (nα : α ≠ 1) {c₀ : B} (h0 : orderOf c₀ = p) : ∃ R : Set B, R.Finite ∧ ∀ c, c ^ p = 1 → c₀⁻¹ * c ∈ j.range → ∃ r ∈ R, IsConj r c := by
  have oB : IsOpen ((j.range ⊔ zpowers c₀ : Subgroup B) : Set B) := Subgroup.isOpen_mono le_sup_left oj
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ oB)
  have : FirstCountableTopology (j.range ⊔ zpowers c₀ : Subgroup B) := Topology.IsInducing.subtypeVal.firstCountableTopology
  have m0 : c₀ ∈ j.range ⊔ zpowers c₀ := (le_sup_right : zpowers c₀ ≤ _) (mem_zpowers c₀)
  have er : (j.codRestrict (j.range ⊔ zpowers c₀) fun q => (le_sup_left : j.range ≤ _) ⟨q, rfl⟩).range = j.range.subgroupOf (j.range ⊔ zpowers c₀) := by
    ext x
    exact ⟨fun ⟨q, h⟩ => ⟨q, congrArg Subtype.val h⟩, fun ⟨q, h⟩ => ⟨q, Subtype.ext h⟩⟩
  have nE : (j.codRestrict (j.range ⊔ zpowers c₀) fun q => (le_sup_left : j.range ≤ _) ⟨q, rfl⟩).range.Normal := er ▸ inferInstance
  have bt : j.range ⊓ zpowers c₀ = ⊥ := (eq_bot_iff_forall _).2 fun x hx => by
    obtain ⟨k, rfl⟩ := hx.2
    exact eq_one_of_pow_prime_eq_one_of_mem_range ij _ hx.1 (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← h0, pow_orderOf_eq_one, one_zpow])
  have iE : (j.codRestrict (j.range ⊔ zpowers c₀) fun q => (le_sup_left : j.range ≤ _) ⟨q, rfl⟩).range.index = p := by
    rw [er]
    show j.range.relIndex (j.range ⊔ zpowers c₀) = p
    rw [relIndex_sup_left, ← inf_relIndex_right, bt, relIndex_bot_left, Nat.card_zpowers, h0]
  have nE' : α.comp (j.range ⊔ zpowers c₀ : Subgroup B).subtype ≠ 1 := fun q => nα (MonoidHom.ext fun e => by
    have := finiteIndex_of_isOpen_subgroup oj
    exact padicInt_torsionFree_multiplicative j.range.index_ne_zero_of_finite (by
      rw [← map_pow]
      exact DFunLike.congr_fun q ⟨_, (le_sup_left : j.range ≤ _) (j.range.pow_index_mem e)⟩))
  obtain ⟨R, fR, hR⟩ := finite_orderP_classes_coset_index_p ci sd (pro_sub pr _) (cj.subtype_mk _) (fun x y h => ij (congrArg Subtype.val h)) (by rw [er]; exact oj.preimage continuous_subtype_val) iE
    (α.comp (j.range ⊔ zpowers c₀ : Subgroup B).subtype) (cα.comp continuous_subtype_val) nE' ⟨c₀, m0⟩
  refine ⟨Subtype.val '' R, fR.image _, fun c c1 cb => ?_⟩
  have mc : c ∈ j.range ⊔ zpowers c₀ := by simpa using mul_mem m0 ((le_sup_left : j.range ≤ _) cb)
  obtain ⟨r, hr, cr⟩ := hR ⟨c, mc⟩ (Subtype.ext c1) (by rw [er]; exact cb)
  exact ⟨r.1, ⟨r, hr, rfl⟩, (j.range ⊔ zpowers c₀ : Subgroup B).subtype.map_isConj cr⟩

theorem finite_orderP_classes (ci : InfiniteIndexClosedSubgroups) (sd : SubgroupCohomologyStatement) (pr : ProP p B) (cj : Continuous j) (ij : Function.Injective j) (oj : IsOpen (j.range : Set B)) [nj : j.range.Normal]
    (α : B →* Multiplicative ℤ_[p]) (cα : Continuous α) (nα : α ≠ 1) : ∃ R : Set B, R.Finite ∧ ∀ c : B, orderOf c = p → ∃ r ∈ R, IsConj r c := by
  have := j.range.quotient_finite_of_isOpen oj
  have h : ∀ q : B ⧸ j.range, ∃ R : Set B, R.Finite ∧ ∀ c : B, orderOf c = p → (c : B ⧸ j.range) = q → ∃ r ∈ R, IsConj r c := fun q => by
    by_cases ex : ∃ c₀ : B, orderOf c₀ = p ∧ (c₀ : B ⧸ j.range) = q
    · obtain ⟨c₀, h0, rfl⟩ := ex
      obtain ⟨R, fR, hR⟩ := finite_orderP_classes_coset ci sd pr cj ij oj α cα nα h0
      exact ⟨R, fR, fun c hc e => hR c (hc ▸ pow_orderOf_eq_one c) (QuotientGroup.eq.1 e.symm)⟩
    · exact ⟨∅, Set.finite_empty, fun c hc e => absurd ⟨c, hc, e⟩ ex⟩
  choose R fR hR using h
  exact ⟨⋃ q, R q, Set.finite_iUnion fR, fun c hc => (hR _ c hc rfl).imp fun r hr => ⟨Set.mem_iUnion.2 ⟨_, hr.1⟩, hr.2⟩⟩
end
end ProPGrothendieck.SO.D
