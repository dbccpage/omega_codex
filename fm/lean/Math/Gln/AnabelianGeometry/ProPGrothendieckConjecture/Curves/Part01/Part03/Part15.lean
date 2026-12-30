import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
theorem q2_nu {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C) : NuS L C {p} = MaxProPUnramifiedKernel L C p := congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_left'
  ⟨fun o => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (fun z => by simpa using (o 2 Nat.prime_two (z ▸ dvd_zero _)).trans (o 3 Nat.prime_three (z ▸ dvd_zero _)).symm) (o _)⟩,
    fun ⟨_, e⟩ _ a b => (Nat.prime_dvd_prime_iff_eq a hp.1).1 (a.dvd_of_dvd_pow (e ▸ b))⟩)))
theorem q2_gh {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (Qb p) Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField (Qb p) Ω} {C 𝓘} {h : ProPGrothendieck.Ge M →* Q} (m : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) : IsProPCurveGroup p C h ∧ ∃ x y : Q, x * y ≠ y * x :=
  ⟨⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1.trans (q2_nu M C)⟩, m.2.2.2.2.1.elim fun x ⟨y, n⟩ => ⟨h x, h y, fun e => n (m.2.2.2.1.le (by simp [e]))⟩⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] {h : ProPGrothendieck.Ge M →* Q}
theorem q2_u {γ : RingAut X.Ω} {c} (a : ActsByRelation h γ c) {u v : ProPGrothendieck.Ge M} (e : ∀ z, v.1 (γ z) = γ (u.1 z)) : c (h u) (h v) := by
  obtain ⟨w, b, d⟩ := a u
  rwa [show v = w from geometric_group_ext (γ.surjective.forall.2 fun z => (e z).trans (b z).symm)]
variable [TopologicalSpace Q] [IsTopologicalGroup Q] {C} (G : IsProPCurveGroup p C h)
omit [IsTopologicalGroup Q] in
theorem LayerWithFilledCusps.le (l : LayerWithFilledCusps h) : M ≤ l.L := fun z m => (l.lk.1 z).2 fun u _ => u.1.commutes ⟨z, m⟩
include G
omit [IsTopologicalGroup Q] in
theorem eventually_inv_mul_mem_openSubgroup (N : OpenSubgroup Q) : ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ κ : Q → Q, ActsByRelation h γ (κ · = ·) → ∀ y, y⁻¹ * κ y ∈ N := by
  have := G.1.2.2.2.1
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | h ⟨γ, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M γ⟩ ∈ N}).1 ((N.isOpen.preimage (G.2.1.comp (continuous_id.subtype_mk _))).mem_nhds (show h 1 ∈ N by simp))
  have o : ∀ z : X.Ω, ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ γ : X.Ω ≃ₐ[M] X.Ω, s (γ z) = γ z := fun z => ⟨((minpoly M z).rootSet_finite X.Ω).toFinset, fun s m γ => m _ (by
    rw [Set.Finite.mem_toFinset, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])⟩
  refine ((eventually_all_finset T).2 fun z _ => o z).mono fun s d κ a => G.2.2.1.forall.2 fun u => ?_
  obtain ⟨v, b, c⟩ := a u
  rw [c, ← map_inv, ← map_mul]
  refine hT (u⁻¹ * v).1 fun z m => u.1.symm_apply_eq.2 ?_
  have := b z
  rwa [d z m, show s z = z from d z m 1] at this
theorem LayerWithFilledCusps.on [T2Space Q] (l : LayerWithFilledCusps h) : Continuous l.q ∧ ∀ v : ProPGrothendieck.Ge l.L, ∃ u : ProPGrothendieck.Ge M, h u ∈ l.O ∧ ∀ z, u.1 z = v.1 z := by
  have := G.1.2.2.2.1
  obtain ⟨-, ⟨_, _, m⟩, -⟩ := l.fe
  have := m.1.2.2.2.1
  have := compactSpace_Ge M
  have : IsAlgClosure M X.Ω := ⟨inferInstance, ‹_›⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsGalois M X.Ω := IsAlgClosure.isGalois _ _
  choose s hs using fun u : l.O.toSubgroup.comap h => exists_geometric_element_eq_ringEquiv (M := l.L) u.1.1.toRingEquiv fun z o => (l.lk.1 z).1 o _ u.2
  have : CompactSpace (l.O.toSubgroup.comap h) := isCompact_iff_compactSpace.1 (l.O.isClosed.preimage G.2.1).isCompact
  refine ⟨((show Continuous fun u : l.O.toSubgroup.comap h => (⟨_, u.2⟩ : l.O.toSubgroup) from (G.2.1.comp continuous_subtype_val).subtype_mk _).isClosedMap.isQuotientMap ((G.2.1.comp continuous_subtype_val).subtype_mk _)
    fun y => (G.2.2.1 y).elim fun u e => ⟨⟨u, show h u ∈ _ from e ▸ y.2⟩, Subtype.ext e⟩).continuous_iff.2 ((m.2.1.comp (Continuous.subtype_mk (e1_cont (fun u => (s u).1) fun t z => ?_) _)).congr fun u => (l.lk.2 _ _ _ fun z => (hs u z).symm).symm), fun v => ?_⟩
  · simp only [hs]
    exact ((e1_gal z).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)).eventually_eq t
  obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv v.1.toRingEquiv fun z o => v.1.commutes ⟨z, l.le o⟩
  exact ⟨u, (InfiniteGalois.fixingSubgroup_fixedField ⟨l.O.toSubgroup.comap (h.comp ((MonoidHom.id _).codRestrict _ (AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M))), l.O.isClosed.preimage (G.2.1.comp (continuous_id.subtype_mk _))⟩).le
    fun z => (e z).trans (v.1.commutes ⟨z, (l.lk.1 z).2 fun w o => z.2 ⟨w.1, o⟩⟩), e⟩
end ProPGrothendieck.CurveTowers.A
