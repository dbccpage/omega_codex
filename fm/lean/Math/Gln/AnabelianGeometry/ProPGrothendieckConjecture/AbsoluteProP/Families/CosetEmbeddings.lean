import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial
theorem exists_relIndex_dvd_prime_pow_of_op_le {p : ℕ} (hp : p.Prime) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {N H : Subgroup E} (c : IsClosed (N : Set E)) (o : IsOpen (H : Set E))
    (h : ProPResidual₃ p N ≤ H) : ∃ e, H.relIndex N ∣ p ^ e := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 c.isCompact
  let F := {U : Subgroup N | U.Normal ∧ IsOpen (U : Set N) ∧ ∃ e, U.index = p ^ e}
  have : Nonempty F := ⟨⊤, inferInstance, isOpen_univ, 0, by simp⟩
  obtain ⟨⟨U, _, _, e, a⟩, b⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((o.preimage (continuous_subtype_val (p := (· ∈ N)))).isClosed_compl.isCompact) (fun U : F => (U.1 : Set N))
    (fun U => U.1.isClosed_of_isOpen U.2.2.1) (Set.eq_empty_of_forall_notMem fun x m => m.1 (h ⟨x, mem_sInf.2 fun U u => Set.mem_iInter.1 m.2 ⟨U, u⟩, rfl⟩)) (by
      rintro ⟨U, _, u, e, a⟩ ⟨V, _, v, f, b⟩
      refine ⟨⟨U ⊓ V, inferInstance, u.inter v, ((Nat.dvd_prime_pow hp).1 (?_ : _ ∣ p ^ (e + f))).imp fun _ r => r.2⟩, fun _ m => m.1, fun _ m => m.2⟩
      rw [← relIndex_mul_index (inf_le_right : U ⊓ V ≤ V), inf_relIndex_right, pow_add, ← a, ← b]
      exact mul_dvd_mul_right (relIndex_dvd_index_of_normal U V) _)
  exact ⟨e, a ▸ index_dvd_of_le fun x m => by_contra fun n => b.le ⟨n, m⟩⟩
theorem relIndex_eq_of_forall_exists_mul_mem {E : Type} [Group E] {H N D : Subgroup E} (le : N ≤ D) (h : ∀ d ∈ D, ∃ g ∈ H, d * g ∈ N) : H.relIndex N = H.relIndex D :=
  Nat.card_eq_of_bijective (quotientSubgroupOfEmbeddingOfLE H le) ⟨Function.Embedding.injective _, fun q => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, a, b⟩ := h d d.2
    exact ⟨QuotientGroup.mk ⟨_, b⟩, ((QuotientGroup.eq (s := H.subgroupOf D) (a := d) (b := ⟨_, le b⟩)).2 (show d.1⁻¹ * (d.1 * g) ∈ H by simpa using a)).symm⟩⟩
section
variable {F k K Ω : Type} [Field F] [Field k] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [IsGalois F Ω]
theorem isClosed_fixingSubgroup_algEquiv (s : Set Ω) : IsClosed (fixingSubgroup (Ω ≃ₐ[F] Ω) s : Set (Ω ≃ₐ[F] Ω)) := by
  show IsClosed {g : Ω ≃ₐ[F] Ω | ∀ a : s, g • a.1 = a}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral a.1)
theorem fixed_by_fixingSubgroup_range_iff_mem_range (e : K →ₐ[F] Ω) (z : Ω) : (∀ g ∈ fixingSubgroup (Ω ≃ₐ[F] Ω) (Set.range e), g z = z) ↔ z ∈ Set.range e :=
  (IntermediateField.mem_fixedField_iff e.fieldRange.fixingSubgroup z).symm.trans (by rw [InfiniteGalois.fixedField_fixingSubgroup]; rfl)
variable [Algebra F k] [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower F k K] [IsScalarTower F k Ω] [IsScalarTower F K Ω] [IsScalarTower k K Ω] {G D : Subgroup (Ω ≃ₐ[F] Ω)}
  (hG : ∀ g, g ∈ G ↔ ∀ y, g (algebraMap K Ω y) = algebraMap K Ω y) (hD : ∀ g, g ∈ D ↔ ∀ y, g (algebraMap k Ω y) = algebraMap k Ω y)
include hG hD
theorem exists_bijective_quotient_algHom : ∃ Φ : D ⧸ G.subgroupOf D → (K →ₐ[k] Ω), Φ.Bijective ∧ ∀ c y, Φ c y = c.out.1 (algebraMap K Ω y) := by
  refine ⟨fun c => ⟨(c.out.1 : Ω →+* Ω).comp (algebraMap K Ω), fun r => (congrArg c.out.1 (IsScalarTower.algebraMap_apply k K Ω r).symm).trans ((hD _).1 c.out.2 r)⟩, ⟨fun c c' a => ?_, fun σ => ?_⟩, fun _ _ => rfl⟩
  · rw [← c.out_eq, ← c'.out_eq]
    exact QuotientGroup.eq.2 ((hG _).2 fun y => c.out.1.symm_apply_eq.2 (DFunLike.congr_fun a y).symm)
  · obtain ⟨τ, a⟩ : ∃ τ : Ω ≃ₐ[F] Ω, ∀ y, τ (algebraMap K Ω y) = σ y :=
      ⟨.ofBijective ((σ.restrictScalars F).liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _), (σ.restrictScalars F).liftNormal_commutes Ω⟩
    obtain ⟨g, b⟩ := QuotientGroup.mk_out_eq_mul (G.subgroupOf D) ⟨τ, (hD _).2 fun y => by rw [IsScalarTower.algebraMap_apply k K Ω, a, σ.commutes, IsScalarTower.algebraMap_apply k K Ω]⟩
    exact ⟨_, AlgHom.ext fun y => (congrArg (fun t : D => t.1 (algebraMap K Ω y)) b).trans ((congrArg τ ((hG _).1 g.2 y)).trans (a y))⟩
omit [Algebra F k] [IsScalarTower F k K] [IsScalarTower F k Ω] in
theorem exists_mul_apply_eq_of_natDegree_minpoly_eq (ζ : Ω) (h : (minpoly K ζ).natDegree = (minpoly k ζ).natDegree) (i : IsIntegral k ζ) : ∀ d ∈ D, ∃ g ∈ G, (d * g) ζ = ζ := fun d m => by
  have := IsGalois.tower_top_of_isGalois F K Ω
  have e := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (i.tower_top (A := K))) ((minpoly.monic i).map (algebraMap k K)) (minpoly.dvd_map_of_isScalarTower k K ζ) (by rw [natDegree_map, h])
  obtain ⟨g, a⟩ := minpoly.exists_algEquiv_of_root' (K := K) (x := d⁻¹ ζ) (i.tower_top (A := K)).isAlgebraic (by
    rw [← e, aeval_map_algebraMap]
    exact (aeval_algHom_apply (AlgEquiv.ofRingEquiv (f := d⁻¹.toRingEquiv) ((hD _).1 (inv_mem m))) ζ _).trans (by rw [minpoly.aeval, map_zero]))
  exact ⟨g.restrictScalars F, (hG _).2 g.commutes, (congrArg d a).trans (d.apply_symm_apply ζ)⟩
end
theorem disjointFieldsAndGroups_of (_bu : ProPGrothendieck.ForallProSigmaSurfaceQuotients.BU) : ProPGrothendieck.ForallProSigmaSurfaceQuotients.DisjointFieldsAndGroups := by
  rintro p hp K _ _ _ - k _ _ _ _ e G D h1 h2
  let _ : Algebra K (Qb p) := e.toRingHom.toAlgebra
  let _ : Algebra k (Qb p) := (e.toRingHom.comp (algebraMap k K)).toAlgebra
  have : IsScalarTower ℚ_[p] K (Qb p) := .of_algebraMap_eq fun c => (e.commutes c).symm
  have : IsScalarTower k K (Qb p) := .of_algebraMap_eq fun c => rfl
  have : IsScalarTower ℚ_[p] k (Qb p) := .of_algebraMap_eq fun c => ((e.comp (IsScalarTower.toAlgHom ℚ_[p] k K)).commutes c).symm
  have : FiniteDimensional k K := .right ℚ_[p] k K
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hG : ∀ g, g ∈ G ↔ ∀ y, g (algebraMap K (Qb p) y) = algebraMap K _ y := fun g => h1 ▸ (mem_fixingSubgroup_iff _).trans Set.forall_mem_range
  have hD : ∀ g, g ∈ D ↔ ∀ y, g (algebraMap k (Qb p) y) = algebraMap k _ y := fun g => h2 ▸ (mem_fixingSubgroup_iff _).trans Set.forall_mem_range
  obtain ⟨Φ, b, f⟩ := exists_bijective_quotient_algHom hG hD
  refine ⟨e.toLinearMap.continuous_of_finiteDimensional, fun z => ⟨h1 ▸ fixed_by_fixingSubgroup_range_iff_mem_range e z, h2 ▸ fixed_by_fixingSubgroup_range_iff_mem_range (e.comp (IsScalarTower.toAlgHom ℚ_[p] k K)) z⟩, fun y => ?_, fun ⟨n, h⟩ => ?_⟩
  · refine ((finprod_eq_of_bijective Φ b fun c => (f c y).symm).trans (finprod_eq_prod_of_fintype _)).trans (Algebra.norm_eq_prod_embeddings k (Qb p) y).symm
  have le : G ≤ D := fun g m => (hD g).2 fun y => (hG g).1 m _
  have le' : G ⊔ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p) ≤ D := sup_le le ((map_subtype_le _).trans inf_le_left)
  have : Algebra.IsAlgebraic K (Qb p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : IsAlgClosure K (Qb p) := ⟨inferInstance, inferInstance⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let ε := IsAlgClosure.equiv K (Qb p) (AlgebraicClosure K)
  have m := exists_mul_apply_eq_of_natDegree_minpoly_eq hG hD ζ (by
    rw [← minpoly.algEquiv_eq ε, ← minpoly.algEquiv_eq (ε.restrictScalars k)]
    exact h _ (by rw [← map_pow, z.pow_eq_one, map_one])) (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ).tower_top
  have o : IsOpen (G : Set (G0 p)) := by
    have : FiniteDimensional ℚ_[p] e.fieldRange := (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional
    exact h1 ▸ e.fieldRange.fixingSubgroup_isOpen
  obtain ⟨i, a⟩ := exists_relIndex_dvd_prime_pow_of_op_le hp.out (N := D ⊓ RootsOfUnityFixer p p) (IsClosed.inter (h2 ▸ isClosed_fixingSubgroup_algEquiv _) (isClosed_fixingSubgroup_algEquiv _)) (isOpen_mono le_sup_left o) le_sup_right
  rw [relIndex_eq_of_forall_exists_mul_mem (H := G ⊔ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)) (N := D ⊓ RootsOfUnityFixer p p) (D := D) inf_le_left fun d u => (m d u).imp fun g r => ⟨mem_sup_left r.1, mul_mem u (le r.1), (mem_fixingSubgroup_iff _).2 fun w v => by
    obtain ⟨j, -, rfl⟩ := z.eq_pow_of_pow_eq_one v
    exact (map_pow (d * g) ζ j).trans (by rw [r.2])⟩] at a
  have c := relIndex_dvd_of_le_left D (le_sup_left : G ≤ G ⊔ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p))
  rw [show G.relIndex D = Module.finrank k K from (Nat.card_eq_of_bijective Φ b).trans (Nat.card_eq_fintype_card.trans (AlgHom.card k K (Qb p)))] at c
  exact le_antisymm le' (relIndex_eq_one.1 (Nat.eq_one_of_dvd_coprimes (((Nat.Prime.coprime_iff_not_dvd hp.out).2 n).pow_left i) a c))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
