import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.ContinuousFunctionals
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.FixedField.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.StableComplement
open Filter Topology IntermediateField ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.SO.S
section
variable {K k Ω : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Field Ω] [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
theorem invariant_map_eq_zero (re : IR.SingleIrreducibleLayer.WeightedBaseAllDimensions) {p : ℕ} [Fact p.Prime] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K k] (hk : ∀ x : Ω, IsAlgebraic K x → ∃ c, algebraMap k Ω c = x) (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K)
    {A : Finset Ω} [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    (ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (c : Continuous ϖ) (G : Subgroup E) (cG : IsClosed (G : Set E)) (φ : E → ℤ_[p]) (cφ : ContinuousOn φ G)
    (ad : ∀ d ∈ G, ∀ d' ∈ G, φ (d * d') = φ d + φ d') (ie : ∀ d ∈ G, IsInertiaAtClosedPoint A (ϖ d) → φ d = 0) (ge : ∀ d ∈ G, ϖ d ∈ Ge _) (S₀ S₁ : Finset Ω)
    (h0 : ∀ s ∈ Ge (adjoin K (A : Set Ω)), (∀ x ∈ S₀, s x = x) → s ∈ G.map ϖ)
    (h1 : ∀ s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω, (∀ x ∈ S₁, s x = x) → ∃ e, ϖ e = s ∧ ∀ d ∈ G, e * d * e⁻¹ ∈ G ∧ φ (e * d * e⁻¹) = φ d) : ∀ d ∈ G, φ d = 0 := by
  classical
  obtain ⟨A', l0, l1⟩ : ∃ A' : Finset Ω, A ⊆ A' ∧ S₀ ⊆ A' := ⟨A ∪ S₀, Finset.subset_union_left, Finset.subset_union_right⟩
  let F := adjoin k (A' : Set Ω)
  have le : adjoin K (A : Set Ω) ≤ F.restrictScalars K := adjoin_le_iff.2 fun x o => subset_adjoin k _ (l0 o)
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_of_algebraMap_comp_eq (E := adjoin K (A : Set Ω)) _ ((algebraMap _ Ω).codRestrict _ fun y => le y.2) fun _ => rfl
  have := hs_gal F
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := { toCompactSpace := inferInstanceAs (CompactSpace ℤ_[p]), toTotallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]) }
  obtain ⟨r, cr, er⟩ : ∃ r : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), Continuous r ∧ ∀ x z, r x z = x z :=
    ⟨galoisHomOfBaseChange fun a => ⟨⟨a.1, le a.2⟩, rfl⟩, continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x, fun _ _ => rfl⟩
  have hr : ∀ x, r x ∈ G.map ϖ := fun x => h0 _ ((hs_mem _).2 fun z o => by
    obtain ⟨a, rfl⟩ := hk z o
    exact (er _ _).trans (x.commutes (algebraMap k F a))) fun z o => (er _ _).trans (x.commutes ⟨z, subset_adjoin k _ (l1 o)⟩)
  obtain ⟨ρ, hρ⟩ := exists_additive_descend_to_image ϖ c G cG φ cφ ad (fun d m e => ie d m (e ▸ isInertiaAtClosedPoint_one A)) r cr hr
  obtain ⟨U, B, u, fx⟩ := exists_finite_fixing_set_fixes_base k Ω pt
  obtain ⟨s, s1, s2, s3⟩ := re k Ω _ F A' ρ ((Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le pt.1 Cardinal.aleph0_le_continuum)) rfl (fun m hm s h => by
    obtain ⟨d, o, e⟩ := hr s
    rw [hρ s d o e, ie d o (isInertiaAtClosedPoint_of_sub_mem l0 m hm _ fun y z a => h y z (by rw [a, e, er])), ofAdd_zero]) p U (A ∪ (S₁ ∪ B)) trivial u (openSubgroup_index_eq_prime_pow_of_isCompact _ (isCompact_range ρ.continuous))
  obtain ⟨t, ht⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := K) A s (fx s s2 fun x o => s1 x (by simp [o])) fun x o => s1 x (Finset.mem_union_left _ o)
  obtain ⟨e, rfl, he⟩ := h1 t fun x o => (ht x).symm.trans (s1 x (by simp [o]))
  have z := MotivicMarkedExtensions.eq_one_of_bw (s3 1 fun g g' a => by
    obtain ⟨d, o, b⟩ := hr g
    rw [mul_one, one_mul, hρ g d o b, hρ g' _ (he d o).1 (by
      rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, b]
      exact AlgEquiv.ext fun x => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, er, er, ← ht, ← ht, a]), (he d o).2])
  intro d o
  let V : Subgroup E := (fixingSubgroup _ (A' : Set Ω)).comap ϖ
  have mv : ∀ e, e ∈ V ↔ ∀ x ∈ A', ϖ e x = x := fun e => mem_fixingSubgroup_iff _
  have := V.quotient_finite_of_isOpen (by convert (isOpen_fixing_finset A').preimage c using 1; exact Set.ext mv)
  obtain ⟨n, n0, -, hn⟩ := V.exists_pow_mem_of_index_ne_zero V.index_ne_zero_of_finite d
  obtain ⟨x, hx⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := k) A' (ϖ (d ^ n)).toRingEquiv (fun a => (hs_mem _).1 (ge _ (G.pow_mem o n)) _ (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algebraMap) ((mv _).1 hn)
  have w := (hρ x _ (G.pow_mem o n) (AlgEquiv.ext fun y => (hx y).trans (er x y).symm)).symm.trans (z _ ⟨x, rfl⟩)
  have pw : ∀ j : ℕ, φ (d ^ j) = j * φ d := fun j => by
    induction j with
    | zero => simpa using ad 1 G.one_mem 1 G.one_mem
    | succ j ih => rw [pow_succ, ad _ (G.pow_mem o j) _ o, ih]; push_cast; ring
  rw [ofAdd_eq_one, pw] at w
  exact (mul_eq_zero.1 w).resolve_left (Nat.cast_ne_zero.2 n0.ne')
end
theorem invariantMaps_of_reduction (re : IR.SingleIrreducibleLayer.WeightedBaseAllDimensions) : FV := by
  intro p _ K _ _ p2 pt Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR cj ij cπ sπ kπ ur P f D hD cf hf d hd
  subst hF hR hD
  by_contra n0
  obtain ⟨l, cl, l0⟩ := exists_continuous_functional_ne_zero (f d) n0
  have nP := P.isNormal'
  have nG : ((Ge (adjoin K (A : Set Ω))).comap π).Normal := (Ge_normal₃ _).comap π
  have cD : IsClosed (((Ge (adjoin K (A : Set Ω))).comap π : Subgroup E) : Set E) := (isClosed_Ge _).preimage cπ
  have fi : ∀ (X Y : Subgroup E), IsOpen (X : Set E) → X.relIndex Y ≠ 0 := fun X Y o => by
    have := X.quotient_finite_of_isOpen o
    have : X.FiniteIndex := ⟨X.index_ne_zero_of_finite⟩
    exact (X.subgroupOf Y).index_ne_zero_of_finite
  have cG : IsClosed (↑((Ge (adjoin K (A : Set Ω))).comap π ⊓ P.toSubgroup) : Set E) := cD.inter P.toOpenSubgroup.isClosed
  obtain ⟨O, o1, o2⟩ := exists_nhds_one_subset_map_of_relIndex π cπ (Ge _) cG (Y := (Ge _).comap π) (by rw [Subgroup.inf_relIndex_left]; exact fi _ _ P.toOpenSubgroup.isOpen)
    (by rw [Subgroup.map_comap_eq_self_of_surjective sπ, Subgroup.relIndex_self]; exact one_ne_zero)
  obtain ⟨S₀, h0⟩ := hs_fin o1
  obtain ⟨W, w1, w2⟩ := exists_nhds_one_subset_map_of_relIndex π cπ ⊤ (X := P.toSubgroup) (Y := ⊤) P.toOpenSubgroup.isClosed (fi _ _ P.toOpenSubgroup.isOpen)
    (by rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 sπ, Subgroup.relIndex_self]; exact one_ne_zero)
  obtain ⟨S₁, h1⟩ := hs_fin w1
  have ci : ContinuousOn (fun d => l (f d)) ↑((Ge (adjoin K (A : Set Ω))).comap π ⊓ P.toSubgroup) := cl.comp_continuousOn cf
  obtain ⟨C, hC⟩ := cG.isCompact.exists_bound_of_continuousOn ci
  obtain ⟨Φ, u, u0, hΦ⟩ := exists_scaling_into_padicInt (p := p) C
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have z := invariant_map_eq_zero (k := algebraicClosure K Ω) re (fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩) pt π cπ _ cG (fun d => Φ (l (f d)))
    (IsInducing.subtypeVal.continuousOn_iff.2 ((continuousOn_const.mul ci).congr fun d m => hΦ _ (hC d m)))
    (fun d m d' m' => PadicInt.ext (by rw [PadicInt.coe_add, hΦ _ (hC _ (mul_mem m m')), hΦ _ (hC d m), hΦ _ (hC d' m'), (hf d m).1 d' m', map_add, mul_add]))
    (fun d m ⟨mm, hm, h⟩ => PadicInt.ext (by
      obtain ⟨e, e1, e2⟩ := ur mm hm (π d) h
      have o : d ∈ j.range ⊔ Subgroup.centralizer (j.range : Set E) := by
        rw [show d = e * (e⁻¹ * d) by group]
        refine mul_mem (Subgroup.mem_sup_right (Subgroup.mem_centralizer_iff.2 ?_)) (Subgroup.mem_sup_left (kπ.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, e1, inv_mul_cancel])))
        rintro _ ⟨q, rfl⟩
        exact (e2 q).symm
      rw [hΦ _ (hC d m), (hf d m).2.2 o]
      simp)) (fun d m => m.1) S₀ S₁ (fun s a b => o2 s (h0 s b) a) fun s a => by
      obtain ⟨e, m, b⟩ := w2 s (h1 s a) trivial
      exact ⟨e, b, fun d o => ⟨⟨nG.conj_mem d o.1 e, nP.conj_mem d o.2 e⟩, by rw [(hf d o).2.1 e m]⟩⟩
  have := hΦ _ (hC d hd)
  rw [z d hd] at this
  exact l0 ((mul_eq_zero.1 this.symm).resolve_left u0)
end ProPGrothendieck.StableComplement
