import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral
import Gln.AnabelianGeometry.CoveringTowers.Surface.Fox

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {D : Type}
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] {π : FreeProP p ι →ₜ* D}

namespace Fox

omit [Fintype ι] [TotallyDisconnectedSpace D] in
theorem exists_submodule (hπ : Function.Surjective π) {N : Subgroup (FreeProP p ι)} [hn : N.Normal]
    (hN : IsClosed (N : Set (FreeProP p ι))) (h : ∀ u ∈ N, π u = 1) :
    ∃ S : Submodule (Iwasawa p D) (ι → Iwasawa p D), (S : Set (ι → Iwasawa p D)) = fox π '' N := by
  let S : AddSubmonoid (ι → Iwasawa p D) :=
    { carrier := fox π '' N
      zero_mem' := ⟨1, N.one_mem, fox_one π⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u * v, N.mul_mem hu hv, fox_mul_of_eq_one π (h u hu) v⟩ }
  refine ⟨⟨S, ?_⟩, rfl⟩
  rintro a _ ⟨v, hv, rfl⟩
  refine Iwasawa.smul_mem_of_isClosed (W := S) (hN.isCompact.image (continuous_fox π)).isClosed
    (fun d => ?_) a
  obtain ⟨u, rfl⟩ := hπ d
  exact ⟨_, hn.conj_mem v hv u, fox_conj π u (h v hv)⟩

variable (π) in
def relations (S : Submodule (Iwasawa p D) (ι → Iwasawa p D)) : Subgroup (FreeProP p ι) where
  carrier := {u | π u = 1 ∧ fox π u ∈ S}
  one_mem' := by simp
  mul_mem' hu hv := ⟨by simp [hu.1, hv.1], fox_mul_of_eq_one π hu.1 _ ▸ S.add_mem hu.2 hv.2⟩
  inv_mem' {u} hu := ⟨by simp [hu.1], fox_inv π u ▸ S.neg_mem (S.smul_mem _ hu.2)⟩

instance relations_normal (S : Submodule (Iwasawa p D) (ι → Iwasawa p D)) : (relations π S).Normal :=
  ⟨fun _ hv u => ⟨by simp [hv.1], fox_conj π u hv.1 ▸ S.smul_mem _ hv.2⟩⟩

omit [Fintype ι] [IsTopologicalGroup D] [CompactSpace D] in
theorem isClosed_relations {S : Submodule (Iwasawa p D) (ι → Iwasawa p D)}
    (hS : IsClosed (S : Set (ι → Iwasawa p D))) : IsClosed (relations π S : Set (FreeProP p ι)) :=
  (Profinite.isClosed_ker π).inter (hS.preimage (continuous_fox π))

omit [Fintype ι] [IsTopologicalGroup D] [CompactSpace D] in
theorem derived_le_relations {S : Submodule (Iwasawa p D) (ι → Iwasawa p D)}
    (hS : IsClosed (S : Set (ι → Iwasawa p D))) : derived π.toMonoidHom.ker 1 ≤ relations π S := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 ?_) (isClosed_relations hS)
  intro u (hu : π u = 1) v (hv : π v = 1)
  exact ⟨by simp [commutatorElement_def, hu, hv],
    by simp [commutatorElement_def, fox_mul, fox_inv, hu, hv]⟩

omit [TotallyDisconnectedSpace D] in
theorem cocycle_eq_zero {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [CompactSpace M] [TotallyDisconnectedSpace M]
    {c : D → FreeProP p ι → M} (hc : Continuous c.uncurry)
    (h : ∀ d u v, c d (u * v) = c d u + c (d * π u) v) {u : FreeProP p ι} (hu : fox π u = 0) (d : D) :
    c d u = 0 := by
  let L : (ι → Iwasawa p D) →L[ℤ_[p]] M :=
    ∑ i, Iwasawa.integral p ⟨(c · (FreeProP.gen p i)), hc.uncurry_right _⟩ ∘L .proj i
  have one (d : D) : c d 1 = 0 := by simpa using h d 1 1
  let U : Subgroup (FreeProP p ι) :=
    { carrier := {u | ∀ d, c d u = L (Iwasawa.of p d • fox π u)}
      one_mem' d := by simp [one]
      mul_mem' {u v} hu hv d := by rw [h, hu, hv, fox_mul, smul_add, map_add, map_mul, mul_smul]
      inv_mem' {u} hu d := by
        rw [fox_inv, smul_neg, map_neg, ← mul_smul, ← map_mul, ← hu, eq_neg_iff_add_eq_zero,
          ← map_inv, ← h, inv_mul_cancel, one] }
  have hU : IsClosed {u | ∀ d, c d u = L (Iwasawa.of p d • fox π u)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_eq (hc.uncurry_left d) <|
      L.continuous.comp ((continuous_fox π).const_smul (Iwasawa.of p d))
  have hgen (i : ι) : FreeProP.gen p i ∈ U := fun d => by
    simp [L, Pi.single_apply, apply_ite, Iwasawa.integral_of]
  simpa [hu] using
    (FreeProP.topologicallyGenerates p ι).mem (U := U) hU (Set.range_subset_iff.2 hgen) u d

theorem eq_one_of_eq_zero {u : FreeProP p ι} (hu : fox π u = 0) : π u = 1 :=
  Iwasawa.of_injective (p := p) <| by rw [map_one, ← sub_eq_zero, ← boundary_fox, hu, map_zero]

theorem map_eq_one_of_commute (hπ : Function.Surjective π) {H : Type} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] [Finite H] (ψ : FreeProP p ι →ₜ* H) (hψ : Function.Surjective ψ)
    (h : ∀ u v, π u = 1 → π v = 1 → Commute (ψ u) (ψ v)) {u : FreeProP p ι} (hu : fox π u = 0) :
    ψ u = 1 := by
  have := IsProP.of_surjective p ψ hψ
  let A := π.toMonoidHom.ker.map ψ.toMonoidHom
  have : A.Normal := .map inferInstance _ hψ
  have : DiscreteTopology (H ⧸ A) := QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨f, hf⟩ : ∃ f : D →ₜ* H ⧸ A, ∀ u, f (π u) = ψ u :=
    ⟨_, Profinite.descend_apply π hπ ((Profinite.quotientMap A).comp ψ) fun u hu =>
      (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩
  obtain ⟨s, hs, hsf⟩ : ∃ s : D → H, Continuous s ∧ ∀ d, (s d : H ⧸ A) = f d :=
    ⟨(fun x : H ⧸ A => x.out) ∘ f, continuous_of_discreteTopology.comp f.continuous,
      fun _ => QuotientGroup.out_eq' _⟩
  let c (d : D) (u : FreeProP p ι) : A :=
    ⟨s d * ψ u * (s (d * π u))⁻¹, (QuotientGroup.eq_one_iff _).1 (by simp [hsf, hf])⟩
  have hc : Continuous c.uncurry := .subtype_mk (by fun_prop) _
  have hmul (d u v) : c d (u * v) = c d u * c (d * π u) v := Subtype.ext (by simp [c, mul_assoc])
  let _ : CommGroup A :=
    { mul_comm := by
        rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
        exact Subtype.ext (h u v hu hv) }
  let _ := padicModule p A
  have : ContinuousSMul ℤ_[p] (Additive A) :=
    ⟨continuous_prod_of_discrete_right.2 fun x => continuous_padicPow_right (H := A) x.toMul⟩
  have : c 1 u = 1 := cocycle_eq_zero (M := Additive A) (c := fun d u => .ofMul (c d u)) hc hmul hu 1
  simpa [c, eq_one_of_eq_zero hu] using this

theorem map_cycle_eq_zero (hπ : Function.Surjective π) {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [CompactSpace M]
    [TotallyDisconnectedSpace M] (q : (ι → Iwasawa p D) →+ M) (hq : Continuous q)
    (h : ∀ u, π u = 1 → q (fox π u) = 0) {v : ι → Iwasawa p D} (hv : boundary π v = 0) : q v = 0 := by
  have hd (u) : q (fox π (Function.surjInv hπ (π u))) = q (fox π u) := by
    have hr : π (Function.surjInv hπ (π u) * u⁻¹) = 1 := by simp [Function.surjInv_eq hπ]
    simpa [h _ hr] using congrArg q (fox_mul_of_eq_one π hr u)
  obtain ⟨δ, hδ⟩ := Iwasawa.exists_integral p ⟨fun d => q (fox π (Function.surjInv hπ d)),
    (Profinite.isQuotientMap_of_surjective π hπ).continuous_iff.2 <|
      (hq.comp (continuous_fox π)).congr fun u => (hd u).symm⟩
  replace hδ (u) : δ (Iwasawa.of p (π u)) = q (fox π u) := (hδ _).trans (hd u)
  have key (a : Iwasawa p D) (u) : δ (a * (Iwasawa.of p (π u) - 1)) = q (a • fox π u) := by
    induction a using Iwasawa.induction_on with
    | closed =>
      exact isClosed_eq (δ.continuous.comp (continuous_mul_const _))
        (hq.comp (continuous_pi fun i => continuous_mul_const (fox π u i)))
    | of d =>
      obtain ⟨t, rfl⟩ := hπ d
      rw [mul_sub_one, ← map_mul, ← map_mul, map_sub, hδ, hδ, fox_mul, map_add, add_sub_cancel_left]
    | add a b ha hb => rw [add_mul, add_smul, map_add, map_add, ha, hb]
  rw [← δ.map_zero, ← hv, boundary_apply, map_sum]
  simp only [key, fox_gen, ← map_sum, ← pi_eq_sum_univ']

theorem map_cycle_mem (hπ : Function.Surjective π) {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M] [CompactSpace M]
    [TotallyDisconnectedSpace M] (q : (ι → Iwasawa p D) →+ M) (hq : Continuous q)
    (S : Submodule ℤ_[p] M) (hS : IsClosed (S : Set M)) (h : ∀ u, π u = 1 → q (fox π u) ∈ S)
    {v : ι → Iwasawa p D} (hv : boundary π v = 0) : q v ∈ S := by
  have hc : Continuous S.mkQ := continuous_quot_mk
  have : CompactSpace (M ⧸ S) := S.mkQ_surjective.compactSpace hc
  have : T2Space (Multiplicative (M ⧸ S)) := inferInstanceAs (T2Space (M ⧸ S))
  have : TotallyDisconnectedSpace (M ⧸ S) :=
    Profinite.totallyDisconnectedSpace_of_surjective (H' := Multiplicative (M ⧸ S))
      ⟨S.mkQ.toAddMonoidHom.toMultiplicative, hc⟩ S.mkQ_surjective
  exact (Submodule.Quotient.mk_eq_zero S).1 <|
    map_cycle_eq_zero hπ (S.mkQ.toAddMonoidHom.comp q) (hc.comp hq)
      (fun u hu => (Submodule.Quotient.mk_eq_zero S).2 (h u hu)) hv

end Fox

theorem exists_fox_eq (hπ : Function.Surjective π) {v : ι → Iwasawa p D} (hv : Fox.boundary π v = 0) :
    ∃ u, π u = 1 ∧ fox π u = v := by
  obtain ⟨S, hS⟩ := Fox.exists_submodule hπ (Profinite.isClosed_ker π) fun _ h => h
  have hc : IsClosed (S : Set (ι → Iwasawa p D)) :=
    hS ▸ ((Profinite.isClosed_ker π).isCompact.image (continuous_fox π)).isClosed
  exact hS.subset <| Fox.map_cycle_mem hπ (.id _) continuous_id (S.restrictScalars ℤ_[p]) hc
    (fun u hu => hS.superset ⟨u, hu, rfl⟩) hv

theorem fox_eq_zero_iff (hπ : Function.Surjective π) (u : FreeProP p ι) :
    fox π u = 0 ↔ u ∈ derived π.toMonoidHom.ker 1 := by
  refine ⟨fun hu => ?_, fun hu => (Fox.derived_le_relations (S := ⊥) isClosed_singleton hu).2⟩
  refine Profinite.mem_of_forall_mem_sup (Subgroup.isClosed_topologicalClosure _) fun N => ?_
  let K := derived π.toMonoidHom.ker 1 ⊔ N.toSubgroup
  have hK : IsOpen (K : Set (FreeProP p ι)) := Subgroup.isOpen_mono le_sup_right N.isOpen
  have := QuotientGroup.discreteTopology hK
  have := K.quotient_finite_of_isOpen hK
  refine (QuotientGroup.eq_one_iff (N := K) u).1 <| Fox.map_eq_one_of_commute hπ _
    (Profinite.quotientMap_surjective K) (fun v w hv hw => ?_) hu
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 <| Subgroup.mem_sup_left <|
    Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hv hw)

theorem exists_fox_eq_smul_iff (hπ : Function.Surjective π) {w : FreeProP p ι} (hw : π w = 1)
    (u : FreeProP p ι) :
    (∃ a : Iwasawa p D, fox π u = a • fox π w) ↔
      u ∈ consequences w ⊔ derived π.toMonoidHom.ker 1 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨S, hS⟩ := Fox.exists_submodule hπ (isClosed_consequences w) fun _ h =>
      consequences_le (Profinite.isClosed_ker π) hw h
    obtain ⟨v, hv, hva⟩ := hS.subset (S.smul_mem a (hS.superset ⟨w, mem_consequences w, rfl⟩))
    rw [← mul_inv_cancel_left v u]
    exact Subgroup.mul_mem_sup hv ((fox_eq_zero_iff hπ _).1 (by simp [fox_mul, fox_inv, hva, ha]))
  · intro hu
    have hS : IsClosed (Submodule.span (Iwasawa p D) {fox π w} : Set (ι → Iwasawa p D)) := by
      rw [Submodule.span_singleton_eq_range]
      exact (isCompact_range (continuous_pi fun i => continuous_mul_const (fox π w i))).isClosed
    have := sup_le (consequences_le (Fox.isClosed_relations (π := π) hS)
      ⟨hw, Submodule.mem_span_singleton_self _⟩) (Fox.derived_le_relations hS) hu
    exact (Submodule.mem_span_singleton.1 this.2).imp fun _ => Eq.symm

theorem exists_fox_eq_smul_iff_mem_derived {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (hπ : Function.Surjective π) {w : FreeProP p ι} (hw : π w = 1)
    {θ : FreeProP p ι →ₜ* E} (hθw : θ w = 1)
    (hθ : θ.toMonoidHom.ker ≤ consequences w ⊔ derived π.toMonoidHom.ker 1) (u : FreeProP p ι) :
    (∃ a : Iwasawa p D, fox π u = a • fox π w) ↔
      θ u ∈ derived (π.toMonoidHom.ker.map θ.toMonoidHom) 1 := by
  have : consequences w ⊔ derived π.toMonoidHom.ker 1 =
      derived π.toMonoidHom.ker 1 ⊔ θ.toMonoidHom.ker :=
    le_antisymm (sup_le (le_sup_of_le_right (consequences_le (Profinite.isClosed_ker θ) hθw))
      le_sup_left) (sup_le le_sup_right hθ)
  rw [exists_fox_eq_smul_iff hπ hw, ← map_derived, this, ← Subgroup.comap_map_eq]
  rfl

end MainClauses.AnabelianReciprocity.Tower
