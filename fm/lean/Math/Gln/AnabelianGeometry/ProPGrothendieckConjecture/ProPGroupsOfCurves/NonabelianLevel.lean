import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.CurveOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.FieldChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open IntermediateField ProPGrothendieck.OpenImageReduction
theorem exists_open_subgroup_comap_eq {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {j : Q →* E} (j1 : Continuous j) (j2 : Function.Injective j) {V : Subgroup Q} (o : IsOpen (V : Set Q)) :
    ∃ R : Subgroup E, IsOpen (R : Set E) ∧ R.comap j = V := by
  obtain ⟨X, x1, x2⟩ := (j1.isClosedEmbedding j2).isInducing.isOpen_iff.1 o
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one x1 (map_one j ▸ x2.ge (one_mem V))
  refine ⟨V.map j ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen, le_antisymm (fun x m => ?_) (Subgroup.map_le_iff_le_comap.1 le_sup_left)⟩
  obtain ⟨_, ⟨y, a, rfl⟩, b⟩ := (mem_sup_openNormalSubgroup_iff U _).1 m
  simpa using mul_mem a (show y⁻¹ * x ∈ V from x2.le (by simpa using u b))
theorem mem_valuationSubring_iff_map_mem {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (s : Ω →+* Ω) (h : ∀ x ∈ V, V.valuation (s x - x) < 1) (z : Ω) : z ∈ V ↔ s z ∈ V := by
  have nu : ∀ z, V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := fun z => by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  refine ⟨fun hz => sub_add_cancel (s z) z ▸ add_mem ((V.valuation_le_one_iff _).1 (h z hz).le) hz, fun hz => by_contra fun hn => ?_⟩
  have h1 : V.valuation z⁻¹ < 1 := (nu _).2 (.inr (by rwa [inv_inv]))
  have h2 := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 h1.le)) h1
  rw [sub_add_cancel, nu, map_inv₀, inv_inv] at h2
  exact h2.elim (fun e => hn ((by simpa using e : z = 0) ▸ zero_mem V)) (· hz)
theorem exists_level_proP_nonabelian {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} (c : Cv L C) (p2 : p ≠ 2)
    (ι : Nonempty (algebraicClosure K Ω →+* AbsoluteGrothendieck.L0.Qb p)) {x y : Ge L} (n : x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} (klJ L C)) : ∃ U : Subgroup (Ge L), IsOpen (U : Set (Ge L)) ∧
      primeSetResidualKernel {p} (klJ L C) ≤ U ∧ ∃ x y : U, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} (U.subtype ⁻¹' klJ L ∅) := by
  have := c.2.2.2.1
  have := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have : (primeSetResidualKernel {p} (klJ L C)).Normal := ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
  obtain ⟨G, _, _, _, _, h, j1, j2, j3⟩ := mvQ this (by rw [primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have k := j3.trans (klP p).symm
  have q : IsStableUnramifiedProPQuotient L C p h := ⟨j1, j2, k.ge, k ▸ normal_map_Nu L C p⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨⟨T, e, r⟩, f⟩ := allCurveTowerCofinalLevels_holds p G K Ω L C h c q
  obtain ⟨V, -, o, -, F, _, _, _, _, _, _, g, a, b, q, -, -, ⟨-, -, g2, -, u⟩, q1, q2, -, -, q3⟩ :=
    f p2 ι k ⟨h x, h y, fun e => n (by simp [← j3, e])⟩ T e r ⊤ isOpen_univ
  obtain ⟨H, _, _, d, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
  obtain ⟨t, ⟨t1, t2, -⟩, -⟩ := u H d (fun i => if (i : ℕ) = 0 then x else y) 1 (by simp)
  obtain ⟨m, d⟩ := IsPGroup.iff_card.1 d
  let w := (Subgroup.topEquiv.symm.toMonoidHom.comp q).comp (h.subgroupComap V)
  have w1 : Continuous w := (q1.comp ((j1.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have w2 : Function.Surjective w := (Subgroup.topEquiv.symm.surjective.comp q2).comp (h.subgroupComap_surjective_of_surjective V j2)
  obtain ⟨x', x1⟩ := w2 (a ⟨0, by omega⟩)
  obtain ⟨y', y1⟩ := w2 (a ⟨1, by omega⟩)
  refine ⟨V.comap h, o.preimage j1, j3 ▸ Subgroup.ker_le_comap h V, x', y', fun v => n ?_⟩
  have w3 : (V.comap h).subtype ⁻¹' klJ L ∅ ⊆ w ⁻¹' {1} := by
    rintro s ⟨O, o1, -, o2⟩
    have : h.subgroupComap V s ∈ q.ker := by
      refine q3.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨⟨O.comap (e : T.KK →+* Ω), fun c => ?_, fun z => o1.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) O fun l => ?_)⟩, fun z => ?_⟩))
      · exact (congrArg (· ∈ O) (e.commutes c)).mpr (o1.2 _ (mem_algebraicClosure_iff.1 c.2))
      · obtain ⟨a, b⟩ := (r.1 _).2 fun s _ => s.1.commutes l
        exact (congrArg (· ∈ O) b).mp (z.ge trivial : a ∈ O.comap (e : T.KK →+* Ω))
      exact (mem_valuationSubring_iff_map_mem O (s.1.1 : Ω →+* Ω) o2 (e z)).trans (iff_of_eq (congrArg (· ∈ O) (r.2 s.1 z).symm))
    exact Subtype.ext this
  simpa [x1, y1, t2, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_of_card_eq_pow d t (t1.isOpen_fiber 1) (klA w w1 w3 v)
theorem isCompleteCurveKernel_constant_extension {K K1 Ω : Type} [Field K] [Field K1] [Field Ω] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [FiniteDimensional K K1] [IsAlgClosed Ω]
    {k E : Type} [Field k] [Algebra K k] [Group E] [TopologicalSpace E] {π : E →* (k ≃ₐ[K] k)} {p : ℕ} {P} {M : IntermediateField K1 Ω} [c : Algebra.IsAlgebraic M Ω]
    {D : Set (ValuationSubring M)} {i : (Ω ≃ₐ[M] Ω) →* E} {e : algebraicClosure K Ω ≃ₐ[K] k} (c1 : M.FG) (d : Algebra.trdeg K1 M = 1)
    (fD : D.Finite) (i1 : Continuous i) (i2 : Function.Surjective i) (i3 : i.ker = (NuS M D P).map (Ge M).subtype)
    (i4 : ∀ (t : Ω ≃ₐ[M] Ω) (x y : algebraicClosure K Ω), (y : Ω) = t x → e y = π (i t) (e x)) : IsCompleteCurveKernel p P π (((NuS M ∅ {p}).map (Ge M).subtype).map i) :=
  have : Algebra.EssFiniteType K1 M := essFiniteType_iff.2 c1
  have : Algebra.EssFiniteType K M := .comp K K1 M
  ⟨Ω, _, _, inferInstance, M.restrictScalars K, c, D, i, e, ⟨essFiniteType_iff.1 this, (trdeg_restrictScalars_eq M).symm.trans d, fD, i1, i2, ((map_NuS_restrictScalars (K := K) M D P).trans i3.symm).symm, i4⟩,
    (congrArg (Subgroup.map i) (map_NuS_restrictScalars (K := K) M ∅ {p})).symm⟩
theorem bl : ExistsLevelOfGenusTwoLE := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm sp Z z ⟨_, ⟨-, x0⟩, _, ⟨-, y0⟩, n⟩
  obtain ⟨K1, Ω, _, _, _, fd, _, _, _, _, _, L, C, e, φ, h, c, f1, f2, h1, h2, h3, f3, -, f5, f6, -⟩ := exists_curve_over_constants fm z
  obtain ⟨⟨p2, pP, -⟩, j1, j2, jk⟩ := fm
  have := c.2.2.2.1
  have := compactSpace_Ge L
  have := (algebraicClosure.isAlgClosure K1 Ω).isAlgClosed
  have := Algebra.IsAlgebraic.trans K K1 (algebraicClosure K1 Ω)
  rw [klE] at h3 f3
  have hn : ∀ s, h s ∈ primeSetResidualKernel {p} {1} ↔ s ∈ primeSetResidualKernel {p} (klJ L C) := fun s => by rw [ProSigmaSurfaceGroups.map_mem_primeSetResidualKernel_iff h h1 h2, h3, ProSigmaSurfaceGroups.primeSetResidualKernel_singleton_of_mem pP]
  have hl : primeSetResidualKernel P (klJ L C) ≤ primeSetResidualKernel {p} (klJ L C) := fun s m => (hn s).1 (by rw [show h s = 1 from h3.ge m]; exact one_mem _)
  obtain ⟨x, rfl⟩ := jk.le x0
  obtain ⟨y, rfl⟩ := jk.le y0
  obtain ⟨x, rfl⟩ := h2 x
  obtain ⟨y, rfl⟩ := h2 y
  obtain ⟨U, o, u, x, y, n⟩ := exists_level_proP_nonabelian c p2 (emb p _ K sp).1 (x := x) (y := y) fun m => n ⟨_, (hn _).2 m, by simp⟩
  obtain ⟨R, o', r⟩ := exists_open_subgroup_comap_eq j1 j2 (V := U.map h) ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (h1.isClosedMap.isQuotientMap h1 h2)).isOpenMap _ o)
  obtain ⟨A, a⟩ := c.1
  obtain ⟨B, M, l, m, -, b⟩ := sh_fld a.symm (R.comap φ) (o'.preimage f1)
  have := hs_alg l
  have := compactSpace_Ge M
  obtain ⟨ρ, r1, r2, r0, r3, -⟩ := klR (C := C) (fun _ => .rfl) (inclusion l : L →+* M) fun _ => rfl
  replace r0 : ∀ t, (ρ t).1 = galoisInclusionHom₂ l t.1 := fun t => AlgEquiv.ext (r0 t)
  obtain rfl : ρ.range = U := SetLike.ext fun s => by
    rw [← Subgroup.comap_map_eq_self (h3.le.trans (hl.trans u)), ← r, Subgroup.mem_comap, Subgroup.mem_comap, f5, ← Subgroup.mem_comap, ← b]
    exact ⟨fun ⟨t, e⟩ => ⟨t, e ▸ (r0 t).symm⟩, fun ⟨t, e⟩ => ⟨⟨t, (e ▸ s.2 : galoisInclusionHom₂ l t ∈ Ge L)⟩, Subtype.ext ((r0 _).trans e)⟩⟩
  obtain ⟨ψ, w⟩ : ∃ ψ : (Ω ≃ₐ[M] Ω) →* R, ∀ s, (ψ s : E) = φ (galoisInclusionHom₂ l s) := ⟨(φ.comp (galoisInclusionHom₂ l)).codRestrict R fun s => b.le ⟨s, rfl⟩, fun _ => rfl⟩
  have w1 : ∀ t : Ge M, (ψ t : E) = j (h (ρ t)) := fun t => by rw [w, f5, r0]
  have w2 : ∀ t : Ge M, ψ t = 1 ↔ ρ t ∈ primeSetResidualKernel P (klJ L C) := fun t => by rw [← h3, MonoidHom.mem_ker, ← map_eq_one_iff j j2, ← w1, OneMemClass.coe_eq_one]
  have kk : ∀ t, ρ t ∈ primeSetResidualKernel {p} (klJ L C) → t ∈ NuS M ∅ {p} := fun t v => (klE M ∅ {p}).ge (klB (J' := klJ M ∅) ρ r1 r2 o u (fun _ u g => klS g.1 rfl u)
    (fun _ z => let ⟨V, a, _, b⟩ := r3.le z; ⟨V, a, id, b⟩) le_rfl v)
  have cu : Continuous (galoisInclusionHom₂ l) := continuous_galois_monoidHom_of_apply_eq _ fun _ _ => rfl
  refine ⟨R, _, o', isCompleteCurveKernel_constant_extension (i := ψ) (e := e) ⟨B, m.symm⟩ ((hs_tr M).trans ((hs_tr L).symm.trans c.2.1)) (klF l ⟨B, m.symm⟩ c.2.2.2.2) ?_ (fun g => ?_) ?_ fun s x y o => ?_, ?_, ?_⟩
  · exact continuous_induced_rng.2 ((f1.comp cu).congr fun s => (w s).symm)
  · obtain ⟨s, v⟩ := f2 g
    obtain ⟨s, rfl⟩ := b.ge (show φ s ∈ R from v ▸ g.2)
    exact ⟨s, Subtype.ext ((w s).trans v)⟩
  · rw [klE]
    refine le_antisymm (fun s v => ?_) (by rintro _ ⟨t, v, rfl⟩; exact (w2 t).2 (klA ρ r1 r3.ge v))
    have g : galoisInclusionHom₂ l s ∈ Ge L := Subgroup.map_subtype_le _ (f3.le (show φ _ = 1 from (w s).symm.trans (congrArg Subtype.val v)))
    exact ⟨⟨s, g⟩, klB ρ r1 r2 o (hl.trans u) (fun _ u g => klS g.1 rfl u) r3.le le_rfl ((w2 ⟨s, g⟩).1 v), rfl⟩
  · rw [f6 (galoisInclusionHom₂ l s) x y o, ← w]; rfl
  · obtain ⟨x, rfl⟩ := ρ.rangeRestrict_surjective x
    obtain ⟨y, rfl⟩ := ρ.rangeRestrict_surjective y
    refine ⟨ψ x, ⟨trivial, jk.ge ⟨_, (w1 x).symm⟩⟩, ψ y, ⟨trivial, jk.ge ⟨_, (w1 y).symm⟩⟩, ?_⟩
    rintro ⟨_, ⟨t, v, rfl⟩, g⟩
    have := mul_mem v (kk _ (hl ((w2 (t⁻¹ * (x * y * x⁻¹ * y⁻¹))).1 (by rw [Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv, inv_mul_eq_one]; simpa using g))))
    rw [mul_inv_cancel_left, klE] at this
    exact n (by simpa using klA (J := ρ.range.subtype ⁻¹' klJ L ∅) (J' := klJ M ∅) ρ.rangeRestrict (r1.subtype_mk _) (fun s ⟨V, a, _, b⟩ => ⟨V, a, id, fun x m => (congrArg (fun z : Ω ≃ₐ[L] Ω => V.valuation (z x - x)) (r0 s)).trans_lt (b x m)⟩) this)
  rintro _ ⟨y, v, rfl⟩
  obtain ⟨s, rfl⟩ := h2 y
  obtain ⟨t, rfl⟩ := u ((hn s).1 v)
  exact ⟨_, ⟨_, ⟨t, kk t ((hn _).1 v), rfl⟩, rfl⟩, w1 t⟩
end ProPGrothendieck.ProPGroupsOfCurves
