import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part05

noncomputable section
namespace ProPGrothendieck.SO.S
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SO.G Filter Topology Matrix IntermediateField
open scoped Pointwise
theorem ht_holds : HodgeTateWeightsZeroOne₂ := by
  intro p _ K Ω E _ _ _ _ _ A _ _ _ _ ϖ D hp _ td ⟨c1, c2, c3, c4, _, c6⟩ n μ ι ⟨cμ, P, f, f1, f2, f3⟩ fd
  obtain ⟨X, θ, S, t, tA, tr, θ1, fS, tS, rs, sj⟩ := exists_constant_extension_compatible (A := A) td ι fd
  have : CharZero (adjoin K (A : Set Ω)) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := isGalois_of_isAlgClosed_charZero (adjoin K (A : Set Ω)) Ω
  have wf : ∀ d ∈ D ⊓ P.toSubgroup, ∀ d' ∈ D ⊓ P.toSubgroup, ϖ d = ϖ d' → f d = f d' := fun d a d' b e => by
    have m := mul_mem a (inv_mem b)
    rw [← inv_mul_cancel_right d d', (f3 _ m).1 _ b, (f3 _ m).2.2 (ie_of_valuation_sub_lt_one (.id _) ⊤ (fun _ => trivial) (fun _ _ => trivial) fun z _ => by simp [e]), zero_add]
  have ext : ∀ M M' : Matrix (Fin n) (Fin n) ℚ_[p], (∀ d ∈ D ⊓ P.toSubgroup, M *ᵥ f d = M' *ᵥ f d) → M = M' := fun M M' h => toLin'.injective (LinearMap.ext_on f2 (by rintro _ ⟨d, m, rfl⟩; exact h d m))
  have nm := (inferInstance : (D ⊓ P.toSubgroup).Normal).conj_mem
  have wμ : ∀ e e', ϖ e = ϖ e' → μ e = μ e' := fun e e' k => ext _ _ fun d m => by rw [← (f3 d m).2.1, ← (f3 d m).2.1]; exact wf _ (nm d m e) _ (nm d m e') (by simp [k])
  have μ1 : ∀ d ∈ D ⊓ P.toSubgroup, μ d = 1 := fun d m => ext _ _ fun x o => by
    have := (f3 _ (nm x o d)).1 d m
    rw [inv_mul_cancel_right, (f3 d m).1 x o, add_comm, add_left_inj] at this
    rw [← (f3 x o).2.1, ← this, one_mulVec]
  have f0 : f 1 = 0 := by simpa using (f3 1 (one_mem _)).1 1 (one_mem _)
  let R (s : X.Au) (e : E) := ∀ z, θ (ϖ e z) = s (θ z)
  have uq : ∀ {s e e'}, R s e → R s e' → ϖ e = ϖ e' := fun a b => AlgEquiv.ext fun z => θ.injective ((a z).trans (b z).symm)
  have mu : ∀ {s e s' e'}, R s e → R s' e' → R (s * s') (e * e') := fun a b z => by rw [map_mul]; exact (a _).trans (congrArg _ (b z))
  have iv : ∀ {s e}, R s e → R s⁻¹ e⁻¹ := fun {s e} a z => s.injective (by rw [← a]; simp)
  have lf : ∀ ε > 0, ∃ T : Set X.Ω, T.Finite ∧ (∀ s ∈ X.PointwiseFixingSubgroup T, ∃ e, R s e ∧ ∀ i j, ‖(μ e - 1) i j‖ ≤ ε) ∧ ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), ∃ d ∈ D ⊓ P.toSubgroup, R s d ∧ ∀ i, ‖f d i‖ ≤ ε := fun ε o => by
    have a1 : ∀ᶠ e in 𝓝 (1 : E), ∀ i j, ‖(μ e - 1) i j‖ ≤ ε := eventually_all.2 fun i => eventually_all.2 fun j => (((cμ.sub continuous_const).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa using o)
    have a2 : ∀ᶠ e in 𝓝[↑(D ⊓ P.toSubgroup)] (1 : E), ‖f e‖ ≤ ε := (f1 1 (one_mem _)).norm.eventually_le_const (by simpa [f0] using o)
    obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (a1.and (eventually_nhdsWithin_iff.1 a2)))
    obtain ⟨T, h⟩ := exists_finset_fixing_mem_map_inf_openSubgroup c1 (D := ⊤) isClosed_univ (G := ⊤) (by
      rw [Subgroup.relIndex_top_right, ← MonoidHom.range_eq_map]
      exact have := ϖ.range.quotient_finite_of_isOpen c2; Subgroup.index_ne_zero_of_finite) U.toOpenSubgroup
    obtain ⟨T', h'⟩ := exists_finset_fixing_mem_map_inf_openSubgroup c1 c3 c6 (P.toOpenSubgroup ⊓ U.toOpenSubgroup)
    refine ⟨S ∪ θ '' (T ∪ T'), fS.union ((T.finite_toSet.union T'.finite_toSet).image _), fun s m => ?_, fun s m => ?_⟩
    · obtain ⟨g, k⟩ := rs s (Fx_le_Fx_of_subset Set.subset_union_left m)
      obtain ⟨e, a, rfl⟩ := h g trivial fun x o => θ.injective ((k x).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨x, .inl o, rfl⟩)))
      exact ⟨e, k, (interior_subset (u a.2)).1⟩
    · obtain ⟨g, k⟩ := rs s (Fx_le_Fx_of_subset (Set.subset_union_left.trans Set.subset_union_left) m)
      obtain ⟨e, a, rfl⟩ := h' g (fun x => θ.injective ((k x).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨_, (θ1 ⟨x, mem_algebraicClosure_iff.2 x.2⟩).symm⟩))))
        fun x o => θ.injective ((k x).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inl (.inr ⟨x, .inr o, rfl⟩))))
      exact ⟨e, ⟨a.1, a.2.1⟩, k, fun i => (norm_le_pi_norm _ i).trans ((interior_subset (u a.2.2)).2 ⟨a.1, a.2.1⟩)⟩
  obtain ⟨T₁, g1, g2, g3⟩ := lf 1 one_pos
  obtain ⟨T₀, h0⟩ := exists_finset_fixing_mem_map_inf_openSubgroup c1 c3 c6 P.toOpenSubgroup
  obtain ⟨T, sT, fT, st, -⟩ := exists_finite_superset_stable_Fx_singleton ev_holds₂ hp tr ((g1.union (T₀.finite_toSet.image θ)).insert (θ t))
  simp only [Set.insert_subset_iff, Set.union_subset_iff, ge_iff_le] at sT
  choose! a a1 a2 using fun s (m : s ∈ X.PointwiseFixingSubgroup T) => g2 s (Fx_le_Fx_of_subset sT.2.1 m)
  choose! b b1 b2 b3 using fun s (m : s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => g3 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ sT.2.1) m)
  choose! M hM using fun s (m : s ∈ X.PointwiseFixingSubgroup T) => (⟨1 + of fun i j => ⟨_, a2 s m i j⟩, fun e k => by
    rw [map_add, map_one, wμ _ _ (uq k (a1 s m))]; exact add_sub_cancel 1 (μ (a s))⟩ : ∃ M, ∀ e, R s e → PadicInt.Coe.ringHom.mapMatrix M = μ e)
  choose! F hF using fun s (m : s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => (⟨fun i => ⟨_, b3 s m i⟩, fun d o k => wf _ (b1 s m) _ o (uq (b2 s m) k)⟩ : ∃ F : Fin n → ℤ_[p], ∀ d ∈ D ⊓ P.toSubgroup, R s d → PadicInt.Coe.ringHom ∘ F = f d)
  have i1 : Function.Injective ((PadicInt.Coe.ringHom (p := p)).mapMatrix (m := Fin n)) := Matrix.map_injective Subtype.val_injective
  have i2 : ∀ {x y : Fin n → ℤ_[p]}, (∀ i, (x i).1 = (y i).1) → x = y := fun h => funext fun i => Subtype.ext (h i)
  have l : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup T := Fx_le_Fx_of_subset Set.subset_union_left
  have br := (eventually_stabilizer_fixes_finite_stable_set hp tr fT st).and (A.eventually_all.2 fun x _ => eventually_imp_distrib_left.2 (((ev_holds₂ p X hp).2 _ tr).2.2 (θ x)))
  obtain ⟨H, ν, Θ, o, n1, n2, n3, n4⟩ := homology_quotient_weights_zero_one hp tr br sT.1 (μ := M) ⟨fT, i1 ((hM 1 (one_mem _) 1 fun z => by simp).trans (by simp)), fun s m s' m' => i1 (by
      rw [map_mul, hM _ (mul_mem m m') _ (mu (a1 s m) (a1 s' m')), hM _ m _ (a1 s m), hM _ m' _ (a1 s' m'), map_mul]), fun ε o => (lf ε o).elim fun T' k => ⟨T ∪ T', fT.union k.1, fun s m i j => by
      obtain ⟨e, x, y⟩ := k.2.1 s (Fx_le_Fx_of_subset Set.subset_union_right m)
      have := y i j
      rwa [← hM s (Fx_le_Fx_of_subset Set.subset_union_left m) e x, ← map_one PadicInt.Coe.ringHom.mapMatrix, ← map_sub] at this⟩⟩ F
    (fun d m => ⟨i1 ((hM d (l m) _ (b2 d m)).trans ((μ1 _ (b1 d m)).trans (map_one _).symm)), fun d' m' => i2 (congrFun ((hF _ (mul_mem m m') _ (mul_mem (b1 d m) (b1 d' m')) (mu (b2 d m) (b2 d' m'))).trans (by
      rw [(f3 _ (b1 d m)).1 _ (b1 d' m'), ← hF d m _ (b1 d m) (b2 d m), ← hF d' m' _ (b1 d' m') (b2 d' m')]; rfl))), fun g k => i2 (congrFun ((hF _ ((Fx_union_eq_inf _ _).ge ⟨(X.PointwiseFixingSubgroup T).mul_mem (mul_mem k (l m)) (inv_mem k),
      Fx_Cs_normal.conj_mem _ (Fx_le_Fx_of_subset Set.subset_union_right m) g⟩) _ (nm _ (b1 d m) _) (mu (mu (a1 g k) (b2 d m)) (iv (a1 g k)))).trans (by
      rw [(f3 _ (b1 d m)).2.1, ← hF d m _ (b1 d m) (b2 d m), ← hM g k _ (a1 g k)]; exact funext fun i => (RingHom.map_mulVec _ _ _ i).symm)))⟩)
    (fun ε o => (lf ε o).elim fun T' k => ⟨T ∪ T', fT.union k.1, fun s m i => by
      obtain ⟨d, x, y, z⟩ := k.2.2 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)
      have := z i
      rwa [← hF s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m) d x y] at this⟩) fun V v s m e => by
      obtain ⟨x, y⟩ := not_not.1 v.2.2
      have x := x V ⟨v.1, v.2.1, rfl⟩ s m e
      have m' : s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := (Fx_union_eq_inf _ _).ge ⟨x, Fx_le_Fx_of_subset (Set.subset_insert _ _) m⟩
      refine ⟨x, i2 (congrFun ((hF s m' _ (b1 s m') (b2 s m')).trans ((f3 _ (b1 s m')).2.2 (ie_of_valuation_sub_lt_one θ V (fun c => (θ1 (algebraMap K _ c)).symm ▸ c_mem_valuationSubring v.1 _)
        (fun z o => (em (θ z = 0)).elim (· ▸ zero_mem V) fun q => (V.valuation_le_one_iff _).1 (y z o q V ⟨v.1, v.2.1, rfl⟩).le) fun z o => ?_))))⟩
      have := valuation_sub_placeValue_lt_one v.1 (f := s (θ z)) (e ▸ apply_mem_smul_valuationSubring_iff.2 o)
      rw [← e, ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 m).2 o, e] at this
      rw [b2 s m', ← sub_sub_sub_cancel_right _ _ (X.c (X.ev V (θ z)))]
      exact V.valuation.map_sub_lt this (valuation_sub_placeValue_lt_one v.1 o)
  refine ⟨H, ν, Θ, ⟨(fixingSubgroup _ (T₀ : Set Ω)).comap ϖ, Subgroup.isOpen_of_mem_nhds _ (g := 1) (((c1.tendsto' 1 1 (map_one ϖ)).eventually (T₀.eventually_all.2 fun x _ => FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq x)).mono fun e k x => k x x.2)⟩,
    o, n1, n2, sub_eq_zero.1 ?_, fun e m h k => ?_⟩
  · have : ∀ v ∈ Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)), (Θ * Θ - Θ) *ᵥ (algebraMap _ ℂ_[p] ∘ v) = 0 := fun v m => by
      refine (Submodule.span_le (p := LinearMap.ker (((Θ * Θ - Θ).mulVecLin.restrictScalars ℚ_[p]).comp ((Algebra.linearMap _ _).compLeft _)))).2 ?_ m
      rintro _ ⟨d, m, rfl⟩
      obtain ⟨s, s1, s2⟩ := sj _ (‹D.map ϖ ≤ _› ⟨d, m.1, rfl⟩)
      obtain ⟨N, N0, q⟩ := exists_pow_mem_Fx_of_finite fT (s := s) fun i => st _ (pow_mem (mem_Fx_singleton_iff.2 ((s2 t).symm.trans (congrArg θ ((ϖ d).commutes ⟨t, subset_adjoin _ _ tA⟩)))) i)
      have q : s ^ N ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := (Fx_union_eq_inf _ _).ge ⟨q, (X.PointwiseFixingSubgroup _).pow_mem s1 N⟩
      have w : ∀ i : ℕ, R (s ^ i) (d ^ i) ∧ f (d ^ i) = (i : ℚ_[p]) • f d := fun i => i.rec ⟨fun z => by simp, by simpa using f0⟩ fun i k => by
        rw [pow_succ, pow_succ, (f3 _ (pow_mem m i)).1 d m, k.2, Nat.cast_succ, add_smul, one_smul]; exact ⟨mu k.1 s2, rfl⟩
      refine (Submodule.smul_mem_iff _ (show (N : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.2 N0)).1 ?_
      rw [← (w N).2, ← hF _ q _ (pow_mem m N) (w N).1]
      exact n3 _ q
    exact Matrix.ext fun i j => by simpa [mulVec, dotProduct, Pi.single_apply, apply_ite] using congrFun (this (Pi.single j 1) (f2.ge trivial)) i
  obtain ⟨s, s1, s2, s3⟩ := n4 h
  obtain ⟨d, x, y⟩ := h0 (ϖ (e⁻¹ * a s)) (fun z => show ϖ _ z.1 = z by
    rw [map_mul, map_inv, AlgEquiv.mul_apply]
    refine (ϖ e).symm_apply_eq.2 (θ.injective ((a1 s s1 z).trans ?_))
    have o := mem_algebraicClosure_iff.2 z.2
    have o' := mem_algebraicClosure_iff.2 (IsAlgebraic.algHom ((ϖ e).restrictScalars K).toAlgHom z.2)
    exact (congrArg s (θ1 ⟨_, o⟩)).trans ((c_res_eq_apply_c s _).symm.trans ((congrArg X.c (by rw [s2]; exact (k ⟨_, o⟩ ⟨_, o'⟩ rfl).symm)).trans (θ1 ⟨_, o'⟩).symm))) fun z o => by
    rw [map_mul, map_inv, AlgEquiv.mul_apply, θ.injective ((a1 s s1 z).trans (mem_Fx_iff_forall_apply_eq.1 s1 _ (sT.2.2 ⟨z, o, rfl⟩)))]
    exact (ϖ e).symm_apply_eq.2 (m ⟨z, o⟩).symm
  rw [s3, ← mul_one (μ e), ← μ1 d x, wμ _ _ y, ← map_mul, mul_inv_cancel_left]
  exact (hM s s1 _ (a1 s s1)).symm
end ProPGrothendieck.SO.S
