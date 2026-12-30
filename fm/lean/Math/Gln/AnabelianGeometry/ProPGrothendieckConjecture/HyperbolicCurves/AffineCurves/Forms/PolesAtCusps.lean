import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.PolesAtCuspsLemmas

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
theorem ne_zero_and_valuation_lt_one_of_pm (ht : Transcendental (Qb p) t) {V : X.ValuationRings} {w w' : X.Ω} (h : IsParameterWithDlog t B V w w') : w ≠ 0 ∧ V.valuation w < 1 ∧ ∀ M : IntermediateField (Qb p) X.Ω, t ∈ M → w ∈ M := by
  rcases h with ⟨v, rfl, -⟩ | ⟨v, m, rfl, -⟩
  · exact ⟨sub_ne_zero.2 fun e => ht (e ▸ isAlgebraic_algebraMap _), valuation_sub_placeValue_lt_one v.1 v.2.1, fun M m => sub_mem m (M.algebraMap_mem _)⟩
  · exact ⟨inv_ne_zero fun e => ht (e ▸ isAlgebraic_zero), (ev_eq_zero_iff_valuation_lt_one v (inv_mem_and_ev_inv_eq_zero_of_notMem v m).1).1 (inv_mem_and_ev_inv_eq_zero_of_notMem v m).2, fun M => inv_mem⟩
theorem eq_zero_on_inertia_of_no_pole (hp : p ≠ 2) {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (Jt : J ≤ X.PointwiseFixingSubgroup {t}) (nB : B.Nonempty) {G : X.Ω} (hG : ChartFunctionCondition t B J G) (z : ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = X.ev V G)
    {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : ∀ w w', IsParameterWithDlog t B V w w' → V.valuation (w' * G) < 1) {s : X.Au} (hs : s ∈ J) (e : s • V = V) : l s = 0 := by
  have sg : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (Jt hs), h.2.2.1 hs⟩
  by_cases c : V ∈ X.PP t Bᶜ
  · exact unipotent_eq_one_iff.1 (h.2.2.2.2.2.2 V c s sg e).2
  obtain ⟨w, w', pm⟩ : ∃ w w', IsParameterWithDlog t B V w w' := by
    by_cases m : t ∈ V
    · exact ⟨_, _, .inl ⟨⟨v, m, not_not.1 fun n => c ⟨v, m, n⟩⟩, rfl, rfl⟩⟩
    · exact ⟨_, _, .inr ⟨v, m, rfl, rfl⟩⟩
  obtain ⟨r, rfl, rr⟩ := exists_rootTower w
  obtain ⟨y, hy, -⟩ := existsUnique_km_of_fixed rr (ne_zero_and_valuation_lt_one_of_pm h.1 pm).1 (mem_Fx_iff_forall_apply_eq.1 ((Fx_adjoin_Qb_eq_Fx_union_Cs {t}).ge sg) _ ((ne_zero_and_valuation_lt_one_of_pm h.1 pm).2.2 _ (IntermediateField.mem_adjoin_simple_self _ t)))
  rw [unipotent_entry_eq_zC_mul_residue ev_holds₂ hv_holds₂ hp h Jt nB hG z pm rr hs e hy, (ev_eq_zero_iff_valuation_lt_one v (hG.2.2 _ _ _ pm)).2 (n _ _ pm)]
  simp
theorem eq_zero_of_sum_mul_ev_eq_zero (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) (m : ∀ i, ∀ V ∈ X.PP t Bᶜ, G i ∈ V) {b : Fin n → ℂ_[p]}
    (h : ∀ V ∈ X.PP t Bᶜ, ∑ i, b i * X.ev V (G i) = 0) : b = 0 := funext fun i => (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ =>
  Fintype.linearIndependent_iff.1 li (fun i => φ (b i)) (eq_zero_of_ev_eq_zero_off_finite ev_holds₂ hp ht hB fun V v => by
    rw [(eval_sum_smul_of_mem v.1 _ fun i => m i V v).2, ← map_zero φ, ← h V v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coe_Qb_eq_algebraMap, mul_comm (b i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]) i
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {A : Cu X Q} {O : OpenSubgroup Q}
theorem class_descends_of_unramified_off_cusps (tg : A.IsProPGroupOfCurve₂) (hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup) {l : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1])
    (i : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ¬ A.IsCuspPlace V → ∀ s ∈ J, s • V = V → l s = 0) : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c ∧ ∀ s ∈ J, c (A.π s) = l s := by
  obtain ⟨M, C, k, g, eJ, id⟩ := tg
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  have su : ∀ s ∈ A.J, ∃ u, ι u = s ∧ k u = A.π s := fun s m => (id s m).imp fun u a => ⟨AlgEquiv.ext fun x => (hι u x).trans (a.1 x).symm, a.2⟩
  have mJ : ∀ u, ι u ∈ A.J := fun u => eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩)
  have pk : ∀ u, A.π (ι u) = k u := fun u => by
    obtain ⟨v, a, b⟩ := id _ (mJ u)
    rw [← b, show v = u from Subtype.ext (AlgEquiv.ext fun x => (a x).symm.trans (hι u x))]
  have mO : ∀ u, k u ∈ O → ι u ∈ J := fun u m => (hJ _).2 ⟨mJ u, (pk u).symm ▸ m⟩
  have o : IsOpen (O.toSubgroup.comap k : Set (ProPGrothendieck.Ge M)) := O.isOpen.preimage g.2.1
  have : CompactSpace (O.toSubgroup.comap k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  let T : O.toSubgroup.comap k → ℂ_[p] := fun u => l (ι u)
  have ad : ∀ a b, T (a * b) = T a + T b := fun a b => (congrArg l (map_mul ι a.1 b.1)).trans (map_mul_eq_add_of_rc_unipotent h (mO _ a.2) (mO _ b.2))
  have tl : Tendsto l (automorphismGermFilter X) (𝓝 0) := by simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_germFilter_one_of_rc h) 0) 1
  have c : Continuous T := fz_con ad (tl.comp (tι.comp (continuous_subtype_val.tendsto' _ _ rfl)))
  obtain ⟨N, n, -, ⟨a, ha⟩, le⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu M C p⟩ O O.isOpen O.one_mem
  have z : ∀ u, k u.1 = 1 → T u = 0 := fun u hu => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => by
    obtain ⟨U, n, o, j, r, b⟩ := fz_core (N := N.comap k) o ((N.index_comap_of_surjective g.2.2.1).trans ha) (fun _ x => le x) ad c e
    refine (b u (Subgroup.mem_sInf.1 (g.2.2.2.le hu) U ⟨n, o, j, fun V v hV s hs => r s fun x => ?_⟩)).le
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have ie : ∀ s, ι s • V = V ↔ ∀ x ∈ V, V.valuation (s.1 x - x) < 1 := fun s => by
      rw [inertia_iff_decomposition v', smul_valuationSubring_eq_iff₂]
      exact forall_congr' fun y => by rw [show ι s y = s.1 y from hι s y]; exact Iff.comm
    have k1 : ∀ s, ι s • V = V → k s = 1 := fun s hs => g.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v hV s ((ie s).1 hs))
    have m : k (x * s * x⁻¹) ∈ O := by simp [k1 s ((ie s).2 hs)]
    refine ⟨m, i (ι x • V) (Pl_smul_valuationSubring v' _) (fun ⟨_, y, y1, y2, y3⟩ => y3 ?_) _ (mO _ m) ?_⟩
    · obtain ⟨w, rfl, f⟩ := su y y1
      have := k1 (x⁻¹ * w * x) (by rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, y2, inv_smul_smul])
      rw [← f]
      simpa [mul_assoc, inv_mul_eq_one] using this
    · rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, (ie s).2 hs])
  have e : ∀ u, k u ∈ O → l (ι (Function.surjInv g.2.2.1 (k u))) = l (ι u) := fun u m => by
    have q : k (u⁻¹ * Function.surjInv g.2.2.1 (k u)) = 1 := by rw [map_mul, Function.surjInv_eq g.2.2.1, map_inv, inv_mul_cancel]
    have q' : k _ ∈ O := q ▸ one_mem O
    have := ad ⟨u, m⟩ ⟨_, q'⟩
    rw [z ⟨_, q'⟩ q, add_zero] at this
    exact (congrArg (fun u => l (ι u)) (mul_inv_cancel_left _ _).symm).trans this
  let κ := k.subgroupComap O.toSubgroup
  have sκ : Function.Surjective κ := k.subgroupComap_surjective_of_surjective _ g.2.2.1
  have cκ : Continuous κ := (g.2.1.comp continuous_subtype_val).subtype_mk _
  refine ⟨fun q => l (ι (Function.surjInv g.2.2.1 q)), ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 ((cκ.isClosedMap.isQuotientMap cκ sκ).continuous_iff.2 (c.congr fun u => (e u u.2).symm)),
    rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩, fun s hs => ?_⟩
  · obtain ⟨a, rfl⟩ := g.2.2.1 a
    obtain ⟨b, rfl⟩ := g.2.2.1 b
    simp only [← map_mul, e _ ha, e _ hb, Pi.one_apply, one_mul]
    exact (e _ (map_mul k a b ▸ mul_mem ha hb)).trans (ad ⟨a, ha⟩ ⟨b, hb⟩)
  · obtain ⟨u, rfl, f⟩ := su s ((hJ s).1 hs).1
    rw [← f]
    exact e u (f ▸ ((hJ _).1 hs).2)
omit [IsTopologicalGroup Q] [T2Space Q] in
theorem form_of_quotient_class_poles_at_cusps (hp : p ≠ 2) {L : IntermediateField (Qb p) X.Ω} (tL : A.t ∈ L) (hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup) {c : Q → ℂ_[p]} (h : IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) fun s => !![1, (c ∘ A.π) s; 0, 1]) :
    ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → X.Ω), (∀ i, A.Lw O.toSubgroup (G i)) ∧ ∀ V ∈ X.PP A.t A.Bᶜ, cr X A.t 1 (c ∘ A.π) V = ∑ i, a i * X.ev V (G i) := by
  obtain ⟨n, a, G, h1, h2, h3⟩ := hv_holds₂ p X hp _ _ _ _ h (Fx_le_Fx_of_subset (by simpa)) A.mp.ne
  obtain ⟨m, b, u, li, hu⟩ := exists_linearIndependent_spanning_subfamily (k := Qb p) a
  have key : ∀ (V : X.ValuationRings) w, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ i, w * G i ∈ V) → (∀ j, w * ∑ i, u i j • G i ∈ V) ∧ ∑ i, a i * X.ev V (w * G i) = ∑ j, a (b j) * X.ev V (w * ∑ i, u i j • G i) := fun V w v k => by
    simp only [Finset.mul_sum, mul_smul_comm]
    refine ⟨fun j => (eval_sum_smul_of_mem v _ k).1, ?_⟩
    simp only [(eval_sum_smul_of_mem v _ k).2, coe_Qb_eq_algebraMap, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hu i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; ring
  refine ⟨m, a ∘ b, fun j => ∑ i, u i j • G i, fun j => ⟨fun s hs => ?_, fun V => ?_, fun V w w' pm => ⟨(key V w' (pl_of_pm_homomorphismSpace pm) fun i => (h1 i).2.2 _ _ _ pm).1 j, or_iff_not_imp_left.2 fun nc => ?_⟩⟩, fun V v => ?_⟩
  · simp only [map_sum, Algebra.smul_def, map_mul, (h1 _).1 s ((hJ s).2 hs), mem_Fx_iff_forall_apply_eq.1 ((hJ s).2 hs) _ (L.algebraMap_mem _)]
  · exact (eval_sum_smul_of_mem V.2.1 _ fun i => (h1 i).2.1 V V.2).1
  · have v := pl_of_pm_homomorphismSpace pm
    obtain ⟨k1, k2⟩ := key V w' v fun i => (h1 i).2.2 _ _ _ pm
    obtain ⟨w0, w1, wL⟩ := ne_zero_and_valuation_lt_one_of_pm h.1 pm
    obtain ⟨⟨y, hy⟩, ⟨s, hs⟩, q⟩ := lp_cg padicSimpson_w0 p X hp L _ tL h.1 (gm_mem_of_rc h) V v
    obtain ⟨y0, q1, q2⟩ := q y hy
    obtain ⟨e, he⟩ := q1 w (wL L tL) w0
    have e0 : 0 < e := by
      rw [he] at w1
      exact (zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 y0)) hy.2.1).1 w1
    lift e to ℕ using e0.le
    obtain ⟨r, rfl, rr⟩ := exists_rootTower w
    have := h3 V r w' pm rr s hs.1 _ hs.2.1 ((q2 _ (wL L tL) e (he.trans (zpow_natCast _ _))).1 s r hs rfl rr)
    rw [k2, Function.comp, not_not.1 fun n => nc ⟨v, s, ((hJ s).1 hs.1).1, hs.2.1, n⟩, ← co_one A.mp, show c (A.π 1) = 0 from unipotent_entry_map_one h, map_natCast] at this
    refine (ev_eq_zero_iff_valuation_lt_one v (k1 j)).1 (Fintype.linearIndependent_iff.1 li (fun j => X.ev V (w' * ∑ i, u i j • G i)) ?_ j)
    rw [← (mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast e0.ne')]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]; rfl
  · simpa [h2 V v] using (key V 1 v.1 fun i => by simpa using (h1 i).2.1 V v).2
end
theorem exists_fin_basis_subset_span {K U : Type} [Field K] [AddCommGroup U] [Module K U] {S : Set U} {n : ℕ} {b : Fin n → U} (h : S ⊆ Submodule.span K (Set.range b)) :
    ∃ (m : ℕ) (e : Fin m → U), (∀ i, e i ∈ S) ∧ Submodule.span K (Set.range e) = Submodule.span K S ∧ LinearIndependent K e :=
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  have := Submodule.finiteDimensional_of_le (Submodule.span_le.2 h)
  ⟨_, Submodule.exists_fun_fin_finrank_span_eq K S⟩
theorem weightsZeroAndOne_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (t2 : T2) : WeightsZeroAndOne₂ := by
  intro p _ X hp Q _ _ _ _ _ _ A tg O
  obtain ⟨-, -, -, -, -, -, -, -, -, -, f1, f3, -, -, ga⟩ := hP
  have su := (ga p X hp Q A tg).1
  have h := co_rc0 A.mp O.toOpenSubgroup
  obtain ⟨-, L, ⟨T, eT⟩, eL, sL, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t (co_sub A.mp O.toSubgroup) h.1 (fun s m => mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (A.mp.ft m.1), h.2.2.1 m⟩) (homomorphismSpace_gm_of_rc h)
  have tL : A.t ∈ L := sL.ge fun s m => mem_Fx_singleton_iff.1 (A.mp.ft m.1)
  obtain ⟨g, gn⟩ := exists_gn_of_fg_of_ne_bot ⟨T, eT⟩ fun e => h.1 (isAlgebraic_Qb_iff_mem_Cs.2 (IntermediateField.mem_bot.1 (e ▸ tL)))
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => eL ▸ Iff.rfl
  have rz : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c → IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) fun s => !![1, (c ∘ A.π) s; 0, 1] := fun c z => eL ▸ affine_matrix_cocycle_comp_openSubgroup A.mp O.toOpenSubgroup z
  have fm := fun c z => form_of_quotient_class_poles_at_cusps (O := O.toOpenSubgroup) hp tL hJ (rz c z)
  rw [← eL] at h
  obtain ⟨⟨n0, G0, sp0⟩, sur⟩ := logarithmic_form_eq_form_of_class hp tL A.mp.ne gn h
  obtain ⟨b, -, hb⟩ := (fv_holds p X hp _ _ L g tL A.mp.ne gn h).2
  simp only [cuspWeight_A] at sur
  rw [← eT, Fx_adjoin_Qb_eq_Fx_union_Cs] at hJ rz h sp0 sur hb
  have Jt : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ≤ X.PointwiseFixingSubgroup {A.t} := fun s m => A.mp.ft ((hJ s).1 m).1
  have lg : ∀ f, A.Lw O.toSubgroup f → ChartFunctionCondition A.t A.B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) f := fun f k => ⟨fun s m => k.1 s ((hJ s).1 m), fun V v => k.2.1 ⟨V, v⟩, fun V w w' pm => (k.2.2 V w w' pm).1⟩
  obtain ⟨n, G, g1, g2, g3⟩ := exists_fin_basis_subset_span (S := {f | A.Lw O.toSubgroup f}) fun f k => sp0 f (lg f k)
  obtain ⟨m, e', e1, e2, li⟩ := exists_fin_basis_subset_span (K := ℂ_[p]) (b := fun i (s : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => b i s) (S := (fun l (s : X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) => l s) '' {l | IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) (fun s => !![1, l s; 0, 1]) ∧
      F0 X l ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), s • V = V → l s = 0}) (by
    rintro _ ⟨l, k, rfl⟩
    obtain ⟨a, ha⟩ := (hb l).1 ⟨k.1, f1 p X hp _ _ _ l k.1 k.2.1⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, funext fun s => Eq.trans (by simp) (ha _ s.2).symm⟩)
  choose e e1 e3 using e1
  obtain rfl := funext e3
  have ez := fun i => f1 p X hp _ _ _ _ (e1 i).1 (e1 i).2.1
  have sp : ∀ l ∈ unipotentHomSpace h, (∀ V ∈ X.PP A.t A.Bᶜ, cr X A.t 1 l V = 0) → ∃ a : Fin m → ℂ_[p], ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), l s = ∑ i, a i * e i s := fun l k z => by
    obtain ⟨r, a, d, d1, d2⟩ := f3 p X hp _ _ _ l k Jt A.mp.ne z
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e2.ge (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨d i, d1 i, rfl⟩)))
    exact ⟨c, fun s q => (d2 s q).trans (by simpa using (congrFun hc ⟨s, q⟩).symm)⟩
  have w0 := fun i => weight_zero_on_whole_group hp h Jt T.finite_toSet (e1 i).1 (e1 i).2.1
  have lin : ∀ {r} (a : Fin r → ℂ_[p]) (d : Fin r → X.Au → ℂ_[p]) l, (∀ i, d i ∈ unipotentHomSpace h) → l ∈ unipotentHomSpace h → l - ∑ i, a i • d i ∈ unipotentHomSpace h ∧
      ∀ V ∈ X.PP A.t A.Bᶜ, cr X A.t 1 (l - ∑ i, a i • d i) V = cr X A.t 1 l V - ∑ i, a i * cr X A.t 1 (d i) V := fun a d l x y => ⟨sub_mem y (sum_mem fun i _ => Submodule.smul_mem _ _ (x i)), fun V v => by
    have := congrFun ((cornerLinearMap (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h).map_sub ⟨l, y⟩ (∑ i, a i • ⟨d i, x i⟩)) ⟨V, v⟩
    simp only [map_sum, map_smul, Pi.sub_apply, Finset.sum_apply] at this
    exact (congrArg (cr X A.t 1 · V) (by simp)).trans this⟩
  have one : ∀ i, ∃ l ∈ unipotentHomSpace h, (∀ V ∈ X.PP A.t A.Bᶜ, cr X A.t 1 l V = X.ev V (G i)) ∧ ∀ᶠ s in nearOneFilter₃ X, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), l (s * g * s⁻¹) = zC p (X.χ s) ^ 1 * X.res s • l g := fun i => by
    obtain ⟨l, k, q⟩ := sur _ (lg _ (g1 i))
    obtain ⟨c, hc⟩ := exists_weight_one_class_with_form t2 hp h T.finite_toSet li w0 sp k fun V v => ⟨(g1 i).2.1 ⟨V, v⟩, q V v⟩
    obtain ⟨x, y⟩ := lin c e l (fun i => (e1 i).1) k
    exact ⟨_, x, fun V v => by simp [y V v, ez _ V v, q V v], by simpa only [pow_one, twistedConstAction_apply] using hc⟩
  choose l l1 l2 l3 using one
  choose E E1 E2 using fun i => class_descends_of_unramified_off_cusps (O := O.toOpenSubgroup) tg hJ (e1 i).1 fun V v _ => (e1 i).2.2 V v
  choose Λ Λ1 Λ2 using fun i => class_descends_of_unramified_off_cusps (O := O.toOpenSubgroup) tg hJ (cuspWeight_A.1 (l1 i)) fun V v nc s => eq_zero_on_inertia_of_no_pole hp (cuspWeight_A.1 (l1 i)) Jt A.mp.ne (lg _ (g1 i)) (l2 i) v fun w w' pm => ((g1 i).2.2 V w w' pm).2.resolve_left nc
  have on : ∀ u ∈ O.toSubgroup, ∃ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), A.π s = u := fun u k => let ⟨s, q, r⟩ := su u; ⟨s, (hJ s).2 ⟨q, r ▸ k⟩, r⟩
  have wv : ∀ k c (d : X.Au → ℂ_[p]), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c → (∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), c (A.π s) = d s) → (∀ᶠ s in nearOneFilter₃ X, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), d (s * g * s⁻¹) = zC p (X.χ s) ^ k * X.res s • d g) →
      A.HasWeight₂ O.toSubgroup k c := fun k c d z x y => ⟨z, nearOne_iff_eventually.2 ((y.and ⟨T, T.finite_toSet, fun _ => id⟩).mono fun s ⟨y, q⟩ κ r u o' => by
    obtain ⟨g, o, rfl⟩ := on u o'
    rw [← (r.2 g ((hJ g).1 o).1).2.2, x g o, x _ (by simpa using inv_conj_mem_fx_union ((X.PointwiseFixingSubgroup T).inv_mem q) o), y g o])⟩
  have cc := fun {l l' : X.Au → ℂ_[p]} => homomorphismSpace_cr_of_rc (l := l) (l' := l') (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h
  refine ⟨m, n, E, Λ, G, g3, fun f => ⟨fun k => g2.ge (Submodule.subset_span k), fun k => ?_⟩, fun i => ⟨wv 0 _ _ (E1 i) (E2 i) (by simpa using w0 i), funext fun V => (cc (E2 i) V.2).trans (ez i V V.2)⟩,
    fun i => ⟨wv 1 _ _ (Λ1 i) (Λ2 i) (l3 i), fun V => (cc (Λ2 i) V.2).trans (l2 i V V.2)⟩, fun c z => existsUnique_of_exists_of_unique ?_ fun a a' x y => ?_⟩
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 k
    refine ⟨fun s q => ?_, fun V => (eval_sum_smul_of_mem V.2.1 _ fun i => (g1 i).2.1 V).1, fun V w w' pm => ?_⟩
    · simp only [map_sum, Algebra.smul_def, map_mul, (g1 _).1 s q, ← c_eq_algebraMap₂, mem_Fx_Cs_iff.1 (h.2.2.1 ((hJ s).2 q))]
    · have v := pl_of_pm_homomorphismSpace pm
      obtain ⟨x, y⟩ := eval_sum_smul_of_mem v a fun i => ((g1 i).2.2 V w w' pm).1
      simp only [Finset.mul_sum, mul_smul_comm]
      refine ⟨x, or_iff_not_imp_left.2 fun nc => (ev_eq_zero_iff_valuation_lt_one v x).1 (y.trans (Finset.sum_eq_zero fun i _ => ?_))⟩
      rw [(ev_eq_zero_iff_valuation_lt_one v ((g1 i).2.2 V w w' pm).1).2 (((g1 i).2.2 V w w' pm).2.resolve_left nc), mul_zero]
  · obtain ⟨r, a, F, x, y⟩ := fm c z
    choose u hu using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (g2.ge (Submodule.subset_span (x i)))
    obtain ⟨k, q⟩ := lin (fun j => ∑ i, a i * u i j) l _ l1 (rz c z)
    obtain ⟨a', ha⟩ := sp _ k fun V v => by
      rw [q V v]
      simp only [y V v, l2 _ V v, ← hu, (eval_sum_smul_of_mem v.1 _ fun i => (g1 i).2.1 ⟨V, v⟩).2, coe_Qb_eq_algebraMap, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, sub_self]
    refine ⟨(a', fun j => ∑ i, a i * u i j), fun o ho => ?_⟩
    obtain ⟨s, hs, rfl⟩ := on o ho
    simp only [E2 _ s hs, Λ2 _ s hs, ← ha s hs]
    simp
  · have k : ∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), (0 - ∑ i, (a.2 - a'.2) i • l i) s = (0 - ∑ i, (a'.1 - a.1) i • e i) s := fun s hs => by
      have := (x _ ((hJ s).1 hs).2).symm.trans (y _ ((hJ s).1 hs).2)
      simp only [E2 _ s hs, Λ2 _ s hs] at this
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      linear_combination -this
    have k2 : a.2 - a'.2 = 0 := eq_zero_of_sum_mul_ev_eq_zero hp h.1 h.2.1 g3 (fun i V v => (g1 i).2.1 ⟨V, v⟩) fun V v => by
      have := cc k v
      rw [(lin _ l 0 l1 (zero_mem _)).2 V v, (lin _ e 0 (fun i => (e1 i).1) (zero_mem _)).2 V v, sub_right_inj] at this
      simpa only [l2 _ V v, ez _ V v, mul_zero, Finset.sum_const_zero] using this
    refine Prod.ext (sub_eq_zero.1 (funext (Fintype.linearIndependent_iff.1 li (a'.1 - a.1) (funext fun s => ?_)))).symm (sub_eq_zero.1 k2)
    rw [k2] at k
    simpa using (k s s.2).symm
end ProPGrothendieck.HyperbolicCurves
