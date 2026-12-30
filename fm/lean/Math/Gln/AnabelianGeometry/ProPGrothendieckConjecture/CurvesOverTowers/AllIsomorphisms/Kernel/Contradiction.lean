import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Kernel.FiniteIndex

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X : HyperbolicCurve} {Z : ClosedCurveField p} {A D : CurveWithCusps Z} {ω ι} (M : tbM n X A ω ι) (p2 : p ≠ 2)
theorem exists_place_not_mem_C (p2 : p ≠ 2) (A : CurveWithCusps Z) : ∃ V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ V ∉ A.C := by
  obtain ⟨S, -, j, t, a, b⟩ := A.lv
  obtain ⟨T, f, h⟩ := A.fin
  obtain ⟨z, o⟩ := (f.image (Z.ev · t)).exists_notMem
  obtain ⟨W, w⟩ := (((ev_holds₂ p Z p2).2 t b).2.1 z).1
  refine ⟨W, w.1, fun m => ?_⟩
  obtain ⟨s, c, d⟩ := h W m
  have q := ev_smul_apply_of_fixes_c w.1 (fun y => mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 c) _ ⟨y, rfl⟩) w.2.1
  rw [mem_Fx_iff_forall_apply_eq.1 (j.le c) t (.inl a)] at q
  exact o ⟨_, d, q.trans w.2.2⟩
include M
theorem open_map_inf_of_fixingSubgroup_le {W : Subgroup X.G} (o : IsOpen (W : Set X.G)) (k : X.T.fixingSubgroup ≤ W) : A.IsCoveringGroup ((Ge X.F ⊓ W).map ι) := by
  obtain ⟨S, f, a⟩ := near_of_eventually_nhds_one M (o.mem_nhds W.one_mem)
  obtain ⟨T, f', b⟩ := (go_geo A).2
  refine ⟨(Subgroup.map_mono inf_le_left).trans M.j.ge, ⟨S ∪ T, f.union f', fun s m => ?_⟩, fun V v c s m r => ?_⟩
  · obtain ⟨g, i, rfl⟩ := M.j.le (b s (Fx_le_Fx_of_subset (by grind) m))
    exact ⟨g, ⟨i, a _ (Fx_le_Fx_of_subset (by grind) m) g rfl⟩, rfl⟩
  obtain ⟨g, i, rfl⟩ := M.k.le (Subgroup.mem_sInf.2 fun H h => h.2.2 V v c s m r)
  exact ⟨g, ⟨(res_eq_one_iff_mem_geometric M g).1 (res_eq_one_of_mem_J m), k i⟩, rfl⟩
theorem eventually_exists_mul_mem_Fx_inf_stabilizer {H : Subgroup Z.Au} (h : PadicSimpsonCocycles.AutomorphismCondition Z (· ∈ H)) {S : Set Z.Ω} (f : S.Finite) {V : Z.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∀ᶠ g in 𝓝 1, ∃ u ∈ H, u * ι g ∈ Z.PointwiseFixingSubgroup S ⊓ MulAction.stabilizer _ V := by
  obtain ⟨T, f', b⟩ := h
  obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer v (f.union f')
  filter_upwards [(eventually_all_finite f').2 fun y _ => lyingOver_hom_eventually_apply_eq M 1 y, ((continuous_res_comp_lyingOver_hom M).tendsto' 1 1 (map_one _)).eventually (U.isOpen.mem_nhds U.one_mem)] with g a c
  obtain ⟨d, d1, d2, d3⟩ := u _ c
  have e : ι g ∈ Z.PointwiseFixingSubgroup T := mem_Fx_iff_forall_apply_eq.2 (by simpa using a)
  have r : Z.res (d * (ι g)⁻¹) = 1 := by rw [map_mul, map_inv, d3]; exact mul_inv_cancel _
  refine ⟨d * (ι g)⁻¹, b _ (mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 (mul_mem (Fx_le_Fx_of_subset Set.subset_union_right d1) (inv_mem e)) x) (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 r) x)), ?_⟩
  rw [inv_mul_cancel_right]
  exact ⟨Fx_le_Fx_of_subset Set.subset_union_left d1, d2⟩
include p2
theorem exists_class_conj_invariant_near_extending (nr : HyperbolicCurves.HoldsNearIdentity₃ Z (· ∈ ι.range)) {P : Subgroup X.G} [nP : P.Normal] (o : IsOpen (P : Set X.G)) (l : A.IsCoveringWithSameCusps D) (j : D.J = (Ge X.F ⊓ P).map ι) {ε : X.G → ℤ_[p]} (a : ∀ x ∈ P, ∀ y ∈ P, ε (x * y) = ε x + ε y)
    (c : Tendsto ε (𝓝 1) (𝓝 0)) (k : ∀ x ∈ X.T.fixingSubgroup, x ∈ P ∧ ε x = 0) : ∃ e, D.IsPadicClass p e ∧ (HyperbolicCurves.HoldsNearIdentity₃ Z fun g => cj ℤ_[p] g e = e) ∧ ∀ x ∈ Ge X.F ⊓ P, e (ι x) = ε x := by
  have nG := Ge_normal₃ X.F
  obtain ⟨e, e1, e2⟩ : ∃ e : Z.Au → ℤ_[p], (∀ s ∉ D.J, e s = 0) ∧ ∀ x ∈ Ge X.F ⊓ P, e (ι x) = ε x := ⟨Set.indicator D.J (ε ∘ Function.invFun ι), fun s m => Set.indicator_of_notMem m _, fun x m => by
    rw [Set.indicator_of_mem (show ι x ∈ (D.J : Set Z.Au) from j.ge ⟨x, m, rfl⟩), Function.comp_apply, Function.leftInverse_invFun (lyingOver_hom_injective M)]⟩
  have z := (k 1 (one_mem _)).2
  have iv : ∀ x ∈ P, ε x⁻¹ = -ε x := fun x m => eq_neg_of_add_eq_zero_left (by rw [← a _ (inv_mem m) x m, inv_mul_cancel, z])
  refine ⟨e, Hz_iff₂.2 ⟨fun s u t v => ?_, e1, fun m => ?_⟩, nearOne_mono (nearOne_inter (nearOne_inter nr (near_of_eventually_nhds_one M (o.mem_nhds P.one_mem))) (levelsRanksParameters_holds p Z p2 D).2.2.1) ?_, e2⟩
  · obtain ⟨x, u', rfl⟩ := j.le u
    obtain ⟨y, v', rfl⟩ := j.le v
    rw [← map_mul, e2 _ ((Ge X.F ⊓ P).mul_mem u' v'), e2 x u', e2 y v', a x u'.2 y v'.2]
  · let W : Subgroup X.G := ⟨⟨⟨{x ∈ P | (p : ℤ_[p]) ^ m ∣ ε x}, fun u v => ⟨mul_mem u.1 v.1, a _ u.1 _ v.1 ▸ dvd_add u.2 v.2⟩⟩, one_mem _, z ▸ dvd_zero _⟩, fun u => ⟨inv_mem u.1, iv _ u.1 ▸ u.2.neg_right⟩⟩
    have w : IsOpen (W : Set X.G) := W.isOpen_of_mem_nhds (g := 1) (((c.eventually ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m {0}).mem_nhds (map_zero (PadicInt.toZModPow m)))).and (o.mem_nhds P.one_mem)).mono fun x u => ⟨u.2, toZModPow_eq_zero_iff_dvd.1 u.1⟩)
    refine ⟨_, (((levelsRanksParameters_holds p Z p2 A).2.1 D l).2.2.2.2 _).2 ⟨open_map_inf_of_fixingSubgroup_le M w fun x u => ⟨(k x u).1, (k x u).2 ▸ dvd_zero _⟩, (Subgroup.map_mono (inf_le_inf_left _ (show W ≤ P from fun _ u => u.1))).trans j.ge⟩, ?_⟩
    rintro _ ⟨x, u, rfl⟩
    exact e2 x ⟨u.1, u.2.1⟩ ▸ u.2.2
  rintro _ ⟨⟨⟨g, rfl⟩, b⟩, d⟩
  have b := b g rfl
  funext s
  change e ((ι g)⁻¹ * s * ι g) = e s
  by_cases m : s ∈ D.J
  · obtain ⟨x, u, rfl⟩ := j.le m
    rw [← map_inv, ← map_mul, ← map_mul, e2 _ ⟨nG.conj_mem' x u.1 g, nP.conj_mem' x u.2 g⟩, e2 x u, a _ (mul_mem (inv_mem b) u.2) g b, a _ (inv_mem b) x u.2, iv g b]; ring
  rw [e1 s m, e1 _ (mt (classModule_conj_mem_J_iff d).1 m)]
theorem false_of_ker_le_topologicalClosure_sup_fixingSubgroup (ze : PadicCharacterExistence) (tt : CurvesOverTowers.TT) (iv : PointsGiveOneSection) (gr : CurvesOverTowers.FixedClassCoveringFamily) (nr : HyperbolicCurves.HoldsNearIdentity₃ Z (· ∈ ι.range)) (F : X.G →* padicAbsGaloisGroup p) (c : Continuous F) (k : X.T.fixingSubgroup ≤ F.ker) (o : IsOpen ((Ge X.F).map F : Set (padicAbsGaloisGroup p)))
    (T : Finset X.G) (t : ∀ x ∈ T, F x = 1) (g : F.ker ≤ (Subgroup.closure T ⊔ X.T.fixingSubgroup).topologicalClosure) : False := by
  classical
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have nG := Ge_normal₃ X.F
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  have : X.T.fixingSubgroup.Normal := (Subgroup.ext (restrictionHom_eq_one_iff_mem_fixingSubgroup q) : r.ker = _) ▸ r.normal_ker
  obtain ⟨N, E, n1, n2, _, ⟨δ, d1, rfl⟩, σ, τ, d2, d3⟩ := ze p p2 ⟨_, o⟩
  obtain ⟨η, h1, h2⟩ : ∃ η : padicAbsGaloisGroup p → ℤ_[p], (∀ x : N, η x = (E x).toAdd) ∧ Tendsto η (𝓝 1) (𝓝 0) := by
    refine ⟨Subtype.val.extend (fun x : N => (E x).toAdd) 0, fun x => Subtype.val_injective.extend_apply _ _ x, ?_⟩
    rw [← show map Subtype.val (𝓝 (1 : N)) = 𝓝 1 from N.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : N), tendsto_map'_iff, Function.extend_comp Subtype.val_injective]
    exact (continuous_toAdd.comp n2).tendsto' 1 0 (by simp)
  have ad : ∀ x ∈ N.toSubgroup, ∀ y ∈ N.toSubgroup, η (x * y) = η x + η y := fun x a y b => (h1 (⟨x, a⟩ * ⟨y, b⟩)).trans (by rw [map_mul, toAdd_mul, ← h1, ← h1])
  have z : η 1 = 0 := by simpa using ad 1 (one_mem _) 1 (one_mem _)
  have nN : N.toSubgroup.Normal := inferInstance
  have oP : IsOpen (N.toSubgroup.comap F : Set X.G) := N.isOpen.preimage c
  have kP : ∀ x, F x = 1 → x ∈ N.toSubgroup.comap F := fun x m => show F x ∈ N.toSubgroup from m ▸ one_mem _
  obtain ⟨D, l, j⟩ := (levelsRanksParameters_holds p Z p2 A).1 _ (open_map_inf_of_fixingSubgroup_le M oP fun x m => kP x (k m))
  have tF := h2.comp (c.tendsto' 1 1 (map_one F))
  obtain ⟨e₀, a1, a2, a3⟩ := exists_class_conj_invariant_near_extending M p2 nr oP l j (ε := fun x => η (F x)) (fun x a y b => by rw [map_mul, ad _ a _ b]) tF fun x m => ⟨kP x (k m), by rw [show F x = 1 from k m, z]⟩
  obtain ⟨e, b1, b2, b3⟩ := exists_class_conj_invariant_near_extending M p2 nr oP l j (ε := fun x => η ((F δ)⁻¹ * F x * F δ) - η (F x)) (fun x a y b => by
    rw [map_mul, ad _ a _ b, show (F δ)⁻¹ * (F x * F y) * F δ = (F δ)⁻¹ * F x * F δ * ((F δ)⁻¹ * F y * F δ) by group, ad _ (nN.conj_mem' _ a _) _ (nN.conj_mem' _ b _)]; ring)
    (sub_self (0 : ℤ_[p]) ▸ (h2.comp (((c.const_mul (F δ)⁻¹).mul_const (F δ)).tendsto' 1 1 (by rw [map_one, mul_one, inv_mul_cancel]))).sub tF) fun x m => ⟨kP x (k m), by simp [show F x = 1 from k m]⟩
  obtain ⟨V, v, vC⟩ := exists_place_not_mem_C p2 A
  obtain ⟨U₀, S, l₀, fS, big⟩ := gr p Z p2 D e b1 b2 V (((levelsRanksParameters_holds p Z p2 A).2.1 D l).2.1 M.hy) (fun o => by
    obtain ⟨x, m, r⟩ := n1 σ.2
    have := b3 x ⟨m, show F x ∈ N.toSubgroup from r ▸ σ.2⟩
    rw [o, r, d2, h1, h1, eq_comm] at this
    exact d3 (Multiplicative.toAdd.injective (sub_eq_zero.1 this)).symm) v
  obtain ⟨S₁, f₁, s₁⟩ := nearOne_inter (nearOne_inter (nearOne_inter (iv p Z p2 D e₀ a1 a2 V _ v (Pl_smul_valuationSubring v (ι δ)⁻¹)) (near_of_eventually_nhds_one M (oP.mem_nhds (one_mem _)))) (nearOne_inter b2 (levelsRanksParameters_holds p Z p2 U₀).2.2.1)) (R' := (· ∈ Z.PointwiseFixingSubgroup S)) ⟨S, fS, fun _ => id⟩
  generalize hG : Z.PointwiseFixingSubgroup S₁ ⊓ MulAction.stabilizer _ V = G
  have m1 : ∀ d ∈ G, d ∈ Z.PointwiseFixingSubgroup S₁ ∧ d • V = V := fun d m => hG.ge m
  have nb := fun H h => hG ▸ eventually_exists_mul_mem_Fx_inf_stabilizer M (H := H) h f₁ v
  have k0 : ∀ x, ι x ∈ G → η ((F δ)⁻¹ * F x * F δ) - η (F x) = 0 := fun x m => by
    obtain ⟨⟨⟨u, w⟩, -⟩, -⟩ := s₁ _ (m1 _ m).1
    have w : F x ∈ N.toSubgroup := w x rfl
    have y : δ⁻¹ * (x * δ * x⁻¹) ∈ Ge X.F ⊓ N.toSubgroup.comap F := ⟨(Ge X.F).mul_mem ((Ge X.F).inv_mem d1) (nG.conj_mem δ d1 x), show F _ ∈ N.toSubgroup by
      simpa only [map_mul, map_inv, mul_assoc] using mul_mem (nN.conj_mem' _ w (F δ)) (inv_mem w)⟩
    have := u (m1 _ m).2 _ (j.ge ⟨_, y, rfl⟩) (by simp [mul_smul, (m1 _ m).2])
    rw [a3 _ y] at this
    rw [show (F δ)⁻¹ * F x * F δ = F (δ⁻¹ * (x * δ * x⁻¹)) * F x by simp [mul_assoc], ad _ y.2 _ w, this, zero_add, sub_self]
  have n₀ : ∀ d ∈ G, ∀ u ∈ U₀.J, d * u * d⁻¹ ∈ U₀.J := fun d m u => ((s₁ d (m1 d m).1).1.2.2.1 u).2
  obtain ⟨B, hB⟩ := encard_open_zmod_two_characters_le tt p2 F c (Subgroup.isOpen_mono (Subgroup.map_le_range _ _) o) _ T t g ((normalizedSubgroupProduct _ G n₀).comap ι) (Subgroup.isOpen_of_mem_nhds _ (nb _ (go_geo U₀).2))
  obtain ⟨i, U, l₁, u₁, le⟩ := big (B + 1)
  have n₁ : ∀ d ∈ G, ∀ u ∈ U.J, d * u * d⁻¹ ∈ U.J := fun d m u a => (u₁ _).2 ⟨n₀ d m u ((u₁ u).1 a).1,
    (show e (d * u * d⁻¹) = e u from (congrArg e (by rw [inv_inv])).trans (congrFun (s₁ _ (m1 _ (inv_mem m)).1).1.2.1 u)) ▸ ((u₁ u).1 a).2⟩
  have lA := hz_le p2 l l₁
  generalize hH : {h : Z.Au → ZMod 2 | U.IsHomExtendedByZero (pure 0) h ∧ ∀ g ∈ Z.PointwiseFixingSubgroup S, g • V = V → cj (ZMod 2) g h = h} = H at le
  have : ∀ h ∈ H, ∃ φ : normalizedSubgroupProduct U.J G n₁ →* Multiplicative (ZMod 2), ∀ x : normalizedSubgroupProduct U.J G n₁, ∀ u ∈ U.J, u * x ∈ G → φ x = .ofAdd (h u) := fun h m =>
    have m := hH.ge m
    exists_zmod_two_hom_normalizedSubgroupProduct n₁ m.1.1 (fun d a u => (congrArg h (by rw [inv_inv])).trans (congrFun (m.2 _ (s₁ _ (m1 _ (inv_mem a)).1).2 (m1 _ (inv_mem a)).2) u)) fun u a b =>
      (m.1.2.2 {0} rfl).elim fun W w => w.2 u (w.1.2.2 V v (lA.2 ▸ vC) u a (m1 u b).2)
  choose! φ hφ using this
  have jm : ∀ x, ι x ∈ U.J → (ι x)⁻¹ * ι x ∈ G := fun x _ => by rw [inv_mul_cancel]; exact one_mem _
  refine absurd (le.trans ((Set.encard_le_encard_of_injOn (f := fun h => (φ h).comp (ι.subgroupComap _)) (fun h m => ?_) fun h m h' m' y => funext fun s => ?_).trans
    (hB ((normalizedSubgroupProduct _ G n₁).comap ι) (fun x a => a.imp fun u b => ⟨((u₁ u).1 b.1).1, b.2⟩) (Subgroup.isOpen_of_mem_nhds _ (nb _ (go_geo U).2)) ?_))) (by norm_cast; omega)
  · obtain ⟨W, w, w'⟩ := (hH.ge m).1.2.2 {0} rfl
    refine ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) (((continuous_subtype_val.tendsto _).eventually (nb W w.2.1)).mono fun x ⟨u, a, b⟩ => (hφ h m ⟨_, x.2⟩ u (w.1 a) b).trans (congrArg _ (w' u a))), fun x a => ?_⟩
    have b : ι x ∈ W := Subgroup.mem_sInf.1 (M.k.ge ⟨x, a, rfl⟩) W ((((levelsRanksParameters_holds p Z p2 A).2.1 U lA).2.2.2.2 W).1 w).1
    exact ⟨⟨x, _, inv_mem (w.1 b), jm x (w.1 b)⟩, (hφ h m _ _ (inv_mem (w.1 b)) (jm x (w.1 b))).trans (congrArg _ (w' _ (inv_mem b))), rfl⟩
  · by_cases a : s ∈ U.J
    · obtain ⟨x, -, b⟩ := M.j.le (lA.1.1 (inv_mem a))
      obtain rfl : s = (ι x)⁻¹ := by rw [b, inv_inv]
      have d := jm x (inv_mem_iff.1 a)
      exact (hφ h m ⟨_, _, a, d⟩ _ a d).symm.trans ((DFunLike.congr_fun y ⟨x, _, a, d⟩).trans (hφ h' m' ⟨_, _, a, d⟩ _ a d))
    rw [(hH.ge m).1.2.1 s a, (hH.ge m').1.2.1 s a]
  rintro x ⟨a, u, b, d⟩
  obtain ⟨w, y, rfl⟩ := j.le (l₀.1.1 b)
  have := k0 (w * x) (by rwa [map_mul])
  rw [map_mul, show F x = 1 from a, mul_one, ← b3 w y] at this
  exact ⟨_, (u₁ _).2 ⟨b, this ▸ dvd_zero _⟩, d⟩
end ProPGrothendieck.CurvesOverTowers
