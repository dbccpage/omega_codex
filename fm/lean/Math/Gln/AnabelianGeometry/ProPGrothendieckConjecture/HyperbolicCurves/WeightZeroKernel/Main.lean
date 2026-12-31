import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {M : IntermediateField (Qb p) X'.Ω} {θ : X'.Ω ≃ₐ[Qb p] X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {C : Set (ValuationSubring M)} {k : ProPGrothendieck.Ge M →* Q} {ι : ProPGrothendieck.Ge M →* X.Au}
theorem fz_down (g : IsProPCurveGroup p C k) (hι : ∀ u x, ι u (θ x) = θ (u.1 x)) (O : OpenSubgroup Q) {T : O.toSubgroup.comap k → ℂ_[p]} (h : ∀ a b, T (a * b) = T a + T b) (c : Continuous T)
    (i : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ u, ι u.1 • V = V → T u = 0) (w : ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ u v, ι v.1 = s * ι u.1 * s⁻¹ → T v = X.res s • T u) :
    ∃ ψ ∈ HodgeTateWeightZeroPart p k O.toSubgroup, ∀ u, ψ ⟨k u.1, u.2⟩ = T u := by
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  have o : IsOpen (O.toSubgroup.comap k : Set (ProPGrothendieck.Ge M)) := O.isOpen.preimage g.2.1
  have : CompactSpace (O.toSubgroup.comap k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨N, n, -, ⟨a, ha⟩, l⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M ⟨g.2.1, g.2.2.1, g.2.2.2.ge, g.2.2.2 ▸ normal_map_Nu M C p⟩ O O.isOpen O.one_mem
  have z : ∀ u, k u.1 = 1 → T u = 0 := fun u hu => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => by
    obtain ⟨U, n, o, j, r, b⟩ := fz_core (N := N.comap k) o ((N.index_comap_of_surjective g.2.2.1).trans ha) (fun _ x => l x) h c e
    refine (b u (Subgroup.mem_sInf.1 (g.2.2.2.le hu) U ⟨n, o, j, fun V v hV s hs => r s fun x => ⟨?_, ?_⟩⟩)).le
    · have : k s = 1 := g.2.2.2.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v hV s hs)
      simp [Subgroup.mem_comap, this]
    · replace v := Pl_Qb_iff_Pl_padic.1 v
      have m : ∀ y, θ y ∈ V.comap (θ.symm : X.Ω →+* X'.Ω) ↔ y ∈ V := fun y => by simp [ValuationSubring.mem_comap]
      refine i (ι x • V.comap (θ.symm : X.Ω →+* X'.Ω)) (Pl_smul_valuationSubring (Pl_iff_ne_top_and_c_mem.2 ⟨fun e => v.1 (eq_top_iff.2 fun y _ => (m y).1 (by rw [e]; trivial)), fun a => ?_⟩) _) _ ?_
      · rw [← show θ (X'.c a) = X.c a from θ.commutes a, m]; exact (Pl_iff_ne_top_and_c_mem.1 v).2 a
      · rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, (smul_valuationSubring_eq_iff₂ (s := ι s) (W := V.comap (θ.symm : X.Ω →+* X'.Ω))).2 (θ.surjective.forall.2 fun y => by
          rw [hι, m, m]; exact ((inertia_iff_decomposition v s.1).1 hs y).symm)])
  let κ := k.subgroupComap O.toSubgroup
  have su : Function.Surjective κ := k.subgroupComap_surjective_of_surjective _ g.2.2.1
  have cκ : Continuous κ := (g.2.1.comp continuous_subtype_val).subtype_mk _
  have e : ∀ u, T (Function.surjInv su (κ u)) = T u := fun u => by
    have := h u (u⁻¹ * Function.surjInv su (κ u))
    rw [mul_inv_cancel_left, z (u⁻¹ * _) (congrArg Subtype.val (show κ _ = 1 by rw [map_mul, Function.surjInv_eq su, map_inv, inv_mul_cancel])), add_zero] at this
    exact this
  obtain ⟨S, f, hS⟩ := w
  refine ⟨T ∘ Function.surjInv su, Submodule.subset_span ⟨(cκ.isClosedMap.isQuotientMap cκ su).continuous_iff.2 (c.congr fun u => (e u).symm), fun a b => ?_,
    (f.image θ.symm).toFinset, fun s hs σ cσ hσ u v a b huv ha hb => ?_⟩, e⟩
  · obtain ⟨a, rfl⟩ := su a
    obtain ⟨b, rfl⟩ := su b
    simp only [Function.comp, ← map_mul, e, h]
  obtain ⟨r, hr, e'⟩ := exists_aut_conj_res_eq θ.symm s
  have e1 : ∀ x, r (θ x) = θ (s x) := fun x => θ.symm.injective (by simp [hr])
  have e2 : ⇑σ = (X'.res s • ·) := UniformSpace.Completion.ext cσ (galoisExtendCompletion_continuous _) fun a =>
    (hσ a _ (c_res_eq_apply_c s a).symm).trans (padicAbsGalois_smul_coe _ a).symm
  rw [← show κ ⟨u, show k u ∈ _ from ha ▸ a.2⟩ = a from Subtype.ext ha, ← show κ ⟨v, show k v ∈ _ from hb ▸ b.2⟩ = b from Subtype.ext hb]
  simp only [Function.comp, e, e2, ← e']
  refine hS r (mem_Fx_iff_forall_apply_eq.2 fun x hx => θ.symm.injective ((hr x).trans (hs _ (by simpa using hx)))) _ _ ?_
  rw [eq_mul_inv_iff_mul_eq]
  exact AlgEquiv.ext (θ.surjective.forall.2 fun x => by simp [e1, hι, huv])
end
theorem fz_of (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (f1 : ProPGrothendieck.HyperbolicCurves.F1) (f3 : ProPGrothendieck.HyperbolicCurves.F3) : ProPGrothendieck.HyperbolicCurves.FZ := by
  intro p _ X hp t B J Q _ _ _ _ _ _ π mp X' M C k θ g id O l z
  classical
  obtain ⟨⟨J', hJ, rc, -⟩, co⟩ := co p X hp t B J Q π mp O
  have rc' : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → IsUnramifiedContinuousRep X t B J' fun s => !![1, l (π s); 0, 1] := fun l z => fz_rc (R := fun ρ => IsUnramifiedContinuousRep X t B J' (ρ ∘ π)) z (rc 2)
  have := g.1.2.2.2.1
  obtain ⟨ι, hι, tι, geo⟩ := exists_geometric_group_hom_aut M θ
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have key : ∀ ψ ∈ HodgeTateWeightZeroPart p k O.toSubgroup, ∃ m, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m ∧ (∀ u : O.toSubgroup, m u = ψ u) ∧ CocycleForm X t B π 1 m = 0 := fun ψ hψ => by
      have ln : ∀ (a : ℂ_[p]) m m', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m' → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (a • m + m') := fun a m m' x y =>
        ⟨x.1, (x.2.1.const_smul a).add y.2.1, rfl, fun u hu v hv => ⟨by simp, by
          simp only [Pi.add_apply, Pi.smul_apply]
          rw [(x.2.2.2 u hu v hv).2, (y.2.2.2 u hu v hv).2]; ring⟩⟩
      induction hψ using Submodule.span_induction with
      | zero => exact ⟨_, ln (-1) l l z z, by simp, by rw [(co 1 l z).2.1 _ _ z]; simp⟩
      | add x y _ _ a b =>
        obtain ⟨m, a, a', a''⟩ := a
        obtain ⟨m', b, b', b''⟩ := b
        exact ⟨_, ln 1 _ _ a b, by simp [a', b'], by rw [(co 1 m a).2.1 _ _ b, a'', b'']; simp⟩
      | smul c x _ a =>
        obtain ⟨m, a, a', a''⟩ := a
        exact ⟨_, ln (c - 1) _ _ a a, fun u => by simp [a']; ring, by rw [(co 1 m a).2.1 _ _ a, a'']; simp⟩
      | mem ψ hψ =>
        obtain ⟨c, a, S, H⟩ := hψ
        obtain ⟨m, hm⟩ : ∃ m : Q → ℂ_[p], ∀ u : O.toSubgroup, m u = ψ u := ⟨fun u => if h : u ∈ O.toSubgroup then ψ ⟨u, h⟩ else 0, fun u => dif_pos u.2⟩
        have zm : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 m := ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 (c.congr fun u => (hm u).symm), rfl, fun u hu v hv =>
          ⟨by simp, by simpa [← hm] using a ⟨u, hu⟩ ⟨v, hv⟩⟩⟩
        refine ⟨m, zm, hm, funext fun V => f1 p X hp t B J' (m ∘ π) (rc' m zm) ⟨θ '' S, S.finite_toSet.image _, fun s hs => ?_⟩ V V.2⟩
        have j := gm_mem_of_rc (rc' m zm)
        refine gm_mono_germ (gm_and_germ j (tendsto_conj_galois_filter s⁻¹ j)) fun γ ⟨x, y⟩ => ?_
        replace y : s * γ * s⁻¹ ∈ J' := by simpa using y
        obtain ⟨u, hu, eu⟩ := id _ ((hJ _).1 x).1
        obtain ⟨v, hv, ev⟩ := id _ ((hJ _).1 y).1
        obtain ⟨r, hr, e⟩ := exists_aut_conj_res_eq θ s
        have := H r (fun x hx => θ.injective ((hr x).trans (mem_Fx_iff_forall_apply_eq.1 hs _ ⟨x, hx, rfl⟩))) (MulSemiringAction.toRingHom _ _ (X'.res r)) (galoisExtendCompletion_continuous _)
          (fun x y e => (padicAbsGalois_smul_coe _ x).trans (congrArg _ (X'.c.injective ((c_res_eq_apply_c _ x).trans e)))) u v ⟨_, ((hJ _).1 x).2⟩ ⟨_, ((hJ _).1 y).2⟩
          (fun x => θ.injective (by rw [← hv, hr, hr, ← hu, ← AlgEquiv.mul_apply, inv_mul_cancel_right]; rfl)) eu ev
        rw [← hm, ← hm, e] at this
        exact this
    obtain ⟨m, zm, hm, b⟩ := key _ H
    rw [← b]
    exact ((co 1 m zm).1 1 l (fun _ _ => rfl) fun u hu => hm ⟨u, hu⟩).symm
  obtain ⟨n, a, e, he, hl⟩ := f3 p X hp t B J' (l ∘ π) (rc' l z) (fun s hs => mp.ft ((hJ s).1 hs).1) mp.ne fun V hV => congrFun H ⟨V, hV⟩
  have := compactSpace_Ge M
  let G := O.toSubgroup.comap k
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (O.isOpen.preimage g.2.1)).isCompact
  let ι' := ι.comp G.subtype
  have t' : Tendsto ι' (𝓝 1) (automorphismGermFilter X) := tι.comp (continuous_subtype_val.tendsto' _ _ rfl)
  have j := gm_mem_of_rc (rc' l z)
  have := (J'.comap ι').quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (t' j))
  let _ := Fintype.ofFinite (G ⧸ J'.comap ι')
  choose T h1 h2 h3 h4 h5 using fun i => fz_up ι' t' (fun u => geo u.1) (he i).1 (he i).2.1 (he i).2.2
  choose ψ hψ eψ using fun i => fz_down g hι O (h1 i) (h2 i) (h3 i) (h4 i)
  have N0 : (Fintype.card (G ⧸ J'.comap ι') : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have al : ∀ u v : G, l (k (u * v).1) = l (k u.1) + l (k v.1) := fun u v => by simpa using (z.2.2.2 _ u.2 _ v.2).2
  have pk : ∀ u : G, ι' u ∈ J' → π (ι' u) = k u.1 := fun u hu => by
    obtain ⟨v, hv, ev⟩ := id _ ((hJ _).1 hu).1
    rw [← ev, show v = u.1 from Subtype.ext (AlgEquiv.ext fun x => θ.injective ((hv x).symm.trans (hι _ x)))]
  have h6 : ∀ᶠ u in 𝓝 (1 : G), ∀ q : G ⧸ J'.comap ι', ι' (q.out⁻¹ * u * q.out) ∈ J' := eventually_all.2 fun q => by
    simp only [map_mul, map_inv]
    exact ((tendsto_conj_galois_filter (ι' q.out)).comp t') j
  rw [← Submodule.smul_mem_iff _ N0]
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (a i) (hψ i)
  funext ⟨q, hq⟩
  obtain ⟨u, rfl⟩ := g.2.2.1 q
  obtain ⟨m, m0, x, y⟩ := fz_near (h6.and (eventually_all.2 h5)) (⟨u, hq⟩ : G)
  have key : ∑ i, a i * T i (⟨u, hq⟩ ^ m) = Fintype.card (G ⧸ J'.comap ι') * l (k ((⟨u, hq⟩ : G) ^ m).1) := by
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => ((hl _ (x q)).symm.trans (congrArg l (pk _ (x q)))).trans
      (fz_cg (H := ⊤) (T := fun u : G => l (k u.1)) (fun u _ v _ => al u v) trivial trivial), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [fz_pow (T := fun u : G => l (k u.1)) al] at key
  simp only [fz_pow (h1 _), mul_left_comm _ (m : ℂ_[p]), ← Finset.mul_sum] at key
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, eψ _ ⟨u, hq⟩]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0) key).symm
end ProPGrothendieck.HyperbolicCurves
