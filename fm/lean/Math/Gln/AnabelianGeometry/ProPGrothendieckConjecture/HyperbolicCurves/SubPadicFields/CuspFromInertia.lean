import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Cusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem exists_open_subgroup_mem_iff_eq_zero {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] {κ κ' μ : G → R} (k1 : IsLocallyConstant κ) (m1 : IsLocallyConstant μ) (k2 : ∀ v w, κ (v * w) = κ v + κ w)
    (m2 : ∀ v w, μ (v * w) = μ v + μ w + κ v * κ' w) : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ v, v ∈ H ↔ κ v = 0 ∧ μ v = 0 := by
  have k0 : κ 1 = 0 := by simpa using k2 1 1
  have m0 : μ 1 = 0 := by simpa [k0] using m2 1 1
  exact ⟨⟨⟨⟨{v | κ v = 0 ∧ μ v = 0}, fun {a b} u v => ⟨by rw [k2, u.1, v.1, add_zero], by simp [m2, u.1, u.2, v.2]⟩⟩, k0, m0⟩,
    fun {a} u => ⟨by simpa [k0, u.1] using (k2 a a⁻¹).symm, by simpa [m0, u.1, u.2] using (m2 a a⁻¹).symm⟩⟩, (k1 {0}).inter (m1 {0}), fun _ => Iff.rfl⟩
theorem isLocallyConstant_and_map_mul_zmod {G : Type} [Group G] [TopologicalSpace G] {m : ℕ} {l : G → ZMod m} (h : CurveSurfaceGroup.IsLocallyConstantCharacter m ⊤ l) : IsLocallyConstant l ∧ ∀ v w, l (v * w) = l v + l w :=
  ⟨h.1.comp_continuous (f := fun v => (⟨v, trivial⟩ : (⊤ : Subgroup G))) (continuous_id.subtype_mk _), fun v w => h.2 v trivial w trivial⟩
theorem exists_open_subgroup_separating_cusp {G : Type} [Group G] [TopologicalSpace G] {n m : ℕ} {x : Fin n → G} {c0 : Fin n} (v1 : CurveSurfaceGroup.Vals p x) (v2 : CurveSurfaceGroup.CupProductNondegenerateAt p x c0)
    {z : Fin m → (⊤ : Subgroup G)} (hz : FreeSys p ⊤ m z) (m2 : 2 ≤ m) {y : G} (hy : y = 1 ∨ ∃ c ≠ c0, y = x c) : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ y ∈ H ∧ x c0 ∉ H := by
  classical
  by_contra! h
  have ch : ∀ {m : ℕ} {l : G → ZMod m}, CurveSurfaceGroup.IsLocallyConstantCharacter m ⊤ l → l y = 0 → l (x c0) = 0 := fun {m l} c e => by
    obtain ⟨H, o, hH⟩ := exists_open_subgroup_mem_iff_eq_zero (κ := 0) (κ' := 0) (IsLocallyConstant.const 0) (isLocallyConstant_and_map_mul_zmod c).1 (by simp) (by simpa using (isLocallyConstant_and_map_mul_zmod c).2)
    exact ((hH _).1 (h H o ((hH _).2 ⟨rfl, e⟩))).2
  by_cases q : ∃ c ≠ c0, x c ≠ y
  · obtain ⟨c, n1, n2⟩ := q
    obtain ⟨l, l1, l2⟩ := (v1 1 (Pi.single c0 1 - Pi.single c 1)).2 (by simp)
    have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
    have := ch l1 (by
      obtain rfl | ⟨d, n3, rfl⟩ := hy
      · simpa using (isLocallyConstant_and_map_mul_zmod l1).2 1 1
      · simp [l2, n3, show d ≠ c from fun e => n2 (e ▸ rfl)])
    simp [l2, n1.symm] at this
  push Not at q
  have hl : ∀ i : Fin m, ∃ l : G → ZMod p, CurveSurfaceGroup.IsLocallyConstantCharacter p ⊤ l ∧ ∀ j, l (z j) = (Pi.single i 1 : Fin m → ZMod p) j := fun i => by
    obtain ⟨l, ⟨l1, l2⟩, -⟩ := hz (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) fun j => .ofAdd ((Pi.single i 1 : Fin m → ZMod p) j)
    exact ⟨fun y => (l ⟨y, trivial⟩).toAdd, ⟨l1.comp _, fun u _ v _ => congrArg Multiplicative.toAdd (map_mul l ⟨u, trivial⟩ ⟨v, trivial⟩)⟩, fun j => congrArg Multiplicative.toAdd (l2 j)⟩
  obtain ⟨κ, k1, k2, k3⟩ : ∃ κ : G → ZMod p, CurveSurfaceGroup.IsLocallyConstantCharacter p ⊤ κ ∧ κ ≠ 0 ∧ κ y = 0 := by
    obtain ⟨a, a1, a2⟩ := hl ⟨0, by omega⟩
    obtain ⟨b, b1, b2⟩ := hl ⟨1, by omega⟩
    by_cases e : a y = 0
    · exact ⟨a, a1, fun f => by simpa [f] using a2 ⟨0, by omega⟩, e⟩
    · refine ⟨fun v => a y * b v - b y * a v, ⟨b1.1.comp₂ a1.1 fun s t => a y * s - b y * t, fun u _ v _ => ?_⟩, fun f => e ?_, by ring⟩
      · simp only [(isLocallyConstant_and_map_mul_zmod a1).2, (isLocallyConstant_and_map_mul_zmod b1).2]; ring
      · simpa [a2, b2, Pi.single_apply, Fin.ext_iff] using congrFun f (z ⟨1, by omega⟩)
  obtain ⟨κ', μ, ⟨-, -, u0, u1⟩, -, u2, u3⟩ := v2 κ k1 k2 fun c => if e : c = c0 then e ▸ ch k1 k3 else q c e ▸ k3
  obtain ⟨H, o, hH⟩ := exists_open_subgroup_mem_iff_eq_zero (isLocallyConstant_and_map_mul_zmod k1).1 u0 (isLocallyConstant_and_map_mul_zmod k1).2 u1
  refine u2 ((hH _).1 (h H o ?_)).2
  obtain rfl | ⟨d, n3, rfl⟩ := hy
  exacts [H.one_mem, (hH _).2 ⟨k3, u3 d n3⟩]
theorem cusp_eq_of_inertia_le {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (hA : Algebra.IsAlgebraic M Ω) {n : ℕ} (hG : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M))
    (na : ∃ x y : Ω ≃ₐ[M] Ω, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (x * y * x⁻¹ * y⁻¹)) {V V' : Place k M} (hV : V ∈ S) {O O' : ValuationSubring Ω} (o : O.comap (algebraMap M Ω) = V.1)
    (h : ∀ γ, CurveSurfaceGroup.Ine V O γ → ∃ δ, CurveSurfaceGroup.Ine V' O' δ ∧ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (δ * γ⁻¹)) : V = V' := by
  classical
  obtain ⟨_, _, _, -⟩ := hG
  have hp : p.Prime := Fact.out
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨⟨ε, hε⟩, ⟨G, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω S
  obtain ⟨hP, hnu⟩ := hP G π hπ
  obtain ⟨γ, hγ⟩ := hnu ε hε V O o
  obtain ⟨δ, hδ, e⟩ := h γ hγ.1
  obtain ⟨γ', hγ'⟩ := hnu ε hε V' O' hδ.1
  rw [← hπ.2.2, map_mul, map_inv, mul_inv_eq_one] at e
  by_contra ne
  have hc : ∀ W : Place k M, ∃ g, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε W g ∧ (W = V → g = γ) ∧ (W = V' → g = γ') := fun W => by
    by_cases h : W = V
    · exact ⟨γ, ⟨O, h ▸ hγ⟩, fun _ => rfl, fun c => absurd (h.symm.trans c) ne⟩
    by_cases h' : W = V'
    · exact ⟨γ', ⟨O', h' ▸ hγ'⟩, fun c => absurd c h, fun _ => rfl⟩
    obtain ⟨P, hP⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p k M Ω ε W hε).1
    obtain ⟨g, hg⟩ := hnu ε hε W P hP
    exact ⟨g, ⟨P, hg⟩, fun c => absurd c h, fun c => absurd c h'⟩
  choose g g1 g2 g3 using hc
  let b : Fin S.card → Place k M := fun c => S.equivFin.symm c
  obtain ⟨v1, v2⟩ := CurveSurfaceGroup.cuspCharacterValues_holds p k M Ω G π S ε _ b (fun c => π (g (b c))) hπ hε
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective,
      fun W => ⟨fun hW => ⟨S.equivFin ⟨W, hW⟩, by simp [b]⟩, by rintro ⟨c, rfl⟩; exact (S.equivFin.symm c).2⟩, fun c => ⟨_, g1 _, IsConj.refl _⟩⟩
  obtain ⟨m, z, hz, -⟩ := CurveSurfaceGroup.curveGroup_freeness_holds p k M Ω G π S hπ ⟨V, hV⟩
  have m2 : 2 ≤ m := not_lt.1 fun h => by
    obtain ⟨x, y, h3⟩ := na
    exact h3 ((hπ.2.2 _).1 (by simp [ProSigmaSurfaceGroups.mul_comm_of_freeSys_lt_two hP hz h (π x) (π y)]))
  obtain ⟨H, h1, h2, h3⟩ := exists_open_subgroup_separating_cusp v1 (CurveSurfaceGroup.cupProductNondegenerate_holds p G _ _ (S.equivFin ⟨V, hV⟩) v2) hz m2 (y := π γ') (by
    by_cases s : V' ∈ S
    · exact .inr ⟨S.equivFin ⟨V', s⟩, fun c => ne (congrArg Subtype.val (S.equivFin.injective c)).symm, by simp only [g3 (b (S.equivFin ⟨V', s⟩)) (by simp [b])]⟩
    · exact .inl ((hπ.2.2 _).2 fun N _ _ _ u => u V' O' γ' s hγ'.1))
  simp only [g2 (b (S.equivFin ⟨V, hV⟩)) (by simp [b])] at h3
  obtain ⟨t, ht⟩ := cutex_exists_isUnif V'
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h1 H.one_mem
  obtain ⟨c, hc⟩ := hP U.toSubgroup U.isOpen inferInstance
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have := QuotientGroup.discreteTopology U.isOpen
  have : NeZero (p ^ c) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) (NeZero.pos (p ^ c))
  have y0 : y ≠ 0 := fun e0 => ht.1 (by simpa [e0, hp.ne_zero] using hy.symm)
  obtain ⟨i, -, hi⟩ := (((hε c).1.map_of_injective (algebraMap k M).injective).map_of_injective (algebraMap M Ω).injective).eq_pow_of_pow_eq_one (ξ := δ y / y)
    (by rw [div_pow, ← map_pow, hy, δ.commutes, ← hy, div_self (pow_ne_zero _ y0)])
  have e1 := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p k M Ω ε V' hε).2.2 O' γ' δ t c i y _ ((QuotientGroup.mk' U.toSubgroup).comp π) hγ' hδ ht hc.dvd
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hπ.1)) hy ((eq_div_iff y0).1 hi).symm
  rw [← map_pow, MonoidHom.comp_apply, e] at e1
  have := hU (QuotientGroup.eq.1 e1)
  exact h3 (H.inv_mem_iff.1 ((H.mul_mem_cancel_right (map_pow π γ' i ▸ H.pow_mem h2 i)).1 this))
theorem mem_iff_mem_of_stabilizer_le {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
    (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) {V V' : ValuationSubring Ω} (pl : IsPlaceTrivialOnConstants K V) (pl' : IsPlaceTrivialOnConstants K V')
    (hC : V.comap (algebraMap L Ω) ∈ C) (h : ∀ u : ProPGrothendieck.Ge L, (∀ z, z ∈ V ↔ u.1 z ∈ V) → ∃ w : ProPGrothendieck.Ge L, (∀ z, z ∈ V' ↔ w.1 z ∈ V') ∧ w * u⁻¹ ∈ NuS L C {p}) {x : Ω} (hx : x ∈ L) : x ∈ V ↔ x ∈ V' := by
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := ⟨L ⊓ algebraicClosure K Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars le, rfl⟩
  have aM : Algebra.IsAlgebraic M Ω := ‹Algebra.IsAlgebraic (M.restrictScalars K) Ω›
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 f
  have : CharZero A := algebraRat.charZero _
  have : CharZero (algebraicClosure A Ω) := algebraRat.charZero _
  have := (algebraicClosure.isAlgClosure A Ω).isAlgClosed
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, -, -, b2, b3, b4⟩ := geometricGroup_comparison p A Ω M C ⟨essFiniteType_iff.1 (.of_comp K A M),
    by rw [← d, hs_tr, hs_tr, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, aM, c⟩
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at na h
  let i : ProPGrothendieck.Ge (M.restrictScalars K) →* (Ω ≃ₐ[CurvesBelowTowersStatements.GeometricFunctionField M] Ω) := MonoidHom.mk' (fun s => ψ.symm ⟨s.1, (hn_ge (K := K) M).le s.2⟩) fun s u =>
    map_mul ψ.symm ⟨s.1, (hn_ge (K := K) M).le s.2⟩ ⟨u.1, (hn_ge (K := K) M).le u.2⟩
  have i1 : ∀ s x, i s x = s.1 x := fun s x => (b2 _ x).symm.trans (congrArg (fun y : ProPGrothendieck.Ge M => y.1 x) (ψ.apply_symm_apply _))
  have i2 : ∀ s, CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (i s) ↔ s ∈ MaxProPUnramifiedKernel (M.restrictScalars K) C p := fun s => by
    rw [← b4, show ψ (i s) = ⟨s.1, (hn_ge (K := K) M).le s.2⟩ from ψ.apply_symm_apply _]
    exact (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).symm.trans ((SetLike.ext_iff.1 (maxProPUnramifiedKernel_restrictScalars_map (K := K) M C p) s.1).symm.trans
      (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge _).subtype_injective (x := s)))
  let P : ∀ V, IsPlaceTrivialOnConstants K V → Place (algebraicClosure A Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) := fun V pl => ⟨V.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField M) Ω), fun z => pl.2 _ ((mem_algebraicClosure_iff.1 z.2).restrictScalars K),
    fun q => pl.1 (top_le_iff.1 fun z _ => ProSigmaSurfaceGroups.mem_valuationSubring_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField M) V (fun w => q.ge trivial) (hA.isAlgebraic z))⟩
  obtain ⟨s, t, na⟩ := na
  have := cusp_eq_of_inertia_le hA hn S ⟨i s, i t, fun q => na ((i2 _).1 (by simpa only [map_mul, map_inv] using q))⟩ (V := P V pl) (V' := P V' pl') ((b3 _).2 hC) (O := V) (O' := V') rfl fun γ hγ => by
    obtain ⟨u, rfl⟩ : ∃ u, i u = γ := ⟨⟨(ψ γ).1, (hn_ge (K := K) M).ge (ψ γ).2⟩, ψ.symm_apply_apply γ⟩
    obtain ⟨w, w1, w2⟩ := h u fun z => i1 u z ▸ hγ.2 z
    exact ⟨i w, ⟨rfl, fun z => (i1 w z).symm ▸ w1 z⟩, by simpa only [map_mul, map_inv] using (i2 _).2 w2⟩
  exact SetLike.ext_iff.1 (congrArg Subtype.val this) (CurvesBelowTowersStatements.geometricFunctionFieldInclusion M ⟨x, hx⟩)
theorem trivialActionPreservesCusps_of_trivialCentraliser (_gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) : TrivialActionPreservesCusps := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP g f d c na τ al sa x hx
  have fx : ∀ u w : ProPGrothendieck.Ge L, w * u⁻¹ ∈ NuS L C P → u.1 x = x → w.1 x = x := fun u w m e => by
    have : w.1 (u.1.symm x) = x := hx _ m
    rwa [u.1.symm_apply_eq.2 e.symm] at this
  refine ⟨fun s m e => ?_, fun V pl hC => ?_⟩
  · obtain ⟨v, w, a, -, b⟩ := sa ⟨s, m⟩
    exact (a x).2.trans (congrArg τ (fx _ w b e))
  obtain ⟨M, le, xM, fM, hM⟩ : ∃ M : IntermediateField K Ω, L ≤ M ∧ x ∈ M ∧ M.FG ∧ ∀ s : Ω ≃ₐ[L] Ω, s x = x → ∀ z ∈ M, s z = z :=
    ⟨L ⊔ K⟮x⟯, le_sup_left, (le_sup_right : K⟮x⟯ ≤ _) (mem_adjoin_simple_self K x), fg_sup f (fg_adjoin_of_finite (Set.finite_singleton x)), fun s e z m =>
      hs_fix s (S := {y | s y = y}) (fun _ => id) z ((sup_le (fun y q => subset_adjoin K _ (s.commutes ⟨y, q⟩)) (adjoin.mono K _ _ (Set.singleton_subset_iff.2 e)) : L ⊔ K⟮x⟯ ≤ adjoin K {y | s y = y}) m)⟩
  have := hs_alg le
  obtain ⟨fD, -, -, kl, -⟩ := kl_main p P K Ω L M le C _ f fM d c rfl
  refine (mem_iff_mem_of_stabilizer_le (p := p) fM (by rw [← d, hs_tr, hs_tr]) fD (sm p P K Ω L C p2 pP g f d c na M le _ fM le_rfl fD).1 pl (V' := V.comap (τ : Ω →+* Ω))
    ⟨fun e => pl.1 (eq_top_iff.2 fun y _ => τ.apply_symm_apply y ▸ (e.ge trivial : τ.symm y ∈ V.comap (τ : Ω →+* Ω))), fun y hy => pl.2 _ ((al y).2 hy)⟩ hC (fun u hu => ?_) xM).symm
  obtain ⟨v, w, a, -, b⟩ := sa ⟨hsU u.1 fun z m => u.1.commutes ⟨z, le m⟩, (hs_mem _).2 ((hs_mem _).1 u.2)⟩
  refine ⟨⟨hsU w.1 (hM _ (fx _ w b (u.1.commutes ⟨x, xM⟩))), (hs_mem _).2 ((hs_mem _).1 w.2)⟩, fun z => (hu (τ z)).trans (iff_of_eq (congrArg (· ∈ V) (a z).2)), ?_⟩
  exact (kl _ _ fun _ => rfl).2 pP (fun s m => hM _ (hx s m)) b
end ProPGrothendieck.HyperbolicCurves
