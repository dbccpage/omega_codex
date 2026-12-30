import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Ramification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.KernelField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

theorem comm_of_generators_mem_commuting_set {g n : ℕ} {α β : Fin g → G} {x : Fin n → G} (hP : ProP p G) (h : CurveSurfaceGroup.Pre p α β x) (A : Set G)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u) (ha : ∀ i, α i ∈ A) (hb : ∀ i, β i ∈ A) (hx : ∀ c, x c ∈ A) (u v : G) :
    u * v = v * u := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({(u * v)⁻¹ * (v * u)}ᶜ : Set G))
    isOpen_compl_singleton (fun e => hne (inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm))
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨e, he⟩ := hP N.toSubgroup N.isOpen inferInstance
  have hp : IsPGroup p (G ⧸ N.toSubgroup) := IsPGroup.of_card he
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  let q : G →* G ⧸ N.toSubgroup := QuotientGroup.mk' _
  have hq : IsLocallyConstant q := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have key : ∀ y : G, (∀ w ∈ A, q y * q w = q w * q y) → ∀ w, q y * q w = q w * q y := fun y hy w => by
    have h1 : ∀ w ∈ A, ((MulAut.conj (q y)).toMonoidHom.comp q) w = q w := fun w hw => by
      show q y * q w * (q y)⁻¹ = q w
      rw [hy w hw, mul_inv_cancel_right]
    have h2 := ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h hp ((MulAut.conj (q y)).toMonoidHom.comp q) q (hq.comp (MulAut.conj (q y))) hq
      (fun i => h1 _ (ha i)) (fun i => h1 _ (hb i)) (fun i => h1 _ (hx i))
    have h3 : q y * q w * (q y)⁻¹ = q w := DFunLike.congr_fun h2 w
    exact mul_inv_eq_iff_eq_mul.1 h3
  have h4 := key u (fun w hw => (key w (fun w' hw' => by rw [← map_mul, hA w hw w' hw', map_mul]) u).symm) v
  rw [← map_mul, ← map_mul] at h4
  exact hN (QuotientGroup.eq.1 h4) rfl

theorem comm_of_genus_le_one_of_punctures_trivial {g n : ℕ} {α β : Fin g → G} {x : Fin n → G} (hP : ProP p G) (h : CurveSurfaceGroup.Pre p α β x) (hg : g ≤ 1)
    (hx : ∀ c, x c = 1) (u v : G) : u * v = v * u := by
  interval_cases g
  · exact comm_of_generators_mem_commuting_set hP h {1} (by simp) (fun i => i.elim0) (fun i => i.elim0) (fun c => hx c) u v
  · have h1 := h.1
    have h2 : (List.ofFn x).prod = 1 := List.prod_eq_one fun y hy => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact hx j
    have h3 : α 0 * β 0 = β 0 * α 0 := by
      rw [CuspedSurfaceGroupWeights.rel, h2] at h1
      simpa [mul_inv_eq_iff_eq_mul] using h1
    refine comm_of_generators_mem_commuting_set hP h {1, α 0, β 0} (by simp [h3]) (fun i => ?_) (fun i => ?_) (fun c => by simp [hx c]) u v <;>
      simp [Subsingleton.elim i 0]

theorem comm_of_genus_zero_of_punctures_le_two {g n : ℕ} {α β : Fin g → G} {x : Fin n → G} (hP : ProP p G) (h : CurveSurfaceGroup.Pre p α β x) (hg : g = 0)
    (hn : n ≤ 2) (u v : G) : u * v = v * u := by
  subst hg
  interval_cases n
  · exact comm_of_genus_le_one_of_punctures_trivial hP h (by omega) (fun c => c.elim0) u v
  · exact comm_of_generators_mem_commuting_set hP h {x 0} (by simp) (fun i => i.elim0) (fun i => i.elim0) (fun c => by simp [Subsingleton.elim c 0]) u v
  · have h1 : x 0 * x 1 = 1 := by simpa [CuspedSurfaceGroupWeights.rel] using h.1
    have h2 : x 1 * x 0 = 1 := mul_eq_one_comm.1 h1
    exact comm_of_generators_mem_commuting_set hP h {x 0, x 1} (by simp [h1, h2]) (fun i => i.elim0) (fun i => i.elim0)
      (fun c => by fin_cases c <;> simp) u v

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem not_isOfFinOrder_puncture_generator {n : ℕ} {x : Fin n → G} (h : CurveSurfaceGroup.Vals p x) (hn : 2 ≤ n) (c : Fin n) : ¬ IsOfFinOrder (x c) := by
  classical
  intro hf
  obtain ⟨r, hr, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨c', hc⟩ := exists_ne c
  obtain ⟨l, ⟨-, hl⟩, hv⟩ := (h r (Pi.single c 1 - Pi.single c' 1)).2 (by simp [Finset.sum_sub_distrib])
  have l1 : l 1 = 0 := by simpa using hl 1 trivial 1 trivial
  have lx : l (x c) = 1 := by simp [hv, hc.symm]
  have lp : ∀ j : ℕ, l (x c ^ j) = j := fun j => by
    induction j with
    | zero => simpa using l1
    | succ j ih => rw [pow_succ, hl _ trivial _ trivial, ih, lx, Nat.cast_succ]
  have h2 := lp r
  rw [h1, l1, eq_comm, ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd hr h2) (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))

theorem exists_open_normal_separating_powers {ι : Type} [Finite ι] (x : ι → G) (d : ℕ) (hx : ∀ i, ∀ j j' : Fin (d + 1), x i ^ (j' : ℕ) = x i ^ (j : ℕ) → j = j') :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V.Normal ∧
      ∀ i, ∀ j j' : Fin (d + 1), x i ^ (j' : ℕ) * (x i ^ (j : ℕ))⁻¹ ∈ V → j = j' := by
  let B : Set G := Set.range (fun u : ι × Fin (d + 1) × Fin (d + 1) =>
    x u.1 ^ (u.2.2 : ℕ) * (x u.1 ^ (u.2.1 : ℕ))⁻¹) \ {1}
  have hB : B.Finite := (Set.finite_range _).sdiff
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := Bᶜ)
    hB.isClosed.isOpen_compl (fun h => h.2 rfl)
  refine ⟨V.toSubgroup, V.isOpen, inferInstance, fun i j j' h => hx i j j' (mul_inv_eq_one.1 ?_)⟩
  by_contra h2
  exact hV h ⟨⟨(i, j, j'), rfl⟩, h2⟩

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
  [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem genusGrowth_riemannHurwitz (hGN : GenusBasicProperties k) (hGA : TowerGaloisCorrespondence k G) (T : BranchedGaloisCover k G) (j : M →ₐ[k] T.KK) (hj : ProfiniteSurfaceGroupLocal.Fix T.af j) (S : Finset (Place k M))
    (hS : ∀ (O : Place k T.KK) (W : Place k M), O.1.comap (j : M →+* T.KK) = W.1 → W ∉ S → ∀ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O O → f = 1)
    (up : S → Place k T.KK) (hup : ∀ W, (up W).1.comap (j : M →+* T.KK) = W.1.1) (x : S → G)
    (hxm : ∀ W, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (x W) (up W) (up W)) (d : ℕ)
    (hx : ∀ i, ∀ j j' : Fin (d + 1), x i ^ (j' : ℕ) = x i ^ (j : ℕ) → j = j') :
    ∃ (V : Subgroup G) (g m s : ℕ), IsOpen (V : Set G) ∧ IsFunctionFieldOfGenus k (fx k T.af V) g ∧ m ≠ 0 ∧
      2 * (g : ℤ) - 2 + s = m * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card) ∧ s * (d + 1) ≤ S.card * m := by
  have hfx := (hGA T).1
  obtain ⟨-, -, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af j T.lin hj
  obtain ⟨V, hVo, hVn, hVx⟩ := exists_open_normal_separating_powers x d hx
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', hi, hS', hRH⟩ :=
    ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af j V ⊥ S T.lin hj hVo inferInstance bot_le
      (fun f hf => T.inj (hf.trans (map_one _).symm)) hS
  have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp V.subtype) :=
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨hup', -, horb'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M' V T.KK _ j' hlin hj'
  choose up' hup' using hup'
  have hr : j'.fieldRange = fx k T.af V := by
    ext z
    rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  let E : M' ≃ₐ[k] fx k T.af V := (AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq hr)
  have hgen : IsFunctionFieldOfGenus k (fx k T.af V) (FunctionFieldAdelesRiemannRoch.gen k M') :=
    ((hGN M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
      (fun c => E.commutes c) _).2 rfl
  have hc : ∀ s : S', ∃ (W : S) (f : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (up W) (up' s) := fun s => by
    obtain ⟨W, hW, e⟩ := (hS' s).1 s.2
    refine ⟨⟨W, hW⟩, (horb _ _).1 ?_⟩
    rw [hup, ← e, ← hup']
    ext m
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, hi]
  choose c f hf using hc
  have hcnt := ram_count V x d hVx c f (fun s t u u' e hv => by
    have h2 := hf t
    rw [← e] at h2
    have h3 := ram_mul (ram_inv (ram_mul (ram_pow (hxm _) u) (hf s))) (ram_mul (ram_pow (hxm _) u') h2)
    have h4 := (horb' (up' s) (up' t)).2 ⟨⟨_, hv⟩, h3⟩
    rw [hup', hup'] at h4
    exact Subtype.ext (Subtype.ext h4))
  rw [Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at hcnt
  exact ⟨V, _, _, _, hVo, hgen, Subgroup.FiniteIndex.index_ne_zero, hRH, hcnt⟩
end

theorem two_le_genus_of_riemannHurwitz_of_two_le {g n m s d : ℕ} (hm : m ≠ 0) (h : 2 * (g : ℤ) - 2 + s = m * (2 * (n : ℤ) - 2 + d)) (h4 : s * (0 + 1) ≤ d * m)
    (hn : 2 ≤ n) : 2 ≤ g := by
  have h1 : (s : ℤ) ≤ d * m := by exact_mod_cast (by simpa using h4 : s ≤ d * m)
  have h2 : (1 : ℤ) ≤ m := by omega
  have h3 : (2 : ℤ) ≤ n := by omega
  have : (2 : ℤ) ≤ g := by nlinarith
  omega

theorem two_le_genus_of_riemannHurwitz_of_three_le {g n m s d : ℕ} (hm : m ≠ 0) (h : 2 * (g : ℤ) - 2 + s = m * (2 * (n : ℤ) - 2 + d)) (h4 : s * (d + 1) ≤ d * m)
    (hn : 3 ≤ 2 * n + d) : 2 ≤ g := by
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hs : s < m := by
    by_contra hc
    have := Nat.mul_le_mul_right (d + 1) (not_lt.1 hc)
    nlinarith
  have h1 : (s : ℤ) < m := by omega
  have h2 : (0 : ℤ) < m := by omega
  have h3 : (1 : ℤ) ≤ 2 * n - 2 + d := by omega
  have : (2 : ℤ) < 2 * g := by nlinarith
  omega

section
variable {k M Ω G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω]
  [IsScalarTower k M Ω] [IsGalois M Ω] [Group G] [TopologicalSpace G] {π : (Ω ≃ₐ[M] Ω) →* G} {T : BranchedGaloisCover k G} {e : T.KK →ₐ[k] Ω}

theorem genusGrowth_exists_fixed_embedding (hs : Function.Surjective π) (h : isFieldOfKernel π T e) :
    ∃ j : M →ₐ[k] T.KK, (∀ m, e (j m) = algebraMap M Ω m) ∧ ProfiniteSurfaceGroupLocal.Fix T.af j := by
  have hi : Function.Injective e := (e : T.KK →+* Ω).injective
  choose j hj using fun m : M => (h.1 (algebraMap M Ω m)).2 fun s _ => s.commutes m
  refine ⟨⟨⟨⟨⟨j, hi ?_⟩, fun a b => hi ?_⟩, hi ?_, fun a b => hi ?_⟩, fun c => hi ?_⟩, hj, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · simp [hj]
  · simp [hj]
  · simp [hj]
  · simp [hj]
  · exact (hj _).trans ((IsScalarTower.algebraMap_apply k M Ω c).symm.trans (e.commutes c).symm)
  · obtain ⟨m, hm⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (e z)).2 fun s => by rw [← h.2, hz]
    exact ⟨m, hi ((hj m).trans hm)⟩
  · rintro ⟨m, rfl⟩ f
    obtain ⟨s, rfl⟩ := hs f
    refine hi ((h.2 s _).trans ?_)
    change s (e (j m)) = e (j m)
    rw [hj, s.commutes]

omit [IsScalarTower k M Ω] [IsGalois M Ω] in
theorem exists_valuationSubring_lift_place {j : M →ₐ[k] T.KK} (hj : ∀ m, e (j m) = algebraMap M Ω m) (O : Place k T.KK) :
    ∃ P : ValuationSubring Ω, (∀ z, e z ∈ P ↔ z ∈ O.1) ∧ P.comap (algebraMap M Ω) = O.1.comap (j : M →+* T.KK) := by
  obtain ⟨P, hP⟩ := rep_ext (e : T.KK →+* Ω) O.1
  refine ⟨P, hP, ?_⟩
  ext m
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hj]
  exact hP _

omit [IsScalarTower k M Ω] in
theorem eq_one_of_stabilizes_place_outside {p : ℕ} [Fact p.Prime] [T2Space G] {S : Finset (Place k M)} (hπ : CurveSurfaceGroup.Grp p S π) (h : isFieldOfKernel π T e) {j : M →ₐ[k] T.KK}
    (hj : ∀ m, e (j m) = algebraMap M Ω m) (O : Place k T.KK) (W : Place k M) (hO : O.1.comap (j : M →+* T.KK) = W.1) (hW : W ∉ S)
    (f : G) (hf : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O O) : f = 1 := by
  obtain ⟨P, hP, hPW⟩ := exists_valuationSubring_lift_place hj O
  obtain ⟨s, rfl⟩ := hπ.2.1 f
  obtain ⟨t, ht, hts⟩ := rep_conj π.ker (isClosed_singleton.preimage hπ.1) P (P.comap (s : Ω →+* Ω)) (fun x hx => by
    obtain ⟨z, rfl⟩ := (h.1 x).2 hx
    rw [hP, hf z, ← hP, h.2]
    rfl)
  have h1 : π (s * t) = 1 := (hπ.2.2 _).2 fun N _ _ _ hN => hN W P _ hW ⟨hPW.trans hO, fun z => (hts z).symm⟩
  rwa [map_mul, show π t = 1 from ht, mul_one] at h1
end

theorem nonabelianTowerGenusGrowth_of (F : InF) (hk : allMaximalProPQuotientType) : NonabelianTowerGenusGrowth := by
  intro p _ k _ _ _ M Ω _ _ _ _ _ _ _ G _ _ _ _ _ _ S π n ⟨_, _, _, _⟩ _ hQ hπ ⟨u, v, huv⟩ T e h
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := IsAlgClosure.isGalois M Ω
  obtain ⟨j, hj, hfix⟩ := genusGrowth_exists_fixed_embedding hπ.2.1 h
  obtain ⟨⟨ε, hε⟩, -, hG⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω S
  obtain ⟨hP, hnu⟩ := hG G π hπ
  obtain ⟨hup, -, -⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M G T.KK T.af j T.lin hfix
  choose up hup using hup
  have hc : ∀ W : Place k M, ∃ γ, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε W γ ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (π γ) (up W) (up W) := fun W => by
    obtain ⟨P, hP, hPW⟩ := exists_valuationSubring_lift_place hj (up W)
    obtain ⟨γ, hγ⟩ := hnu ε hε W P (hPW.trans (hup W))
    exact ⟨γ, ⟨P, hγ⟩, fun z => by rw [← hP, ← hP, h.2]; exact hγ.1.2 _⟩
  choose γ hγ hmv using hc
  have core := genusGrowth_riemannHurwitz (F.gn k) (F.ga k G) T j hfix S (eq_one_of_stabilizes_place_outside hπ h hj) (fun W => up W) (fun W => hup W)
    (fun W => π (γ W)) (fun W => hmv W)
  by_cases hn : 2 ≤ FunctionFieldAdelesRiemannRoch.gen k M
  · obtain ⟨V, g, m, s, h1, h2, h3, h4, h5⟩ := core 0 fun _ a b _ => Subsingleton.elim (α := Fin 1) a b
    exact ⟨V, g, h1, two_le_genus_of_riemannHurwitz_of_two_le h3 h4 h5 hn, h2⟩
  obtain ⟨α, β, x, hpre⟩ := hk p k M Ω G π S hQ hπ
  have hd : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen k M + S.card := by
    by_contra hc
    by_cases h0 : FunctionFieldAdelesRiemannRoch.gen k M = 0
    · exact huv (comm_of_genus_zero_of_punctures_le_two hP hpre h0 (by omega) u v)
    · exact huv (comm_of_genus_le_one_of_punctures_trivial hP hpre (by omega) (fun c => by have := c.2; omega) u v)
  let b : Fin S.card → Place k M := fun c => S.equivFin.symm c
  have hcus : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b fun c => π (γ (b c)) :=
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective,
      fun W => ⟨fun hW => ⟨S.equivFin ⟨W, hW⟩, by simp [b]⟩, by rintro ⟨c, rfl⟩; exact (S.equivFin.symm c).2⟩,
      fun c => ⟨_, hγ _, IsConj.refl _⟩⟩
  obtain ⟨V, g, m, s, h1, h2, h3, h4, h5⟩ := core S.card fun W a a' ha => by
    obtain ⟨c, rfl⟩ := S.equivFin.symm.surjective W
    by_cases h2 : 2 ≤ S.card
    · exact Fin.ext (injective_pow_iff_not_isOfFinOrder.2
        (not_isOfFinOrder_puncture_generator (CurveSurfaceGroup.cuspCharacterValues_holds p k M Ω G π S ε _ b _ hπ hε hcus).1 h2 c) ha).symm
    by_contra hne
    have h1 : π (γ (b c)) = 1 := by
      have h3 : ((a : ℕ) = 0 ∧ (a' : ℕ) = 1) ∨ ((a : ℕ) = 1 ∧ (a' : ℕ) = 0) := by
        have := a.2
        have := a'.2
        have : (a : ℕ) ≠ a' := fun e => hne (Fin.ext e)
        omega
      rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, pow_one, pow_zero] at ha
      exacts [ha, ha.symm]
    obtain ⟨g, α', β', x', hg, hx', hpre'⟩ := CurveSurfaceGroup.curveGroupTypeLe_holds p k M Ω G π S ε _ b _ hπ hε hcus (by omega)
    refine huv (comm_of_genus_le_one_of_punctures_trivial hP hpre' (by omega) (fun c' => ?_) u v)
    obtain rfl : c' = c := Fin.ext (by have := c.2; have := c'.2; omega)
    have h4 := hx' c'
    rw [h1] at h4
    exact isConj_one_right.1 h4
  exact ⟨V, g, h1, two_le_genus_of_riemannHurwitz_of_three_le h3 h4 h5 hd, h2⟩
end ProPGrothendieck
