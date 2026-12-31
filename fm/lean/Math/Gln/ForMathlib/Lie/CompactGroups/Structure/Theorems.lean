import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Centerless
import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Conjugacy
import Gln.ForMathlib.Lie.CompactGroups.Theorems

open NormedSpace Filter Topology
open scoped Pointwise commutatorElement

namespace Science.CompactGroups

open CharacterRegularity (expGL)
open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

theorem mem_lieAlgebraOf_of_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {G : Submonoid A} (closed : ∀ x ∈ closure (G : Set A), IsUnit x → x ∈ G) (inv : ∀ g ∈ G, Ring.inverse g ∈ G)
    {c : ℝ → A} {X : A} (mem : ∀ᶠ t in 𝓝 0, c t ∈ G) (one : c 0 = 1) (hc : HasDerivAt c X 0) :
    X ∈ lieAlgebraOf G := by
  obtain ⟨Λ, hΛ, zero, -, right⟩ := exists_log (A := A)
  rw [← one] at hΛ right
  refine mem_lieAlgebraOf_of_tendsto closed inv (l := 𝓝[>] (0 : ℝ)) (s := id) (Z := fun s => Λ (c s))
    self_mem_nhdsWithin nhdsWithin_le_nhds (nhdsWithin_le_nhds ?_)
    (by simpa [one, zero] using (hΛ.hasFDerivAt.comp_hasDerivAt 0 hc).tendsto_slope_zero_right)
  filter_upwards [hc.continuousAt.eventually right, mem] with s h hs using h.symm ▸ hs

section Abstract

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
  [T2Space A] (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ)

include hρ inj

theorem isOpen_connectedComponentOfOne : IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  refine (isOpen_subgroupOf hσ injσ (H := ⊤) (S := .connectedComponentOfOne G) (by simp) isClosed_connectedComponent
    fun X hX => (mem_lieAlgebra hσ isClosed_connectedComponent).2 fun t => ?_).preimage
      (continuous_id.subtype_mk fun _ => trivial)
  obtain ⟨g, -, e⟩ := (mem_lieAlgebra hσ (by simp)).1 hX t
  exact ⟨g, (connectedComponentIn_univ 1).le (mem_connectedComponentIn hσ injσ (H := ⊤) (by simp)
    ((lieAlgebra σ ⊤).smul_mem t hX) e), e⟩

theorem isTorus_iff {T : Subgroup G} :
    IsTorus T ↔ IsClosed (T : Set G) ∧ IsConnected (T : Set G) ∧ IsMulCommutative T := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  exact ⟨IsTorus.isClosed_and, fun ⟨closed, connected, _⟩ => isTorus_of_isMulCommutative hσ injσ closed connected.2⟩

theorem IsTorus.exists_le_isMaximalTorus {S : Subgroup G} (hS : IsTorus S) : ∃ T, IsMaximalTorus T ∧ S ≤ T := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  obtain ⟨_, ⟨T, ⟨hT, le⟩, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    ((fun T => (lieAlgebra σ T).toSubmodule) '' {T | IsTorus T ∧ S ≤ T}) ⟨_, S, ⟨hS, le_rfl⟩, rfl⟩
  exact ⟨T, ⟨hT, fun U hU h => le_of_lieAlgebra_le hσ injσ hU.isClosed_and.1 hU.isClosed_and.2.1.2 hT.isClosed_and.1
    (eq_of_le_of_not_lt (a := (lieAlgebra σ T).toSubmodule) (lieAlgebra_mono h) (max _ ⟨U, ⟨hU, le.trans h⟩, rfl⟩)).ge⟩,
    le⟩

theorem finite_orbit_isPerfect : (MulAction.orbit (ConjAct G) ''
    {H : Subgroup G | IsClosed (H : Set G) ∧ IsConnected (H : Set G) ∧ Group.IsPerfect H}).Finite := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  obtain ⟨s, fin, hs⟩ := exists_finite_conj hσ
  refine ((fin.biUnion (t := fun 𝔩 => {H : Subgroup G | IsClosed (H : Set G) ∧ IsPreconnected (H : Set G) ∧
    lieAlgebra σ H = 𝔩}) fun 𝔩 _ => Set.Subsingleton.finite fun H hH K hK => le_antisymm
      (le_of_lieAlgebra_le hσ injσ hH.1 hH.2.1 hK.1 (hH.2.2.trans hK.2.2.symm).le)
      (le_of_lieAlgebra_le hσ injσ hK.1 hK.2.1 hH.1 (hK.2.2.trans hH.2.2.symm).le)).image
    (MulAction.orbit (ConjAct G))).subset ?_
  rintro _ ⟨H, ⟨closed, connected, _⟩, rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have : PreconnectedSpace H := Subtype.preconnectedSpace connected.2
  have e : lieAlgebra (σ.comp H.subtype) ⊤ = lieAlgebra σ H := by
    ext X
    simp [mem_lieAlgebra (σ := σ.comp H.subtype) (hσ.comp continuous_subtype_val), mem_lieAlgebra hσ closed]
  obtain ⟨𝔩, h𝔩, g, h⟩ := hs _ (lieAlgebra_mono le_top) (e ▸ eq_zero_of_isPerfect (σ := σ.comp H.subtype)
    (hσ.comp continuous_subtype_val) (injσ.comp Subtype.val_injective) fun _ => orth _)
  have closed' : IsClosed (↑(ConjAct.toConjAct g • H) : Set G) := closed.smul _
  refine ⟨_, Set.mem_biUnion h𝔩 ⟨closed', connected.2.image _ (continuous_const_smul _).continuousOn,
    LieSubalgebra.ext _ _ fun X => ?_⟩, MulAction.orbit_smul (ConjAct.toConjAct g) H⟩
  rw [← map_conj_inv (σ := σ) g X, ← h]
  exact (mem_lieAlgebra_iff_conj_mem hσ closed closed' fun x => Subgroup.smul_mem_pointwise_smul_iff.symm).symm

theorem IsMaximalTorus.exists_conj {T T' : Subgroup G} (hT : IsMaximalTorus T) (hT' : IsMaximalTorus T') :
    ∃ g : G, MulAut.conj g • T = T' := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  obtain ⟨g, le⟩ := hT'.exists_map_conj_le hσ injσ orth hT.1
  refine ⟨g, le_antisymm le fun x hx => ⟨_, hT.2 (hT'.1.conj g⁻¹) (fun t ht => ⟨_, le ⟨t, ht, rfl⟩, ?_⟩) ⟨x, hx, rfl⟩, ?_⟩⟩
  all_goals simp [mul_assoc]

theorem IsMaximalTorus.finite_weylGroup {T : Subgroup G} (hT : IsMaximalTorus T) :
    Finite (Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  have closed := hT.1.isClosed_and.1
  have : IsClosed (Subgroup.normalizer (T : Set G) : Set G) := by
    refine (congrArg IsClosed ?_).mp ((isClosed_biInter fun t (_ : t ∈ T) =>
      closed.preimage (f := fun g => g * t * g⁻¹) (by fun_prop)).inter
      (isClosed_biInter fun t (_ : t ∈ T) => closed.preimage (f := fun g => g⁻¹ * t * g) (by fun_prop)))
    refine Set.ext fun g => ⟨fun h t => ⟨Set.mem_iInter₂.1 h.1 t, fun ht => ?_⟩, fun h => ⟨Set.mem_biInter fun t ht =>
      (h t).1 ht, Set.mem_biInter fun t ht => (h _).2 (by simpa [mul_assoc] using ht)⟩⟩
    simpa [mul_assoc] using Set.mem_iInter₂.1 h.2 _ ht
  exact finite_quotient_subgroupOf hσ injσ this closed (hT.lieAlgebra_le hσ injσ orth this le_rfl)

variable [ConnectedSpace G]

theorem IsTorus.exists_isMaximalTorus_of_mem_centralizer {S : Subgroup G} (hS : IsTorus S) {g : G}
    (hg : g ∈ Subgroup.centralizer (S : Set G)) : ∃ T, IsMaximalTorus T ∧ S ≤ T ∧ g ∈ T := by
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  have closed : IsClosed (Subgroup.centralizer {g} : Set G) := Set.isClosed_centralizer _
  obtain ⟨X, hX, e⟩ := exists_exp_eq_of_mem hσ (H := ⊤) (by simp) isPreconnected_univ (Subgroup.mem_top g)
  obtain ⟨Y, hY, reg⟩ := hS.exists_commute_imp hσ orth
  obtain ⟨c, hc, comm⟩ := exists_commute_conj hσ orth closed
    (lieAlgebra_mono (fun s hs => Subgroup.mem_centralizer_singleton_iff.2 (hg s hs)) hY)
    ((mem_lieAlgebra hσ closed (X := X)).2 fun t => ((mem_lieAlgebra hσ (by simp)).1 hX t).imp fun u hu =>
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (injσ (by
        rw [map_mul, map_mul, hu.2, ← e]
        exact ((Commute.refl X).smul_left t).exp.eq)), hu.2⟩)
  obtain ⟨T, hT, le, mem⟩ := hS.exists_le_of_commute hσ injσ
    (conj_mem_lieAlgebra hσ (g := c) (by simp) (by simp) (by simp) hX) (reg _ comm)
  obtain ⟨t, ht, e'⟩ := exists_map_eq_exp hσ hT.isClosed_and.1 mem
  rw [exp_map_conj, e, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 hc, mul_inv_cancel_right] at e'
  obtain ⟨U, hU, le'⟩ := hT.exists_le_isMaximalTorus ρ hρ inj
  exact ⟨U, hU, le.trans le', le' (injσ e' ▸ ht)⟩

theorem exists_mem_isMaximalTorus (g : G) : ∃ T, IsMaximalTorus T ∧ g ∈ T :=
  have := T2Space.of_injective_continuous inj hρ
  (((isTorus_iff ρ hρ inj (T := ⊥)).2 ⟨isClosed_singleton, isConnected_singleton, inferInstance⟩
    ).exists_isMaximalTorus_of_mem_centralizer ρ hρ inj fun _ h => by simp [Subgroup.mem_bot.1 h]).imp
      fun _ h => ⟨h.1, h.2.2⟩

theorem IsMaximalTorus.exists_isConj {T : Subgroup G} (hT : IsMaximalTorus T) (g : G) : ∃ t ∈ T, IsConj g t := by
  obtain ⟨U, hU, mem⟩ := exists_mem_isMaximalTorus ρ hρ inj g
  obtain ⟨k, rfl⟩ := hU.exists_conj ρ hρ inj hT
  exact ⟨_, ⟨g, mem, rfl⟩, isConj_iff.2 ⟨k, rfl⟩⟩

theorem IsMaximalTorus.centralizer_eq {T : Subgroup G} (hT : IsMaximalTorus T) :
    Subgroup.centralizer (T : Set G) = T := by
  have := ((isTorus_iff ρ hρ inj).1 hT.1).2.2
  refine le_antisymm (fun g hg => ?_) T.le_centralizer
  obtain ⟨U, hU, le, mem⟩ := hT.1.exists_isMaximalTorus_of_mem_centralizer ρ hρ inj hg
  exact hT.2 hU.1 le mem

private theorem coe_commutator : (commutator G : Set G) = Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ :=
  (commutatorSet_eq_commutator ρ hρ inj).symm.trans (Set.ext fun _ => Prod.exists'.symm)

omit [CompactSpace G] [ConnectedSpace G] hρ inj in
private theorem isClosed_center [T2Space G] : IsClosed (Subgroup.center G : Set G) :=
  Subgroup.centralizer_univ (G := G) ▸ Set.isClosed_centralizer _

private theorem exists_commutator_mul_center (g : G) : ∃ k ∈ commutator G,
    ∃ z ∈ (Subgroup.connectedComponentOfOne (Subgroup.center G)).map (Subgroup.center G).subtype, k * z = g := by
  obtain ⟨n, σ, hσ, injσ, -⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  obtain ⟨K, hK, split⟩ := exists_subgroup_subset_commutatorSet σ hσ injσ
  obtain ⟨k, hk, Z, hZ, comm, e⟩ := split g
  have mem : Z ∈ lieAlgebra σ (Subgroup.center G) := (mem_lieAlgebra hσ isClosed_center).2 fun t =>
    (hZ t).imp fun z hz => ⟨Subgroup.mem_center_iff.2 fun h => injσ (by
      rw [map_mul, map_mul, hz]
      exact ((comm h).smul_left t).exp_left.symm.eq), hz⟩
  obtain ⟨z, -, hz⟩ := exists_map_eq_exp hσ isClosed_center mem
  exact ⟨k, (commutatorSet_eq_commutator ρ hρ inj).le (hK hk), z,
    (connectedComponentIn_eq_image (Subgroup.center G).one_mem).le
      (mem_connectedComponentIn hσ injσ isClosed_center mem hz), injσ (by rw [map_mul, hz, e])⟩

theorem isClosed_commutator : IsClosed (commutator G : Set G) :=
  have := T2Space.of_injective_continuous inj hρ
  coe_commutator ρ hρ inj ▸ (isCompact_range (by fun_prop)).isClosed

theorem isConnected_commutator : IsConnected (commutator G : Set G) :=
  coe_commutator ρ hρ inj ▸ isConnected_range (by fun_prop)

theorem finite_center_iff_isPerfect : Finite (Subgroup.center G) ↔ Group.IsPerfect G := by
  refine ⟨fun _ => ⟨eq_top_iff.2 fun g _ => ?_⟩, fun _ => ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_commutator_of_finite_center ρ hρ inj g
    exact Subgroup.commutator_mem_commutator trivial trivial
  obtain ⟨n, σ, hσ, injσ, orth⟩ := exists_orthogonal_representation ρ hρ inj
  have := T2Space.of_injective_continuous inj hρ
  have closed : IsClosed (Subgroup.center G : Set G) := isClosed_center
  have := finite_quotient_subgroupOf hσ injσ closed (S := ⊥) isClosed_singleton fun Z hZ => by
    rw [eq_zero_of_isPerfect hσ injσ orth Z (lieAlgebra_mono le_top hZ) fun X hX => (commute_of_mem_lieAlgebra hσ (by simp)
      (fun g _ => (commute_of_mem_lieAlgebra hσ closed (fun z hz =>
        Commute.map (Subgroup.mem_center_iff.1 hz g).symm σ) hZ).symm) hX).lie_eq]
    exact zero_mem _
  rw [Subgroup.bot_subgroupOf] at this
  exact .of_equiv _ QuotientGroup.quotientBot.toEquiv

theorem finite_center_commutator : Finite (Subgroup.center (commutator G)) := by
  have : CompactSpace (commutator G) := isCompact_iff_compactSpace.1 (isClosed_commutator ρ hρ inj).isCompact
  have : ConnectedSpace (commutator G) := isConnected_iff_connectedSpace.1 (isConnected_commutator ρ hρ inj)
  refine (finite_center_iff_isPerfect (ρ.comp (commutator G).subtype) (hρ.comp continuous_subtype_val)
    (inj.comp Subtype.val_injective)).2 (Subgroup.isPerfect_iff.2
      (le_antisymm (Subgroup.commutator_mono le_top le_top) (Subgroup.commutator_le.2 fun g _ h _ => ?_)))
  obtain ⟨k, hk, z, hz, rfl⟩ := exists_commutator_mul_center ρ hρ inj g
  obtain ⟨l, hl, w, hw, rfl⟩ := exists_commutator_mul_center ρ hρ inj h
  rw [commutatorElement_mul_center k l (Subgroup.map_subtype_le _ hz) (Subgroup.map_subtype_le _ hw)]
  exact Subgroup.commutator_mem_commutator hk hl

theorem center_sup_commutator :
    let Z := (Subgroup.connectedComponentOfOne (Subgroup.center G)).map (Subgroup.center G).subtype
    IsTorus Z ∧ Z ⊔ commutator G = ⊤ ∧ Finite (Z ⊓ commutator G : Subgroup G) := by
  have := T2Space.of_injective_continuous inj hρ
  intro Z
  have le : Z ≤ Subgroup.center G := Subgroup.map_subtype_le _
  refine ⟨(isTorus_iff ρ hρ inj).2 ⟨isClosed_center.isClosedMap_subtype_val _ isClosed_connectedComponent,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨⟨fun a b => Subtype.ext (Subgroup.mem_center_iff.1 (le b.2) a)⟩⟩⟩, eq_top_iff.2 fun g _ => ?_, ?_⟩
  · obtain ⟨k, hk, z, hz, rfl⟩ := exists_commutator_mul_center ρ hρ inj g
    exact mul_mem (Subgroup.mem_sup_right hk) (Subgroup.mem_sup_left hz)
  · have := finite_center_commutator ρ hρ inj
    exact .of_injective (β := Subgroup.center (commutator G)) (fun x => ⟨⟨x, x.2.2⟩, Subgroup.mem_center_iff.2
      fun g => Subtype.ext (Subgroup.mem_center_iff.1 (le x.2.1) g)⟩) fun _ _ h => Subtype.ext congr(($h).1.1)

end Abstract

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℝ)} (compact : IsCompact (G : Set (GL n ℝ)))
  {𝔤 : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, expGL (t • X) ∈ G)

include compact h𝔤

private theorem eq_lieAlgebra : 𝔤 = lieAlgebra ((Units.coeHom _).comp G.subtype) ⊤ :=
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  LieSubalgebra.ext _ _ fun X => (h𝔤 X).trans ((forall_congr' fun t => ⟨fun h => ⟨⟨_, h⟩, trivial, rfl⟩,
    fun ⟨g, _, e⟩ => (Units.ext e : g.1 = expGL (t • X)) ▸ g.2⟩).trans
      (mem_lieAlgebra (Units.continuous_val.comp continuous_subtype_val) (by simp)).symm)

theorem exists_conj_of_maximal_isLieAbelian
    {𝔱 𝔱' : LieSubalgebra ℝ (Matrix n n ℝ)} (h𝔱 : Maximal (fun 𝔞 => 𝔞 ≤ 𝔤 ∧ IsLieAbelian 𝔞) 𝔱)
    (h𝔱' : Maximal (fun 𝔞 => 𝔞 ≤ 𝔤 ∧ IsLieAbelian 𝔞) 𝔱') :
    ∃ g ∈ G, ∀ X, X ∈ 𝔱 ↔ g.val * X * (g⁻¹).val ∈ 𝔱' := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  obtain rfl := eq_lieAlgebra compact h𝔤
  set σ := (Units.coeHom (Matrix n n ℝ)).comp G.subtype
  have hσ : Continuous σ := Units.continuous_val.comp continuous_subtype_val
  have inj : Function.Injective σ := Units.val_injective.comp Subtype.val_injective
  have torus {𝔞} (h : Maximal (fun 𝔞 => 𝔞 ≤ lieAlgebra σ ⊤ ∧ IsLieAbelian 𝔞) 𝔞) :
      ∃ T, IsMaximalTorus T ∧ 𝔞 = lieAlgebra σ T := by
    obtain ⟨S, hS, le⟩ := exists_isTorus hσ inj (𝔞 := 𝔞.toSubmodule) h.1.1 fun X hX Y hY =>
      commute_iff_lie_eq.2 (congrArg Subtype.val (h.1.2.trivial ⟨X, hX⟩ ⟨Y, hY⟩))
    obtain ⟨T, hT, le'⟩ := hS.exists_le_isMaximalTorus σ hσ inj
    obtain ⟨closed, -, _⟩ := hT.1.isClosed_and
    exact ⟨T, hT, h.eq_of_le ⟨lieAlgebra_mono le_top, ⟨fun X Y => Subtype.ext
      (commute_of_isMulCommutative hσ closed X.2 Y.2).lie_eq⟩⟩ fun X hX => lieAlgebra_mono le' (le X hX)⟩
  obtain ⟨T, hT, rfl⟩ := torus h𝔱
  obtain ⟨T', hT', rfl⟩ := torus h𝔱'
  obtain ⟨g, rfl⟩ := hT.exists_conj σ hσ inj hT'
  exact ⟨g, g.2, fun X => mem_lieAlgebra_iff_conj_mem hσ hT.1.isClosed_and.1 hT'.1.isClosed_and.1 (g := g)
    fun x => Subgroup.smul_mem_pointwise_smul_iff.symm⟩

theorem exists_finite_conj_of_center_eq_bot : ∃ s : Set (LieSubalgebra ℝ (Matrix n n ℝ)), s.Finite ∧
    ∀ 𝔨 ≤ 𝔤, LieAlgebra.center ℝ 𝔨 = ⊥ → ∃ 𝔩 ∈ s, ∃ g ∈ G, ∀ X, X ∈ 𝔨 ↔ g.val * X * (g⁻¹).val ∈ 𝔩 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  obtain rfl := eq_lieAlgebra compact h𝔤
  obtain ⟨s, fin, hs⟩ := exists_finite_conj (σ := (Units.coeHom (Matrix n n ℝ)).comp G.subtype)
    (Units.continuous_val.comp continuous_subtype_val)
  refine ⟨s, fin, fun 𝔨 le center => ?_⟩
  obtain ⟨𝔩, h𝔩, g, h⟩ := hs 𝔨 le fun Z hZ h =>
    congrArg Subtype.val ((LieSubmodule.eq_bot_iff _).1 center ⟨Z, hZ⟩ fun X => Subtype.ext (h X X.2))
  exact ⟨𝔩, h𝔩, g, g.2, h⟩

end Science.CompactGroups
