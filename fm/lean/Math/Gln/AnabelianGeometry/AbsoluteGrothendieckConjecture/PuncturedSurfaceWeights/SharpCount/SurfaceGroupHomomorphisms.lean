import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.FiniteLevels

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem card_multiplicative_zmod : Nat.card (Multiplicative (ZMod p)) = p :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

section frat
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem frattini_exists_hom_zmod_vanishing_on_closed_proper (hP : ProP p F) (G : Subgroup F) (hG : IsClosed (G : Set F)) {y : F} (hy : y ∉ G) :
    ∃ m ∈ locallyConstantHomsZMod p F, (∃ x, m x ≠ 0) ∧ ∀ x ∈ G, m x = 0 := by
  classical
  have hU : IsOpen {u : F | y * u ∉ (G : Set F)} :=
    hG.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : F) ∈ {u : F | y * u ∉ (G : Set F)} := by simpa using hy
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  let N : Subgroup F := H.toSubgroup
  have hNn : N.Normal := H.isNormal'
  have hNo : IsOpen (N : Set F) := H.isOpen'
  obtain ⟨hFin, hQ⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.finite_and_isPGroup_quotient p hP N hNo hNn
  have hne : G.map (QuotientGroup.mk' N) ≠ ⊤ := by
    intro h
    have : (QuotientGroup.mk' N y) ∈ G.map (QuotientGroup.mk' N) := h ▸ Subgroup.mem_top _
    obtain ⟨z, hz, hzy⟩ := this
    have hm : y⁻¹ * z ∈ N := QuotientGroup.eq.1 hzy.symm
    have := hH hm
    apply this
    simpa using hz
  have : Finite (Subgroup (F ⧸ N)) :=
    Finite.of_injective (fun H : Subgroup (F ⧸ N) => (H : Set (F ⧸ N))) SetLike.coe_injective
  obtain ⟨K, hK, hGK⟩ := (eq_top_or_exists_le_coatom (G.map (QuotientGroup.mk' N))).resolve_left hne
  have := hQ.isNilpotent
  have hKn : K.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have hc := AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms.card_quotient_eq_of_isCoatom p hQ K hK
  let e := mulEquivOfPrimeCardEq hc (card_multiplicative_zmod p)
  let φ : F ⧸ N → ZMod p := fun q => Multiplicative.toAdd (e (QuotientGroup.mk' K q))
  have : DiscreteTopology (F ⧸ N) := QuotientGroup.discreteTopology hNo
  have hq : IsLocallyConstant (fun v : F => (QuotientGroup.mk v : F ⧸ N)) :=
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  refine ⟨fun x => φ (QuotientGroup.mk x), ⟨hq.comp φ, fun x z => ?_⟩, ?_, fun x hx => ?_⟩
  · simp only [φ, QuotientGroup.mk_mul, map_mul, toAdd_mul]
  · obtain ⟨q, hq⟩ : ∃ q, q ∉ K := by
      by_contra h
      push Not at h
      exact hK.1 (eq_top_iff.2 fun q _ => h q)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨x, fun h0 => hq ?_⟩
    have h2 : e (QuotientGroup.mk' K (QuotientGroup.mk x)) = 1 := h0
    have h3 : QuotientGroup.mk' K (QuotientGroup.mk x : F ⧸ N) = 1 := by simpa using h2
    exact (QuotientGroup.eq_one_iff _).1 h3
  · have h2 : (QuotientGroup.mk x : F ⧸ N) ∈ K := hGK ⟨x, hx, rfl⟩
    have h3 : QuotientGroup.mk' K (QuotientGroup.mk x : F ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff _).2 h2
    show Multiplicative.toAdd (e (QuotientGroup.mk' K (QuotientGroup.mk x : F ⧸ N))) = 0
    rw [h3, map_one]
    rfl
end frat

@[ext] structure heisenbergRankTwo where
  u1 : ZMod p
  u2 : ZMod p
  v1 : ZMod p
  v2 : ZMod p
  z : ZMod p

variable {p} in
instance instMulHeisenbergRankTwo : Mul (heisenbergRankTwo p) :=
  ⟨fun x y => ⟨x.u1 + y.u1, x.u2 + y.u2, x.v1 + y.v1, x.v2 + y.v2,
    x.z + y.z + (x.u1 * y.v1 - x.u2 * y.v2)⟩⟩
variable {p} in
instance instOneHeisenbergRankTwo : One (heisenbergRankTwo p) := ⟨⟨0, 0, 0, 0, 0⟩⟩
variable {p} in
instance instInvHeisenbergRankTwo : _root_.Inv (heisenbergRankTwo p) :=
  ⟨fun x => ⟨-x.u1, -x.u2, -x.v1, -x.v2, -x.z + (x.u1 * x.v1 - x.u2 * x.v2)⟩⟩

section
variable {p}
@[simp] theorem Hs_mul_u1 (x y : heisenbergRankTwo p) : (x * y).u1 = x.u1 + y.u1 := rfl
@[simp] theorem Hs_mul_u2 (x y : heisenbergRankTwo p) : (x * y).u2 = x.u2 + y.u2 := rfl
@[simp] theorem Hs_mul_v1 (x y : heisenbergRankTwo p) : (x * y).v1 = x.v1 + y.v1 := rfl
@[simp] theorem Hs_mul_v2 (x y : heisenbergRankTwo p) : (x * y).v2 = x.v2 + y.v2 := rfl
@[simp] theorem Hs_mul_z (x y : heisenbergRankTwo p) :
    (x * y).z = x.z + y.z + (x.u1 * y.v1 - x.u2 * y.v2) := rfl
@[simp] theorem Hs_one_u1 : (1 : heisenbergRankTwo p).u1 = 0 := rfl
@[simp] theorem Hs_one_u2 : (1 : heisenbergRankTwo p).u2 = 0 := rfl
@[simp] theorem Hs_one_v1 : (1 : heisenbergRankTwo p).v1 = 0 := rfl
@[simp] theorem Hs_one_v2 : (1 : heisenbergRankTwo p).v2 = 0 := rfl
@[simp] theorem Hs_one_z : (1 : heisenbergRankTwo p).z = 0 := rfl
@[simp] theorem Hs_inv_u1 (x : heisenbergRankTwo p) : x⁻¹.u1 = -x.u1 := rfl
@[simp] theorem Hs_inv_u2 (x : heisenbergRankTwo p) : x⁻¹.u2 = -x.u2 := rfl
@[simp] theorem Hs_inv_v1 (x : heisenbergRankTwo p) : x⁻¹.v1 = -x.v1 := rfl
@[simp] theorem Hs_inv_v2 (x : heisenbergRankTwo p) : x⁻¹.v2 = -x.v2 := rfl
@[simp] theorem Hs_inv_z (x : heisenbergRankTwo p) :
    x⁻¹.z = -x.z + (x.u1 * x.v1 - x.u2 * x.v2) := rfl
end

instance instGroupHeisenbergRankTwo : Group (heisenbergRankTwo p) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

def heisenbergRankTwoEquiv : heisenbergRankTwo p ≃ ZMod p × ZMod p × ZMod p × ZMod p × ZMod p where
  toFun x := (x.u1, x.u2, x.v1, x.v2, x.z)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteHeisenbergRankTwo : Finite (heisenbergRankTwo p) := Finite.of_equiv _ (heisenbergRankTwoEquiv p).symm

theorem isPGroup_heisenbergRankTwo : IsPGroup p (heisenbergRankTwo p) := by
  apply IsPGroup.of_card (n := 5)
  rw [Nat.card_congr (heisenbergRankTwoEquiv p), Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_zmod]
  ring

theorem heisenbergRankTwo_commutator (x y : heisenbergRankTwo p) :
    x * y * x⁻¹ * y⁻¹ =
      ⟨0, 0, 0, 0, (x.u1 * y.v1 - y.u1 * x.v1) - (x.u2 * y.v2 - y.u2 * x.v2)⟩ := by
  ext <;> simp <;> ring

theorem heisenbergRankTwo_prod_central (n : ℕ) : ∀ f : Fin n → ZMod p,
    (List.ofFn fun i => (⟨0, 0, 0, 0, f i⟩ : heisenbergRankTwo p)).prod = ⟨0, 0, 0, 0, ∑ i, f i⟩ := by
  induction n with
  | zero => intro f; simp; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]
    ext <;> simp

section surf
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g : ℕ}
  {a b : Fin g → (⊤ : Subgroup F)}

theorem continuous_codRestrict_top : Continuous (fun x : F => (⟨x, trivial⟩ : (⊤ : Subgroup F))) :=
  continuous_id.subtype_mk _

theorem exists_hom_modP_values_of_surfSys (hS : SurfSys p ⊤ g a b) (α β : Fin g → ZMod p) :
    ∃ l ∈ locallyConstantHomsZMod p F, (∀ j, l (a j) = α j) ∧ ∀ j, l (b j) = β j := by
  obtain ⟨-, -, hU⟩ := hS
  have hp : IsPGroup p (Multiplicative (ZMod p)) := by
    apply IsPGroup.of_card (n := 1)
    rw [pow_one, card_multiplicative_zmod]
  obtain ⟨t, ⟨ht, ha, hb⟩, -⟩ := hU (Multiplicative (ZMod p)) hp
    (fun j => Multiplicative.ofAdd (α j)) (fun j => Multiplicative.ofAdd (β j)) (by
      apply List.prod_eq_one
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      rw [mul_inv_cancel_comm, mul_inv_cancel])
  refine ⟨fun x => Multiplicative.toAdd (t ⟨x, trivial⟩),
    ⟨(ht.comp_continuous continuous_codRestrict_top).comp Multiplicative.toAdd, fun x y => ?_⟩,
    fun j => ?_, fun j => ?_⟩
  · rw [← toAdd_mul, ← map_mul]
    rfl
  · show Multiplicative.toAdd (t (a j)) = _
    rw [ha]; rfl
  · show Multiplicative.toAdd (t (b j)) = _
    rw [hb]; rfl

theorem exists_dual_intersectionFormModP_eq_one (hS : SurfSys p ⊤ g a b) (m : F → ZMod p) (hm : m ∈ locallyConstantHomsZMod p F)
    (hne : ∃ x, m x ≠ 0) : ∃ m' ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b m m' = 1 := by
  classical
  by_cases ha : ∀ j, m (a j) = 0
  · by_cases hb : ∀ j, m (b j) = 0
    · obtain ⟨x, hx⟩ := hne
      exact absurd (surfaceHom_eq_zero_of_generators p F g a b hS m hm ha hb x) hx
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      obtain ⟨m', hm', h1, h2⟩ := exists_hom_modP_values_of_surfSys p hS (Pi.single j (-(m (b j))⁻¹)) 0
      refine ⟨m', hm', ?_⟩
      unfold intersectionFormModP
      rw [Finset.sum_eq_single j]
      · rw [h1, h2]; simp [hj]
      · intro i _ hi
        rw [h1, h2]; simp [hi]
      · simp
  · push Not at ha
    obtain ⟨j, hj⟩ := ha
    obtain ⟨m', hm', h1, h2⟩ := exists_hom_modP_values_of_surfSys p hS 0 (Pi.single j ((m (a j))⁻¹))
    refine ⟨m', hm', ?_⟩
    unfold intersectionFormModP
    rw [Finset.sum_eq_single j]
    · rw [h1, h2]; simp [hj]
    · intro i _ hi
      rw [h1, h2]; simp [hi]
    · simp

theorem exists_pair_intersectionFormModP_eq_one (hS : SurfSys p ⊤ g a b) :
    ∃ l ∈ locallyConstantHomsZMod p F, ∃ l' ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l l' = 1 := by
  obtain ⟨l, hl, h1, -⟩ := exists_hom_modP_values_of_surfSys p hS 1 0
  have hg : 0 < g := by have := hS.1; omega
  obtain ⟨l', hl', h⟩ := exists_dual_intersectionFormModP_eq_one p hS l hl ⟨a ⟨0, hg⟩, by rw [h1]; simp⟩
  exact ⟨l, hl, l', hl', h⟩

theorem exists_coboundary_of_intersectionFormModP_eq (hS : SurfSys p ⊤ g a b) (l l' m m' : F → ZMod p) (hl : l ∈ locallyConstantHomsZMod p F)
    (hl' : l' ∈ locallyConstantHomsZMod p F) (hm : m ∈ locallyConstantHomsZMod p F) (hm' : m' ∈ locallyConstantHomsZMod p F)
    (h : intersectionFormModP p a b l l' = intersectionFormModP p a b m m') :
    ∃ f : F → ZMod p, IsLocallyConstant f ∧
      ∀ x y, f (x * y) = f x + f y + (l x * l' y - m x * m' y) := by
  have hS' := hS
  obtain ⟨-, -, hU⟩ := hS'
  let τ : F → heisenbergRankTwo p := fun x => ⟨l x, m x, l' x, m' x, 0⟩
  obtain ⟨t, ⟨ht, ha, hb⟩, -⟩ := hU (heisenbergRankTwo p) (isPGroup_heisenbergRankTwo p) (fun j => τ (a j)) (fun j => τ (b j)) (by
    simp only [heisenbergRankTwo_commutator]
    rw [heisenbergRankTwo_prod_central, Finset.sum_sub_distrib]
    have h0 : intersectionFormModP p a b l l' - intersectionFormModP p a b m m' = 0 := sub_eq_zero.2 h
    ext
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h0)
  let T : F → heisenbergRankTwo p := fun x => t ⟨x, trivial⟩
  have hT : IsLocallyConstant T := ht.comp_continuous continuous_codRestrict_top
  have hTm : ∀ x y, T (x * y) = T x * T y := fun x y => by
    show t _ = t _ * t _
    rw [← map_mul]; rfl
  have hTa : ∀ j, T (a j) = τ (a j) := ha
  have hTb : ∀ j, T (b j) = τ (b j) := hb
  have key : ∀ (u : heisenbergRankTwo p → ZMod p) (n : F → ZMod p), n ∈ locallyConstantHomsZMod p F →
      (∀ x y, u (x * y) = u x + u y) → (∀ x, u (τ x) = n x) → ∀ x, u (T x) = n x := by
    intro u n hn hu hun x
    have hin : (fun x => u (T x)) ∈ locallyConstantHomsZMod p F := ⟨hT.comp u, fun x y => by
      show u (T (x * y)) = u (T x) + u (T y)
      rw [hTm, hu]⟩
    have := surfaceHom_eq_zero_of_generators p F g a b hS _ ((locallyConstantHomsZMod p F).sub_mem hin hn)
      (fun j => by simp [hTa, hun]) (fun j => by simp [hTb, hun]) x
    exact sub_eq_zero.1 this
  have e1 := key (fun x => x.u1) l hl (fun _ _ => rfl) (fun _ => rfl)
  have e2 := key (fun x => x.u2) m hm (fun _ _ => rfl) (fun _ => rfl)
  have e3 := key (fun x => x.v1) l' hl' (fun _ _ => rfl) (fun _ => rfl)
  have e4 := key (fun x => x.v2) m' hm' (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨fun x => (T x).z, hT.comp (fun x => x.z), fun x y => ?_⟩
  show (T (x * y)).z = (T x).z + (T y).z + _
  rw [hTm, Hs_mul_z, e1 x, e2 x, e3 y, e4 y]
end surf

section dens
variable {F Gt : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
  [Group Gt] [TopologicalSpace Gt] [IsTopologicalGroup Gt] [CompactSpace Gt]

theorem hom_eq_zero_on_comap_cyc (π : Gt →* F) (hπ : Continuous π) (ct : Gt) (D : Gt → ZMod p)
    (hD : isLocallyConstantHomZMod p ((Cyc (π ct)).comap π) D) (hker : ∀ z, π z = 1 → D z = 0) (hc : D ct = 0) :
    ∀ y ∈ (Cyc (π ct)).comap π, D y = 0 := by
  let C := (Cyc (π ct)).comap π
  have hCc : IsClosed (C : Set Gt) :=
    (Subgroup.isClosed_topologicalClosure _).preimage hπ
  let K : Subgroup Gt :=
    { carrier := {y | y ∈ C ∧ D y = 0}
      one_mem' := ⟨C.one_mem, homP_map_one p hD⟩
      mul_mem' := fun {x y} hx hy => ⟨C.mul_mem hx.1 hy.1, by
        rw [hD.2 x hx.1 y hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨C.inv_mem hx.1, by
        have := hD.2 x hx.1 x⁻¹ (C.inv_mem hx.1)
        rw [mul_inv_cancel, homP_map_one p hD, hx.2, zero_add] at this
        exact this.symm⟩ }
  have hKc : IsClosed (K : Set Gt) := by
    have h1 : IsClosed {y : C | D y = 0} := hD.1.isClosed_fiber 0
    have h2 := hCc.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨⟨y, hy⟩, h0, rfl⟩
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      exact ⟨hy, h0⟩
  have hKm : IsClosed ((K.map π : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact (hKc.isCompact.image hπ).isClosed
  have hct : ct ∈ C := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hle : Cyc (π ct) ≤ K.map π := by
    apply Subgroup.topologicalClosure_minimal _ _ hKm
    rw [Subgroup.zpowers_le]
    exact ⟨ct, ⟨hct, hc⟩, rfl⟩
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hle hy
  have h1 : π (z⁻¹ * y) = 1 := by rw [map_mul, map_inv, hzy, inv_mul_cancel]
  have h2 := hD.2 z hz.1 (z⁻¹ * y) (C.mul_mem (C.inv_mem hz.1) hy)
  rw [mul_inv_cancel_left, hz.2, hker _ h1, add_zero] at h2
  exact h2
end dens

theorem hom_conj_eq_of_mem_coset {G : Type} [Group G] (S : Subgroup G) (h : G → ZMod p)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, h (x * y) = h x + h y) (x x2 z : G) (hy : x⁻¹ * x2 ∈ S)
    (hu : x⁻¹ * z * x ∈ S) : h (x⁻¹ * z * x) = h (x2⁻¹ * z * x2) := by
  have hyi : (x⁻¹ * x2)⁻¹ ∈ S := inv_mem hy
  have h1 : h 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    linear_combination -this
  have e : x2⁻¹ * z * x2 = (x⁻¹ * x2)⁻¹ * (x⁻¹ * z * x) * (x⁻¹ * x2) := by group
  rw [e, hadd _ (mul_mem hyi hu) _ hy, hadd _ hyi _ hu]
  have h2 := hadd _ hyi _ hy
  rw [inv_mul_cancel, h1] at h2
  linear_combination h2
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
