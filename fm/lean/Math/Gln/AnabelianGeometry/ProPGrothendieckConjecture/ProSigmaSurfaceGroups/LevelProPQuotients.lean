import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll Up)

theorem map_surfaceRel {G G' : Type} [Group G] [Group G'] (t : G →* G') {g : ℕ} (a b : Fin g → G) : t (rel a b) = rel (t ∘ a) (t ∘ b) := by
  simp only [rel, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]
theorem cuspedRel_zero_eq_rel {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) (x : Fin 0 → G) : CuspedSurfaceGroupWeights.rel a b x = rel a b := by
  simp [CuspedSurfaceGroupWeights.rel, rel]
theorem profiniteSurface_of_preAll {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {a b : Fin g → G} (hg : 2 ≤ g) (h : PreAll a b (ClosedSurfaceTowers.nil G)) :
    SfS Set.univ a b := by
  refine ⟨hg, cuspedRel_zero_eq_rel a b _ ▸ h.1, fun H _ _ _ α β hr => ?_⟩
  obtain ⟨t, ⟨h1, h2, h3, -⟩, hu⟩ := h.2 H α β (ClosedSurfaceTowers.nil H) ((cuspedRel_zero_eq_rel _ _ _).trans hr)
  exact ⟨t, ⟨h1, funext h2, funext h3⟩, fun u ⟨k1, k2, k3⟩ => hu u ⟨k1, congrFun k2, congrFun k3, fun c => c.elim0⟩⟩
theorem sf_of_sfS {p : ℕ} [Fact p.Prime] {P : Set ℕ} (hp : p ∈ P) {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {a b : Fin g → G}
    (h : SfS P a b) : IsProPSurfaceGroup p a b := by
  refine ⟨h.1, h.2.1, fun H _ _ hH => h.2.2 H fun q hq hd => ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hH
  rw [hn] at hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow hd)]

section
variable {P : Set ℕ} {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ}
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isLocallyConstant_quotient_mk_of_isOpen₈ (N : Subgroup Q) [N.Normal] (h : IsOpen (N : Set Q)) : IsLocallyConstant (QuotientGroup.mk' N) :=
  have := QuotientGroup.discreteTopology h
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
omit [T2Space Q] in
theorem mem_of_isClosed_of_surface_generators_mem {a b : Fin g → Q} (h : SfS P a b) (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P)
    (D : Subgroup Q) (hD : IsClosed (D : Set Q)) (ha : ∀ i, a i ∈ D) (hb : ∀ i, b i ∈ D) (y : Q) : y ∈ D := by
  by_contra hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => y * n) ⁻¹' (D : Set Q)ᶜ)
    (hD.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  let m := QuotientGroup.mk' N.toSubgroup
  have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hr : rel (m ∘ a) (m ∘ b) = 1 := by rw [← map_surfaceRel, h.2.1, map_one]
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h.2.2 (D.map m) (fun q hq hd => hP N q hq (hd.trans (Subgroup.card_subgroup_dvd_card _)))
    (fun i => ⟨m (a i), _, ha i, rfl⟩) (fun i => ⟨m (b i), _, hb i, rfl⟩) (Subtype.ext ((map_surfaceRel (D.map m).subtype _ _).trans hr))
  have e := (h.2.2 _ (hP N) _ _ hr).unique (y₁ := (D.map m).subtype.comp t) (y₂ := m)
    ⟨t1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun t2 i), funext fun i => congrArg Subtype.val (congrFun t3 i)⟩
    ⟨isLocallyConstant_quotient_mk_of_isOpen₈ _ N.isOpen, rfl, rfl⟩
  obtain ⟨d, hd, hm⟩ := (t y).2
  have h2 : m y = m d := ((DFunLike.congr_fun e y).symm.trans hm.symm :)
  exact hN (QuotientGroup.eq.1 h2) (by simpa using hd)
theorem exists_map_from_profinite_surface_group {α β : Fin g → G} {a b : Fin g → Q} (h0 : SfS Set.univ α β) (h : SfS P a b)
    (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) :
    ∃ r : G →* Q, Continuous r ∧ Function.Surjective r ∧ r ∘ α = a ∧ r ∘ β = b ∧
      ∀ W : Subgroup G, W.Normal → IsOpen (W : Set G) → (∀ q, q.Prime → q ∣ W.index → q ∈ P) → r.ker ≤ W := by
  let S : Set (G × Q) := Set.range (fun i => (α i, a i)) ∪ Set.range fun i => (β i, b i)
  let H := (Subgroup.closure S).topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have m : ∀ z ∈ S, z ∈ H := fun z hz => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hz)
  let f := (MonoidHom.fst G Q).comp H.subtype
  have fc : Continuous f := continuous_fst.comp continuous_subtype_val
  obtain ⟨r, rc, hr⟩ := CurveSurfaceGroup.as_lift f ((MonoidHom.snd G Q).comp H.subtype) fc
    (mem_of_isClosed_of_surface_generators_mem h0 (fun _ _ _ _ => trivial) f.range (isCompact_range fc).isClosed (fun i => ⟨⟨_, m _ (.inl ⟨i, rfl⟩)⟩, rfl⟩)
      (fun i => ⟨⟨_, m _ (.inr ⟨i, rfl⟩)⟩, rfl⟩)) (continuous_snd.comp continuous_subtype_val) (by
    rintro ⟨⟨x, y⟩, hz⟩ (rfl : x = 1)
    show y = 1
    by_contra hy
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y} : Set Q)ᶜ) isOpen_compl_singleton (Ne.symm hy)
    let k := QuotientGroup.mk' N.toSubgroup
    have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
    obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h0.2.2 _ (fun _ _ _ => trivial) (k ∘ a) (k ∘ b) (by rw [← map_surfaceRel, h.2.1, map_one])
    have : H ≤ (t.comp (MonoidHom.fst G Q)).eqLocus (k.comp (MonoidHom.snd G Q)) := Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 (by
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        exacts [congrFun t2 i, congrFun t3 i]))
      (isClosed_eq (t1.continuous.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd))
    have e : t 1 = k y := this hz
    rw [map_one] at e
    exact hN ((QuotientGroup.eq_one_iff y).1 e.symm) rfl)
  have ra : r ∘ α = a := funext fun i => hr ⟨_, m _ (.inl ⟨i, rfl⟩)⟩
  have rb : r ∘ β = b := funext fun i => hr ⟨_, m _ (.inr ⟨i, rfl⟩)⟩
  refine ⟨r, rc, mem_of_isClosed_of_surface_generators_mem h hP r.range (isCompact_range rc).isClosed (fun i => ⟨_, congrFun ra i⟩) (fun i => ⟨_, congrFun rb i⟩),
    ra, rb, fun W _ hW hi x hx => ?_⟩
  let k := QuotientGroup.mk' W
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen _ hW
  have hk : rel (k ∘ α) (k ∘ β) = 1 := by rw [← map_surfaceRel, h0.2.1, map_one]
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h.2.2 _ hi _ _ hk
  have e := (h0.2.2 _ (fun _ _ _ => trivial) _ _ hk).unique (y₁ := t.comp r) (y₂ := k)
    ⟨t1.comp_continuous rc, by rw [← t2, ← ra]; rfl, by rw [← t3, ← rb]; rfl⟩ ⟨isLocallyConstant_quotient_mk_of_isOpen₈ _ hW, rfl, rfl⟩
  refine (QuotientGroup.eq_one_iff x).1 ((DFunLike.congr_fun e x).symm.trans ?_)
  rw [MonoidHom.comp_apply, show r x = 1 from hx, map_one]

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem exists_open_normal_core_prime_dvd_index {p : ℕ} (hp : p.Prime) (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G)) (W : Subgroup U) [W.Normal] (hW : IsOpen (W : Set U))
    {e : ℕ} (he : W.index = p ^ e) : ∃ C : Subgroup G, C.Normal ∧ IsOpen (C : Set G) ∧ C ≤ W.map U.subtype ∧
      ∀ q, q.Prime → q ∣ C.index → q = p ∨ q ∣ U.index := by
  have ho : IsOpen (W.map U.subtype : Set G) := hU.isOpenMap_subtype_val _ hW
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have : (W.map U.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(W.map U.subtype).normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ ho)), Subgroup.normalCore_le _, fun q hq hd => ?_⟩
  have := Fact.mk hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ (W.map U.subtype).normalCore) q hd
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have : q ∣ U.index * p ^ e := by
    rw [← hx, orderOf_dvd_iff_pow_eq_one, ← map_pow]
    refine (QuotientGroup.eq_one_iff _).2 fun s => ⟨_, W.pow_index_mem ⟨_, U.pow_index_mem (s * x * s⁻¹)⟩, ?_⟩
    rw [he, map_pow, Subgroup.subtype_apply, ← pow_mul, conj_pow]
  exact ((Nat.Prime.dvd_mul hq).1 this).symm.imp_left fun h => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
omit [T2Space G] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace Q] [CompactSpace Q] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] in
theorem proP_quotient_comap (hp : p ∈ P) (r : G →* Q) (rc : Continuous r) (rs : Function.Surjective r)
    (rk : ∀ W : Subgroup G, W.Normal → IsOpen (W : Set G) → (∀ q, q.Prime → q ∣ W.index → q ∈ P) → r.ker ≤ W)
    (V : Subgroup Q) [V.Normal] (hV : IsOpen (V : Set Q)) (hP : ∀ q, q.Prime → q ∣ V.index → q ∈ P) (q : V →* F) (hq : Up p V q) :
    Up p (V.comap r) (q.comp (r.subgroupComap V)) := by
  have hU : IsOpen (V.comap r : Set G) := hV.preimage rc
  have sc : Continuous (r.subgroupComap V) := (rc.comp continuous_subtype_val).subtype_mk _
  have ss := r.subgroupComap_surjective_of_surjective V rs
  have : CompactSpace (V.comap r) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hU).isCompact
  refine ⟨hq.1.comp sc, hq.2.1.comp ss, fun u => (hq.2.2 _).trans ⟨fun h W _ hW ⟨e, he⟩ => ?_, fun h W _ hW ⟨e, he⟩ =>
    h (W.comap (r.subgroupComap V)) inferInstance (hW.preimage sc) ⟨e, (W.index_comap_of_surjective ss).trans he⟩⟩⟩
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_open_normal_core_prime_dvd_index Fact.out _ hU W hW he
  have hk : (r.subgroupComap V).ker ≤ W := fun x hx => by
    obtain ⟨y, hy, e⟩ := c3 (rk C c1 c2 (fun l hl hd => (c4 l hl hd).elim (· ▸ hp)
      fun h => hP l hl (V.index_comap_of_surjective rs ▸ h)) (show x.1 ∈ r.ker from congrArg Subtype.val hx))
    exact Subtype.ext e ▸ hy
  have hi := (W.index_map_eq ss hk).trans he
  have : (W.map (r.subgroupComap V)).FiniteIndex := ⟨hi ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have := h (W.map (r.subgroupComap V)) (Subgroup.Normal.map ‹_› _ ss) (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (sc.isClosedMap _ (Subgroup.isClosed_of_isOpen _ hW))) ⟨e, hi⟩
  rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_eq_left.2 hk] at this

theorem isProPSurfaceGroup_comp_proP_quotient {U : Subgroup G} (hU : IsOpen (U : Set G)) {q : U →* F} (hq : Up p U q) {α β : Fin g → U} (h : IsProPSurfaceGroup p α β) :
    IsProPSurfaceGroup p (q ∘ α) (q ∘ β) := by
  refine ⟨h.1, by rw [← map_surfaceRel, h.2.1, map_one], fun H _ _ hH a b hr => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3⟩, hu⟩ := h.2.2 H hH a b hr
  obtain ⟨s, s1, s2⟩ := ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p G U hU).2 F q hq).2.2.1 H t hH t1
  refine ⟨s, ⟨s1, funext fun i => (s2 _).trans (congrFun t2 i), funext fun i => (s2 _).trans (congrFun t3 i)⟩, fun s' ⟨k1, k2, k3⟩ => ?_⟩
  have e := hu (s'.comp q) ⟨k1.comp_continuous hq.1, k2, k3⟩
  ext y
  obtain ⟨u, rfl⟩ := hq.2.1 y
  rw [s2, ← e]; rfl

omit [TotallyDisconnectedSpace Q] [T2Space Q] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem exists_isHom_factor_proP_quotient {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {q : V →* F} (hq : Up p V q) {l : Q → ℤ_[p]} (hl : IsHom p ⊤ l) :
    ∃ l' : F → ℤ_[p], IsHom p ⊤ l' ∧ ∀ v, l' (q v) = l v := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  have c : Continuous fun v : V => l v := (continuousOn_univ.1 hl.1).comp continuous_subtype_val
  let L : V →* Multiplicative ℤ_[p] := .mk' (fun x => .ofAdd (l x)) fun x y => by rw [Subgroup.coe_mul, hl.2 _ trivial _ trivial]; rfl
  obtain ⟨L', c', e⟩ := CurveSurfaceGroup.as_lift q L hq.1 hq.2.1 (continuous_ofAdd.comp c) fun v hv => by
    show l v = 0
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let t : V →* Multiplicative (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp L
    have hd : t.ker.index ∣ p ^ n := by
      rw [Subgroup.index_ker]
      simpa using Subgroup.card_subgroup_dvd_card t.range
    have hc : (t.ker : Set V) = {x : V | ‖l x‖ ≤ (p : ℝ) ^ (-n : ℤ)} := Set.ext fun x => by
      rw [Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]; rfl
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
    rw [map_zero]
    exact (hq.2.2 v).1 hv t.ker inferInstance (Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (hc ▸ isClosed_le c.norm continuous_const)) ⟨j, hj⟩
  exact ⟨fun y => (L' y).toAdd, ⟨(continuous_toAdd.comp c').continuousOn, fun x _ y _ => by simp⟩, fun v => congrArg Multiplicative.toAdd (e v)⟩
end

theorem level_proP_quotients_property : aLV := by
  intro p _ P Q _ _ _ _ _ _ F _ _ _ _ _ _ g a b ⟨hp2, hp, hS, hP⟩ V q hV hN hq
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, -, hπ, -, h0, -⟩ := (ProfiniteSurfaceLocalTheorem.instances_section_condition p hp2).2 g hS.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  obtain ⟨r, rc, rs, rfl, rfl, rk⟩ := exists_map_from_profinite_surface_group (profiniteSurface_of_preAll hS.1 h0) hS hP
  have hU : IsOpen (V.comap r : Set π.ker) := hV.preimage rc
  have hq' := proP_quotient_comap hp r rc rs rk V hV (hP ⟨⟨V, hV⟩, hN⟩) q hq
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := rs s
    exact ProfiniteSurfaceLocalTheorem.faithfulActionStatement_holds₂ p _ g α β _ F _ hS.1 h0 hU inferInstance hq' s fun u u' e => hs _ _ (by
      show r u' = r s * r u * (r s)⁻¹
      rw [e, map_mul, map_mul, map_inv])
  have H := ProfiniteSurfaceLocalTheorem.openSubgroupIsSurfaceGroup_holds _ g α β _ (le_of_lt hS.1) h0 hU
  rw [V.index_comap_of_surjective rs] at H
  obtain ⟨α1, β1, h1, ho⟩ := H
  have := Subgroup.quotient_finite_of_isOpen _ hV
  have hi : V.index ≠ 0 := V.index_ne_zero_of_finite
  have hg : 2 ≤ V.index * (g - 1) + 1 := Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by have := hS.1; omega))
  have s1 := surfaceSystem_top_of_isProPSurfaceGroup (isProPSurfaceGroup_comp_proP_quotient hU hq' (sf_of_sfS (Set.mem_univ p) (profiniteSurface_of_preAll hg h1)))
  refine ⟨_, _, ⟨hp2, ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 F q hq).1, s1⟩, fun ψ κ u hψ hκ => ?_⟩
  obtain ⟨z, hz⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p s1 κ
  have hr : ∀ l, IsHom p ⊤ l → IsHom p ⊤ fun x => l (r x) := fun l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp rc).continuousOn, fun x _ y _ => (congrArg l (map_mul r x y)).trans (hl.2 _ trivial _ trivial)⟩
  have hψ' : ∀ l, IsHom p ⊤ l → IsHom p ⊤ fun x => l (ψ x) := fun l hl =>
    ⟨((continuousOn_univ.1 hl.1).comp hψ).continuousOn, fun x _ y _ => (congrArg l (map_mul ψ x y)).trans (hl.2 _ trivial _ trivial)⟩
  have hz' : ActsOnSecondHomologyBy p (tp (r ∘ α)) (tp (r ∘ β)) ψ z := fun l l' hl hl' => by
    obtain ⟨m, hm, em⟩ := exists_isHom_factor_proP_quotient hV hq hl
    obtain ⟨m', hm', em'⟩ := exists_isHom_factor_proP_quotient hV hq hl'
    have k : ∀ v, m (κ (q v)) = l (ψ v) ∧ m' (κ (q v)) = l' (ψ v) := fun v => by
      obtain ⟨v', e1, e2⟩ := hκ v
      rw [← e1, ← e2, em, em']
      exact ⟨rfl, rfl⟩
    have e := hz m m' hm hm'
    have e1 := ho p _ _ (hr _ hl) (hr _ hl')
    have e2 := ho p _ _ (hr _ (hψ' _ hl)) (hr _ (hψ' _ hl'))
    simp only [SecondMomentModules.om, Function.comp_apply, MonoidHom.comp_apply, em, em', (k _).1, (k _).2] at e e1 e2 ⊢
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hi : (V.index : ℤ_[p]) ≠ 0) ?_
    rw [← e2, mul_left_comm, ← e1]
    exact e
  exact ⟨fun h => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p (surfaceSystem_top_of_isProPSurfaceGroup (sf_of_sfS hp hS)) hz' h ▸ hz, fun h => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p s1 hz h ▸ hz'⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
