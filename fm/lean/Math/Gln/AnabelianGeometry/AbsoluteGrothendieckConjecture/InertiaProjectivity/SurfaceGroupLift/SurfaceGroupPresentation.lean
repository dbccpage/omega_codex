import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.FreeProPEndomorphisms

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fin_two_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

theorem finite_multiplicative_zmod : Finite (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  infer_instance

theorem isPGroup_multiplicative_zmod : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.card_multiplicative_zmod, pow_one])

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
  [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (a b : Fin g → (⊤ : Subgroup F)) (pr : Ph →* F)

def toTopSubgroupHom (G : Type) [Group G] : G →* (⊤ : Subgroup G) :=
  { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem toTopSubgroupHom_cont (G : Type) [Group G] [TopologicalSpace G] :
    Continuous (toTopSubgroupHom G) := continuous_id.subtype_mk _

theorem surfaceCover_surjective (hPF : ProP p F) (hS : SurfSys p ⊤ g a b) (hprc : Continuous pr)
    (hpa : ∀ i, pr (gen (i, 0)) = a i) (hpb : ∀ i, pr (gen (i, 1)) = b i) :
    Function.Surjective pr := by
  intro y
  by_contra hy
  have hK : IsClosed ((pr.range : Subgroup F) : Set F) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hprc).isClosed
  have hy' : y ∉ pr.range := fun h => hy (MonoidHom.mem_range.1 h)
  obtain ⟨m, hm, ⟨x0, hx0⟩, hmK⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hPF pr.range hK hy'
  let t : (⊤ : Subgroup F) →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (m x)
      map_one' := by
        have h := hm.2 1 1
        rw [mul_one] at h
        have h0 : m 1 = 0 := by simpa using h
        show Multiplicative.ofAdd (m ((1 : (⊤ : Subgroup F)) : F)) = 1
        rw [Subgroup.coe_one, h0]; rfl
      map_mul' := fun x z => by
        show Multiplicative.ofAdd (m ((x * z : (⊤ : Subgroup F)) : F)) = _
        rw [Subgroup.coe_mul, hm.2]; rfl }
  have htl : IsLocallyConstant t :=
    (hm.1.comp Multiplicative.ofAdd).comp_continuous continuous_subtype_val
  have := finite_multiplicative_zmod p
  have hrel : (List.ofFn fun i : Fin g => (1 : Multiplicative (ZMod p)) * 1 * (1)⁻¹ * (1)⁻¹).prod
      = 1 := by simp
  have hu := (hS.2.2 (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod p) (fun _ => 1) (fun _ => 1) hrel).unique
    (y₁ := t) (y₂ := 1)
    ⟨htl, fun i => by
      show Multiplicative.ofAdd (m (a i : F)) = 1
      rw [← hpa i, hmK _ ⟨_, rfl⟩]; rfl, fun i => by
      show Multiplicative.ofAdd (m (b i : F)) = 1
      rw [← hpb i, hmK _ ⟨_, rfl⟩]; rfl⟩
    ⟨IsLocallyConstant.const 1, fun _ => rfl, fun _ => rfl⟩
  have h1 := DFunLike.congr_fun hu ⟨x0, Subgroup.mem_top x0⟩
  exact hx0 (Multiplicative.ofAdd.injective h1)

theorem proj_surface_relator_eq_one (hS : SurfSys p ⊤ g a b)
    (hpa : ∀ i, pr (gen (i, 0)) = a i) (hpb : ∀ i, pr (gen (i, 1)) = b i) :
    pr (w21_x gen) = 1 := by
  have h := congrArg (Subgroup.subtype (⊤ : Subgroup F)) hS.2.1
  rw [map_one, map_list_prod, List.map_ofFn] at h
  rw [map_commutator_product, w21_x, ← List.ofFn_eq_map, ← h]
  congr 2
  funext i
  simp [hpa, hpb]

theorem p_R_normal : (surfaceRelatorClosure gen).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem surfaceCover_eq_one_iff_mem_relation (hP : ProP p Ph) (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen))
    (hS : SurfSys p ⊤ g a b) (hprc : Continuous pr)
    (hpa : ∀ i, pr (gen (i, 0)) = a i) (hpb : ∀ i, pr (gen (i, 1)) = b i) (v : Ph) :
    pr v = 1 ↔ v ∈ surfaceRelatorClosure gen := by
  have hx1 := proj_surface_relator_eq_one p gen a b pr hS hpa hpb
  constructor
  · intro hv
    by_contra hvR
    have hRn : (surfaceRelatorClosure gen).Normal := p_R_normal gen
    have hRc : IsClosed ((surfaceRelatorClosure gen : Subgroup Ph) : Set Ph) :=
      Subgroup.isClosed_topologicalClosure _
    have hUo : IsOpen {u : Ph | v * u ∉ ((surfaceRelatorClosure gen : Subgroup Ph) : Set Ph)} :=
      hRc.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have h1U : (1 : Ph) ∈ {u : Ph | v * u ∉ ((surfaceRelatorClosure gen : Subgroup Ph) : Set Ph)} := by
      simpa using hvR
    obtain ⟨N, hNo, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds _ (hUo.mem_nhds h1U)
    have := hNn
    let L : Subgroup Ph := surfaceRelatorClosure gen ⊔ N
    have hLo : IsOpen (L : Set Ph) := Subgroup.isOpen_mono le_sup_right hNo
    have hvL : v ∉ L := by
      intro hvL
      have h2 : v ∈ ((surfaceRelatorClosure gen ⊔ N : Subgroup Ph) : Set Ph) := hvL
      rw [Subgroup.mul_normal] at h2
      obtain ⟨r, hr, n, hn, hrn⟩ := Set.mem_mul.1 h2
      have h3 : v * n⁻¹ ∉ ((surfaceRelatorClosure gen : Subgroup Ph) : Set Ph) := hNU (N.inv_mem hn)
      apply h3
      rw [← hrn, mul_inv_cancel_right]
      exact hr
    obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hP L hLo
    have hxL : w21_x gen ∈ L := (le_sup_left : surfaceRelatorClosure gen ≤ L)
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))
    have hrel : (List.ofFn fun i : Fin g => (QuotientGroup.mk' L (gen (i, 0))) *
        (QuotientGroup.mk' L (gen (i, 1))) * (QuotientGroup.mk' L (gen (i, 0)))⁻¹ *
        (QuotientGroup.mk' L (gen (i, 1)))⁻¹).prod = 1 := by
      have h4 : QuotientGroup.mk' L (w21_x gen) = 1 := (QuotientGroup.eq_one_iff _).2 hxL
      rw [map_commutator_product, w21_x, ← List.ofFn_eq_map] at h4
      exact h4
    obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (Ph ⧸ L) hpg
      (fun i => QuotientGroup.mk' L (gen (i, 0))) (fun i => QuotientGroup.mk' L (gen (i, 1))) hrel
    have hU := universal_property_of_freeSys p gen hF
    have hu := (hU (Ph ⧸ L) hpg (fun s => QuotientGroup.mk' L (gen s)) (map_one _)).unique
      (y₁ := t.comp ((toTopSubgroupHom F).comp pr)) (y₂ := QuotientGroup.mk' L)
      ⟨htl.comp_continuous ((toTopSubgroupHom_cont F).comp hprc), fun s => by
        obtain ⟨i, j⟩ := s
        rcases fin_two_eq_zero_or_one j with rfl | rfl
        · have e1 : (toTopSubgroupHom F) (pr (gen (i, 0))) = a i := Subtype.ext (hpa i)
          show t ((toTopSubgroupHom F) (pr (gen (i, 0)))) = _
          rw [e1, hta]
        · have e1 : (toTopSubgroupHom F) (pr (gen (i, 1))) = b i := Subtype.ext (hpb i)
          show t ((toTopSubgroupHom F) (pr (gen (i, 1)))) = _
          rw [e1, htb]⟩
      ⟨isLocallyConstant_quotientGroup_mk L hLo, fun _ => rfl⟩
    have h5 := DFunLike.congr_fun hu v
    have h6 : t ((toTopSubgroupHom F) (pr v)) = QuotientGroup.mk' L v := h5
    rw [hv, map_one, map_one] at h6
    exact hvL ((QuotientGroup.eq_one_iff _).1 h6.symm)
  · intro hv
    have hKc : IsClosed ((pr.ker : Subgroup Ph) : Set Ph) := by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage hprc
    have hle : surfaceRelatorClosure gen ≤ pr.ker :=
      Subgroup.topologicalClosure_minimal _
        (Subgroup.normalClosure_le_normal (by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact hx1)) hKc
    exact hle hv
end

theorem exists_surface_group_presentation {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hPF : ProP p F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b) :
    ∃ (Ph : Type) (_ : Group Ph) (_ : TopologicalSpace Ph) (_ : IsTopologicalGroup Ph)
      (_ : CompactSpace Ph) (_ : T2Space Ph) (_ : TotallyDisconnectedSpace Ph)
      (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph),
      ProP p Ph ∧ FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen) ∧ Continuous pr ∧
      Function.Surjective pr ∧ (∀ v : Ph, pr v = 1 ↔ v ∈ surfaceRelatorClosure gen) ∧ Continuous e ∧
      e (Multiplicative.ofAdd 1) = w21_x gen ∧ (∀ i, pr (gen (i, 0)) = a i) ∧
      (∀ i, pr (gen (i, 1)) = b i) := by
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, x, hP, hx⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p (g * 2)
  let gen : Fin g × Fin 2 → Ph := fun s => (x (finProdFinEquiv s) : Ph)
  have hb : surfaceBasisTop gen = x := by
    funext j
    apply Subtype.ext
    show (x (finProdFinEquiv (finProdFinEquiv.symm j)) : Ph) = x j
    rw [Equiv.apply_symm_apply]
  have hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen) := by rw [hb]; exact hx
  obtain ⟨pr, hprc, hprg⟩ := dbl_lim p gen 1 (universal_property_of_freeSys p gen hF) F hPF
    (fun s => if s.2 = 0 then (a s.1 : F) else (b s.1 : F)) (map_one _)
  have hpa : ∀ i, pr (gen (i, 0)) = a i := fun i => by rw [hprg]; simp
  have hpb : ∀ i, pr (gen (i, 1)) = b i := fun i => by rw [hprg]; simp
  obtain ⟨e, hec, he1, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP (w21_x gen)
  exact ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, e, hP, hF, hprc,
    surfaceCover_surjective p gen a b pr hPF hS hprc hpa hpb,
    surfaceCover_eq_one_iff_mem_relation p gen a b pr hP hF hS hprc hpa hpb, hec, he1, hpa, hpb⟩
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
