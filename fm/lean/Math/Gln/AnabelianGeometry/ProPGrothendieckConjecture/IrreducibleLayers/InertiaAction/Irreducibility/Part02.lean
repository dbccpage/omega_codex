import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative ProPGrothendieck.IR.J2 ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem n1_st {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] {χ : B →* ℤ_[p]ˣ} (M : Mx χ g n F E)
    {W : Subgroup E} [W.Normal] (o : IsOpen (W : Set E)) {a : E} (h : M.π a ∈ W.map M.π.toMonoidHom) : ∃ l, a ^ p ^ l ∈ W := by
  obtain ⟨w, m, e⟩ := h
  obtain ⟨y, k⟩ := (M.ex (w⁻¹ * a)).1 (by rw [map_mul, map_inv, show M.π w = _ from e, inv_mul_cancel])
  obtain ⟨l, i⟩ := M.S.pro ⟨W.comap M.j.toMonoidHom, o.preimage M.j.continuous⟩
  have t : M.j (y ^ p ^ l) ∈ W := i ▸ (W.comap M.j.toMonoidHom).pow_index_mem y
  refine ⟨l, ?_⟩
  rw [map_pow, k, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem m), one_mul] at t
  exact (QuotientGroup.eq_one_iff _).1 t
theorem exists_open_subgroup_killed_by_Ho_zmod {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} (o : IsOpen (O : Set Q)) (fe : IsFreeProPRankAtLeastThree p x) :
    ∃ O' : Subgroup Q, IsOpen (O' : Set Q) ∧ ∀ y ∈ O', y ∈ O ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom O f → f y = 0 := by
  have : Finite {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t} := .of_injective (fun t => t.1 ∘ x) fun t s e =>
    Subtype.ext ((fe.2 _ (.of_card (n := 1) (by simp)) _).unique ⟨t.2, e⟩ ⟨s.2, rfl⟩)
  refine ⟨(⨅ t : {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t}, t.1.ker).map O.subtype, o.isOpenMap_subtype_val _ ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun t => t.2 {1}
  rintro _ ⟨y, m, rfl⟩
  exact ⟨y.2, fun f a => Subgroup.mem_iInf.1 m ⟨.mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (a.2.2 _ u.2 _ v.2),
    (IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (a.1.comp continuous_subtype_val))⟩⟩
theorem n1_of (uv : UV) (fk : LayerFreeFaithfulOnHomology) (t2 : T2) (u0 : U0) (c1 : C1) : N1 := by
  intro p _ g n X D O hp g2 gm sb n1 ph U ir
  obtain ⟨gm', sb', -⟩ := u0 p g n X D O hp g2 gm sb n1 ph U
  replace c1 := c1 p g n X D O hp g2 gm sb n1 ph U
  generalize O.comap U.A.φ.toMonoidHom = O₁ at *
  obtain ⟨r, a, fe⟩ := (fk p g _ U.fo _ O₁ hp g2 gm' sb').1 n.succ_ne_zero
  have pp : ProP p U.P := fun N o _ => U.A.N.S.pro ⟨N, o⟩
  let κ := (KernelConj U.A.N).comp (up D U).subtype
  have eG : kernelConjSet U.fo (up D U) = cs κ.range := Set.ext fun k => ⟨fun ⟨e, m, o⟩ => ⟨_, ⟨⟨e, m⟩, rfl⟩, o⟩, by rintro ⟨_, ⟨e, rfl⟩, o⟩; exact ⟨e, e.2, o⟩⟩
  have inn : MulAut.conj.range ≤ κ.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨_, gm'.2.2.1 q⟩, kernelConj_j_eq_conj _ q⟩
  have hG : ∀ k ∈ κ.range, Continuous k := by
    rintro _ ⟨e, rfl⟩
    exact continuous_kernelConj_apply _ continuous_const continuous_id
  have cr : IsOpenAndStable (cs κ.range) O₁ := ⟨sb'.1, by rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; exact sb'.2 e⟩
  obtain ⟨h, x, χ, u⟩ := uv p U.P r a _ hp pp fe inn hG O₁ sb'.1
  have : CompactSpace (up D U) := isCompact_iff_compactSpace.1 gm'.2.1.isCompact
  obtain ⟨O', o', mem⟩ := exists_open_subgroup_killed_by_Ho_zmod u.1 u.2.1
  obtain ⟨M, hM⟩ : ∃ M : Subgroup (MulAut U.P), ∀ k, k ∈ M ↔ k ∈ (1 : up D U →* Matrix (Fin 0) (Fin 0) ℤ_[p]).ker.map κ ∧ ∀ l : U.P → ℂ_[p], IsZeroExtendedHom O₁ l → l ∘ k = l :=
    ⟨⟨⟨⟨{k | k ∈ _ ∧ ∀ l : U.P → ℂ_[p], IsZeroExtendedHom O₁ l → l ∘ k = l}, fun {_ v} a b => ⟨mul_mem a.1 b.1, fun l o => (congrArg (· ∘ v) (a.2 l o)).trans (b.2 l o)⟩⟩, one_mem _, fun _ _ => rfl⟩,
      fun {u} a => ⟨inv_mem a.1, fun l o => funext fun y => by simpa using (congrFun (a.2 l o) (u⁻¹ y)).symm⟩⟩, fun _ => .rfl⟩
  obtain ⟨B, b1, b2, b3⟩ := eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : U.E)) (P := fun e y => y⁻¹ * KernelConj U.A.N e y ∈ O') fun y _ =>
    ((continuous_snd.inv.mul (continuous_kernelConj_apply U.A.N continuous_fst continuous_snd)).tendsto' _ 1 (by simp)).eventually_mem (o'.mem_nhds O'.one_mem))
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b2 b3
  let A := (X.M.π.comp U.A.N.π).toMonoidHom.ker
  let i : U.P →* A := U.A.N.j.toMonoidHom.codRestrict _ fun y => (congrArg X.M.π (Mx_proj_comp_j _ y)).trans (map_one _)
  rw [eG] at ir ⊢
  refine t2 p U.P r a _ hp pp fe inn hG (up D U) κ 0 1 M O₁ O₁ h x χ continuous_const (continuous_kernelConj_apply _ (continuous_subtype_val.comp continuous_fst) continuous_snd) rfl cr cr le_rfl u hM ir
    A ((KernelConj U.A.N).comp A.subtype) (i.comp O₁.subtype) ?_ (fun y => kernelConj_j_eq_conj _ y.1) (fun e => ?_) fun c k => MonoidHom.ext fun y => c1 (c.comp i)
      (continuous_of_continuousAt_one _ ((continuousOn_iff_continuous_domRestrict.2 k).continuousAt (cr.1.mem_nhds O₁.one_mem))) (fun e m z => ?_) y.2
  · rintro _ ⟨e, rfl⟩
    obtain ⟨q, o⟩ := (X.M.ex _).1 e.2
    exact ⟨⟨e, show U.A.N.π e ∈ D from o ▸ gm.2.2.1 q⟩, rfl⟩
  · have := W.isNormal'.map U.A.N.π.toMonoidHom U.A.N.surj
    obtain ⟨k, m⟩ := n1_st X.M (W := W.toSubgroup.map U.A.N.π.toMonoidHom) (U.A.N.π.toMonoidHom.isOpenMap_of_sigmaCompact U.A.N.surj U.A.N.π.continuous _ W.isOpen) (a := U.A.N.π e)
      (by rw [show X.M.π (U.A.N.π e) = 1 from e.2]; exact one_mem _)
    obtain ⟨l, m⟩ := n1_st U.A.N (W := W.toSubgroup) W.isOpen (a := e.1 ^ p ^ k) (by rwa [map_pow])
    rw [← pow_mul, ← pow_add] at m
    refine ⟨k + l, fun f o => funext fun y => ?_⟩
    obtain ⟨t1, t2⟩ := mem _ (b1 _ (hW m) y trivial)
    change f (KernelConj U.A.N (e.1 ^ p ^ (k + l)) y) = f y
    by_cases w : y ∈ O₁
    · simpa only [t2 f o, mul_inv_cancel_left, add_zero] using o.2.2 _ w _ t1
    · exact (o.2.1 _ fun s => w (by simpa using mul_mem s (inv_mem t1))).trans (o.2.1 y w).symm
  · rw [MonoidHom.comp_apply, show i (KernelConj U.A.N e z) = ⟨e, m⟩ * i z * ⟨e, m⟩⁻¹ from Subtype.ext (j_kernelConj _ e z), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    rfl
end ProPGrothendieck.IR.LogKillsPowerClasses
