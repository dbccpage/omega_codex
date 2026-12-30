import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.NormalizingSection

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
noncomputable section

theorem am_cont {X F : Type} [TopologicalSpace X] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g : X → F)
    (h : ∀ N : OpenNormalSubgroup F, ∀ x₀ : X, ∀ᶠ x in 𝓝 x₀,
      (g x : F ⧸ N.toSubgroup) = (g x₀ : F ⧸ N.toSubgroup)) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x₀ U hU => ?_
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F)
    (U := (fun z => g x₀ * z) ⁻¹' V) (hV.preimage (continuous_const.mul continuous_id)) (by simpa using hx)
  refine (h N x₀).mono fun x hx => hVU ?_
  have := hN (QuotientGroup.eq.1 hx.symm)
  simpa using this

theorem am_tube {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [CompactSpace D] (g : X × D → Y)
    (hg : IsLocallyConstant g) (x₀ : X) : ∀ᶠ x in 𝓝 x₀, ∀ d : D, g (x, d) = g (x₀, d) := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x d => g (x, d) = g (x₀, d)) fun d _ => by
      have h2 : IsLocallyConstant fun z : X × D => g (x₀, z.2) :=
        hg.comp_continuous (continuous_const.prodMk continuous_snd)
      filter_upwards [hg.eventually_eq (x₀, d), h2.eventually_eq (x₀, d)] with z a b
      exact a.trans b.symm
  exact this.mono fun x hx d => hx d trivial

variable {p : ℕ} [Fact p.Prime] {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {F : Type} [Group F] [TopologicalSpace F] {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

omit [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] in
theorem am_cmp_map {P P' : Type} [Group P] [Group P'] (r : P →* P') {φ : ∀ v : Fin (S.r + 1), D v →* P}
    {s : Fin k → P} (h : Cmp y φ s) : Cmp y (fun v => r.comp (φ v)) fun e => r (s e) := fun e => by
  simpa using congrArg r (h e)

omit [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [TopologicalSpace F] in
theorem am_over_map {P P' : Type} [Group P] [Group P'] (r : P →* P') {φ : ∀ v : Fin (S.r + 1), D v →* P}
    {s : Fin k → P} {ψ : F →* P} {q : Fin (S.r + 1) → P} (h : Over i t φ s ψ q) :
    Over i t (fun v => r.comp (φ v)) (fun e => r (s e)) (r.comp ψ) fun v => r (q v) :=
  ⟨fun v d => by simpa using congrArg r (h.1 v d), fun e => by simpa using congrArg r (h.2 e)⟩

theorem am_par [∀ v : Fin (S.r + 1), CompactSpace (D v)] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) (hU : IsProPFundamentalGroup p y i t) {X : Type} [TopologicalSpace X]
    (φ : X → ∀ v : Fin (S.r + 1), D v →* F) (s : X → Fin k → F) (ψ : X → F →* F) (q : X → Fin (S.r + 1) → F)
    (hφ : ∀ v, Continuous fun z : X × D v => φ z.1 v z.2) (hs : ∀ e, Continuous fun x => s x e)
    (hc : ∀ x, Cmp y (φ x) (s x)) (hψ : ∀ x, Continuous (ψ x)) (hq : ∀ x, q x 0 = 1)
    (ho : ∀ x, Over i t (φ x) (s x) (ψ x) (q x)) :
    (Continuous fun z : X × F => ψ z.1 z.2) ∧ ∀ v, Continuous fun x => q x v := by
  have key : ∀ N : OpenNormalSubgroup F, ∀ x₀ : X, ∀ᶠ x in 𝓝 x₀,
      (∀ f, (ψ x f : F ⧸ N.toSubgroup) = ψ x₀ f) ∧ ∀ v, (q x v : F ⧸ N.toSubgroup) = q x₀ v := fun N x₀ => by
    have hNo : IsOpen (N.toSubgroup : Set F) := N.isOpen
    obtain ⟨m, hm⟩ := hP _ hNo inferInstance
    have : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ hNo
    have hpg : IsPGroup p (F ⧸ N.toSubgroup) := IsPGroup.of_card hm
    have : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology hNo
    let r := QuotientGroup.mk' N.toSubgroup
    have hr : IsLocallyConstant r := (IsLocallyConstant.iff_continuous _).2 continuous_quotient_mk'
    have e1 : ∀ᶠ x in 𝓝 x₀, ∀ v d, r (φ x v d) = r (φ x₀ v d) :=
      eventually_all.2 fun v => am_tube _ (hr.comp_continuous (hφ v)) x₀
    have e2 : ∀ᶠ x in 𝓝 x₀, ∀ e, r (s x e) = r (s x₀ e) :=
      eventually_all.2 fun e => (hr.comp_continuous (hs e)).eventually_eq x₀
    filter_upwards [e1, e2] with x a b
    have o1 := am_over_map r (ho x)
    rw [show (fun v => r.comp (φ x v)) = fun v => r.comp (φ x₀ v) from funext fun v => MonoidHom.ext (a v),
      show (fun e => r (s x e)) = fun e => r (s x₀ e) from funext b] at o1
    have := (hU.2.2 _ hpg _ _ (fun v => hr.comp_continuous ((hφ v).comp (Continuous.prodMk_right x₀)))
      (am_cmp_map r (hc x₀))).unique (y₁ := (r.comp (ψ x), fun v => r (q x v)))
      (y₂ := (r.comp (ψ x₀), fun v => r (q x₀ v)))
      ⟨hr.comp_continuous (hψ x), by simp [hq], o1⟩
      ⟨hr.comp_continuous (hψ x₀), by simp [hq], am_over_map r (ho x₀)⟩
    exact ⟨fun f => DFunLike.congr_fun (congrArg Prod.fst this) f, fun v => congrFun (congrArg Prod.snd this) v⟩
  refine ⟨am_cont _ fun N z₀ => ?_, fun v => am_cont _ fun N x₀ => (key N x₀).mono fun x h => h.2 v⟩
  have : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have h2 : IsLocallyConstant fun z : X × F => (ψ z₀.1 z.2 : F ⧸ N.toSubgroup) :=
    (IsLocallyConstant.iff_continuous _).2 (continuous_quotient_mk'.comp ((hψ _).comp continuous_snd))
  filter_upwards [continuous_fst.continuousAt.eventually (key N z₀.1), h2.eventually_eq z₀] with z a b
  exact (a.1 _).trans b

theorem am_up [CompactSpace F] {F' : Type} [Group F'] [TopologicalSpace F'] [T2Space F'] (j : F →* F')
    (hj : Continuous j) (hb : Function.Bijective j) (hU : IsProPFundamentalGroup p y i t) :
    IsProPFundamentalGroup p y (fun v => j.comp (i v)) fun e => j (t e) := by
  let u := MulEquiv.ofBijective j hb
  have hu : Continuous u.symm :=
    (show Continuous u.toEquiv from hj).continuous_symm_of_equiv_compact_to_t2
  refine ⟨fun v => hj.comp (hU.1 v), am_cmp_map j hU.2.1, fun P _ _ hp φ s hφ hc => ?_⟩
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, ha⟩ := hU.2.2 P hp φ s hφ hc
  have e : ∀ f, u.symm (j f) = f := u.symm_apply_apply
  refine ⟨(a.1.comp u.symm.toMonoidHom, a.2), ⟨a1.comp_continuous hu, a2, fun v d => ?_, fun e' => ?_⟩,
    fun b ⟨b1, b2, b3⟩ => ?_⟩
  · exact (congrArg a.1 (e _)).trans (a3 v d)
  · exact (congrArg a.1 (e _)).trans (a4 e')
  · have := ha (b.1.comp j, b.2) ⟨b1.comp_continuous hj, b2, b3⟩
    subst this
    exact Prod.ext (MonoidHom.ext fun f => congrArg b.1 (u.apply_symm_apply f).symm) rfl

end
end AbsoluteGrothendieck.NodalDataConverse
