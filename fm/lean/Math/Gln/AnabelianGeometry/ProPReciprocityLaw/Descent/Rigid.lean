import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.UniversalCover
open Filter Topology Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Descent

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g : ℕ} {k P : Type} [Field k] [Group P] [TopologicalSpace P] (X Y : UniversalCover p k P)

theorem mem_level_iff_apply_mem (ε : X.E ≃+* Y.E) {α : MulAut P} (hα : ∀ γ y, ε (γ • y) = α γ • ε y)
    {U : Subgroup P} (hU : ∀ γ, γ ∈ U ↔ α γ ∈ U) (y : X.E) : y ∈ X.level U ↔ ε y ∈ Y.level U := by
  rw [mem_level, mem_level, α.surjective.forall (p := fun γ => γ ∈ U → γ • ε y = ε y)]
  exact forall_congr' fun γ => imp_congr (hU γ) (by simp [← hα])

variable [Fact p.Prime] [IsAlgClosed k] [CharZero k] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem eventually_adjoin_polar {t r : X.F} (h : IsCanonicalPencil k t r) :
    ∀ᶠ N : OpenNormalSubgroup P in atBot, IntermediateField.adjoin k
      (polar k (algebraMap X.F (X.cover N.toSubgroup) t) : Set (X.cover N.toSubgroup)) = ⊤ := by
  obtain ⟨f, hf, onto⟩ := (Genus.bundled hP).exists_homology 1
  filter_upwards [eventually_le_atBot ⟨⟨f.ker, hf {1}⟩, f.normal_ker⟩] with N hN
  refine h.adjoin_polar ?_ (X.ramificationIndex_cover _)
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  calc 4 < 2 ^ (2 * 2) := by norm_num
    _ ≤ p ^ (2 * g) := by have := (Fact.out : p.Prime).two_le; gcongr; omega
    _ = f.ker.index := by rw [Subgroup.index_ker, f.range_eq_top.2 onto]; simp
    _ ≤ _ := (Subgroup.index_antitone (H := N.toSubgroup) hN).trans (X.finrank_cover _).ge

variable [RiemannExistence]

variable (k) in
theorem exists_rigid_level : ∃ N : OpenNormalSubgroup P, ∀ (X : UniversalCover p k P)
    (ε : X.E ≃ₐ[k] X.E) (α : MulAut P), (∀ γ y, ε (γ • y) = α γ • ε y) → (∀ γ, γ⁻¹ * α γ ∈ N) →
      ∃ δ : P, ∀ y, δ • y = ε y := by
  obtain ⟨f, hc, hf⟩ := (Genus.bundled hP).exists_homology 2
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup P, N.toSubgroup ≤ f.ker := ⟨⟨⟨f.ker, hc {1}⟩, f.normal_ker⟩, le_rfl⟩
  refine ⟨N, fun X ε α hα small => X.exists_smul_eq ε.toRingEquiv fun y hy => ?_⟩
  let L := X.cover N.toSubgroup
  obtain ⟨e, he⟩ : ∃ e : L ≃ₐ[k] L, ∀ y, (e y).1 = ε y :=
    ⟨.ofRingEquiv (f := ε.toRingEquiv.restrict L L <|
      X.mem_level_iff_apply_mem X ε.toRingEquiv hα (Levels.mem_iff_apply_mem small))
      fun c => Subtype.ext (ε.commutes c), fun _ => rfl⟩
  obtain rfl := X.genus_eq hP
  refine (he _).symm.trans <| congrArg Subtype.val <|
    apply_algebraMap_of_commute (p := p) (E := L) (G := Gal(L/X.F)) hg
      ((X.isUnramifiedCover X.F).intermediateField L)
      ((X.deck N).liftOfSurjective (X.deck_surjective N) ⟨f, (X.ker_deck N).trans_le hN⟩)
      (hf.forall.2 fun γ => ⟨X.deck N γ, MonoidHom.liftOfRightInverse_comp_apply ..⟩) e
      ((X.deck_surjective N).forall.2 fun γ z => Subtype.ext ?_) ⟨y, hy⟩
  rw [AlgEquiv.smul_def, AlgEquiv.smul_def, he, coe_deck, coe_deck, hα, ← he, ← inv_smul_eq_iff, ← mul_smul]
  exact X.mem_cover.1 (e z).2 _ (small γ)

theorem exists_level_apply_eq (y : X.E) : ∃ N : OpenNormalSubgroup P, ∀ (ε : X.E ≃ₐ[k] X.E) (α : MulAut P),
    (∀ γ y, ε (γ • y) = α γ • ε y) → (∀ γ, γ⁻¹ * α γ ∈ N) → ε y = y := by
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup P, ∀ γ ∈ V, γ • y = y := ⟨⟨_, X.isOpen y⟩, fun _ => id⟩
  obtain ⟨M, hM⟩ := exists_rigid_level k (hg.trans (X.le_genus_level hP V)) (X.isProSurfaceGroup_level hP.1 V)
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 M.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter V.isOpen)
    ⟨e.ge M.one_mem, V.one_mem⟩
  refine ⟨N, fun ε α hα small => ?_⟩
  have coe := Levels.coe_restrictAut (V := V.toSubgroup) (Levels.mem_iff_apply_mem fun γ => (hN (small γ)).2)
  obtain ⟨δ, hδ⟩ := hM (X.restrict V) ε (restrictAut _ α)
    (fun γ (z : X.E) => (hα γ z).trans (congrArg (· • ε z) (coe γ).symm))
    fun γ => e.le (by simpa [coe] using (hN (small γ)).1)
  exact (hδ y).symm.trans (hV δ δ.2)

theorem apply_eq_of_commute (ε : X.E ≃ₐ[k] X.E) (h : ∀ (γ : P) y, ε (γ • y) = γ • ε y) (y : X.E) :
    ε y = y :=
  (X.exists_level_apply_eq hg hP y).elim fun _ hN => hN ε 1 h (by simp)

theorem ringEquiv_ext {ε ε' : X.E ≃+* Y.E} {α : P → P}
    (hc : ∀ c, ε (algebraMap k X.E c) = ε' (algebraMap k X.E c)) (h : ∀ γ y, ε (γ • y) = α γ • ε y)
    (h' : ∀ γ y, ε' (γ • y) = α γ • ε' y) : ε = ε' :=
  RingEquiv.ext fun y => ε'.symm_apply_eq.1 <| X.apply_eq_of_commute hg hP
    (.ofRingEquiv (f := ε.trans ε'.symm) (by simp [hc])) (by simp [ε'.symm_apply_eq, h, h']) y

include X in
theorem eq_one_of_commute (V : OpenSubgroup P) {δ : P} (h : ∀ γ ∈ V, Commute δ γ) : δ = 1 :=
  faithfulSMul_iff.1 X.faithfulSMul δ <|
    (X.restrict V).apply_eq_of_commute (hg.trans (X.le_genus_level hP V)) (X.isProSurfaceGroup_level hP.1 V)
      (MulSemiringAction.toAlgEquiv k X.E δ) fun γ (y : X.E) =>
        show δ • γ.1 • y = γ.1 • δ • y by rw [smul_smul, h γ γ.2, mul_smul]

theorem isomorphic_of_forall_level (h : ∀ N : OpenNormalSubgroup P, ∃ (ε : X.E ≃ₐ[k] Y.E) (α : MulAut P),
    (∀ γ y, ε (γ • y) = α γ • ε y) ∧ ∀ γ, γ⁻¹ * α γ ∈ N) :
    ∃ ε : X.E ≃ₐ[k] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  obtain ⟨N₀, rigid⟩ := exists_rigid_level k hg hP
  have : Nonempty (OpenNormalSubgroup P) := ⟨N₀⟩
  obtain ⟨ε, α, hα, small⟩ := h N₀
  let S (N : OpenNormalSubgroup P) : Set P := ⋂ γ, {δ | γ⁻¹ * (δ * α γ * δ⁻¹) ∈ N}
  have closed (N) : IsClosed (S N) := isClosed_iInter fun γ => N.isClosed.preimage (by fun_prop)
  have nonempty (N) : (S N).Nonempty := by
    obtain ⟨ε', β, hβ, small'⟩ := h (N₀ ⊓ N)
    obtain ⟨δ, hδ⟩ := rigid Y (ε.symm.trans ε') (α.symm.trans β)
      (α.surjective.forall.2 fun γ => ε.surjective.forall.2 fun y => by simp [← hα, hβ]) <|
      α.surjective.forall.2 fun γ => by
        simpa [mul_assoc] using mul_mem (inv_mem (small γ)) (show _ ∈ N₀ from (small' γ).1)
    refine ⟨δ, Set.mem_iInter.2 fun γ => show _ ∈ N from ?_⟩
    have : β γ * δ = δ * α γ := eq_of_smul_eq_smul (α := Y.E) <| ε.surjective.forall.2 fun y => by
      simp [mul_smul, hδ, ← hα, hβ]
    rw [← this, mul_inv_cancel_right]
    exact (small' γ).2
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (Monotone.directed_ge fun _ _ h => Set.iInter_mono fun _ _ hδ => SetLike.le_def.1 h hδ) nonempty
    (fun N => (closed N).isCompact) closed
  refine ⟨ε.trans (MulSemiringAction.toAlgEquiv k Y.E δ), fun γ y => ?_⟩
  have : γ * δ = δ * α γ := mul_eq_of_eq_mul_inv <|
    eq_of_forall_mk_eq fun N => QuotientGroup.eq.2 (Set.mem_iInter₂.1 hδ N γ)
  simp [hα, smul_smul, this]

theorem exists_algEquiv_extends (N : OpenNormalSubgroup P) (θ : X.cover N.toSubgroup →ₐ[k] Y.E)
    (hθ : ∀ (γ : P) (x y : X.cover N.toSubgroup), γ • x.1 = y.1 → γ • θ x = θ y) :
    ∃ (ε : X.E ≃ₐ[k] Y.E) (α : MulAut P), (∀ x : X.cover N.toSubgroup, ε x = θ x) ∧
      (∀ γ y, ε (γ • y) = α γ • ε y) ∧ ∀ γ, γ⁻¹ * α γ ∈ N := by
  obtain ⟨e, he⟩ : ∃ e : X.F ≃ₐ[k] Y.F, ∀ x, (e x).1 = θ (algebraMap X.F _ x) := by
    let φ : X.F →ₐ[k] Y.F := (θ.comp (IsScalarTower.toAlgHom k X.F _)).codRestrict Y.F.toSubalgebra
      fun x γ => hθ γ _ _ (x.2 γ)
    exact ⟨.ofBijective φ ⟨φ.injective, surjective_of_genus_eq φ (hg.trans (X.genus_eq hP).ge)
      ((Y.genus_eq hP).trans (X.genus_eq hP).symm)⟩, fun _ => rfl⟩
  obtain ⟨ε, α, hε, hα⟩ : ∃ (ε : X.E ≃ₐ[k] Y.E) (α : MulAut P),
      (∀ x : X.cover N.toSubgroup, ε x = θ x) ∧ ∀ γ y, ε (γ • y) = α γ • ε y := by
    obtain ⟨ε, α, hε, hc, hα⟩ := X.exists_lift Y hP.1 hP.1 e.toRingEquiv (.refl k) e.commutes
    obtain ⟨δ, hδ⟩ := X.exists_smul_eq_algHom (L := X.cover N.toSubgroup)
      ⟨ε.symm.toRingHom.comp θ.toRingHom, fun x => ε.symm_apply_eq.2 ((hε x).trans (he x)).symm⟩
    refine ⟨(MulSemiringAction.toAlgEquiv k X.E δ).trans (.ofRingEquiv (f := ε) hc),
      (MulAut.conj δ).trans α.toMulEquiv, fun x => ε.eq_symm_apply.1 (hδ x), fun γ y => ?_⟩
    change ε (δ • γ • y) = α (δ * γ * δ⁻¹) • ε (δ • y)
    rw [← hα, mul_smul, inv_smul_smul, mul_smul]
  refine ⟨ε, α, hε, hα, fun γ => X.mem_of_smul_eq N.isClosed fun y hy => ?_⟩
  rw [mul_smul, inv_smul_eq_iff, ← ε.injective.eq_iff, hα γ, hε ⟨y, hy⟩, hε ⟨_, X.smul_mem_level (α γ) hy⟩]
  exact (hθ _ _ _ rfl).symm

theorem eventually_isomorphic : ∀ᶠ N : OpenNormalSubgroup P in atBot, ∀ θ : X.cover N.toSubgroup →ₐ[k] Y.E,
    (∀ (γ : P) (x y : X.cover N.toSubgroup), γ • x.1 = y.1 → γ • θ x = θ y) →
      ∃ ε : X.E ≃ₐ[k] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  by_cases h : ∃ ε : X.E ≃ₐ[k] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y
  · exact .of_forall fun _ _ _ => h
  obtain ⟨N₀, hN₀⟩ := not_forall.1 (mt (X.isomorphic_of_forall_level Y hg hP) h)
  filter_upwards [eventually_le_atBot N₀] with N hN θ hθ
  obtain ⟨ε, α, -, hα, small⟩ := X.exists_algEquiv_extends Y hg hP N θ hθ
  exact (hN₀ ⟨ε, α, hα, fun γ => hN (small γ)⟩).elim

end MainClauses.AnabelianReciprocity.ProP.UniversalCover
