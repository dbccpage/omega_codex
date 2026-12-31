import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.PerfectKernel.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll Up)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem index_eq_prime_pow_of_pow_mem₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (N : Subgroup G)
    [N.Normal] (hN : IsOpen (N : Set G)) (h : ∀ g : G, ∃ e : ℕ, g ^ p ^ e ∈ N) : ∃ e : ℕ, N.index = p ^ e := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  refine IsPGroup.iff_card.1 (show IsPGroup p (G ⧸ N) from fun g => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨e, he⟩ := h g
  exact ⟨e, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact he⟩

theorem exists_pPowerIndex_inertia_avoiding {k : Type} [Field k] {M : Type} [Field M] [CharZero M] [Algebra k M] (S : Finset (Place k M))
    {C : Set (GaM M)} (hC : IsCompact C) (h : ∀ γ ∈ C, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ) : ∃ N : Subgroup (GaM M), N.Normal ∧
      IsOpen (N : Set (GaM M)) ∧ (∃ e : ℕ, N.index = p ^ e) ∧
      (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
        CurveSurfaceGroup.Ine V O δ → δ ∈ N) ∧ ∀ γ ∈ C, γ ∉ N := by
  let I := {N : Subgroup (GaM M) // N.Normal ∧ IsOpen (N : Set (GaM M)) ∧ (∃ e : ℕ, N.index = p ^ e) ∧
    ∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N}
  have : Nonempty I := ⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, fun _ _ _ _ _ => trivial⟩
  obtain ⟨N, hN⟩ := hC.elim_directed_family_closed (fun N : I => (N.1 : Set (GaM M)))
    (fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1)
    (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      exact fun γ hγ => h γ hγ.1 fun N a b c d => Set.mem_iInter.1 hγ.2 ⟨N, a, b, c, d⟩)
    (by
      rintro ⟨N, a1, a2, ⟨e, a3⟩, a4⟩ ⟨N', b1, b2, ⟨e', b3⟩, b4⟩
      refine ⟨⟨N ⊓ N', inferInstance, a2.inter b2, index_eq_prime_pow_of_pow_mem₂ p _ (a2.inter b2) fun g => ⟨e + e', ?_, ?_⟩,
        fun V O δ h1 h2 => ⟨a4 V O δ h1 h2, b4 V O δ h1 h2⟩⟩, fun _ h => h.1, fun _ h => h.2⟩
      · rw [pow_add, pow_mul, ← a3]
        exact pow_mem (N.pow_index_mem g) _
      · rw [pow_add, pow_mul, ← b3]
        exact N'.pow_index_mem _)
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem] at hN
  exact ⟨N.1, N.2.1, N.2.2.1, N.2.2.2.1, N.2.2.2.2, fun γ h1 h2 => hN γ ⟨h1, h2⟩⟩

theorem fixesMaxProPUnramifiedOutside_iff {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] (S : Finset (Place k M)) (γ : GaM M) :
    FixesMaxProPUnramifiedOutside p S γ ↔ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ :=
  ⟨fun h N a b c d => h N a b c fun V O e f δ g => d V O δ e ⟨f, g⟩,
    fun h N a b c d => h N a b c fun V O δ e f => d V O e f.1 δ f.2⟩

theorem noFurtherPExtension_holds : NoFurtherPExtension p := by
  intro M _ _ _ _ _ F _ S π hπ P _ _ t hP ht hk γ
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hK : ∀ δ : GaM M, δ ∈ π.ker ↔ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S δ := fun δ => (hπ δ).trans (fixesMaxProPUnramifiedOutside_iff p S δ)
  have hKc : IsClosed (π.ker : Set (GaM M)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro δ hδ
    obtain ⟨N, n0, a, c, d, e⟩ := exists_pPowerIndex_inertia_avoiding p S (isCompact_singleton (x := δ)) fun _ h => h ▸ fun h1 => hδ ((hK δ).2 h1)
    exact ⟨(N : Set (GaM M))ᶜ, fun x hx h1 => hx ((hK x).1 h1 N n0 a c d), (N.isClosed_of_isOpen a).isOpen_compl,
      e δ rfl⟩
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hKc.isCompact
  obtain ⟨N, n1, n2, n3, n4⟩ := ProfiniteSurfaceGroupLocal.PerfectKernel₂.exists_open_subgroup_contains_inertia_disjoint S (C := Subtype.val '' {δ : π.ker | t δ = 1}ᶜ)
    ((ht.isOpen_fiber 1).isClosed_compl.isCompact.image continuous_subtype_val) (by
      rintro _ ⟨δ, hδ, rfl⟩ h
      exact hδ (hk δ h))
  obtain ⟨V, T, v1, v2, -, v4, v5⟩ := ProfiniteSurfaceGroupLocal.PerfectKernel₂.exists_open_isLocallyConstant_extension_trivial_on π.ker N n2 t fun δ hδ =>
    by_contra fun h => n4 _ ⟨δ, h, rfl⟩ hδ
  obtain ⟨N1, m1, m2, ⟨e, m3⟩, m4, m5⟩ := exists_pPowerIndex_inertia_avoiding p S v1.isClosed_compl.isCompact
    fun δ h h1 => h (v2 ((hK δ).2 h1))
  have hV : N1 ≤ V := fun δ h => by_contra fun h1 => m5 δ h1 h
  let L : Subgroup (GaM M) := (T.ker.map V.subtype).normalCore
  have hL : N ⊓ N1 ≤ L := Subgroup.normal_le_normalCore.2 fun δ h => ⟨⟨δ, hV h.2⟩, v5 _ h.1, rfl⟩
  have hLo : IsOpen (L : Set (GaM M)) := Subgroup.isOpen_mono hL (n2.inter m2)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
  have key : (γ : GaM M) ∈ L := (hK γ).1 γ.2 L inferInstance hLo
    (index_eq_prime_pow_of_pow_mem₂ p L hLo fun g => ⟨e + b, fun h => by
      rw [pow_add, pow_mul, ← conj_pow, ← m3, ← hb]
      exact ⟨⟨_, hV (m1.conj_mem _ (N1.pow_index_mem g) h)⟩ ^ Nat.card P,
        by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, pow_card_eq_one'], rfl⟩⟩)
    fun V0 O δ a c => hL ⟨n3 V0 O δ a c, m4 V0 O δ a c⟩
  obtain ⟨v, hv, h2⟩ := Subgroup.normalCore_le _ key
  rw [← v4 v γ h2]
  exact hv

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
