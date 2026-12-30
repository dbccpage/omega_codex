import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.GeneratedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.OpenImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Punctures.RankPreservation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.Birational₂
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves
theorem towerRestriction_gt (p : ℕ) [Fact p.Prime] : ∀ (n : ℕ) (L : Type) [Field L], IsGaloisOrFiniteTower ℚ n L → HyperbolicCurves.IsGaloisTowerOverSubPadic p n L
  | 0, L, _, ⟨_, _⟩ => OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p ℚ L ⟨ℚ_[p], _, _, IntermediateField.fg_top _ _, ⟨algebraMap _ _⟩⟩ (IntermediateField.fg_top _ _)
  | n + 1, L, _, ⟨M, _, _, a, t⟩ => a.elim (fun a => ⟨M, _, _, a, towerRestriction_gt p n M t⟩) fun _ =>
    (galois_tower_basic_holds p n L L ((galois_tower_basic_holds p n M L (towerRestriction_gt p n M t)).2.1 (IntermediateField.fg_top _ _))).1
theorem mem_open_of_generators_mem_of_ker_le {Γ I : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {z : I → Γ} {K N : Subgroup Γ} [K.Normal]
    (h : ∀ (T : Type) [Group T] [Finite T] (t t' : Γ →* T), IsOpen (t.ker : Set Γ) → K ≤ t.ker → t.ker ≤ t'.ker → t ∘ z = t' ∘ z → t = t') (o : IsOpen (N : Set Γ)) (k : K ≤ N) (hz : ∀ i, z i ∈ N) (g : Γ) : g ∈ N := by
  classical
  have := Subgroup.quotient_finite_of_isOpen N o
  have := Subgroup.finiteIndex_of_finite_quotient (H := N)
  let t : Γ →* Equiv.Perm ((Γ ⧸ N) ⊕ Unit) := (Equiv.Perm.sumCongrHom _ _).comp ((MulAction.toPermHom Γ (Γ ⧸ N)).prod 1)
  have kt : N.normalCore ≤ t.ker := fun x m => by
    rw [N.normalCore_eq_ker, MonoidHom.mem_ker] at m
    show Equiv.Perm.sumCongrHom _ _ (_, 1) = 1
    rw [m]; exact map_one _
  let s : Equiv.Perm ((Γ ⧸ N) ⊕ Unit) := Equiv.swap (.inl (1 : Γ)) (.inr ())
  have e : t g = s * t g * s⁻¹ := DFunLike.congr_fun (h _ t ((MulAut.conj s).toMonoidHom.comp t)
    (Subgroup.isOpen_mono kt (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (N.isClosed_of_isOpen o)))) ((Subgroup.normal_le_normalCore.2 k).trans kt)
    (fun x m => (congrArg (MulAut.conj s) m).trans (map_one _)) (funext fun i => by
      show t (z i) = s * t (z i) * s⁻¹
      rw [eq_mul_inv_iff_mul_eq, Equiv.mul_swap_eq_swap_mul, show t (z i) (.inl (1 : Γ)) = .inl (1 : Γ) from congrArg Sum.inl (QuotientGroup.eq.2 (by simpa using hz i))]
      rfl)) g
  rw [eq_mul_inv_iff_mul_eq] at e
  have := DFunLike.congr_fun e (.inr ())
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show t g (.inr ()) = .inr () from rfl, Equiv.swap_apply_right] at this
  simpa using QuotientGroup.eq.1 (Sum.inl_injective this : ((g * 1 : Γ) : Γ ⧸ N) = (1 : Γ))
theorem geometricGroup_topologically_finitely_generated (X : Bd) : ∃ T : Finset (Ge X.F), ∀ H : Subgroup (Ge X.F), IsClosed (H : Set (Ge X.F)) → NuS X.F X.C Set.univ ≤ H → (T : Set (Ge X.F)) ⊆ H → ∀ g, g ∈ H := by
  classical
  have := X.alg
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure X.L) := .trans ℚ X.L _
  obtain ⟨ι⟩ := nonempty_ringHom_of_isAlgClosed ℚ (AlgebraicClosure X.L) (PadicAlgCl 3)
  have : CharZero (algebraicClosure X.L X.Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure X.L X.Ω) := IsAlgClosure.isAlgClosed X.L
  obtain ⟨n, hn, fin⟩ := exists_genus_and_finite_places_above X.F X.one X.fg
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (algebraicClosure X.L X.Ω) (GeometricFunctionField X.F)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion X.F) ∈ X.C := ⟨_, fun _ => (fin X.C X.fin).mem_toFinset⟩
  rcases S.eq_empty_or_nonempty with rfl | h0
  · obtain ⟨T, hT⟩ := completeCurveGroupFinitelyGenerated_holds 3 X.toFd X.one ⟨ι⟩
    refine ⟨T, fun H c a b g => Subgroup.topologicalClosure_minimal _ (sup_le (le_trans ?_ a) ((Subgroup.closure_le _).2 b)) c (hT.ge trivial)⟩
    refine fun x k => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 k U ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v fun m => ?_⟩
    simpa using (hS (placeBelowValuationSubring X.F v)).2 m
  have := h0.card_pos
  obtain ⟨z, hz⟩ := exists_isFreeBasisUnramifiedOutside (r := 2 * n + S.card - 1) hS X.one (ι.comp (nonempty_ringHom_of_isAlgClosed X.L _ _).some) hn h0 (by omega)
  have := compactSpace_Ge X.F
  have := nuS_normal₂ (C := X.C) Set.univ
  refine ⟨Finset.univ.image z, fun H c a b g => (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, c⟩).ge (Subgroup.mem_sInf.2 fun N ⟨o, le⟩ =>
    mem_open_of_generators_mem_of_ker_le (z := z) (fun T _ _ t t' u k l e => ?_) o (a.trans le) (fun i => le (b (by simp))) g)⟩
  have w : ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∉ X.C → ∀ s : Ge X.F, CurveFamilyReduction.Ine s.1 V → s ∈ t.ker := fun V v m s i => k (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v m s i)
  exact (hz T (t' ∘ z)).unique ⟨⟨u, w⟩, e⟩ ⟨⟨Subgroup.isOpen_mono l u, fun V v m s i => l (w V v m s i)⟩, rfl⟩
theorem t2Space_and_exists_restriction_to_tower (w0 : W0) (X : Bd) : T2Space X.P ∧ ∃ r : X.G →* X.P, Continuous r ∧ Function.Surjective r ∧ (∀ g, FixesAlgebraicNumbers (r g) ↔ g ∈ Ge X.F) ∧ ∀ s ∈ NuS X.F X.C Set.univ, r s.1 = 1 := by
  obtain ⟨_, a, -⟩ := w0 X
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have e : ∀ (g : X.G) (z : X.T), ((AlgEquiv.restrictNormalHom X.T g z : X.T) : X.Ω) = g z := fun g z => g.restrictNormal_commutes X.T z
  have b : ∀ z : X.T, IsAlgebraic ℤ z ↔ IsAlgebraic ℤ z.1 := fun z => (isAlgebraic_algHom_iff (algebraMap X.T X.Ω).toIntAlgHom (algebraMap X.T X.Ω).injective).symm
  refine ⟨inferInstance, AlgEquiv.restrictNormalHom X.T, InfiniteGalois.restrictNormalHom_continuous _, AlgEquiv.restrictNormalHom_surjective _, fun g => ⟨fun h => (_root_.mem_fixingSubgroup_iff _).2 fun x m => ?_, fun h z m => Subtype.ext ?_⟩,
    fun s m => AlgEquiv.ext fun z => Subtype.ext ((e _ z).trans (z.2 ⟨_, s, m, rfl⟩))⟩
  · have m := (a x).1.2 (mem_algebraicClosure_iff.2 m)
    exact (e g ⟨x, (a x).2 m⟩).symm.trans (congrArg Subtype.val (h _ ((b _).2 m)))
  · exact (e g z).trans ((_root_.mem_fixingSubgroup_iff _).1 h _ (mem_algebraicClosure_iff.1 ((a _).1.1 ((b z).1 m))))
theorem rationalTowerKeepsGeometricGroup_of (w0 : W0) (kn : NormalSubgroupsOfOpenImage) : RationalTowerKeepsGeometricGroup := by
  classical
  refine fun n X Y α t => ⟨⟨3, n, inferInstance, by decide, towerRestriction_gt 3 n _ t⟩, fun g f => ?_⟩
  obtain ⟨_, r, r1, r2, r3, r4⟩ := t2Space_and_exists_restriction_to_tower w0 X
  obtain ⟨_, q, q1, q2, q3, -⟩ := t2Space_and_exists_restriction_to_tower w0 Y
  obtain ⟨T, hT⟩ := geometricGroup_topologically_finitely_generated X
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have := (Ge_normal₃ X.F).map r r2
  choose y hy using fun s : Ge X.F => q2 (α (r s.1))
  have my : ∀ s, y s ∈ ((Ge X.F).map r).comap (α.symm.toMulEquiv.toMonoidHom.comp q) := fun s => ⟨s.1, s.2, show r s.1 = α.symm (q (y s)) by rw [hy, α.symm_apply_apply]⟩
  obtain ⟨g, rfl⟩ := r2 g
  by_contra o
  refine (((kn 3 n Y.toFd ⊤ (((Ge X.F).map r).comap (α.symm.toMulEquiv.toMonoidHom.comp q)) ⟨Y.ncl, .inl t⟩ isClosed_univ (top_has_open_image _)).2 le_top
    (((isClosed_Ge X.F).isCompact.image r1).isClosed.preimage (α.symm.continuous.comp q1)) inferInstance fun l => o (hy ⟨g, (r3 g).1 f⟩ ▸ (q3 _).2 (l (my _)))).2 (T.image y) (fun x m => ?_) ?_).1 t
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 m
    exact my s
  generalize hH : Subgroup.topologicalClosure (G := Y.G) _ = H
  have cl : IsClosed (H : Set Y.G) := hH ▸ Subgroup.isClosed_topologicalClosure _
  obtain ⟨l1, l2⟩ := sup_le_iff.1 ((Subgroup.le_topologicalClosure _).trans hH.le)
  replace l2 := (Subgroup.closure_le _).1 l2
  rintro x ⟨s, m, e⟩
  obtain ⟨h, mh, eh⟩ := hT ((H.map q).comap (α.toMulEquiv.toMonoidHom.comp (r.comp (Ge X.F).subtype))) ((cl.isCompact.image q1).isClosed.preimage (α.continuous.comp (r1.comp continuous_subtype_val)))
    (fun u a => ⟨1, H.one_mem, show q 1 = α (r u.1) by rw [r4 u a, map_one, map_one]⟩) (fun u a => ⟨y u, l2 (Finset.mem_image_of_mem _ a), hy u⟩) ⟨s, m⟩
  have : q (h⁻¹ * x) = 1 := by rw [map_mul, map_inv, show q h = α (r s) from eh, show r s = α.symm (q x) from e, α.apply_symm_apply, inv_mul_cancel]
  exact (H.mul_mem_cancel_left (H.inv_mem mh)).1 (l1 ((q3 _).1 (by rw [this]; exact fun _ _ => rfl)))
end ProPGrothendieck.Birational₂
