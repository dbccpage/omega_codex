import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.CompactAutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.Part01

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
section
open Cardinal
theorem f0_fld (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] {T : Set k} (h : #k ≤ 𝔠) (hx : IsTranscendenceBasis ℚ ((↑) : T → k)) :
    ∃ K : Subfield k, Algebra.IsAlgebraic K k ∧ IsSubPadic p K ∧ IsFiniteOverPurelyTranscendental₂ K ∧ T ⊆ K ∧ K ≤ Subfield.closure T := by
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' ℚ ℚ_[p]
  have c : 𝔠 ≤ #κ := by
    have := hy.isAlgebraic_field
    have a := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ (Set.range y)) ℚ_[p])
    have b := ((le_max_iff.1 a).resolve_right aleph0_lt_continuum.not_ge).trans (IntermediateField.cardinalMk_adjoin_le ℚ _)
    rw [Cardinal.mkRat, le_max_iff, le_max_iff] at b
    exact ((b.resolve_right aleph0_lt_continuum.not_ge).resolve_left aleph0_lt_continuum.not_ge).trans mk_range_le
  obtain ⟨e⟩ := (le_def _ _).1 (((mk_le_of_injective hx.1.injective).trans h).trans c)
  obtain ⟨K, k1, k2, k3, k4⟩ : ∃ K : Subfield k, Algebra.IsAlgebraic K k ∧ IsSubPadic p K ∧ T ⊆ K ∧ K ≤ Subfield.closure T :=
    ⟨(IntermediateField.adjoin ℚ (Set.range ((↑) : T → k))).toSubfield, hx.isAlgebraic_field, ⟨ℚ_[p], inferInstance, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, sk_hom hx.1 (hy.1.comp e e.injective)⟩,
      fun z o => IntermediateField.subset_adjoin ℚ _ ⟨⟨z, o⟩, rfl⟩,
      (IntermediateField.adjoin_le_iff (T := (Subfield.closure T).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2 (by rintro _ ⟨z, rfl⟩; exact Subfield.subset_closure z.2)⟩
  refine ⟨K, k1, k2, ⟨(mk_subtype_le _).trans h, Subtype.val ⁻¹' T, .of_comp K.subtype.toRatAlgHom (hx.1.comp (fun t : (Subtype.val ⁻¹' T : Set K) => (⟨t.1.1, t.2⟩ : T))
    fun s t o => Subtype.ext (Subtype.ext (Subtype.ext_iff.1 o :))), .of_surjective (Algebra.linearMap _ _) fun x => ?_⟩, k3, k4⟩
  obtain ⟨z, m, o⟩ : x.1 ∈ (IntermediateField.adjoin ℚ (Subtype.val ⁻¹' T : Set K)).toSubfield.map K.subtype :=
    (Subfield.closure_le (t := Subfield.map _ _)).2 (fun z o => ⟨⟨z, k3 o⟩, by exact IntermediateField.subset_adjoin ℚ _ o, by rfl⟩) (k4 x.2)
  exact ⟨⟨z, m⟩, Subtype.ext o⟩
end
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion
theorem f0_grp (z1 : Z1) (fi : IrreducibleLayersFiniteIndex) {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q) (π : E →* Γ) (cj : Continuous j) (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2)
    (cπ : Continuous π) (hk : π.ker = j.range) (kj : ∀ q, κ (j q) = MulAut.conj q) (gl : IrreducibleOnCofinalLayers p (cs κ.range))
    (ar : ∀ᶠ s in 𝓝 (1 : Γ), ∃ c : MulAut Y.Q, Continuous c ∧
      ∀ e, ∃ e', κ e' = c * κ e * c⁻¹ ∧ π e' = s * π e * s⁻¹) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : T2Space H) (μ : H →* MulAut Y.Q) (ρ : H →* Γ) (δ : E →* H) (N : Subgroup H) (_ : CompactSpace N) (i : Y.Q →* N),
      (∀ e, μ (δ e) = κ e ∧ ρ (δ e) = π e) ∧ (∀ x, Continuous (μ x)) ∧ Continuous ρ ∧ N.Normal ∧ IsOpen (N.map ρ : Set Γ) ∧ Continuous i ∧ Function.Injective i ∧ (∀ n : N, ρ n = 1 ↔ n ∈ i.range) ∧
      (∀ (n : N) q, i (μ n q) = n * i q * n⁻¹) ∧
      (∀ e, κ e = 1 → π e ∈ N.map ρ → δ e ∈ N) ∧ IrreducibleOnCofinalLayers p (cs ((N.comap δ).map κ)) := by
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  obtain ⟨A, _, _, _, _, _, K, J, S, ki, lift, KJ, cS, hS, into, inn⟩ := f1_aut Y
  obtain ⟨k, rfl⟩ : ∃ k : E →* A, K.comp k = κ := by
    choose k0 h0 using fun e => (lift (κ e)).1 (cκ.comp (Continuous.prodMk_right e))
    exact ⟨.mk' k0 fun u v => ki (by rw [map_mul, h0, h0, h0, map_mul]), MonoidHom.ext h0⟩
  have ck : Continuous k := into E k fun x => cκ.comp (f := fun e => (e, x)) (by fun_prop)
  have kJ : ∀ q, k (j q) = J q := fun q => ki ((kj q).trans (KJ q).symm)
  have pj : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  obtain ⟨⟨N₀, h1⟩, h2⟩ := centralizer_discrete_and_Gl_open_subgroup Y j z1 fi _ cκ kj gl (S.comap (k.prod 1)) (cS.preimage (f := fun e => (k e, 1)) (by fun_prop)) fun e => hS (k e) 1
  obtain ⟨I, _, i1, i2, i3⟩ := inn k.range N₀ (by rwa [← MonoidHom.range_comp])
  obtain ⟨H, V, a1, a2, a3, a4, -⟩ := exists_normalizer_open_part_kernel_inner k π ck cπ J.range I i1 (fun e m => by obtain ⟨q, rfl⟩ := hk.le m; exact ⟨q, (kJ q).symm⟩) i3
    ⊤ isClosed_univ (fun _ _ => trivial)
    (ar.mono fun s ⟨c, u, w⟩ => by
      obtain ⟨c, rfl⟩ := (lift c).1 u
      exact ⟨c, trivial, fun e => (w e).imp fun e' r => ⟨ki (by rw [map_mul, map_mul, map_inv]; exact r.1), r.2⟩⟩)
  have : CompactSpace H := isCompact_iff_compactSpace.1 a1.isCompact
  let δ : E →* H := (k.prod π).codRestrict H a2
  have cδ : Continuous δ := (ck.prodMk cπ).subtype_mk _
  let N : Subgroup H := (I.prod V.toSubgroup).comap H.subtype
  have oN : IsOpen (N : Set H) := (i1.prod V.isOpen).preimage continuous_subtype_val
  have jN : ∀ q, δ (j q) ∈ N := fun q => ⟨i2 ⟨q, (kJ q).symm⟩, show π (j q) ∈ V.toSubgroup from pj q ▸ one_mem _⟩
  let i : Y.Q →* N := (δ.comp j).codRestrict N jN
  have hi : ∀ q, (i q).1.1 = (J q, 1) := fun q => Prod.ext (kJ q) (pj q)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, K.comp ((MonoidHom.fst _ _).comp H.subtype), (MonoidHom.snd _ _).comp H.subtype, δ, N,
    isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen oN).isCompact, i, fun _ => ⟨rfl, rfl⟩, fun _ => (lift _).2 ⟨_, rfl⟩, continuous_snd.comp continuous_subtype_val, inferInstance,
    Subgroup.isOpen_mono (fun s m => let ⟨c, u, v⟩ := a3 s m; ⟨⟨_, v⟩, ⟨u, m⟩, rfl⟩) V.isOpen, (cδ.comp cj).subtype_mk _, (injective_iff_map_eq_one _).2 fun q e => ?_, fun n => ⟨fun e => ?_, ?_⟩,
    fun n q => Subtype.ext (Subtype.ext ?_), fun e u ⟨n, v, w⟩ => ⟨?_, ?_⟩, h2 _ (oN.preimage cδ) (by rintro _ ⟨q, rfl⟩; exact jN q)⟩
  · have := hi q
    rw [e] at this
    exact NodalSurfaceGroup.as_center hP (surfaceSystem_top_of_isProPSurfaceGroup Y.sf) fun y => eq_mul_inv_iff_mul_eq.1 (by simpa [KJ] using congrArg (fun u => K u.1 y) this)
  · obtain ⟨⟨⟨c, s⟩, u⟩, v⟩ := n
    obtain rfl : s = 1 := e
    obtain ⟨q, rfl⟩ := a4 c v.1 u
    exact ⟨q, Subtype.ext (Subtype.ext (hi q))⟩
  · rintro ⟨q, rfl⟩
    exact pj q
  · show (i _).1.1 = n.1.1 * (i q).1.1 * n.1.1⁻¹
    rw [hi, hi]
    exact Prod.ext (ki (MulEquiv.ext fun x => by simp [KJ])) (by simp)
  · show k e ∈ I
    rw [ki (a₁ := k e) (a₂ := 1) (u.trans (map_one K).symm)]
    exact one_mem _
  · show π e ∈ V.toSubgroup
    exact w ▸ v.2
end ProPGrothendieck.IR.SingleIrreducibleLayer
