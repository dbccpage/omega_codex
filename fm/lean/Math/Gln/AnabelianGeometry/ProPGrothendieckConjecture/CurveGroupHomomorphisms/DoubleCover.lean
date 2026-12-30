import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
theorem isProPSurfaceGroup_of_presentation_no_punctures {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → F} {x : Fin 0 → F} (hg : 2 ≤ g)
    (h : CurveSurfaceGroup.Pre p a b x) : IsProPSurfaceGroup p a b := by
  refine ⟨hg, (rel_nil_eq_prod_commutators a b x).symm.trans h.1, fun P _ _ hP α β hr => ?_⟩
  obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP α β Fin.elim0 ((rel_nil_eq_prod_commutators α β _).trans hr)
  exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
theorem im_onto {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {Γ Q : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (hQ : ProP p Q) (π : Γ →* Q) (hc : Continuous π)
    (hs : Function.Surjective π) (H : Subgroup Γ) (hH : IsClosed (H : Set Γ)) (hi : H.index = 2) : H.map π = ⊤ := by
  have hn := Subgroup.normal_of_index_eq_two hi
  have hd : (H.map π).index ∣ 2 := hi ▸ H.index_map_dvd hs
  have : (H.map π).FiniteIndex := ⟨fun e => by rw [e] at hd; norm_num at hd⟩
  obtain ⟨e, he⟩ := hQ (H.map π) (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hH.isCompact.image hc).isClosed) (hn.map π hs)
  rw [← Subgroup.index_eq_one, he]
  cases e with
  | zero => rfl
  | succ e =>
    rw [he] at hd
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((dvd_pow_self p e.succ_ne_zero).trans hd)) h2
theorem im_grp (hk : allMaximalProPQuotientType) (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) {g : ℕ} (hg : 2 ≤ g) {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] (hι : Nonempty (k →+* Qb p))
    (hG : IsFunctionFieldOfGenus k M g) (E : IntermediateField M Ω) (hE : Module.finrank M E = 2) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (a b : Fin g → Q)
      (π : (Ω ≃ₐ[M] Ω) →* Q), IsProPSurfaceGroup p a b ∧ Grp p (∅ : Finset (Place k M)) π ∧ ∀ q, ∃ γ : Ω ≃ₐ[M] Ω, (∀ y ∈ E, γ y = y) ∧ π γ = q := by
  obtain ⟨_, _, _, rfl⟩ := hG
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois M Ω := inferInstance
  have : FiniteDimensional M E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, hP⟩ := curveGroupExists_holds p k M Ω ∅
  obtain ⟨a, b, x, hab⟩ := hk p k M Ω Q π ∅ hι hπ
  refine ⟨Q, _, _, ‹_›, ‹_›, a, b, π, isProPSurfaceGroup_of_presentation_no_punctures (x := x) hg hab, hπ, fun q => ?_⟩
  rw [finrank_eq_fixingSubgroup_index] at hE
  obtain ⟨γ, hγ, rfl⟩ : q ∈ E.fixingSubgroup.map π := by
    rw [im_onto Fact.out h2 (hP Q π hπ).1 π hπ.1 hπ.2.1 _ (fixingSubgroup_isClosed _) hE]; trivial
  exact ⟨γ, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ, rfl⟩
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M L : IntermediateField K Ω}
theorem im_res (hML : M ≤ L) [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic M Ω] :
    ∃ r : Ge L →* Ge M, Continuous r ∧ ∀ s x, (r s).1 x = s.1 x := by
  choose f hf using exists_geometricGroup_eq_of_le hML
  let r : Ge L →* Ge M := MonoidHom.mk' f fun s t => Subtype.ext (AlgEquiv.ext fun x => by
    show _ = (f s).1 ((f t).1 x)
    rw [hf, hf, hf]; rfl)
  refine ⟨r, continuous_of_continuousAt_one r fun W hW => ?_, hf⟩
  rw [map_one] at hW
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).1 hW
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset U).1 hU
  exact (mem_nhds_subtype _ _ _).2 ⟨{σ | ∀ x ∈ S, σ x = x}, (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun _ h => h⟩,
    fun t ht => hUW (hS _ fun x hx => (hf t x).trans (ht x hx))⟩
theorem im_nu {p : ℕ} (hp : p.Prime) (r : Ge L →* Ge M) (hc : Continuous r) (hr : ∀ s x, (r s).1 x = s.1 x) :
    MaxProPUnramifiedKernel L ∅ p ≤ (MaxProPUnramifiedKernel M ∅ p).comap r := fun s hs => by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, he⟩, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hs (U.comap r) ⟨h1.comap r, h2.preimage hc, exists_eq_pow_of_dvd_prime_pow (e := e) hp ?_, fun V hV _ t ht =>
    h4 V hV (Set.notMem_empty _) (r t) fun x hx => by rw [hr]; exact ht x hx⟩
  rw [Subgroup.index_comap, ← he]
  exact Subgroup.relIndex_dvd_index_of_normal U _
theorem normal_map_comap_geometric (hML : M ≤ L) (r : Ge L →* Ge M) (hr : ∀ s x, (r s).1 x = s.1 x) (N : Subgroup (Ge M))
    (hN : (N.map (Ge M).subtype).Normal) : ((N.comap r).map (Ge L).subtype).Normal := ⟨by
  rintro _ ⟨t, ht, rfl⟩ s
  let s' : Ω ≃ₐ[M] Ω := { s.toRingEquiv with commutes' := fun c => s.commutes ⟨c.1, hML c.2⟩ }
  obtain ⟨u, hu, e⟩ := hN.conj_mem _ ⟨r t, ht, rfl⟩ s'
  refine ⟨⟨_, (Ge_normal₃ L).conj_mem _ t.2 s⟩, ?_, rfl⟩
  suffices h : r ⟨_, (Ge_normal₃ L).conj_mem _ t.2 s⟩ = u from show r _ ∈ N from h ▸ hu
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  rw [hr]
  refine Eq.trans ?_ (DFunLike.congr_fun e x).symm
  show s (t.1 (s.symm x)) = s ((r t).1 (s.symm x))
  rw [hr]⟩
end
theorem im_core (F : InF) (hk : allMaximalProPQuotientType) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) {g : ℕ} (hg : 2 ≤ g)
    {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] {M L : IntermediateField K Ω} (hι : Nonempty (algebraicClosure K Ω →+* Qb p))
    (hML : M ≤ L) (hM : Cv M ∅) (hL : Cv L ∅) (hG : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField M) g) (hr : relfinrank (GeometricFunctionField M) (GeometricFunctionField L) = 2) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (a b : Fin g → Q)
      (h : Ge L →* Q), IsProPSurfaceGroup p a b ∧ IsStableUnramifiedProPQuotient L ∅ p h ∧ IsCompleteCurveBelow L p h M ∧ ¬ h.ker ≤ MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨-, hA, -, -, ψ, S, -, hψ, hψe, hS0, hN⟩ := hb p K Ω M ∅ hM
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS0 V).1 hV
  obtain ⟨⟨n, hn⟩, hA', -, -, φ, S, hφ, -, -, hS1, hN'⟩ := hb p K Ω L ∅ hL
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS1 V).1 hV
  have hle : GeometricFunctionField M ≤ GeometricFunctionField L := adjoin.mono _ _ _ hML
  have hgn : g ≠ n := by
    rintro rfl
    have h0 : (inclusion hle).fieldRange ≠ ⊥ := fun e => by
      have : Algebra.IsAlgebraic K M := ⟨fun x => by
        have h1 : inclusion hle (geometricFunctionFieldInclusion M x) ∈ (inclusion hle).fieldRange := ⟨_, rfl⟩
        rw [e] at h1
        obtain ⟨c, hc⟩ := mem_bot.1 h1
        have h3 : (c : Ω) = x := congrArg Subtype.val hc
        exact IntermediateField.isAlgebraic_iff.2 (h3 ▸ mem_algebraicClosure_iff.1 c.2)⟩
      have h4 := hM.2.1
      rw [trdeg_eq_zero_iff.2 this] at h4
      exact zero_ne_one h4
    obtain ⟨m, -, hm, hs⟩ := (F.gn _ _ _ g hn).2 (inclusion hle) h0
    obtain rfl : m = g := ((F.gn _ _ _ g hG).1 (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) m).1 hm
    have e : GeometricFunctionField M = GeometricFunctionField L := le_antisymm hle fun x hx => by
      obtain ⟨y, hy⟩ := hs hg rfl ⟨x, hx⟩
      exact (show (y : Ω) = x from congrArg Subtype.val hy) ▸ y.2
    rw [e, relfinrank_self] at hr
    norm_num at hr
  obtain ⟨Q, _, _, _, _, a, b, π, hS, hπ, hon⟩ := im_grp hk p h2 hg hι hG (extendScalars hle)
    ((relfinrank_eq_finrank_of_le hle).symm.trans hr)
  have := hM.2.2.2.1
  have := hL.2.2.2.1
  obtain ⟨r, hc, hre⟩ := im_res hML
  let i : Ge M →* Q := π.comp ψ.symm.toMonoidHom
  have hi : i.ker = MaxProPUnramifiedKernel M ∅ p := Subgroup.ext fun s => by
    refine (hπ.2.2 (ψ.symm s)).trans ((hN _).symm.trans ?_)
    rw [ψ.apply_symm_apply]
  have hk : (i.comp r).ker = (MaxProPUnramifiedKernel M ∅ p).comap r := by rw [← hi, MonoidHom.comap_ker]
  have hQ : IsStableUnramifiedProPQuotient L ∅ p (i.comp r) := by
    refine ⟨(hπ.1.comp hψ).comp hc, fun q => ?_, hk ▸ im_nu Fact.out r hc hre, hk ▸ normal_map_comap_geometric hML r hre _ (hp p K Ω M ∅ hM).1⟩
    obtain ⟨γ, hγ, rfl⟩ := hon q
    obtain ⟨s, hs⟩ := exists_geometricGroup_eq_of_fixes (M := L) (ψ γ) fun y hy => (hψe γ y).trans
      (hγ y (subset_adjoin _ _ hy : y ∈ GeometricFunctionField L))
    have e : r s = ψ γ := Subtype.ext (AlgEquiv.ext fun y => (hre s y).trans (hs y))
    exact ⟨s, congrArg π (ψ.symm_apply_eq.2 e)⟩
  refine ⟨Q, _, _, ‹_›, ‹_›, a, b, i.comp r, hS, hQ, ⟨hML, hM.2.1, i, hi, fun s t e => congrArg i
    (Subtype.ext (AlgEquiv.ext fun y => (e y).trans (hre s y).symm))⟩, fun H => hgn ?_⟩
  exact (genus_eq_iff_ker_le_unramifiedKernel hι hn (presentation_of_isProPSurfaceGroup hS) ((i.comp r).comp φ.toMonoidHom) (hQ.1.comp hφ) (hQ.2.1.comp φ.surjective)
    fun γ hγ => hQ.2.2.1 ((hN' γ).2 hγ)).2 fun γ hγ => (hN' γ).1 (H hγ)

theorem im_of (F : InF) (hk : allMaximalProPQuotientType) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (_hl : RestrictionToConstantsOpenSurjective) (hn : CurveWithDoubleCoverExists) : SurfaceQuotientExamples := by
  intro p g hq h2 hg A
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨K, Ω, _, iK, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := hn ℚ g
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : Algebra.IsAlgebraic ℚ (algebraicClosure K Ω) := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, -, hne⟩ := im_core F hk hb hp p h2 hg
    ⟨(IsAlgClosed.lift : algebraicClosure K Ω →ₐ[ℚ] Qb p).toRingHom⟩ hML hM hL hG hr
  exact hne (A p K Ω Q L ∅ g a b h h2 hL hS hQ rfl rfl {})
end ProPGrothendieck
