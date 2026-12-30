import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField)
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω]
  [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {r : ℕ} {L : IntermediateField K Ω}
section
variable {D : Subgroup Q} {h : Ge L →* D}

theorem exists_solution_of_largestTower (res : allTowerRestriction) (hS : Fr p Q r) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (hD : IsOpen (D : Set Q))
    (hh : Function.Surjective h) {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e) (T0 : BranchedGaloisCover (algebraicClosure K Ω) Q)
    (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω) (hF : Max T0 r) (hε : ∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) :
    ∃ K1, Sol T (rk D r) K1 ∧ ∀ x, (∃ z, ε z = x) ↔ ∃ w ∈ K1, e w = x := by
  obtain ⟨⟨T', i, h4⟩, h3⟩ := res p _ Q r hS hι D T0 hD
  obtain ⟨θ, hθ⟩ := exists_algHom_factor_of_mem_range (ε.comp i.toAlgHom) e fun z => (hR.1 _).2 fun s hs => by
    have := hε s (i z)
    rw [show h s = 1 from hs, OneMemClass.coe_one, map_one] at this
    exact this.symm
  have hθ' : ∀ z, e (θ z) = ε (i z) := hθ
  refine ⟨_, ⟨T', θ, (h3 T' i h4).1 hF, fun d z => ?_, rfl⟩, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hh d
    apply e.injective
    show e _ = e _
    rw [hθ', hR.2, hθ', h4, hε]
  · rintro ⟨z, rfl⟩
    exact ⟨θ (i.symm z), ⟨_, rfl⟩, by rw [hθ', i.apply_symm_apply]⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨i z, (hθ' z).symm⟩

theorem fixedField_top_le_of_towers (sch : allFreeProPSchreier) (xu : allEquivarianceExtension) (res : allTowerRestriction) (cfx : allFreeTowerIsLargest) (unq : allFreeTowerSolutionUnique) (hS : Fr p Q r)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (hD : IsOpen (D : Set Q)) (hh : Function.Surjective h)
    {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e) (T0 T0' : BranchedGaloisCover (algebraicClosure K Ω) Q)
    (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω) (ε' : T0'.KK →ₐ[algebraicClosure K Ω] Ω) (hF : Max T0 r) (hF' : Max T0' r)
    (hε : ∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) (hε' : ∀ s z, ε' (T0'.af (h s) z) = s.1 (ε' z)) :
    (fx _ T0.af ⊤).map ε ≤ (fx _ T0'.af ⊤).map ε' := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  obtain ⟨K1, t1, r1⟩ := exists_solution_of_largestTower res hS hι hD hh hR T0 ε hF hε
  obtain ⟨K2, t2, r2⟩ := exists_solution_of_largestTower res hS hι hD hh hR T0' ε' hF' hε'
  obtain rfl := unq p _ D _ ((sch p Q r hS).2.2 D hD) hι T K1 K2 t1 t2
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_eq ε.toRingHom ε'.toRingHom (RingEquiv.refl Ω) (fun z => (r2 _).2 ((r1 _).1 ⟨z, rfl⟩))
    (fun w => ((r1 _).2 ((r2 _).1 ⟨w, rfl⟩)).imp fun _ h => h.symm)
  have hτ' : ∀ z, ε' (τ z) = ε z := hτ
  have key := xu p _ Q hι D T0 T0' id τ 1 hD (cfx p _ Q r hS hι T0 hF).1
    (fun c => ε'.injective ((hτ' _).trans ((ε.commutes c).trans (ε'.commutes c).symm))) (fun v hv z => by
      obtain ⟨s, hs⟩ := hh ⟨v, hv⟩
      obtain rfl : (h s : Q) = v := congrArg Subtype.val hs
      apply ε'.injective
      show ε' _ = ε' (T0'.af (h s) _)
      rw [hτ', hε, hε', hτ'])
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨τ z, (tower_mem_fixedField_top_iff _ _).2 fun d => ?_, hτ' z⟩
  exact (key d z).symm.trans (congrArg τ ((tower_mem_fixedField_top_iff _ _).1 hz d))

theorem exists_galois_stable_largest_tower [CharZero K] [IsAlgClosed Ω] (sch : allFreeProPSchreier) (twistAux₂ : allTowerTwist) (xu : allEquivarianceExtension) (cfx : allFreeTowerIsLargest) (unq : allFreeTowerSolutionUnique) (xt : allActionExtension) {C}
    (hc : Cv L C) (hS : Fr p Q r) (hp : IsSubPadic p K) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (hD : IsOpen (D : Set Q))
    (hq : IsStableUnramifiedProPQuotient L C p h) (κ : (Ω ≃ₐ[L] Ω) → MulAut Q) (k0 : κ 1 = 1)
    (k1 : ∀ s (x y : Ge L), y.1 = s * x.1 * s⁻¹ → (h y : Q) = κ s (h x))
    (k2 : ∀ x, Continuous fun s => κ s x) {T : BranchedGaloisCover (algebraicClosure K Ω) D} {e} (hR : Rep L h T e) {K1} (hK : Sol T (rk D r) K1) :
    ∃ (T0 : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T0.KK →ₐ[algebraicClosure K Ω] Ω), Max T0 r ∧
      (∀ s z, ε (T0.af (h s) z) = s.1 (ε z)) ∧ ∀ s : Ω ≃ₐ[L] Ω, ∃ τ : T0.KK ≃+* T0.KK, (∀ z, ε (τ z) = s (ε z)) ∧
        ∀ d z, τ (T0.af d z) = T0.af (κ s d) (τ z) := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have := hc.2.2.2.1
  obtain ⟨-, -, hN, -, l5⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C hc
  have ov := galoisActsOnTower_holds K Ω L C hc D h T e hq.2.1 hq.2.2.2 hR
  have st : ∀ s : Ω ≃ₐ[L] Ω, ∀ z ∈ K1, ∃ w ∈ K1, e w = s (e z) := fun s z hz => by
    obtain ⟨σ, τ, κ', o1, o2, -⟩ := ov s
    obtain ⟨K2, hK2, h2⟩ := twistAux₂ _ D _ T σ τ κ' ∅ K1 o1 hK
    rw [← unq p _ D _ ((sch p Q r hS).2.2 D hD) hι T K1 K2 hK hK2] at h2
    exact ⟨τ z, (h2 z).2 hz, o2 z⟩
  obtain ⟨T1, θ, hf, hm, rfl⟩ := hK
  have ea : ∀ s z, (e.comp θ) (T1.af (h s) z) = s.1 ((e.comp θ) z) := fun s z => by
    rw [AlgHom.comp_apply, hm, hR.2]; rfl
  have eb : ∀ (s : Ω ≃ₐ[L] Ω) z, ∃ w, (e.comp θ) w = s ((e.comp θ) z) := fun s z => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := st s (θ z) ⟨z, rfl⟩
    exact ⟨w, hw⟩
  generalize e.comp θ = η at ea eb
  have ec : ∀ s : Ω ≃ₐ[L] Ω, ∃ (τ : RingAut T1.KK) (κ' : MulAut D), (∀ z, η (τ z) = s (η z)) ∧ (∀ v : D, (κ' v : Q) = κ s v) ∧
      ∀ d z, τ (T1.af d z) = T1.af (κ' d) (τ z) := fun s => by
    obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_eq η.toRingHom η.toRingHom s.toRingEquiv (eb s) fun w =>
      (eb s.symm w).imp fun z hz => (s.symm_apply_eq.1 hz.symm)
    have hτ' : ∀ z, η (τ z) = s (η z) := hτ
    obtain ⟨-, -, κ', -, -, -, o4⟩ := ov s
    refine ⟨τ, κ', hτ', fun v => ?_, fun d z => ?_⟩
    · obtain ⟨x, rfl⟩ := hq.2.1 v
      rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, k1 s x _ rfl]
    · obtain ⟨x, rfl⟩ := hq.2.1 d
      apply η.injective
      show η _ = η _
      rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, ea, hτ', hτ', ea]
      show _ = s (x.1 (s.symm (s _)))
      rw [s.symm_apply_apply]
  obtain ⟨T0, i, t1, t2⟩ := xt p _ Q r K hS hp D T1 hD hf fun B N d hN => by
    have w1 : {s : Ω ≃ₐ[L] Ω | ∀ x ∈ B.image η, s x = x} ∈ nhds 1 := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨_, fun _ h => h⟩
    have w2 : (fun s => d * (κ s d)⁻¹) ⁻¹' (N : Set Q) ∈ nhds 1 :=
      (hN.preimage (continuous_const.mul (k2 d).inv)).mem_nhds (by simp [k0])
    obtain ⟨U, hU⟩ := exists_openSubgroup_subset_of_mem_nhds_one (Filter.inter_mem w1 w2)
    obtain ⟨c, hc⟩ := l5 U
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨s, s1, s2⟩ := hc σ hσ
    obtain ⟨τ, κ', u1, u2, u3⟩ := ec s
    refine ⟨τ, κ s, κ', ⟨fun x => η.injective ?_, u3, fun z hz => η.injective ?_⟩, u2, (hU s s1).2⟩
    · exact (u1 _).trans ((congrArg s (η.commutes x)).trans ((s2 x).trans (η.commutes _).symm))
    · exact (u1 _).trans ((hU s s1).1 _ (Finset.mem_image_of_mem _ hz))
  refine ⟨T0, η.comp i.symm.toAlgHom, t1, fun s z => ?_, fun s => ?_⟩
  · obtain ⟨z, rfl⟩ := i.surjective z
    show η (i.symm _) = s.1 (η (i.symm _))
    rw [← t2, i.symm_apply_apply, i.symm_apply_apply, ea]
  · obtain ⟨τ, κ', u1, u2, u3⟩ := ec s
    obtain ⟨σ, -, -, -, -, o3, -⟩ := ov s
    refine ⟨(i.symm.toRingEquiv.trans τ).trans i.toRingEquiv, fun z => ?_,
      xu p _ Q hι D T0 T0 σ _ (κ s) hD (cfx p _ Q r hS hι T0 t1).1 (fun c => ?_) fun v hv z => ?_⟩
    · show η (i.symm (i (τ (i.symm z)))) = s (η (i.symm z))
      rw [i.symm_apply_apply, u1]
    · show i (τ (i.symm _)) = _
      rw [i.symm.commutes, ← i.commutes]
      exact congrArg i (η.injective ((u1 _).trans ((congrArg s (η.commutes c)).trans ((o3 c).trans (η.commutes _).symm))))
    · obtain ⟨z, rfl⟩ := i.surjective z
      show i (τ (i.symm _)) = T0.af _ (i (τ (i.symm _)))
      rw [← t2 ⟨v, hv⟩, i.symm_apply_apply, i.symm_apply_apply, u3, t2, u2]
end

omit [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] in
theorem cv_of_finite {C D} (h : Cv L C) (hD : D.Finite) : Cv L D := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hD⟩

variable [CharZero K] [IsAlgClosed Ω]
omit [T2Space Q] in
theorem exists_finite_maxProPUnramifiedKernel_le_ker (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e : T.KK →ₐ[algebraicClosure K Ω] Ω) (hp : ProP p Q) {C} (hc : Cv L C)
    (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField L) {i : Ge L →* Q} (h1 : Continuous i) (h2 : Function.Surjective i)
    (hr : Rep L i T e) : ∃ D : Set (ValuationSubring L), D.Finite ∧ MaxProPUnramifiedKernel L D p ≤ i.ker := by
  have := hc.2.2.2.1
  obtain ⟨S, hS⟩ := T.ram
  have m0 : ∀ m : L, ∃ z ∈ fx (algebraicClosure K Ω) T.af ⊤, e z = m := fun m =>
    (he.ge (subset_adjoin _ _ m.2) : m.1 ∈ (fx (algebraicClosure K Ω) T.af ⊤).map e)
  choose f f1 f2 using m0
  let μ : L →+* T.KK :=
    { toFun := f
      map_one' := e.injective (by simp [f2])
      map_mul' := fun x y => e.injective (by simp [f2])
      map_zero' := e.injective (by simp [f2])
      map_add' := fun x y => e.injective (by simp [f2]) }
  let ν : Place (algebraicClosure K Ω) T.KK → ValuationSubring L := fun O => O.1.comap μ
  refine ⟨ν '' (S : Set (Place (algebraicClosure K Ω) T.KK)), S.finite_toSet.image ν, fun s hs => ?_⟩
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ ν '' (S : Set (Place (algebraicClosure K Ω) T.KK)) →
      ∀ t : Ge L, (∀ x ∈ V, V.valuation (t.1 x - x) < 1) → i t = 1 := fun V hV hn t ht => by
    by_contra h0
    obtain ⟨O0, o1, d, o2⟩ := hS ⟨V.comap e.toRingHom, fun c => by
        show e _ ∈ V
        rw [e.commutes]
        exact hV.2 _ (mem_algebraicClosure_iff.1 c.2), fun h => hV.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) V fun a => by
        have : e (f a) ∈ V := (h ▸ trivial : f a ∈ V.comap e.toRingHom)
        rwa [f2] at this)⟩ _ h0 fun z => by
      show e z ∈ V ↔ e _ ∈ V
      rw [hr.2]
      exact ((geometricGroup_comparison p K Ω L C hc).2.2.2.1 V hV t).2 ht _
    refine hn ⟨O0, o1, SetLike.ext fun a => (o2 (f a)).trans ?_⟩
    show e _ ∈ V ↔ a.1 ∈ V
    rw [(tower_mem_fixedField_top_iff _ _).1 (f1 a) d, f2]
  by_contra hn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {i s}ᶜ) isOpen_compl_singleton
    (fun h => hn (Eq.symm h))
  have hN' : N.toSubgroup.Normal := N.isNormal'
  have : s ∈ N.toSubgroup.comap i := by
    refine Subgroup.mem_sInf.1 hs _ ⟨hN'.comap i, N.isOpen'.preimage h1, ?_, fun V hV h0 t ht => ?_⟩
    · rw [Subgroup.index_comap_of_surjective _ h2]
      exact hp _ N.isOpen' hN'
    · show i t ∈ N.toSubgroup
      rw [hin V hV h0 t ht]; exact one_mem _
  exact hN this rfl

theorem exists_curve_of_stable_largest_tower (gk : aGK) {C} (hc : Cv L C) (hS : Fr p Q r) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (h : Ge L →* Q)
    (κ : (Ω ≃ₐ[L] Ω) → MulAut Q) (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω) (hf : Max T r)
    (ea : ∀ s z, ε (T.af (h s) z) = s.1 (ε z)) (eb : ∀ s : Ω ≃ₐ[L] Ω, ∃ τ : T.KK ≃+* T.KK, (∀ z, ε (τ z) = s (ε z)) ∧
      ∀ d z, τ (T.af d z) = T.af (κ s d) (τ z)) :
    ∃ (M : IntermediateField K Ω) (hM : M ≤ L), Cv M ∅ ∧ ∃ i : Ge M →* Q, Function.Surjective i ∧
      (∃ D : Set (ValuationSubring M), D.Finite ∧ i.ker = MaxProPUnramifiedKernel M D p) ∧
      (∀ (s : Ge L) (t : Ge M), t.1 = galoisInclusionHom₂ hM s.1 → i t = h s) ∧
      ∀ s (x y : Ge M), y.1 = galoisInclusionHom₂ hM s * x.1 * (galoisInclusionHom₂ hM s)⁻¹ → i y = κ s (i x) := by
  obtain ⟨⟨n, hn⟩, -, g3, -⟩ := geometricGroup_comparison p K Ω L C hc
  obtain ⟨-, -, -, l4, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C hc
  obtain ⟨M, hM, hcM, he⟩ := exists_curve_below_of_stable_subfield hc hn ((fx (algebraicClosure K Ω) T.af ⊤).map ε)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact (g3 _).2 fun s => (ea s z).symm.trans (congrArg ε ((tower_mem_fixedField_top_iff _ _).1 hz _)))
    (fun hb => by
      obtain ⟨y, hy, ht⟩ := gal_tr T.curveCondition.choose_spec
      have : ε y ∈ (⊥ : IntermediateField (algebraicClosure K Ω) Ω) := hb ▸ ⟨y, hy, rfl⟩
      obtain ⟨c, hc⟩ := mem_bot.1 this
      rw [← ε.commutes] at hc
      exact ht (ε.injective hc ▸ isAlgebraic_algebraMap c))
    (by
      rintro s _ ⟨z, hz, rfl⟩
      obtain ⟨τ, t1, t2⟩ := eb s
      refine ⟨τ z, (tower_mem_fixedField_top_iff _ _).2 fun d => ?_, t1 z⟩
      obtain ⟨d, rfl⟩ := (κ s).surjective d
      rw [← t2, (tower_mem_fixedField_top_iff _ _).1 hz d])
  obtain ⟨i, i1, ir⟩ := exists_continuous_hom_representing_tower T ε hcM he.symm
  have i2 := surjective_of_represents_tower T ε hcM he.symm ir
  have i4 : ∀ (u : Ω ≃ₐ[M] Ω) z, u (ε z) ∈ Set.range ε := fun u z => by
    obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup hM l4 u
    obtain ⟨τ, t1, -⟩ := eb s
    refine ⟨T.af (i ⟨_, hs⟩) (τ z), ?_⟩
    rw [ir.2, t1]
    show u (s.symm (s _)) = _
    rw [s.symm_apply_apply]
  obtain ⟨C', c1, c2⟩ := exists_finite_maxProPUnramifiedKernel_le_ker T ε hS.2.1 hcM he.symm i1 i2 ir
  have hQ : IsStableUnramifiedProPQuotient M C' p i := ⟨i1, i2, c2, ker_map_normal_of_Rep T ε ir i4⟩
  refine ⟨M, hM, hcM, i, i2, (gk p Q r hS K Ω M C' i (cv_of_finite hcM c1) hQ hι T ε ir).1 hf,
    fun s t hst => deck_eq_of_embedded_action_eq T ε fun z => ?_,
    fun s x y hy => deck_eq_of_embedded_action_eq T ε fun z => ?_⟩
  · rw [ir.2, ea, hst]; rfl
  · obtain ⟨τ, t1, t2⟩ := eb s
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [← t2, ir.2, t1, t1, ir.2, hy]
    show s (x.1 (s.symm (s _))) = _
    rw [s.symm_apply_apply]

theorem exists_largest_tower_of_curve (gk : aGK) {M : IntermediateField K Ω} {C D} (hc : Cv L C) (hS : Fr p Q r)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (h : Ge L →* Q) (hh : Continuous h) (hM : M ≤ L) (hC : Cv M D) (i : Ge M →* Q)
    (i1 : Function.Surjective i) (i2 : i.ker = MaxProPUnramifiedKernel M D p) (i4 : ((MaxProPUnramifiedKernel M D p).map (Ge M).subtype).Normal)
    (i3 : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s) :
    ∃ (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω), Max T r ∧
      (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ (fx _ T.af ⊤).map ε = GeometricFunctionField M := by
  have := hc.2.2.2.1
  have := hC.2.2.2.1
  have hQ : IsStableUnramifiedProPQuotient M D p i := ⟨continuous_geometricGroup_hom_of_compatible hc.1 h i hh i3, i1, i2.ge, i2 ▸ i4⟩
  obtain ⟨⟨T, ε, hR⟩, hT⟩ := rep_holds_curveGroupHom p K Ω M D hC Q i hQ
  refine ⟨T, ε, (gk p Q r hS K Ω M D i hC hQ hι T ε hR).2 ⟨D, hC.2.2.2.2, i2⟩, fun s z => ?_, (hT T ε hR).1⟩
  obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hM s
  rw [← i3 s t ht, hR.2, ht]
end ProPGrothendieck.FreeGroupTowers
