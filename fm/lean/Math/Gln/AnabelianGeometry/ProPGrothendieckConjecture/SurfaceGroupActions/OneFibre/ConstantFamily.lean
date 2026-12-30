import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_arithmetic_group_of_curve (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {r : ℕ} (hr : 2 ≤ r) (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.IsAlgebraic k κ] (hι : Nonempty (κ →+* Qb p)) :
    ∃ (Y : ClosedProPSurfaceGroup p) (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P) (_ : CompactSpace P) (_ : T2Space P) (j : Y.Q →* P) (ρ : P →* (κ ≃ₐ[k] κ)),
      Y.g = r ∧ Continuous j ∧ Function.Injective j ∧ Continuous ρ ∧ Function.Surjective ρ ∧ ρ.ker = j.range ∧
      SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : κ ≃ₐ[k] κ) (c : Y.Q → Y.Q) => ∃ e, ρ e = σ ∧ ∀ q, j (c q) = e * j q * e⁻¹ := by
  obtain ⟨Ω, _, _, _, -, M, -, -, -, c1, hG⟩ := curveWithInvolutionExists_holds k r
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let θ : κ ≃ₐ[k] algebraicClosure k Ω := IsAlgClosure.equiv k _ _
  obtain ⟨f⟩ := hι
  obtain ⟨Y, h, hY, h1, h2, h3⟩ := exists_su_surjective_ker_eq_nu M p hp hr ⟨f.comp θ.symm.toAlgHom.toRingHom⟩ c1 hG
  obtain ⟨ρ, ρc, ρs, hρ⟩ := exists_surjective_restrict_constants M θ c1
  have := c1.2.2.2.1
  have := isGalois_curveField_algClosure M
  have := compactSpace_Ge M
  have hρ1 : ∀ s, ρ s = 1 ↔ s ∈ ProPGrothendieck.Ge M := fun s => by
    rw [mem_Ge_iff_fixes_algebraic]
    refine ⟨fun e x hx => ?_, fun e => AlgEquiv.ext fun y => θ.injective (Subtype.ext ((hρ s y).trans (e _ (mem_algebraicClosure_iff.1 (θ y).2))))⟩
    have := hρ s (θ.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩)
    rw [e, AlgEquiv.one_apply, θ.apply_symm_apply] at this
    exact this.symm
  let ι := (ProPGrothendieck.Ge M).subtype
  have ic : Continuous ι := continuous_subtype_val
  have ii : Function.Injective ι := Subtype.val_injective
  have hk : ρ.ker = ι.range := Subgroup.ext fun s => (hρ1 s).trans (by rw [Subgroup.range_subtype])
  obtain ⟨c, hc⟩ := exists_conj_action_of_normal_range ι ii (hk ▸ inferInstance)
  have hN : (h.ker.map ι).Normal := ⟨by
    rintro _ ⟨n, hn, rfl⟩ s
    refine ⟨c s n, ?_, hc s n⟩
    rw [h3] at hn ⊢
    refine nu_le_comap_conj M Fact.out (s.restrictScalars k) (c s).toMonoidHom ((ic.isClosedEmbedding ii).isInducing.continuous_iff.2 ?_) (fun t x => ?_) hn
    · rw [show ι ∘ (c s).toMonoidHom = fun q => s * ι q * s⁻¹ from funext (hc s)]
      fun_prop
    · exact DFunLike.congr_fun (hc s t) x⟩
  let N := h.ker.map ι
  have hcl : IsClosed (N : Set (Ω ≃ₐ[M] Ω)) := ic.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  have πs : Function.Surjective π := QuotientGroup.mk'_surjective N
  let j : Y.Q →* (Ω ≃ₐ[M] Ω) ⧸ N := h.liftOfSurjective h2 ⟨π.comp ι, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j (h x) = π (ι x) := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have jc : Continuous j := (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 (by
    rw [show j ∘ h = π ∘ ι from funext hj]; exact πc.comp ic)
  have ji : Function.Injective j := (injective_iff_map_eq_one _).2 fun q hq => by
    obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := ii e
    exact hy
  let ρ' : (Ω ≃ₐ[M] Ω) ⧸ N →* (κ ≃ₐ[k] κ) := QuotientGroup.lift N ρ (by rintro _ ⟨x, -, rfl⟩; exact (hρ1 _).2 x.2)
  have e1 : ∀ s, ρ' (π s) = ρ s := fun _ => rfl
  refine ⟨Y, (Ω ≃ₐ[M] Ω) ⧸ N, _, _, inferInstance, inferInstance, inferInstance, j, ρ', hY, jc, ji, Continuous.quotient_lift ρc _,
    fun σ => (ρs σ).elim fun s e => ⟨π s, e⟩, le_antisymm (fun e he => ?_) ?_,
    Ω, _, _, inferInstance, M, (algebraicClosure k Ω).val.comp θ.toAlgHom, h, c1, h1, h2, h3, ?_⟩
  · obtain ⟨s, rfl⟩ := πs e
    exact ⟨_, hj ⟨s, (hρ1 s).1 he⟩⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := h2 q
    rw [hj]
    exact (hρ1 _).2 u.2
  · rintro s σ d hs ⟨e, hσ, hd⟩
    obtain ⟨t, rfl⟩ := πs e
    have h4 : ρ s = σ := AlgEquiv.ext fun y => θ.injective (Subtype.ext ((hρ _ y).trans (hs y).symm))
    have h5 : s * t⁻¹ ∈ ProPGrothendieck.Ge M := (hρ1 _).1 (by rw [map_mul, h4, ← hσ, e1, map_inv, mul_inv_cancel])
    refine ⟨h ⟨_, h5⟩, fun u v e => ji ?_⟩
    rw [map_mul, map_mul, map_inv, hd, hj, hj, hj]
    show π v.1 = π (s * t⁻¹) * (π t * π u.1 * (π t)⁻¹) * (π (s * t⁻¹))⁻¹
    rw [e]
    have h6 : ∀ {G : Type} [Group G] (a b c : G), a * b * a⁻¹ = a * c⁻¹ * (c * b * c⁻¹) * (a * c⁻¹)⁻¹ := fun _ _ _ => by group
    simp only [map_mul, map_inv]
    exact h6 _ _ _
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_algClosed_field_trdeg_eq (K : Type) [Field K] (d : ℕ) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (A : Finset Ω),
    Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω ∧ Algebra.trdeg K (adjoin K (A : Set Ω)) = d := by
  classical
  let R := MvPolynomial (Fin d) K
  let Ω := AlgebraicClosure (FractionRing R)
  have : Algebra.IsAlgebraic R (FractionRing R) := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h0 := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp (A := FractionRing R)
  have h1 := h0.algebraMap_comp (A := Ω)
  generalize (algebraMap (FractionRing R) Ω ∘ algebraMap R (FractionRing R) ∘ MvPolynomial.X) = t at h1
  have h2 : ((Finset.univ.image t : Finset Ω) : Set Ω) = Set.range t := by simp
  refine ⟨Ω, _, inferInstance, inferInstance, Finset.univ.image t, ?_⟩
  rw [h2]
  have h3 := h1.isAlgebraic_field
  refine ⟨h3, ?_⟩
  have h4 := trdeg_add_eq K (adjoin K (Set.range t)) (A := Ω)
  rw [trdeg_eq_zero (R := adjoin K (Set.range t)), add_zero, ← h1.cardinalMk_eq_trdeg] at h4
  rw [h4]; simp
theorem exists_continuous_restrict_constants {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] :
    ∃ τ : (Ω ≃ₐ[F] Ω) →* (algebraicClosure K Ω ≃ₐ[(⊥ : IntermediateField K (algebraicClosure K Ω))] algebraicClosure K Ω),
      Continuous τ ∧ ∀ s y, (τ s y : Ω) = s y := by
  classical
  let τ : (Ω ≃ₐ[F] Ω) →* (algebraicClosure K Ω ≃ₐ[(⊥ : IntermediateField K (algebraicClosure K Ω))] algebraicClosure K Ω) :=
    MonoidHom.mk' (fun s => { (restrictToConstants F s).toRingEquiv with
      commutes' := fun z => by
        obtain ⟨_, c, rfl⟩ := z
        exact (restrictToConstants F s).commutes c }) fun s t => AlgEquiv.ext fun _ => rfl
  have hτ : ∀ s y, (τ s y : Ω) = s y := fun _ _ => rfl
  refine ⟨τ, continuous_of_continuousAt_one _ fun U hU => ?_, hτ⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image Subtype.val, fun s hs => hS _ fun x hx => Subtype.ext ((hτ s x).trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
theorem constantFamily_XM_holds : SurfaceActionLimitTower.SubPadicSurfaceExtensionExamples := by
  intro p _ K _ r d hp hS hr H
  have : CharZero K := by
    obtain ⟨F, _, _, -, ⟨f⟩⟩ := hS
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
    exact f.charZero
  obtain ⟨Ω, _, _, _, A, hA, hd⟩ := exists_algClosed_field_trdeg_eq K d
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero (⊥ : IntermediateField K (algebraicClosure K Ω)) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨Y, P, _, _, _, _, _, j, ρ, hY, jc, ji, ρc, ρs, hk, hC⟩ := exists_arithmetic_group_of_curve p hp hr (⊥ : IntermediateField K (algebraicClosure K Ω)) (algebraicClosure K Ω)
    (emb p (algebraicClosure K Ω) K hS).1
  obtain ⟨τ, τc, hτ⟩ := exists_continuous_restrict_constants (adjoin K (A : Set Ω))
  have := isGalois_curveField_algClosure (adjoin K (A : Set Ω))
  let E := (τ.comp (MonoidHom.fst _ P)).eqLocus (ρ.comp (MonoidHom.snd _ P))
  have : CompactSpace E := isCompact_iff_compactSpace.1 (isClosed_eq (τc.comp continuous_fst) (ρc.comp continuous_snd)).isCompact
  have k0 : ∀ q, ρ (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  let J : Y.Q →* E := ((MonoidHom.inr _ P).comp j).codRestrict E fun q => (map_one τ).trans (k0 q).symm
  let π := (MonoidHom.fst _ P).comp E.subtype
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  refine H Ω Y.Q E (adjoin K (A : Set Ω)) A _ Y.g Y.a Y.b J π rfl rfl Y.sf Y.pro (Continuous.subtype_mk (continuous_const.prodMk jc) _)
    (fun u v e => ji (congrArg (fun x : E => x.1.2) e)) (continuous_fst.comp continuous_subtype_val)
    (fun s => (ρs (τ s)).elim fun e he => ⟨⟨(s, e), he.symm⟩, rfl⟩) (le_antisymm ?_ ?_) (fun n hn s hs => ?_) hY hd ⟨m, hm, ⊥, inferInstance, ?_⟩
  · rintro ⟨⟨s, e⟩, he⟩ hs
    obtain rfl : s = 1 := hs
    obtain ⟨q, rfl⟩ := hk.le (show ρ e = 1 from he.symm.trans (map_one τ))
    exact ⟨q, rfl⟩
  · rintro _ ⟨q, rfl⟩
    rfl
  · have h1 : ∀ y : algebraicClosure K Ω, (y : Ω) ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω := fun y =>
      IsIntegral.tower_top (R := K) (mem_algebraicClosure_iff'.1 y.2)
    have h2 : τ s = 1 := AlgEquiv.ext fun y => by
      by_contra hy
      have h3 : τ s y - y ≠ 0 := sub_ne_zero.2 hy
      refine hn.ne_top (n.eq_top_iff_one.2 ?_)
      have := n.mul_mem_left ⟨_, h1 (τ s y - y)⁻¹⟩ (hs ⟨_, h1 y⟩ ⟨_, h1 (τ s y)⟩ (hτ s y))
      convert this using 1
      exact Subtype.ext (congrArg Subtype.val (inv_mul_cancel₀ h3)).symm
    refine ⟨⟨(s, 1), h2.trans (map_one ρ).symm⟩, rfl, fun q => Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (mul_one s).trans (one_mul s).symm
    · exact (one_mul (j q)).trans (mul_one (j q)).symm
  · obtain ⟨Ω', _, _, _, M, θ, h, c1, h1, h2, h3, h4⟩ := hC
    refine ⟨Ω', _, _, inferInstance, M, θ, h, c1, h1, h2, h3, fun s σ c hs ⟨e, _, he, hc⟩ => h4 s σ c hs ⟨e.1.2, ?_, fun q => congrArg (fun x : E => x.1.2) (hc q)⟩⟩
    exact e.2.symm.trans (AlgEquiv.ext fun y => Subtype.ext ((hτ _ y).trans (he y).symm))
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
