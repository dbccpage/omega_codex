import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.LineGroupNormal

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] {S : Finset k} {e : k →+* Qb p} {ι : Qb p →+* RatFuncAlgebraicClosure₃ k} {q : GeometricProPGroup p (pb S) →* G0 p}
theorem y2_on (d : Algebra.trdeg k k⟮tt k⟯ = 1) (ov : IsActionOnConstants e ι (mq p (pb S)) q) {a : Fin 3 → Qb p} {V : ValuationSubring (RatFuncAlgebraicClosure₃ k)} (tr : Tr (EmbeddedFieldGaloisGroup e) a) (v : PlaceLiesOver₇ ι k (tt k) (cr a) V) {g : G0 p} (m : g ∈ EmbeddedFieldGaloisGroup e) :
    ∃ b : CubicJLineGaloisGroup k, PreservesValuationSubring₃ b V ∧ PermutesCubicRoots ι a b g := by
  obtain ⟨-, i1, -, i3, -, i5⟩ := ov
  obtain ⟨n, _⟩ := transcendental_and_isAlgebraic_coordinate k
  obtain ⟨v, w⟩ := v
  obtain ⟨σ, hσ⟩ := tr.2 g m
  obtain ⟨y, rfl⟩ := i5.ge m
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ y
  have : CharZero (RatFuncAlgebraicClosure₃ k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨ζ, h⟩ := (MarkedLine.rootsOfUnity_holds p (RatFuncAlgebraicClosure₃ k)).1
  have al : ∀ z, IsAlgebraic k (ι z) := fun z => (i1 _).1 ⟨z, rfl⟩
  have tj := (((MarkedLine.kummerCharactersInertiaOnLine_of_padicPowers MarkedLine.padicPowers_holds₄ MarkedLine.rootsOfUnity_holds p k (RatFuncAlgebraicClosure₃ k) k⟮tt k⟯ (AdjoinSimple.gen k _) ζ rfl (mt isAlgebraic_iff.1 n) h).2.2 _ (al (cr a))).2 V v w).1
  have it := y2_inj (y2_t k).1 (y2_t k).2
  have d' : Algebra.trdeg (algebraicClosure k (RatFuncAlgebraicClosure₃ k)) (RatFuncAlgebraicClosure₃ k) = 1 := by
    rw [← d, hs_tr, ← trdeg_add_eq k (algebraicClosure k (RatFuncAlgebraicClosure₃ k)), trdeg_eq_zero (R := k), zero_add]
  obtain ⟨θ, hθ⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq d' (n.extendScalars _) (u := cr (![0, 1, tt k] ∘ σ)) (Transcendental.extendScalars (R := k) _ fun o => n (by
    obtain ⟨x, hx⟩ := (i1 _).2 o
    have := al (cr (![0, 1, x] ∘ σ.symm))
    rwa [y2_map', hx, crossRatio_normalised_comp (it.comp σ.injective), Function.comp_assoc, σ.self_comp_symm, Function.comp_id, y2_id] at this))
  have f : ∀ z, IsAlgebraic k z → θ z = z := fun z o => θ.commutes ⟨z, mem_algebraicClosure_iff.2 o⟩
  obtain ⟨b, hb⟩ := exists_algEquiv_adjoin_eq_ringEquiv (K := k) (t := jj k) θ.toRingEquiv (fun c => f _ (isAlgebraic_algebraMap c))
    ((map_threePointInvariant θ.toRingEquiv.toRingHom (tt k)).trans ((congrArg threePointInvariant hθ).trans ((y2_J it σ).trans (congrArg threePointInvariant (y2_id _)))))
  replace hb : ∀ z, b z = θ z := hb
  obtain ⟨u', hu⟩ := y2_up u
  have ia := (ι.injective.comp (y2_inj (y2_ne tr.1).1 (y2_ne tr.1).2)).comp σ.injective
  have l : V.valuation ((b * u') (tt k - ι (cr a))) < 1 := by
    rw [AlgEquiv.mul_apply, hu, hb, map_sub, (algEquiv_adjoin_fixes_gen_and_constants u).1, ← i3, map_sub, hθ, f _ (al _), show q _ (cr a) = cr (a ∘ σ) from (y2_map (q (mq p _ u)).toRingEquiv.toRingHom a).trans (congrArg cr hσ),
      ← crossRatio_normalised_comp tr.1, y2_map]
    refine y2_val V (fun i => ?_) ((V.valuation_le_one_iff _).2 (v.2 _ ((al _).sub (al _)))) (((V.valuation_le_one_iff _).2 (v.2 _ ((al _).sub (al _)))).eq_of_not_lt fun o =>
      ia.ne (show 1 ≠ 0 by decide) (sub_eq_zero.1 (MarkedLine.eq_zero_of_isAlgebraic_of_place_valuation_lt_one v ((al _).sub (al _)) o)))
    simp only [Function.comp]
    generalize σ i = i
    fin_cases i <;> simp [w]
  obtain ⟨W, hW⟩ : ∃ W : ValuationSubring (RatFuncAlgebraicClosure₃ k), ∀ z, z ∈ W ↔ (b * u') z ∈ V := ⟨V.comap ((b * u' : CubicJLineGaloisGroup k) : RatFuncAlgebraicClosure₃ k →+* RatFuncAlgebraicClosure₃ k), fun z => .rfl⟩
  obtain ⟨c, hc⟩ := tj W ⟨fun z => v.1 (top_unique fun y _ => (b * u').apply_symm_apply y ▸ (hW _).1 (z.ge trivial)), fun z y => (hW z).2 (v.2 _ (y.algHom ((b * u').toAlgHom.restrictScalars k)))⟩
    (by rwa [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀, ← hW, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at l)
  obtain ⟨c', hc'⟩ := y2_up c.1
  refine ⟨b * u' * c', fun z => ?_, fun z => ?_, σ, hσ, ?_⟩
  · rw [AlgEquiv.mul_apply, hc', ← hW, hc]
  · rw [AlgEquiv.mul_apply, hc', (hs_mem _).1 c.2 _ (al z), AlgEquiv.mul_apply, hu, hb, ← i3, f _ (al _)]
  · rw [AlgEquiv.mul_apply, hc', (algEquiv_adjoin_fixes_gen_and_constants c.1).1, AlgEquiv.mul_apply, hu, (algEquiv_adjoin_fixes_gen_and_constants u).1, hb, hθ]
end
theorem y2_of (pg : NormalClosedSubgroupCover) (_ : ConstantBaseChange₂) (_ : TowerDeterminedByCusps) (l1 : L1) (bu : BU) (m1 : M1) : Y2 := by
  intro p _ k _ _ _ S e ι q o c2 ov E _ _ _ j m _ hS ⟨jc, js, mc, _, jm, _⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨n, _⟩ := transcendental_and_isAlgebraic_coordinate k
  have := y2_alg k
  have := hs_gal k⟮jj k⟯
  have f0 : pb S ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
  have rt : ∀ x ∈ S, (pb S).IsRoot x := fun x y => by
    rw [pb, IsRoot, eval_prod]; exact Finset.prod_eq_zero y (by simp)
  have := (m1 p k (pb S) 0 1 o ⟨e.toRingHom⟩ f0 zero_ne_one (rt _ (hS.ge (.inl rfl))) (rt _ (hS.ge (.inr rfl)))).1
  have := this.toCompactSpace
  obtain ⟨C, cv, -⟩ := (pg p k (RatFuncAlgebraicClosure₃ k) (tt k) S o ⟨e.toRingHom⟩ n inferInstance _ f0).2.2
  obtain ⟨ρ, rc, hρ⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := k⟮jj k⟯) ι fun c => ⟨algebraMap k _ (algebraMap _ k c), by
    rw [← e.commutes]
    exact (ov.2.2.1 _).symm⟩
  have rq : ∀ (u : Au k) (b : CubicJLineGaloisGroup k), (∀ z, b z = u z) → q (mq p _ u) = ρ b := fun u b h => AlgEquiv.ext fun z => ι.injective (by rw [ov.2.2.2.1, hρ, h])
  have nm : ∀ N : Subgroup (G0 p), N.Normal → ((N.comap q).map m).Normal := fun N h => ⟨by
    rintro _ ⟨y, a, rfl⟩ x
    obtain ⟨b, rfl⟩ := js x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ y
    obtain ⟨c, hc⟩ := y2_up u
    obtain ⟨v, hv⟩ := exists_lineGaloisGroup_eq_conj b c ((hc _).trans (algEquiv_adjoin_fixes_gen_and_constants u).1)
    refine ⟨mq p _ v, show q _ ∈ N from ?_, by rw [← jm v _ hv, ← jm u c hc, map_mul, map_mul, map_inv]⟩
    rw [rq v _ hv, map_mul, map_mul, map_inv, ← rq u c hc]
    exact h.conj_mem _ a _⟩
  obtain ⟨mn, ml⟩ := (l1 p).2.2.2.2 (RootsOfUnityFixer p p) (.inr ⟨p, rfl⟩)
  have cl : IsClosed (((RootsOfUnityFixer p p).comap q : Subgroup _) : Set (GeometricProPGroup p (pb S))) := ml.preimage ov.1
  refine ⟨nm ⊥ inferInstance, ?_, fun a V tr v => ?_⟩
  · have := nm _ mn
    rw [((bu p _ _ cl).2.2.2.2.2.2 E m mc).1]
    exact Subgroup.normalizer_eq_top_iff.1 (top_unique ((Subgroup.normalizer_eq_top _).ge.trans (bu p E (((RootsOfUnityFixer p p).comap q).map m) (mc.isClosedMap _ cl)).2.2.1))
  have it := y2_inj (y2_t k).1 (y2_t k).2
  have ky : ∀ (b : CubicJLineGaloisGroup k) (σ τ : Equiv.Perm (Fin 3)), b (tt k) = cr (![0, 1, tt k] ∘ σ) → b (cr (![0, 1, tt k] ∘ τ)) = cr (![0, 1, tt k] ∘ ⇑(σ * τ)) := fun b σ τ h =>
    (y2_map' b.toRingEquiv.toRingHom _ τ).trans ((congrArg (fun x => cr (![0, 1, x] ∘ τ)) h).trans (crossRatio_normalised_comp (it.comp σ.injective) τ))
  let D : Subgroup (CubicJLineGaloisGroup k) := ⟨⟨⟨{b | (∀ y, b y ∈ V ↔ y ∈ V) ∧ ∃ σ : Equiv.Perm (Fin 3), (∀ i, b (ι (a i)) = ι (a (σ i))) ∧ b (tt k) = cr (![0, 1, tt k] ∘ σ)},
    fun {b c} ⟨b1, σ, b2, b3⟩ ⟨c1, τ, c2, c3⟩ => ⟨fun y => (b1 _).trans (c1 y), σ * τ, fun i => (congrArg b (c2 i)).trans (b2 _), (congrArg b c3).trans (ky b σ τ b3)⟩⟩,
    fun _ => .rfl, 1, fun _ => rfl, (y2_id _).symm⟩, fun {b} ⟨b1, σ, b2, b3⟩ => ⟨fun y => (b1 _).symm.trans (by simp), σ⁻¹, fun i => b.symm_apply_eq.2 (by simp [b2]),
      b.symm_apply_eq.2 (by rw [ky b σ _ b3, mul_inv_cancel]; exact (y2_id _).symm)⟩⟩
  have dc : IsClosed (D : Set (CubicJLineGaloisGroup k)) := IsClosed.inter (Set.ofPred_forall _ ▸ isClosed_iInter fun y => ⟨MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := k⟮jj k⟯) y {x | x ∈ V ↔ y ∈ V}ᶜ⟩ :)
    (Set.ofPred_exists _ ▸ isClosed_iUnion_of_finite fun σ : Equiv.Perm (Fin 3) => IsClosed.inter (Set.ofPred_forall _ ▸ isClosed_iInter fun i => (MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := k⟮jj k⟯) (ι (a i))).isClosed_fiber (ι (a (σ i))) :)
      ((MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := k⟮jj k⟯) (tt k)).isClosed_fiber (cr (![0, 1, tt k] ∘ σ))) :)
  have md : ∀ (b : CubicJLineGaloisGroup k) g, PreservesValuationSubring₃ b V → PermutesCubicRoots ι a b g → b ∈ D ∧ ρ b = g := fun b g h ⟨x, σ, y, z⟩ =>
    ⟨⟨h, σ, fun i => (x _).trans (congrArg ι (congrFun y i)), z⟩, AlgEquiv.ext fun z => ι.injective ((hρ b z).trans (x z))⟩
  obtain ⟨s₀, -, h₀⟩ := (placeSectionsExist_of pg p k S e ι q o c2 ov (cr a)).2 V ⊥ bot_le (by
    rintro ⟨x, y, z⟩
    rcases hS.le y with rfl | rfl
    exacts [(y2_ne tr.1).1 (z.symm.trans (map_zero _)), (y2_ne tr.1).2 (z.symm.trans (map_one _))]) v (by rintro _ rfl; rfl)
  obtain ⟨s, sc, hs⟩ := exists_continuous_section_of_subgroup (D := D) (G := EmbeddedFieldGaloisGroup e.toRingHom) (j := j.prod ρ) (q := .snd _ _) dc (jc.prodMk rc) continuous_snd (fun b ⟨b1, σ, b2, b3⟩ (z : ρ b = 1) => by
    obtain rfl : σ = 1 := Equiv.ext fun i => tr.1 (ι.injective (by rw [← b2, ← hρ, z]; rfl))
    obtain ⟨u, hu⟩ := exists_algEquiv_adjoin_eq_ringEquiv b.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants b).2 (b3.trans (y2_id _))
    have hu : ∀ z, b z = u z := fun z => (hu z).symm
    refine Prod.ext ((jm u b hu).trans ?_) z
    rw [h₀ u 1 (fun y => hu y ▸ b1 y) ((rq u b hu).trans z), map_one, map_one]
    rfl) fun g h => (y2_on cv.2.1 ov tr v h).imp fun b x => md b g x.1 x.2
  exact ⟨(MonoidHom.fst _ _).comp s, continuous_fst.comp sc, fun g => ⟨y2_on cv.2.1 ov tr v g.2, fun b x y => congrArg Prod.fst (hs b (md b g x y).1 g (md b g x y).2)⟩⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
