import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.InertiaAtCusps

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
set_option maxHeartbeats 400000 in
theorem b0_of (te : FourPuncturedTowerExistence) (lf : LF) (a1 : A1) (sb : DiagonalPointTowerInclusion) : B0 := by
  intro p _ Ω _ I _ _ t hp ht ha
  obtain rfl : I = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := b0_tr p
  have η := b0_emb ht _ hx
  obtain ⟨Q, _, _, _, S, T, u, P, ln⟩ := te p Ω t hp η (fun e => ht (e ▸ isAlgebraic_zero)) fun e => ht (e ▸ isAlgebraic_one)
  obtain ⟨l1, τ0, κ0, o0, u0, sw⟩ := lf p Ω Q S T t u P hp η ln
  obtain ⟨nn, a2⟩ := a1 p Ω Q S T t u P hp η ln ht ha
  obtain ⟨G, _, _, _, S₀, φ, h, ε, φs, φk, φc, hc, hs, hk, e1, e2, e3⟩ := sb p Ω Q S T t u P hp η ln ht ha
  obtain ⟨H, _, _, _, i, ρ, μ, Φ, ic, ii, ρc, ρk, ρi, cj, ov, Φi, ho, un⟩ := exists_extended_tower_action T ℚ⟮t⟯ {u} (by rw [Finset.coe_singleton]; exact ln.2.2.2.1)
  obtain ⟨r, rc, rs, hr⟩ := b0_res ht DivisionRing.toRatAlgebra (Subsingleton.elim _ _)
  have := isGalois_curveField_algClosure ℚ⟮t⟯ (Ω := Ω)
  have := absoluteGaloisGroup_profinite_condition Ω
  have : IsAlgClosed (algebraicClosure ℚ Ω) := (isAlgClosure_algebraicClosure_rat Ω).1
  have : CompactSpace (Ge ℚ⟮t⟯) := isCompact_iff_compactSpace.1 (FinitelyGeneratedFields.isClosed_geometricGroup ℚ⟮t⟯).isCompact
  have cN : IsClosed (ThricePuncturedProPKernel p t : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) := hk ▸ continuous_subtype_val.isClosedMap _ (isClosed_singleton.preimage hc)
  have fN : (fixedField (ThricePuncturedProPKernel p t)).fixingSubgroup = ThricePuncturedProPKernel p t := InfiniteGalois.fixingSubgroup_fixedField ⟨_, cN⟩
  have : IsGalois ℚ⟮t⟯ (fixedField (ThricePuncturedProPKernel p t)) := (InfiniteGalois.normal_iff_isGalois _).1 (fN.symm ▸ nn)
  have : Pf (fixedField (ThricePuncturedProPKernel p t) ≃ₐ[ℚ⟮t⟯] fixedField (ThricePuncturedProPKernel p t)) := {}
  let j := AlgEquiv.restrictNormalHom (F := ℚ⟮t⟯) (K₁ := Ω) (fixedField (ThricePuncturedProPKernel p t))
  have jz : ∀ γ z, (j γ z).1 = γ z.1 := fun γ z => AlgEquiv.restrictNormal_commutes γ _ z
  have jk : j.ker = ThricePuncturedProPKernel p t := (restrictNormalHom_ker _).trans fN
  have js : Function.Surjective j := AlgEquiv.restrictNormalHom_surjective Ω
  have jc : Continuous j := InfiniteGalois.restrictNormalHom_continuous _
  clear_value j
  have rk : ∀ γ, r γ = 1 ↔ γ ∈ Ge ℚ⟮t⟯ := fun γ => Iff.trans ⟨fun e z a => by rw [← hr γ ⟨z, mem_algebraicClosure_iff.2 a⟩, e]; rfl,
    fun e => AlgEquiv.ext fun z => Subtype.ext ((hr γ z).trans (e _ (mem_algebraicClosure_iff.1 z.2)))⟩ (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ γ).symm
  have NG : ThricePuncturedProPKernel p t ≤ Ge ℚ⟮t⟯ := Subgroup.map_subtype_le _
  have hj : ∀ s : Ge ℚ⟮t⟯, h s = 1 ↔ j s.1 = 1 := fun s => ⟨fun e => jk.ge (hk.le ⟨s, e, rfl⟩), fun e => by
    obtain ⟨y, a, b⟩ := hk.ge (jk.le e)
    exact Subtype.ext b ▸ a⟩
  obtain ⟨mj, hm⟩ := b0_lift h hc hs (j.comp (Subgroup.subtype _)) (jc.comp continuous_subtype_val) fun s => (hj s).1
  replace hm : ∀ s, mj (h s) = j s.1 := hm
  obtain ⟨π, hπ⟩ := b0_lift j jc js r rc fun s e => (rk s).2 (NG (jk.le e))
  have ch : ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, cyclotomicCharacter Ω p γ.toRingEquiv = cy p ℚ _ (π (j γ)) := fun γ => hπ γ ▸ AbsoluteGenusZero.cyclotomicCharacter_eq_of_ringHom_comm p (algebraMap _ Ω) _ _ (hr γ)
  have ft : ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, γ t = t := fun γ => γ.commutes (AdjoinSimple.gen ℚ t)
  have mk := fun x l => (l1 (ρ x).toRingEquiv (ft _)).2 _ _ l (ov x)
  simp only [ch] at mk
  have fu : ∀ x, Φ x u = u := fun x => (ov x).2.2 u (Finset.mem_singleton_self u)
  obtain ⟨f, fc, hf⟩ := exists_restricted_action_of_image_stable (L := ℚ⟮t⟯) ε Φ ho (fun x z => by
    obtain ⟨a, b⟩ := (e2 _).1 ⟨z, rfl⟩
    refine (e2 _).2 ⟨a.ringHom_of_comp_eq (RingHom.id _) (Φ x).toRingHom Function.injective_id (RingHom.ext fun ⟨c, m⟩ =>
      (RingHom.eqOn_field_closure (f := RingHom.id _) (g := (Φ x).toRingHom) (by rintro _ rfl; exact (fu x).symm) m)), fun d o => ?_⟩
    obtain ⟨w, c, -⟩ := mk x⁻¹ 3
    have := b _ (b0_ker _ φ φk (μ x⁻¹).toMonoidHom ((towerGaloisCorrespondence_holds Ω Q T).2.2.1 _ _ _ _ (ov _)) _ w c d o)
    have e := (ov x).2.1 ((μ x⁻¹).toMonoidHom d) (ε z)
    rw [this] at e
    simpa using e.symm) fun x ⟨c, m⟩ => by
    induction m using adjoin_induction with
    | mem y k => rw [(e1 (algebraMap ℚ⟮t⟯ _ ⟨y, subset_adjoin _ _ k⟩)).1 k, fu]
    | algebraMap y => rw [show (⟨_, IntermediateField.algebraMap_mem _ y⟩ : ℚ⟮t⟯) = (y : ℚ⟮t⟯) from Subtype.ext (by simp), map_ratCast, map_ratCast, map_ratCast]
    | add y z m n a b => rw [show (⟨y + z, _⟩ : ℚ⟮t⟯) = ⟨y, m⟩ + ⟨z, n⟩ from rfl, map_add, map_add, map_add, a, b]
    | inv y m a => rw [show (⟨y⁻¹, _⟩ : ℚ⟮t⟯) = ⟨y, m⟩⁻¹ from rfl, map_inv₀, map_inv₀, map_inv₀, a]
    | mul y z m n a b => rw [show (⟨y * z, _⟩ : ℚ⟮t⟯) = ⟨y, m⟩ * ⟨z, n⟩ from rfl, map_mul, map_mul, map_mul, a, b]
  have ai := (algebraMap Ω T.KK).injective
  obtain ⟨D, _, _, _, M, A, m, rfl, rfl, rfl, rfl, ms, mc, mρ⟩ := b0_grp (cy p ℚ _) S S₀ φ mj π i (j.comp ρ) f μ φs φk φc
    ((injective_iff_map_eq_one mj).2 (hs.forall.2 fun s e => (hj s).2 ((hm s).symm.trans e))) (fun σ => (rs σ).elim fun γ e => ⟨j γ, (hπ γ).trans e⟩)
    (js.forall.2 fun γ => ⟨fun e => ⟨h ⟨γ, (rk γ).1 ((hπ γ).symm.trans e)⟩, hm _⟩, fun ⟨q, e⟩ => by
      obtain ⟨s, rfl⟩ := hs q
      rw [← e, hm, hπ]
      exact (rk _).2 s.2⟩) ic ii (jc.comp ρc) fc cj
    (fun q => by
      obtain ⟨s, e⟩ := hs (φ q)
      refine AlgEquiv.ext fun z => ε.injective ?_
      rw [hf, Φi, ← e, hm]
      exact ((e1 z).2.2.2 s q _ e (jz _ z)).symm)
    (fun x => by
      obtain ⟨γ, e⟩ := js (f x)
      rw [← e, MonoidHom.comp_apply, hπ, hπ]
      refine AlgEquiv.ext fun z => Subtype.ext (ai ?_)
      have a := mem_algebraicClosure_iff.1 z.2
      let y : fixedField (ThricePuncturedProPKernel p t) := ⟨z.1, (mem_fixedField_iff _ _).2 fun s o => (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ s).1 (NG o) _ a⟩
      have b : (j γ y).1 = (r γ z).1 := (jz γ y).trans (hr γ z).symm
      rw [← b, ← (e1 _).2.1 (b ▸ mem_algebraicClosure_iff.1 (r γ z).2), e, hf, (e1 y).2.1 a, (ov x).1, hr])
    (fun q => by rw [MonoidHom.comp_apply, ρi, map_one])
    (fun x o => by
      obtain ⟨τ, v⟩ := a2 _ (jk.le o)
      obtain ⟨y, a, b, -⟩ := un _ _ _ v
      obtain ⟨q, c⟩ := ρk (x * y⁻¹) (by rw [map_mul, map_inv, a, mul_inv_cancel])
      exact ⟨q, by rw [c, map_mul, map_inv, b, inv_one, mul_one]⟩)
    (fun x l => (mk x l).imp fun _ => And.left)
    (js.forall.2 fun γ => by
      obtain ⟨τ, κ, v, k⟩ := (l1 γ.toRingEquiv (ft γ)).1
      obtain ⟨y, rfl, rfl, rfl⟩ := un γ _ _ v
      obtain ⟨w, c, d⟩ := mk y 3
      refine ⟨y, rfl, AlgEquiv.ext fun z => Subtype.ext ?_, by rw [c, d k, one_mul, inv_one, mul_one]⟩
      have a := (e1 (f y z)).2.2.1
      have b : (P 3).1.valuation (Φ y (ε z - algebraMap Ω _ z.1)) < 1 := (b0_val _).2 (((b0_val _).1 (e1 z).2.2.1).imp (fun e => by rw [e, map_zero]) fun e => by
        rwa [← map_inv₀, k])
      rw [map_sub, (ov y).1, ← hf] at b
      have n := Valuation.map_sub_lt _ b a
      rw [sub_sub_sub_cancel_left, ← map_sub, b0_val, ← map_inv₀] at n
      rw [jz]
      exact sub_eq_zero.1 (ai ((n.resolve_right (not_not.2 ((P 3).2.1 _))).trans (map_zero _).symm)))
  refine b0_end M A j T u P ln ρ μ Φ m ms mc mρ ov un (fun x l => (mk x l).imp fun _ => And.left) o0 u0 sw ⟨jc, js, jk, fun γ z => by rw [hπ, hr], fun l W a b => ?_⟩
  · obtain ⟨q, e⟩ := e3 l W a b
    refine ⟨q, Eq.trans ?_ ((congrArg (M.j '' ·) e).trans (Set.range_comp _ _).symm)⟩
    ext g
    refine ⟨fun ⟨s, o, c⟩ => ⟨_, ⟨⟨s, (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic _ s).2 fun z n => sub_eq_zero.1 (((b0_val W).1 (o z (a.2 z n))).resolve_right (not_not.2 (a.2 _ (IsAlgebraic.inv ?_))))⟩, o, rfl⟩, (hm _).trans c⟩, ?_⟩
    · exact (hr s ⟨z, mem_algebraicClosure_iff.2 n⟩ ▸ mem_algebraicClosure_iff.1 (r s _).2).sub n
    · rintro ⟨_, ⟨s, o, rfl⟩, rfl⟩
      exact ⟨s, o, (hm s).symm⟩
end ProPGrothendieck.FourPuncturedLine.G
