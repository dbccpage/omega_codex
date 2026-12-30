import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.KummerCharacterAction

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
section
variable {p : ℕ} [hp : Fact p.Prime] {k E : Type} [Field k] [Group E] [TopologicalSpace E] {S : Finset k} {e : k →+* Qb p} {ι : Qb p →+* RatFuncAlgebraicClosure₃ k} {q : GeometricProPGroup p (pb S) →* G0 p}
  {j : CubicJLineGaloisGroup k →* E} {m : GeometricProPGroup p (pb S) →* E} {a : Fin 3 → Qb p} {V : ValuationSubring (RatFuncAlgebraicClosure₃ k)} {G : Subgroup (G0 p)} {s : G →* E}

theorem exists_isPlaceSection_inf_fixingSubgroup [T2Space E] [CompactSpace (GeometricProPGroup p (pb S))] (ov : IsActionOnConstants e ι (mq p (pb S)) q) (jm : IsCubicJLineGroup j m) (t : a.Injective) (st : IsCubicValuationSection ι a j V s) :
    ∃ s0 : ↥(G ⊓ fixingSubgroup (G0 p) (Set.range a)) →* GeometricProPGroup p (pb S), IsPlaceSection (mq p _) q V s0 ∧ ∀ g, m (s0 g) = s ⟨g, g.2.1⟩ := by
  have key : ∀ g : ↥(G ⊓ fixingSubgroup (G0 p) (Set.range a)), ∃ u : Au k, PreservesValuationSubring₃ u V ∧ q (mq p _ u) = g ∧ m (mq p _ u) = s ⟨g, g.2.1⟩ := fun g => by
    obtain ⟨⟨b, b1, b2⟩, h⟩ := st.2 ⟨g, g.2.1⟩
    have h := h b b1 b2
    obtain ⟨b2, σ, b3, b4⟩ := b2
    obtain rfl : σ = 1 := Equiv.ext fun i => t ((congrFun b3 i).symm.trans (mem_fixingSubgroup_range_iff.1 g.2.2 i))
    obtain ⟨u, hu⟩ := exists_lineGaloisGroup_of_apply_coordinate b (by simpa [cr] using b4)
    exact ⟨u, fun z => hu z ▸ b1 z, AlgEquiv.ext fun z => ι.injective (by rw [ov.2.2.2.1, ← hu, b2]), by rw [← h, jm.2.2.2.2.1 u b hu]⟩
  choose u u1 u2 u3 using key
  refine ⟨MonoidHom.mk' (fun g => mq p _ (u g)) fun g h => jm.2.2.2.1 (by rw [map_mul, u3, u3, u3, ← map_mul]; rfl), ⟨?_, fun g => ⟨u2 g, u g, u1 g, rfl⟩⟩, u3⟩
  refine (jm.2.2.1.isClosedEmbedding jm.2.2.2.1).isInducing.continuous_iff.2 ?_
  exact (st.1.comp (continuous_subtype_val.subtype_mk fun g => g.2.1)).congr fun g => (u3 g).symm

theorem invariant_hom_zmod_eq_one (kb : LinearFactorRootsInTower) [CharZero k] (p2 : p ≠ 2) (p3 : p ≠ 3) (hS : (S : Set k) = {0, 1}) (ov : IsActionOnConstants e ι (mq p (pb S)) q) (jm : IsCubicJLineGroup j m) (t : a.Injective) (st : IsCubicValuationSection ι a j V s) (w : G) (hw : w.1 ∈ RootsOfUnityFixer p p)
    (c : w.1 (a 0) = a 1 ∧ w.1 (a 1) = a 2 ∧ w.1 (a 2) = a 0) (f : q.ker →* Multiplicative (ZMod p)) (l : IsLocallyConstant f) (h : ∀ u v : q.ker, m v = s w * m u * (s w)⁻¹ → f v = f u) : f = 1 := by
  classical
  obtain ⟨s0, s1, e0, e1, n, o, pr⟩ := exists_two_elements_prod_eq hS
  obtain ⟨⟨b, b1, b2⟩, hb⟩ := st.2 w
  have hb := hb b b1 b2
  obtain ⟨b2, σ, b3, b4⟩ := b2
  have t0 : tt k ≠ 0 := fun z => transcendental_coordinate₂ k (z ▸ isAlgebraic_zero)
  have t1 : tt k - 1 ≠ 0 := fun z => transcendental_coordinate₂ k (sub_eq_zero.1 z ▸ isAlgebraic_one)
  have bt : b (tt k) = 1 / (1 - tt k) := by
    have c0 : σ 0 = 1 := t ((congrFun b3 0).symm.trans c.1)
    have c1 : σ 1 = 2 := t ((congrFun b3 1).symm.trans c.2.1)
    have c2 : σ 2 = 0 := t ((congrFun b3 2).symm.trans c.2.2)
    rw [b4, ← neg_sub, div_neg, ← neg_div]
    simp [cr, c0, c1, c2]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let i : Multiplicative (ZMod p) ≃* rootsOfUnity p (Qb p) := mulEquivOfCyclicCardEq (by rw [hζ.card_rootsOfUnity]; simp)
  let r : Ge k⟮tt k⟯ →* q.ker := ((mq p (pb S)).comp (Subgroup.subtype _)).codRestrict _ fun s => (geometricGroup_eq_comap_ker ov).le s.2
  have rc : Continuous r := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have rs : Function.Surjective r := fun u => let ⟨s, m, c⟩ := ov.2.2.2.2.1.le u.2; ⟨⟨s, m⟩, Subtype.ext c⟩
  choose ρ hρ using fun b : S => IsAlgClosed.exists_pow_nat_eq (tt k - algebraMap k (RatFuncAlgebraicClosure₃ k) b) (pow_pos hp.out.pos 1)
  let χ : Multiplicative (ZMod p) →* RatFuncAlgebraicClosure₃ k := (ι : Qb p →* RatFuncAlgebraicClosure₃ k).comp ((Units.coeHom _).comp ((Subgroup.subtype _).comp i.toMonoidHom))
  obtain ⟨x, hx, un⟩ := (kb p k _ _ S p2 ⟨e⟩ (transcendental_coordinate₂ k) (isAlgebraic_adjoin_tt_om k) 1 ρ hρ).2 (χ.comp (f.comp r)) ((l.comp_continuous rc).comp χ) (fun u hu => by
    obtain ⟨b', hb'⟩ := lineGaloisGroup_exists_cubicJLine_eq u.1
    have : r u = 1 := Subtype.ext (jm.2.2.2.1 (((jm.2.2.2.2.1 u.1 b' hb').symm.trans (jm.2.2.2.2.2.ge
      ((_root_.mem_fixingSubgroup_iff _).2 fun z hz => (hb' z).trans (hz _ hu)))).trans (map_one m).symm))
    exact show χ (f (r u)) = 1 by rw [this, map_one, map_one]) fun u => by
      have := pow_card_eq_one' (x := f (r u))
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
      exact show χ (f (r u)) ^ p ^ 1 = 1 by rw [pow_one, ← map_pow, this, map_one]
  have := un (fun z => if z = s0 then x s1 else -(x s0 + x s1)) fun u => by
    obtain ⟨b', hb'⟩ := lineGaloisGroup_exists_cubicJLine_eq u.1
    have ut : u.1 (tt k) = tt k := u.1.commutes (AdjoinSimple.gen k (tt k))
    have ua : ∀ z, IsAlgebraic k z → u.1 z = z := (_root_.mem_fixingSubgroup_iff _).1 u.2
    obtain ⟨v, hv⟩ := exists_lineGaloisGroup_of_apply_coordinate (b⁻¹ * b' * b) (b.symm_apply_eq.2 (show b' (b (tt k)) = _ by rw [hb', bt, map_div₀, map_sub, map_one, ut]))
    have hv' : ∀ z, b (v z) = u.1 (b z) := fun z => (b.symm_apply_eq.1 (hv z)).symm.trans (hb' _)
    have vg : v ∈ Ge k⟮tt k⟯ := (_root_.mem_fixingSubgroup_iff _).2 fun z hz => b.injective ((hv' z).trans (ua _ (IsAlgebraic.algHom (b.toAlgHom.restrictScalars k) hz)))
    have e2 := h (r ⟨v, vg⟩) (r u) (by
      change m (mq p _ u.1) = _ * m (mq p _ v) * _
      rw [← jm.2.2.2.2.1 _ _ hb', ← jm.2.2.2.2.1 _ _ hv, ← hb, map_mul, map_mul, map_inv]; group)
    have e3 : b (χ (f (r ⟨v, vg⟩))) = _ := congrArg b (hx ⟨v, vg⟩)
    have e4 : ∀ y, b (χ y) = χ y := fun y => (b2 _).trans (congrArg ι (congrArg Units.val (f3_mu hw (i y).2)))
    rw [e4, ← e2, pr, map_mul, map_pow, map_pow, map_div₀, map_div₀, hv', hv'] at e3
    rw [pr]
    beta_reduce
    rw [if_pos rfl, if_neg n.symm]
    exact e3.trans (kummer_character_pow_mul_eq (K := k) (u.1 : RatFuncAlgebraicClosure₃ k →+* RatFuncAlgebraicClosure₃ k) (b : RatFuncAlgebraicClosure₃ k →+* RatFuncAlgebraicClosure₃ k) ua t0 t1 (by simpa [e0] using hρ s0) (by simpa [e1] using hρ s1) ut bt _ _)
  have x0 := congrFun this s0
  have x1 := congrFun this s1
  simp only [if_pos, if_neg n.symm] at x0 x1
  have u3 : IsUnit ((3 : ℕ) : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime _ _).2 (((Nat.coprime_primes Nat.prime_three hp.out).2 p3.symm).pow_right 1)
  have x2 : x s0 = 0 := u3.mul_right_eq_zero.1 (by push_cast; linear_combination -x1 - 2 * x0)
  refine MonoidHom.ext (rs.forall.2 fun u => i.injective (Subtype.ext (units_eq_of_map_eq (ι := ι) ?_)))
  have := hx u
  rw [pr, x0, x2, ZMod.val_zero, pow_zero, pow_zero, one_mul] at this
  exact this.trans (map_one χ).symm
end

theorem y4_of : L1 → BU → O2 → OpenSubgroupGeneration → TrivialOnFrattiniQuotient → M1 → GaloisGroupStatement → LinearFactorRootsInTower → KummerCocyclesExist → Y2 → UnobstructedLifting → Y4 := by
  intro l1 bu o2 fg wt m1 gq kb ka y2 oq p hp k _ _ _ S e ι q p2 hc ov E _ _ _ j m p3 hS jm a V s t hV st tr fu
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨s0, s1, e0, e1, -, o, pr⟩ := exists_two_elements_prod_eq hS
  obtain ⟨pf, h2⟩ := m1 p k (pb S) 0 1 p2 ⟨e.toRingHom⟩ (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero zero_ne_one
    (isRoot_prod _ _ _ |>.2 ⟨s0, s0.2, root_X_sub_C.2 e0⟩) (isRoot_prod _ _ _ |>.2 ⟨s1, s1.2, root_X_sub_C.2 e1⟩)
  have : T2Space (GeometricProPGroup p (pb S)) := pf.toT2Space
  have : CompactSpace (GeometricProPGroup p (pb S)) := pf.toCompactSpace
  obtain ⟨-, -, oG, -⟩ := family_lifting_holds p k _ _ _ _ p2 h2 e
  replace gq : IsCenterFreeProPSubgroup p q.ker := ov.2.2.2.2.1 ▸ gq p k _ _ _ _ p2 ⟨e.toRingHom⟩ h2
  obtain ⟨pj, κ, ba, hκ⟩ := ka p k S e ι q p2 hc ov
  have cr' := fun a n => And.intro (hκ a n).1 (hκ a n).2.1
  obtain ⟨-, nZ, -⟩ := y2 p k S e ι q p2 hc ov E j m p3 hS jm
  obtain ⟨σ, se, hσ⟩ := exists_isPlaceSection_inf_fixingSubgroup ov jm t.1 st
  have x0 : cr a ∉ e.toRingHom '' S := by
    rw [hS, Set.image_pair, map_zero, map_one]
    exact fun h => h.elim (crossRatio_ne_zero_and_ne_one t.1).1 (crossRatio_ne_zero_and_ne_one t.1).2
  choose α h1 h2 using fun b => (hκ b 1).2.2 _ V _ σ x0 hV se
  obtain ⟨w, hw, cy⟩ := exists_three_cycle_mem_proPResidual l1 bu p3 oG t tr
  have fx := invariant_hom_zmod_eq_one kb p2 p3 hS ov jm t.1 st ⟨w, (map_subtype_le _ hw).1⟩ (map_subtype_le _ hw).2 cy
  replace fu := dvd_of_crossRatio_pow_mul_eq_pow_mul p2 p3 t (map_subtype_le _ hw).1 cy fu
  have wi := inf_wildInertia_le_fixingSubgroup l1 p2 p3 t
  have oH : IsOpen ((_ : Subgroup (G0 p)) : Set (G0 p)) := isOpen_inf_fixingSubgroup_range (a := a) oG
  have qc := ov.1
  have qr := ov.2.2.2.2.2
  have sc := st.1
  have sq := fun g => (se.2 g).1
  obtain ⟨-, -, mc, mi, -⟩ := jm
  clear st se hκ tr t
  generalize EmbeddedFieldGaloisGroup e.toRingHom = G at *
  generalize fixingSubgroup (G0 p) (Set.range a) = A at *
  have hM := (l1 p).2.2.2.2 (RootsOfUnityFixer p p) (.inr ⟨p, rfl⟩)
  have hH : IsClosed ((RootsOfUnityFixer p p).comap q : Set (GeometricProPGroup p (pb S))) := hM.2.preimage qc
  have hQ : IsClosed (q.ker : Set (GeometricProPGroup p (pb S))) := isClosed_eq qc continuous_const
  have cG : IsClosed (G : Set (G0 p)) := isClosed_of_isOpen _ oG
  have : CompactSpace G := isCompact_iff_compactSpace.mp cG.isCompact
  obtain ⟨-, cZ, -, -, -, -, mZ⟩ := bu p _ _ hH
  replace mZ := (mZ _ q qc).1
  rw [Subgroup.map_comap_eq, qr] at mZ
  obtain ⟨F, _, _, _, φ, φc, φk⟩ := exists_profinite_quotient_ker_eq₂ _ nZ (cZ.isCompact.image mc).isClosed
  have ψk : (φ.comp m).ker = ProPResidual₃ p ((RootsOfUnityFixer p p).comap q) := by rw [← MonoidHom.comap_ker, φk, comap_map_eq_self_of_injective mi]
  have ψc : Continuous (φ.comp m) := φc.comp mc
  obtain ⟨pj', -⟩ := projective_map_and_exists_basis_transport hQ _ ψc (fun u m e => (Subgroup.mem_bot).1 (gq.2.le ⟨m, wt p _ _ _ inferInstance hQ gq.1 (commutator_mem_characterKernelMod ba cr') (ψk.le e)⟩)) pj ba
  obtain ⟨-, cW, -, iW, mW, -⟩ := bu p _ (G ⊓ RootsOfUnityFixer p p) (cG.inter hM.2)
  have lW : ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p) ≤ G ⊓ RootsOfUnityFixer p p := map_subtype_le _
  have eW : ProPResidual₃ p ((G ⊓ A ⊔ ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p)) ⊓ RootsOfUnityFixer p p) = ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p) := le_antisymm (mW _ (inf_le_inf_right _ (sup_le inf_le_left (lW.trans inf_le_left)))).1
    (iW.ge.trans ((bu p _ _ ((isClosed_of_isOpen _ (isOpen_mono le_sup_left oH)).inter hM.2)).2.2.2.2.1 _ (le_inf le_sup_right (lW.trans inf_le_right))).1)
  obtain ⟨-, -, -, -, o5⟩ := o2 p _ oH _ le_sup_left (by rw [eW])
  rw [eW] at o5
  set N := (ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p)).subgroupOf G ⊓ (WildInertia₂ p).subgroupOf G with hN
  have cN : IsClosed (N : Set G) := (cW.inter ((l1 p).2.2.2.2 (WildInertia₂ p) (.inl (by simp))).2).preimage continuous_subtype_val
  have dec : ∀ n : ↥(G ⊓ A), n.1 ∈ ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p) → ∃ u ∈ q.ker, ∃ z ∈ ProPResidual₃ p ((RootsOfUnityFixer p p).comap q), σ n = u * z ∧ φ (s ⟨n, n.2.1⟩) = φ.comp m u := fun n h => by
    obtain ⟨z, hz, e⟩ := mZ.ge h
    exact ⟨σ n * z⁻¹, by simp [MonoidHom.mem_ker, sq, e], z, hz, by simp, by rw [map_mul, map_inv, MonoidHom.mem_ker.1 (ψk.ge hz), inv_one, mul_one, ← hσ]; rfl⟩
  have hΓ : N.map (φ.comp s) = q.ker.map (φ.comp m) := by
    refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 (inf_eq_left.1 ?_))
    · rintro _ ⟨n, h, rfl⟩
      obtain ⟨u, hu, -, -, -, e⟩ := dec ⟨n, n.2, wi ⟨n.2, h.2⟩⟩ h.1
      exact ⟨u, hu, e.symm⟩
    refine (bu p _ _ hQ).2.2.2.2.2.1 gq.1.1 _ inf_le_left (hQ.inter (((cN.isCompact.image (φc.comp sc)).isClosed).preimage ψc)) (sup_characterKernelMod_eq_of_characters_trivial hQ gq.1.2 inf_le_left fun f cf ef kf => ?_)
    obtain ⟨i, hi, -⟩ := (ba 1).2 f cf (by simpa using ef)
    have h3 : ∀ g : ↥(G ⊓ A), ∏ a, κ a 1 (σ g) ^ (i a).val = g • (∏ a, α a ^ (i a).val) / ∏ a, α a ^ (i a).val := fun g => by
      simp only [h2, Finset.smul_prod', smul_pow', div_pow, Finset.prod_div_distrib]
    obtain ⟨y, r, hy, hr, e2⟩ := o5 (∏ a, α a ^ (i a).val : (Qb p)ˣ) (fun g m => by
      have := congrArg (· ^ p) (h3 ⟨g, m⟩)
      simp only [← Finset.prod_pow, pow_right_comm _ _ p, fun a y => (by simpa using (cr' a 1).2 y : κ a 1 y ^ p = 1), one_pow, Finset.prod_const_one] at this
      rw [div_pow, eq_comm, div_eq_one, ← smul_pow'] at this
      exact congrArg Units.val this) (by
      rintro _ ⟨n, h, rfl⟩
      obtain ⟨u, hu, z, hz, e, e'⟩ := dec n h.2
      have := h3 n
      simp only [e, fun a => isCrossedMap_mul_of_mem_ker (cr' a 1).1 hu, fun a => crossedMap_eq_one_of_mem_proPResidual (cr' a 1).1 (by simpa using (cr' a 1).2) hH hz, mul_one] at this
      rw [← hi ⟨u, hu⟩, kf _ ⟨hu, ⟨n, n.2.1⟩, h.symm, e'⟩, eq_comm, div_eq_one] at this
      exact congrArg Units.val this)
    have := fu (i s0).val (i s1).val y r hy (hr w (mem_sup_right hw)) (by
      have a0 := h1 s0
      have a1 := h1 s1
      rw [e0, map_zero, sub_zero, pow_one] at a0
      rw [e1, map_one, pow_one] at a1
      rw [← e2, pr, ← a1, ← a0]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, pow_right_comm _ p])
    intro u
    rw [hi]
    refine Finset.prod_eq_one fun b _ => ?_
    obtain ⟨c, e⟩ : p ∣ (i b).val := by rcases o b with rfl | rfl; exacts [this.1, this.2]
    rw [e, pow_mul, (by simpa using (cr' b 1).2 u : κ b 1 u ^ p = 1), one_pow]
  have : CompactSpace q.ker := isCompact_iff_compactSpace.mp hQ.isCompact
  have rc : Continuous ((φ.comp m).subgroupMap q.ker) := (ψc.comp continuous_subtype_val).subtype_mk _
  have rs := (φ.comp m).subgroupMap_surjective q.ker
  have gf : IsFinitelyGeneratedProP p (q.ker.map (φ.comp m)) := ⟨by rw [← ((bu p _ _ hQ).2.2.2.2.2.2 F _ ψc).1, gq.1.1, Subgroup.map_bot],
    (rc.isClosedMap.isQuotientMap rc rs).isOpen_preimage.1 (isOpen_mono (H₁ := (CharacterKernelMod p q.ker).subgroupOf q.ker) (H₂ := ((CharacterKernelMod p (q.ker.map (φ.comp m))).subgroupOf _).comap ((φ.comp m).subgroupMap q.ker))
      (fun u h => map_mem_characterKernelMod₂ _ ψc (fun y m => mem_map_of_mem _ m) u.1 h) gq.1.2)⟩
  obtain ⟨O, oO, eO⟩ := isOpen_induced_iff.1 (fg p F _ (hQ.isCompact.image ψc).isClosed gf _ (f3_le _ _) gf.2 (p ^ 2) (pow_ne_zero _ hp.out.ne_zero))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oO.preimage φc)
    (show φ 1 ∈ O from (map_one φ).symm ▸ (Set.ext_iff.1 eO 1).2 (one_mem _))
  refine ⟨U, fun s' sc' hu => ?_⟩
  obtain ⟨β, hβ⟩ := oq p G oG F _ _ (φ.comp s) (φ.comp s') rfl (φc.comp sc) (φc.comp sc') hΓ gf pj' (fun f l h => by
    have := fx (f.comp ((φ.comp m).subgroupMap q.ker)) (l.comp_continuous rc) fun u v c => h ⟨w, (lW hw).1⟩ hw _ _ (by
      change φ (m v) = φ _ * φ (m u) * (φ _)⁻¹
      rw [c, map_mul, map_mul, map_inv])
    exact MonoidHom.ext (rs.forall.2 fun u => DFunLike.congr_fun this u)) fun g => by
    rw [show φ.comp s' g * (φ.comp s g)⁻¹ = φ (s' g * (s g)⁻¹) by simp]
    exact (Set.ext_iff.1 eO ⟨_, (Subgroup.map_map _ _ _).le (mem_map_of_mem φ (hu g).1)⟩).1 (hU (hu g).2)
  refine ⟨β, fun g => φk.le ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact hβ g
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
