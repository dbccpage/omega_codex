import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.NormalisedCoordinate.DivisorCharacter

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} {h : Ge M →* P}
  {u : Subgroup P → Cusp₂ S → k} {w : Subgroup P → F} {ζ : ℕ → k} {O : Subgroup P} {a b c : Cusp₂ S}
theorem le_adjoin_normalisedCoordinate_and_mem_iff_fixed (f : IsLayerCoordinateSystem h u w ζ) (t : Algebra.trdeg k M = 1) (l : IsLayer₂ S O) (s : ThreeDistinctCuspClasses O a b c) : M ≤ k⟮wn u w O a b c⟯ ∧ ∀ σ, h σ ∈ O ↔ σ.1 (wn u w O a b c) = wn u w O a b c := by
  have ch := (f.2 O l).1
  have q := fun x y => (f.1.sep O x y l).1
  have e : k⟮wn u w O a b c⟯ = k⟮w O⟯ := adjoin_crossRatio_eq_adjoin (mt (q _ _) s.1) (mt (q _ _) s.2.1) (mt (q _ _) s.2.2) (transcendental_of_trdeg_one_le_adjoin t ch.1)
  refine ⟨e ▸ ch.1, fun σ => (ch.2.1 σ).trans ?_⟩
  have z : ∀ x y : F, y ∈ k⟮x⟯ → σ.1 x = x → σ.1 y = y := fun x y m i =>
    (exists_finite_constants_fixing_mem_adjoin m).choose_spec.2 (σ.1 : F →+* F) (fun c _ => σ.1.commutes (algebraMap k M c)) i
  exact ⟨z _ _ (e ▸ mem_adjoin_simple_self _ _), z _ _ (e ▸ mem_adjoin_simple_self _ _)⟩
end
theorem normalisedCoordinate_of_rigidity (ly : LayersGenusZero) (hm : ScalarTrivialFirstOrder) (wd : SimpleZeroOrbit) (ex : SubfieldMapExtension) (xa : FieldMapsMoveCrossRatios) (xd : FixedCoordinateCriterion) (rg : CoordinateSystemRigidity) : NormalisedCoordinateStatement := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka A F _ _ _ M C h w mc fm ln mt L B fL fB bM lo O a b c d t₀ l s t nt dt
  have H : AllLayersGenusZero X.S := ly p n P X.S
  have tr := mc.1.2.1
  choose! R fR hR using fun z (m : z ∈ B) => exists_finite_constants_fixing_mem_adjoin ((le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm tr l s).1 (bM m))
  obtain ⟨L', fL', le, mR⟩ : ∃ L' : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L' ∧ L ≤ L' ∧ insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z)) ⊆ L' := by
    have : Finite ↥(insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z))) := ((fB.biUnion fR).insert _).insert _
    have := finiteDimensional_adjoin (K := ℚ_[p]) (S := insert (cr u O a b c d) (insert (ζ 1) (⋃ z ∈ B, R z))) fun x _ => Algebra.IsIntegral.isIntegral x
    exact ⟨L ⊔ adjoin _ _, finiteDimensional_sup _ _, le_sup_left, (subset_adjoin _ _).trans (show adjoin _ _ ≤ _ from le_sup_right)⟩
  obtain ⟨k, D, e, Z, d0, d1, dt, de, W⟩ := wd p L' _ t₀ p2 (mR (.inl rfl)) ⟨ζ 1, mR (.inr (.inl rfl)), by simpa using A.prim 1⟩ nt dt
  refine ⟨k, fun x g pa c1 k1 k2 gf m => ?_⟩
  have l' := l.step k s.1
  have s' : ThreeDistinctCuspClasses (sb O a b k) a b c := s.mono (coveringSubgroup_le k)
  have t' : ThreeDistinctCuspClasses (sb O a b k) a b d := t.mono (coveringSubgroup_le k)
  have up : ∀ γ : RingAut F, γ (wn u w (sb O a b k) a b c) = wn u w (sb O a b k) a b c → γ (wn u w O a b c) = wn u w O a b c := fun γ i => by
    rw [← (fm.2 O l).2.2 a b c k s, map_pow, i]
  have c0 : cr u (sb O a b k) a b c a = 0 := by simp [cr, xr]
  have cv : ∀ v ∈ D, ∃ y, ¬ SameCuspClass (sb O a b k) y b ∧ cr u (sb O a b k) a b c y = v := fun v i => by
    obtain rfl | j | j := (de v i).2
    · exact ⟨a, s'.1, c0⟩
    · exact exists_crossRatio_covering_eq_root H l A s t k j
    · exact exists_crossRatio_covering_eq_root H l A s s k (j.trans (crossRatio_self_eq_one A l s).symm)
  obtain ⟨ψ, hψ⟩ := exists_character_with_divisor H l' A s' D (fun v => e v) cv
  have tw := transcendental_of_trdeg_one_le_adjoin tr (le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm tr l' s').1
  obtain ⟨γ, fw, og⟩ := (ex _ F g).2 _ _ tw tw
  obtain ⟨α, xr, a1, ak⟩ := xd p n P X.S F M C h p2 mc u w ζ γ g fm og _ a b c l' s' fw gf
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := ι.charZero
  replace a1 : α.1.2.1 = 1 := a1.trans ((cyclotomicCharacter_eq_of_ringHom_comm p ι (MulSemiringAction.toRingAut _ Ω (X.π x)) g pa).trans c1)
  have x1 := (ka.1 x).2.trans c1
  have sc := rg p n K Ω P E X p2 κ ι u ζ ka A F M C h w mc fm ln mt _ a b c L' D e Z ψ l' s' fL'
    (fun γ g og i j => lo γ g og (fun y o => i y (le o)) fun z o => hR z o (γ : F →+* F)
      (fun y v => (og y).trans (congrArg _ (i y (mR (.inr (.inr (Set.mem_biUnion o v))))))) (up γ (j _ rfl)))
    ⟨fun v i => (de v i).1, W⟩ cv hψ x γ g α og pa xr a1 x1 ak k2
  obtain ⟨ta, mw⟩ := xa p n P X.S F M C h p2 mc u w ζ γ g fm og α xr
  have mv := fun (β : CuspidalAut X.S) N (o : IsLayer₂ X.S N) y (i : ThreeDistinctCuspClasses N a b y) => have j := fun y z => (((H N o).2.2.2 β).2 y z).1.1
    show ThreeDistinctCuspClasses (CuspidalAut.mp β N) (β.1.2.2 a) (β.1.2.2 b) (β.1.2.2 y) from ⟨fun f => i.1 (j _ _ f), fun f => i.2.1 (j _ _ f), fun f => i.2.2 (j _ _ f)⟩
  have aO : CuspidalAut.mp α O = O := Subgroup.ext fun y => by
    obtain ⟨σ, rfl⟩ := mc.2.2.1 y
    rw [(le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm tr ((H O l).2.2.2 α).1 (mv α O l c s)).2, (le_adjoin_normalisedCoordinate_and_mem_iff_fixed fm tr l s).2, ← mw O a b c l s, up γ fw]
  have kb := kp_inv_mul H l' ak k2
  obtain ⟨y, ym, ye⟩ := kb.2 c
  obtain ⟨z, zm, ze⟩ := kb.2 d
  have ne := fun y (i : ¬ SameCuspClass (sb O a b k) y b) (j : cr u (sb O a b k) a b c y ∈ D) => show (if SameCuspClass (sb O a b k) y b then -∑ v ∈ D, (e v : ℤ_[p]) else
    if cr u (sb O a b k) a b c y ∈ D then (e (cr u (sb O a b k) a b c y) : ℤ_[p]) else 0) ≠ 0 by rw [if_neg i, if_pos j]; exact_mod_cast (de _ j).1
  have pe := hm p n P X.S _ _ _ ψ a b c d l' (by simp [a1, x1]) kb hψ s' t' (ne a s'.1 (c0 ▸ d0)) (by simp only [if_pos SameCuspClass.rfl, neg_ne_zero]; exact_mod_cast W.2.2.1.ne')
    (ne c s'.2.2 (crossRatio_self_eq_one A l' s' ▸ d1)) (ne d t'.2.2 (dt _ (A.root O a b c d k l s t))) sc y ym z zm ye ze
  have q := (H.mv l A ⟨mp_inv_mul_eq_self aO k1.1, fun v => (kb.2 v).mono (coveringSubgroup_le k)⟩ s t (coveringSubgroup_le k ym) (coveringSubgroup_le k zm) ye ze m).2
  rw [(H O l).2.2.1 a b k s.1 y ym, (H O l).2.2.1 a b k s.1 z zm, pe] at q
  have lm := l.step m s.1
  have := ta _ _ _ _ _ ((H _ lm).2.2.2 (α⁻¹ * κ x)).1 (mv _ _ lm c (s.mono (coveringSubgroup_le m))) (mv _ _ lm d (t.mono (coveringSubgroup_le m)))
  rw [Tr, mul_left_cancel₀ (pow_ne_zero _ ((A.prim m).ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))) q, ← CuspidalAut.mp_mul, mul_inv_cancel_left] at this
  simpa [Tr] using this
end ProPGrothendieck.AbsoluteGenusZero
