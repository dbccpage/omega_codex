import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.KummerCharacters.CuspInertia

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Multiplicative ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
theorem isGalois_of_isAlgClosed_of_isAlgebraic (A F : Type) [Field A] [CharZero A] [Field F] [IsAlgClosed F] [Algebra A F] (h : Algebra.IsAlgebraic A F) : IsGalois A F :=
  have : IsAlgClosure A F := ⟨inferInstance, h⟩
  inferInstance
theorem exists_continuous_endomorphism_of_ker_le {G P : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group P] [TopologicalSpace P] [Pf P] {h j : G →* P} (a : Continuous h) (b : Function.Surjective h)
    (c : Continuous j) (d : ∀ N : OpenNormalSubgroup P, h.ker ≤ N.toSubgroup.comap j) : ∃ φ : P →* P, Continuous φ ∧ ∀ s, φ (h s) = j s := by
  have ker : h.ker ≤ j.ker := fun s u => by
    by_contra n
    obtain ⟨N, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := j s)) (Ne.symm n)
    exact l (d N u) rfl
  have f : ∀ s, h.liftOfSurjective b ⟨_, ker⟩ (h s) = j s := fun s => h.liftOfRightInverse_comp_apply _ _ _ s
  exact ⟨_, (a.isClosedMap.isQuotientMap a b).continuous_iff.2 (c.congr fun s => (f s).symm), f⟩
section
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [IsAlgClosed F] [Algebra k F] {x : F} {γ : RingAut F} {g : RingAut k}
  {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {M : IntermediateField k F} {h : Ge M →* P} {v : Cusp₂ S → k} {ζ : ℕ → k}
  (ku : HasKummerCharacters h ζ ⊤ x v) (z : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (o : Og γ g) (hx : ∀ c, x ≠ algebraMap k F c)
include ku z o hx
theorem kummer_character_conj_cyclotomicCharacter {d e d' e' : Cusp₂ S} (n : ¬ SameCuspClass ⊤ d e) (n' : ¬ SameCuspClass ⊤ d' e') (R : xeR x γ (v e) (v d) (v e') (v d')) {s s' : Ge M} (q : ∀ z, s'.1 (γ z) = γ (s.1 z)) :
    ps ⊤ d' e' (h s') = (cyclotomicCharacter k p g).1 * ps ⊤ d e (h s) := by
  obtain ⟨C, c, R⟩ := R
  refine PadicInt.ext_of_toZModPow.1 fun i => ?_
  have l := pow_pos (Fact.out : p.Prime).pos i
  obtain ⟨y, a⟩ := IsAlgClosed.exists_pow_nat_eq ((x - algebraMap k F (v d)) / (x - algebraMap k F (v e))) l
  obtain ⟨D, rfl⟩ := IsAlgClosed.exists_pow_nat_eq C l
  have c' : algebraMap k F D ≠ 0 := fun e => c (by rw [(map_eq_zero _).1 e, zero_pow l.ne'])
  have y0 : γ (s.1 y) ≠ 0 := fun e => by
    rw [map_eq_zero, map_eq_zero] at e
    exact div_ne_zero (sub_ne_zero.2 (hx _)) (sub_ne_zero.2 (hx _)) (by rw [← a, e, zero_pow l.ne'])
  have A := congrArg γ (ku d e i y n a s trivial)
  have B := ku d' e' i (γ y / algebraMap k F D) n' (by rw [div_pow, ← map_pow, a, R, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ c')]) s' trivial
  rw [map_div₀, q, (hs_mem _).1 s'.2 _ (isAlgebraic_algebraMap D), Algebra.smul_def, ← mul_div_assoc, div_left_inj' c', ← A, Algebra.smul_def, map_mul,
    mul_left_inj' y0, o, (algebraMap k F).injective.eq_iff, map_pow, cyclotomicCharacter.spec p g _ (z i).pow_eq_one, ← pow_mul,
    ((z i).isOfFinOrder l.ne').pow_eq_pow_iff_modEq, ← (z i).eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val] at B
  rw [map_mul]
  exact B
theorem exists_hom_cusp_eq_cyclotomicCharacter_mul [Pf P] {C} (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (ch : IsLayerCoordinate h ⊤ x v) (G : IsGenusZeroSubgroup S ⊤) (H : LayerProperties S ⊤) (sep : ∀ a b, v a = v b ↔ SameCuspClass ⊤ a b)
    (a0 : ∀ (U : Subgroup (Ge M)) e, IsOpen (U : Set (Ge M)) → U.Normal → U.index = p ^ e →
      (∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) → h.ker ≤ U)
    (m : ∀ z, γ z ∈ M ↔ z ∈ M) {β β' : k} (t : ∀ d, ∃ d', xeR x γ β (v d) β' (v d')) (t' : ∀ d', ∃ d, xeR x γ β (v d) β' (v d')) :
    ∃ φ : P →* P, Continuous φ ∧ (∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = φ (h s)) ∧
      ∀ a d', xeR x γ β (v a) β' (v d') → ∃ a', SameCuspClass ⊤ a' d' ∧ ∀ t, φ (a.1 t) = a'.1 ((cyclotomicCharacter k p g).1 * t) := by
  have : CharZero M := algebraRat.charZero M
  have := mc.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_isAlgebraic M F this
  obtain ⟨c, cc, hc⟩ := exists_continuous_conj_geometric γ m
  have cs : Function.Surjective c := fun s => by
    obtain ⟨c', -, b⟩ := exists_continuous_conj_geometric γ.symm fun z => by rw [← m, γ.apply_symm_apply]
    exact ⟨c' s, Subtype.ext (AlgEquiv.ext fun z => by rw [← γ.apply_symm_apply z, hc, b, γ.apply_symm_apply, γ.apply_symm_apply])⟩
  have : CompactSpace (Ge M) := isCompact_iff_compactSpace.1 (by rw [Set.eq_univ_of_forall (s := (Ge M : Set (F ≃ₐ[M] F))) algEquiv_mem_geometric]; exact isCompact_univ)
  obtain ⟨φ, cφ, f⟩ := exists_continuous_endomorphism_of_ker_le (j := h.comp c) mc.2.1 mc.2.2.1 (mc.2.1.comp cc) fun N => by
    obtain ⟨e, i⟩ := S.pro N.toOpenSubgroup
    refine a0 _ e (N.isOpen.preimage (mc.2.1.comp cc)) inferInstance
      ((Subgroup.index_comap_of_surjective _ (f := h.comp c) (mc.2.2.1.comp cs :)).trans i) fun V pv iv s j => show h (c s) ∈ N.toSubgroup from ?_
    obtain ⟨W, pw, w⟩ := exists_place_transport_ringAut o pv
    obtain f | ⟨d', f⟩ := mem_inertia_groups_iff.1 (mc.2.2.2.2.2.ge ⟨W, pw, rfl⟩)
    · rw [show h (c s) = 1 from f.le ⟨_, (inertial_conj_iff γ w (hc s)).2 j, rfl⟩]; exact one_mem _
    obtain ⟨e', ne, -⟩ := G.third d' d'
    obtain ⟨d, R⟩ := t' d'
    obtain ⟨e, Q⟩ := t' e'
    obtain ⟨a, -, y⟩ := exists_cusp_inertiaImage_eq_range mc ch hx pv (((R.div hx Q).symm o).pl (V := W) (fun z => by rw [← w]; exact iff_of_eq (congrArg _ (γ.apply_symm_apply z)))
      (pl_iff_ne_top_and_algebraMap_mem.1 pw).2 (pl_iff_ne_top_and_algebraMap_mem.1 pv).2 (fun q => ne ((sep _ _).1 q).symm) (ch.2.2 W d' pw f) (hx _)).1
    obtain ⟨b, nb, -⟩ := G.third a a
    have := kummerCharacter_isCuspCharacter H .rfl (mt .symm nb) 1
    rw [show a.1 1 = 1 from (iv.symm.trans y).ge ⟨1, rfl⟩, (H.ps a b).one] at this
    exact absurd this zero_ne_one
  replace f : ∀ s, φ (h s) = h (c s) := f
  have f' : ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = φ (h s) := fun s s' q => by
    rw [f]
    exact congrArg h (Subtype.ext (AlgEquiv.ext fun z => by rw [← γ.apply_symm_apply z, hc, q]))
  refine ⟨φ, cφ, f', fun a d' R => ?_⟩
  obtain ⟨V, pv, iv⟩ := mc.2.2.2.2.2.le (mem_inertia_groups_iff.2 (.inr ⟨a, rfl⟩))
  obtain ⟨W, pw, w⟩ := exists_place_transport_ringAut o pv
  obtain ⟨e, ne, -⟩ := G.third a a
  obtain ⟨e', Q⟩ := t e
  obtain ⟨i, j⟩ := (R.div hx Q).pl w (pl_iff_ne_top_and_algebraMap_mem.1 pv).2 (pl_iff_ne_top_and_algebraMap_mem.1 pw).2 (fun q => ne ((sep _ _).1 q).symm) (ch.2.2 V a pv iv.symm) (hx _)
  obtain ⟨a', l, y⟩ := exists_cusp_inertiaImage_eq_range mc ch hx pw i
  refine ⟨a', l, fun τ => ?_⟩
  obtain ⟨τ', q⟩ := ((iv_eq_image_of_conj m w f').symm.trans y).le ⟨_, iv.le ⟨τ, rfl⟩, rfl⟩
  obtain ⟨s, u⟩ := mc.2.2.1 (a.1 τ)
  have := kummer_character_conj_cyclotomicCharacter ku z o hx (mt .symm ne) (mt (sep _ _).2 j) (R.div hx Q) (hc s)
  rw [← f, u, ← q, kummerCharacter_isCuspCharacter H l (mt (sep _ _).2 j), kummerCharacter_isCuspCharacter H .rfl (mt .symm ne)] at this
  rw [← q, this]
end
theorem exists_related_cusp_of_crossRatio_eq {k F : Type} [Field k] [Field F] [Algebra k F] {x : F} {γ : RingAut F} {g : RingAut k} {I : Type} {v : I → k} {a b c a' b' c' : I}
    (hx : ∀ c, x ≠ algebraMap k F c) (o : Og γ g) (h : v a ≠ v b) (i : v c ≠ v a) (j : v c ≠ v b) (h' : v a' ≠ v b') (i' : v c' ≠ v a') (j' : v c' ≠ v b')
    (t : γ (xr (algebraMap k F (v a)) (algebraMap k F (v b)) (algebraMap k F (v c)) x) = xr (algebraMap k F (v a')) (algebraMap k F (v b')) (algebraMap k F (v c')) x)
    (s : ∀ d, ∃ d', xr (v a') (v b') (v c') (v d') = g (xr (v a) (v b) (v c) (v d))) (d) : ∃ d', xeR x γ (v b) (v d) (v b') (v d') := by
  by_cases l : v d = v b
  · exact ⟨b', l ▸ xeR.rfl hx⟩
  obtain ⟨d', e⟩ := s d
  by_cases l' : v d' = v b'
  · exact ⟨a', .of hx o h i j l h' i' j' h' t (by rw [← e, l']; simp [xr])⟩
  · exact ⟨d', .of hx o h i j l h' i' j' l' t e.symm⟩
theorem coordinateAutomorphismExtension_of_layersGenusZero (ly : LayersGenusZero) (a0 : A0) : CoordinateAutomorphismExtension := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc u w ζ γ g fm o a b c a' b' c' T T' e im
  obtain ⟨G, H, -⟩ := ly p n P S ⊤ .top
  obtain ⟨ch, ku, -⟩ := fm.2 ⊤ .top
  have sep := fun a b => fm.1.sep ⊤ a b .top
  have ne := fun {a b} => mt (sep a b).1
  have hx : ∀ c, w ⊤ ≠ algebraMap (PadicAlgCl p) F c := fun c q => by
    have : ∀ d, c = u ⊤ d := fun d => by
      obtain ⟨V, pv, iv⟩ := mc.2.2.2.2.2.le (mem_inertia_groups_iff.2 (.inr ⟨d, rfl⟩))
      by_contra l
      have := ch.2.2 V d pv iv.symm
      rw [q, ← map_sub, valuation_algebraMap_eq_one_of_mem (pl_iff_ne_top_and_algebraMap_mem.1 pv).2 (sub_ne_zero.2 l)] at this
      exact this.false
    exact ne T.1 ((this a).symm.trans (this b))
  have : CharZero M := algebraRat.charZero M
  have := mc.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_isAlgebraic M F this
  have eM : M = (PadicAlgCl p)⟮w ⊤⟯ := le_antisymm ch.1 (adjoin_simple_le_iff.2 (by
    obtain ⟨y, q⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := M) (w ⊤)).2 fun s => (ch.2.1 ⟨s, algEquiv_mem_geometric s⟩).1 trivial)
    exact q ▸ y.2))
  have o' := og_inv₂ o
  have t := exists_related_cusp_of_crossRatio_eq hx o (ne T.1) (ne T.2.1) (ne T.2.2) (ne T'.1) (ne T'.2.1) (ne T'.2.2) e fun d => im.le ⟨_, ⟨d, rfl⟩, rfl⟩
  have t' := exists_related_cusp_of_crossRatio_eq hx o' (ne T'.1) (ne T'.2.1) (ne T'.2.2) (ne T.1) (ne T.2.1) (ne T.2.2) (γ.symm_apply_eq.2 e.symm) fun d => by
    obtain ⟨_, ⟨d', rfl⟩, q⟩ := im.ge ⟨d, rfl⟩
    exact ⟨d', g.eq_symm_apply.2 q⟩
  have Ra := xeR.of hx o (ne T.1) (ne T.2.1) (ne T.2.2) (ne T.1) (ne T'.1) (ne T'.2.1) (ne T'.2.2) (ne T'.1) e (by simp [xr])
  have Rc := xeR.of hx o (ne T.1) (ne T.2.1) (ne T.2.2) (ne T.2.2) (ne T'.1) (ne T'.2.1) (ne T'.2.2) (ne T'.2.2) e (by
    rw [xr, xr, mul_comm, div_self (mul_ne_zero (sub_ne_zero.2 (ne T.2.2)) (sub_ne_zero.2 (ne T.2.1))), mul_comm,
      div_self (mul_ne_zero (sub_ne_zero.2 (ne T'.2.2)) (sub_ne_zero.2 (ne T'.2.1))), map_one])
  have m : ∀ z, γ z ∈ M ↔ z ∈ M := fun z => ⟨fun q => eM.ge (γ.symm_apply_apply z ▸ (Ra.symm o).mem hx o' (ne T'.1) _ (eM.le q)), fun q => eM.ge (Ra.mem hx o (ne T.1) z (eM.le q))⟩
  have m' : ∀ z, γ⁻¹ z ∈ M ↔ z ∈ M := fun z => by rw [← m]; exact iff_of_eq (congrArg _ (γ.apply_symm_apply z))
  have A := fun U e i (j : Subgroup.Normal U) (l : U.index = p ^ e) => a0 p n P S F M C h p2 mc ⊤ U e isOpen_univ i inferInstance (by rwa [Subgroup.comap_top, Subgroup.relIndex_top_right])
  obtain ⟨φ, cφ, f, q⟩ := exists_hom_cusp_eq_cyclotomicCharacter_mul ku fm.1.prim o hx mc ch G H sep A m t fun d => (t' d).imp fun _ R => R.symm o'
  obtain ⟨ψ, cψ, f', q'⟩ := exists_hom_cusp_eq_cyclotomicCharacter_mul ku fm.1.prim o' hx mc ch G H sep A m' t' fun d => (t d).imp fun _ R => R.symm o
  have l : ∀ y, ψ (φ y) = y := mc.2.2.1.forall.2 fun s => by
    obtain ⟨c, -, i⟩ := exists_continuous_conj_geometric γ m
    rw [← f s _ (i s), ← f' _ s fun z => γ.eq_symm_apply.2 (by rw [← i]; exact congrArg _ (γ.apply_symm_apply z))]
  have l' : ∀ y, φ (ψ y) = y := mc.2.2.1.forall.2 fun s => by
    obtain ⟨c, -, i⟩ := exists_continuous_conj_geometric γ⁻¹ m'
    rw [← f' s _ (i s), ← f _ s fun z => γ.symm_apply_eq.1 ((i s _).symm.trans (congrArg _ (γ.symm_apply_apply z)))]
  rw [map_inv] at q'
  generalize cyclotomicCharacter _ p g = χ at q q'
  choose σ hσ using fun d => (t d).elim fun d' R => (q d d' R).imp fun _ => And.right
  choose τ hτ using fun d => (t' d).elim fun d' R => (q' d d' R).imp fun _ => And.right
  have r : ∀ {d d'}, xeR (w ⊤) γ (u ⊤ b) (u ⊤ d) (u ⊤ b') (u ⊤ d') → SameCuspClass ⊤ (σ d) d' := fun {d d'} R => by
    obtain ⟨y, i, j⟩ := q d d' R
    rwa [show σ d = y from Subtype.ext (funext fun s => by rw [← χ.mul_inv_cancel_left s, ← hσ, j])]
  exact ⟨⟨(⟨⟨φ, ψ, l, l'⟩, φ.map_mul⟩, χ, ⟨σ, τ, fun d => Subtype.ext (funext fun s => by rw [← χ.inv_mul_cancel_left s, ← hτ, ← hσ, l, χ.inv_mul_cancel_left]),
    fun d => Subtype.ext (funext fun s => by rw [← χ.mul_inv_cancel_left s, ← hσ, ← hτ, l', χ.mul_inv_cancel_left])⟩), cφ, cψ, hσ⟩, ⟨m, f⟩, rfl, r Ra, r (.rfl hx), r Rc⟩
end ProPGrothendieck.AbsoluteGenusZero
