import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.DeckGroupBlocks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.PersistentFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Action
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
theorem cocycles_eq_valueSpan_and_finrank_eq : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ (h : ℕ) (x : _ → U) (χ : U →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x χ ∧ HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ IsDomain (Br p U) ∧ IsDomain (Br p (U × U)) ∧ IsNoetherianRing (Br p U) ∧
    Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) ∧ (∀ ψ : Pt p U, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = 0 → c = 0) ∧ ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p U)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles Ψ.1) = 2 * h - 1 := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨f, f', -⟩ := kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o
  have := (boundedRingNoetherianFactorial_holds p U f).1
  exact ⟨h, x, χ, u, f, f', (boundedRingNoetherianFactorial_holds p U f).2.1.1, (boundedRingNoetherianFactorial_holds p _ f').2.1.1, this, finite_of_comp_eq_zero_imp x fun s m e => funext fun y => boundedFunctionRing_ext fun Ψ => (congrFun (cocycle_eq_zero_of_comp_eq_zero (ub_of_uv h2 u) _ (mem_zs_uc_iff.1 m Ψ)
    (funext fun i => (congrArg (vl Ψ) (congrFun e i)).trans (map_zero _))) y).trans (map_zero _).symm, fun ψ => cocycle_eq_zero_of_comp_eq_zero (ub_of_uv h2 u), fun Ψ n =>
    ((sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U h x χ U u f (uc p U) ⟨_root_.id, 1, continuous_id, i2_one, fun _ _ => (mul_one _).symm⟩).2.2 Ψ _ rfl).2.1 n⟩

theorem i2_ev : ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ U => ∀ O (le : O ≤ U), IsOpen (O : Set Q) → ∀ R R', HoldsForDeepGroups p G O R → (∀ K ≤ HomologyTrivialStabilizer p G O ⊓ HomologyTrivialStabilizer p G U, (∀ k ∈ rs K U, (∃ k' ∈ rs K O, k ∘ Subgroup.inclusion le = Subgroup.inclusion le ∘ k') ∧
    ∀ ψ : Pt p U, Continuous ψ → (∀ y, ψ (k y) = ψ y) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k ∈ ContinuousTwistedCocycles ψ) → (∀ k' ∈ rs K O, ∃ k ∈ rs K U, k ∘ Subgroup.inclusion le = Subgroup.inclusion le ∘ k') → R (rs K O) → R' (rs K U)) → HoldsForDeepGroups p G U R' := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U l o O le o' R R' ⟨O₁, d, c1, c2⟩ H
  obtain ⟨N, n, cr⟩ := exists_cr_le_of_sf h2 h3 o'
  have kU := (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U l o).2
  have kO := (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (le.trans l) o').2
  refine ⟨O₁ ⊓ N, d, cr_inf₂ c1 cr, fun W w e m c => ?_⟩
  have w' := (w.trans inf_le_right).trans n
  have a1 := (dr_le_self e).trans (kO W w' c).1
  have a2 := (dr_le_self e).trans (kU W (w'.trans le) c).1
  obtain ⟨r, r1, r2⟩ := (kO W w' c).2.2 _ a1
  obtain ⟨s, s1, s2⟩ := (kU W (w'.trans le) c).2.2 _ a2
  have q : ∀ k, s k ∘ Subgroup.inclusion le = Subgroup.inclusion le ∘ r k := fun k => funext fun y => Subtype.ext (((s2 k).2.1 _).trans ((r2 k).2.1 y).symm)
  refine H _ (le_inf a1 a2) ?_ ?_ (c2 W (w.trans inf_le_left) e m c) <;> rw [r1, s1] <;> rintro _ ⟨k, rfl⟩
  · refine ⟨⟨_, ⟨k, rfl⟩, q k⟩, fun ψ t => ⟨(s2 k).2.2 ψ t, fun v z => ?_⟩⟩
    have := comp_mem_cocycles_comp_of_continuous (k := (s k).toMonoidHom) (s2 k).1 z
    rwa [show ψ.comp (s k).toMonoidHom = ψ from MonoidHom.ext ((s2 k).2.2 ψ t)] at this
  · exact ⟨_, ⟨k, rfl⟩, q k⟩

theorem i2_min (bf : BoundedFunctionRingProperties) (yi : StableFamilyInclusion) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) (il : SplittingsLinearSymmetric) (sa : SplittingFromCoveringToBlocks) : I2 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 h10 U le O h I ⟨⟨ss, rI⟩, sI⟩ cI
  have oU := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨n, x, θ, u, fO, fO', _, _, _, _, ix, zc⟩ := cocycles_eq_valueSpan_and_finrank_eq p Q g a b G₀ h1 h2 h3 h4 h5 O h.1
  obtain ⟨n', x', θ', u', fU, fU', _, _, _, _, -, zc'⟩ := cocycles_eq_valueSpan_and_finrank_eq p Q g a b G₀ h1 h2 h3 h4 h5 U oU
  obtain ⟨m, pe⟩ := exists_persistent_sat_cocycles p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  obtain ⟨td', Φ₀, gp⟩ := exists_finiteOrder_and_exists_genericPoint bf fU'
  replace ft := ft p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU O h _ m Set.univ Φ₀ pe (splittingLinear_a2 (h10 U le oU) _) (.inr rfl) gp
  have ev := i2_ev p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU O h.2.1 h.1
  replace cx := cx p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.2.1.trans le) h.1 n x θ
  replace sa := sa p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU O h
  replace yi := yi p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU
  have rz := (il p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10 O (h.2.1.trans le) h.1).1
  replace il := (il p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10 U le oU).2.2
  have t1 := i2_n1 u' h.1 h.2.1
  have t0 : HoldsOffThinSet fun ψ : Pt p O => ψ ≠ 1 := i2_n1 u h.1 le_rfl
  have t2 : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1 := i2_n1 u' oU le_rfl
  have fin : Finite (charactersTrivialOnSubgroup p h.2.1) := Nat.finite_of_card_ne_zero ((card_characters_eq_relIndex_and_separate h).1.trans_ne (relIndex_ne_zero_of_isOpen₃ h.1))
  have gr := fun ψ W => i2_gr (p := p) h (ψ := ψ) (W := W)
  have cj := fun k => exists_conj_hom_comp_inclusion_eq (p := p) h.2.1 (k := k)
  have lc : ∀ ζ : charactersTrivialOnSubgroup p h.2.1, ζ.1 ∈ FiniteOrderCharacters₂ p U := fun ζ => mem_finiteOrderCharacters_of_isOpen_le_ker (U := O.subgroupOf U) (h.1.preimage continuous_subtype_val) fun y o => MonoidHom.mem_ker.2 (by exact DFunLike.congr_fun ζ.2 ⟨y.1, o⟩)
  generalize κ.range = G at *
  have := fO.1
  have := fU.1
  have hj : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  replace sa := fun K l ψ χ A C D => sa _ K l ψ χ A C D rfl
  unfold charactersTrivialOnSubgroup at fin lc
  unfold up at gr ⊢
  generalize Subgroup.inclusion h.2.1 = j at *
  have wr : isRegularPointMap fun ψ : Pt p U => ψ.comp j := i2_w1 fU j hj fun _ _ => rfl
  have pI : isSpannedBySections I := ss ▸ i2_ps I
  have bI : ∀ ω, TwistedCoboundaries ω ≤ I ω := fun ω => ss ▸ le_sup_left
  have zI : ∀ ω : Pt p O, Continuous ω → I ω ≤ ContinuousTwistedCocycles ω := ss ▸ i2_sz I
  have e2 := i2_e2 x pI fun ω c => ⟨zI ω c, ix ω⟩
  have e2' := i2_e2 (Z := fun ψ => ContinuousTwistedCocycles (ψ.comp j)) x (isSpannedBySections_comp_isRegularPointMap wr pI) fun ω c => ⟨zI _ (wr.1 ω c), ix _⟩
  have aI : ∀ ω : Pt p O, Continuous ω → I ω ≤ commonKernelOfForms₂ (killingRegularForms I) ω := fun ω c v o => i2_a.2 fun f t => t.2 ω c v o
  have aI' : ∀ ω : Pt p U, Continuous ω → I (ω.comp j) ≤ commonKernelOfForms₂ (killingRegularForms fun ψ : Pt p U => I (ψ.comp j)) ω := fun ω c v o => i2_a.2 fun f t => t.2 ω c v o
  obtain ⟨A, hA⟩ : ∃ A : Fa p U, ∀ ψ c, c ∈ A ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ c ∘ j ∈ commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j) := ⟨fun ψ => ContinuousTwistedCocycles ψ ⊓ (commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j)).comap (funLeft _ _ j), fun _ _ => .rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fa p U, ∀ ψ c, c ∈ D ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ c ∘ j ∈ commonKernelOfForms₂ (killingRegularForms fun ψ : Pt p U => I (ψ.comp j)) ψ := ⟨fun ψ => ContinuousTwistedCocycles ψ ⊓ (commonKernelOfForms₂ _ ψ).comap (funLeft _ _ j), fun _ _ => .rfl⟩
  obtain ⟨A1, A2, A3⟩ := i2_blk zc' t2 j ((fun f ψ => f (ψ.comp j)) '' killingRegularForms I) (by rintro _ ⟨f, o, rfl⟩; exact isRegularForm_comp_isRegularPointMap wr o.1 _root_.id)
    (fun ψ c v o => i2_a.2 (by rintro _ ⟨f, t, rfl⟩; exact t.2 _ (wr.1 ψ c) v (bI _ o))) (M := A) fun ψ c => by rw [hA, i2_a, i2_a, Set.forall_mem_image]
  obtain ⟨D1, D2, D3⟩ := i2_blk zc' t2 j _ (fun _ o => o.1) (fun ψ c => (bI _).trans (aI' ψ c)) hD
  have st : ∀ K : Subgroup (MulAut Q), (∀ k ∈ rs K U, (∃ k' ∈ rs K O, k ∘ j = j ∘ k') ∧ ∀ ψ : Pt p U, Continuous ψ → (∀ y, ψ (k y) = ψ y) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k ∈ ContinuousTwistedCocycles ψ) → (∀ ω : Pt p O, Continuous ω → IsStableCocycleSubmodule (rs K O) ω (I ω)) →
      ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule (rs K U) ψ (sat A ψ) ∧ IsStableCocycleSubmodule (rs K U) ψ (sat D ψ) := fun K l s ψ c => by
    refine ⟨⟨le_sup_left, i2_sz _ ψ c, fun k o => ?_⟩, le_sup_left, i2_sz _ ψ c, fun k o => ?_⟩ <;> obtain ⟨⟨k', o', e⟩, t⟩ := l k o <;>
      refine i2_st (fun χ d => ⟨(t χ d).1, (t χ d).2, fun v w => ?_⟩) ψ c
    · exact (hA _ _).2 ⟨(t χ d).2 v ((hA _ _).1 w).1, by rw [Function.comp_assoc, e]; exact comp_mem_commonKernelOfForms_killingRegularForms i2_id (fun ω q => (s ω q).2.2 k' o') ((hA _ _).1 w).2⟩
    · exact (hD _ _).2 ⟨(t χ d).2 v ((hD _ _).1 w).1, by rw [Function.comp_assoc, e]; exact comp_mem_commonKernelOfForms_killingRegularForms (M := fun ψ => I (ψ.comp j)) (M' := fun ψ => I (ψ.comp j)) i2_id (fun ω q => (s _ (wr.1 ω q)).2.2 k' o') ((hD _ _).1 w).2⟩
  have rA : IsRationalStableFamily G (sat A) := ⟨A3, ev _ _ rI fun K _ l _ s ψ c => (st K l s ψ c).1⟩
  have rD : IsRationalStableFamily G (sat D) := ⟨D3, ev _ _ rI fun K _ l _ s ψ c => (st K l s ψ c).2⟩
  have gD : HoldsOffThinSet fun ψ : Pt p U => ψ.comp j ≠ 1 ∧ ContinuousTwistedCocycles (ψ.comp j) ⊓ commonKernelOfForms₂ (killingRegularForms fun ψ : Pt p U => I (ψ.comp j)) ψ ≤ I (ψ.comp j) ∧ sat D ψ = ContinuousTwistedCocycles ψ ⊓ (I (ψ.comp j)).comap (funLeft _ _ j) :=
    holdsOffThinSubset_mono (Th_and_of_isDomain t1 (Th_and_of_isDomain e2' D2)) fun ψ _ c t => ⟨t.1, t.2.1, le_antisymm (fun v o => let w := (hD _ _).1 (D1 ψ c o); ⟨w.1, t.2.1 ⟨comp_mem_cocycles_comp_of_continuous hj w.1, w.2⟩⟩) fun v o => t.2.2 ((hD _ _).2 ⟨o.1, aI' ψ c o.2⟩)⟩
  have cs : ∀ ψ : Pt p U, Continuous ψ → ∀ k ∈ rs (U.map MulAut.conj) O, (∀ v ∈ I (ψ.comp j), v ∘ k ∈ I (ψ.comp j)) ∧ ∀ v ∈ ContinuousTwistedCocycles (ψ.comp j) ⊓ commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j), v ∘ k ∈ ContinuousTwistedCocycles (ψ.comp j) ⊓ commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j) := fun ψ c k o => by
    obtain ⟨k, rfl, d, e⟩ := cj k o
    refine ⟨fun v t => e ψ ▸ cI k o _ (wr.1 ψ c) v t, fun v t => ?_⟩
    rw [← e ψ]
    exact ⟨comp_mem_cocycles_comp_of_continuous d t.1, comp_mem_commonKernelOfForms_killingRegularForms (i2_w1 fO (ω := (·.comp k)) k d fun _ _ => rfl) (cI k o) t.2⟩
  have sg : SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries (sat A) (sat D) := ev _ _ (ev_and₂ (ev_and₂ rI rz.2) (ev_and₂ sI ft)) fun K hK l l' ⟨⟨s1, s2⟩, s3, s4⟩ =>
    exists_bounded_block_sections x fO fO' fU' (exists_finiteOrder_and_exists_genericPoint bf fO).1 td' zc t0 j hj ss e2 gp gD (fun ψ c v o => ((hA _ _).1 (A1 ψ c o)).2) l' s1 s3 (fun ψ c => ⟨⟨twistedCoboundaries_le_cocycles c, le_rfl, fun k o => ((l k o).2 ψ c).2⟩, (st K l s1 ψ c).1⟩) s2
      (fun Ψ => cx K _ _ _ Ψ u (hK.trans inf_le_left) rz.1 s2 fun _ => ⟨rfl, rfl⟩) s4 fun ψ χ c d n1 n2 n3 => sa K hK ψ χ _ _ _ c d n1 n2 n3 ⟨twistedCoboundaries_le_cocycles c, le_rfl, fun k o => ((l k o).2 ψ c).2⟩ (st K l s1 χ d).1
        ⟨bI _, zI _ (wr.1 _ (c.mul d)), fun k o => o.elim ((s1 _ (wr.1 _ (c.mul d))).2.2 k) fun o => (cs _ (c.mul d) k o).1⟩
  have eq : sat A = sat D := (yi _ _ rA rD (il _ _ _ _ _ rA rA rA rA rA).2.2.2.1 sg).antisymm (sat_le_sat_of_th_le (Th_of_forall_continuous fun ψ _ v o => (hA _ _).2 (((hD _ _).1 o).imp_right fun t => comp_mem_commonKernelOfForms_killingRegularForms wr (k := _root_.id) (fun _ _ _ => _root_.id) t)))
  refine ⟨sat D, ⟨rD, eq ▸ sg⟩, holdsOffThinSubset_mono (Th_and_of_isDomain t1 (holdsOffThinSet_forall_finite Set.finite_univ fun (ζ : {ζ : Pt p U // ζ.comp j = 1}) _ => holdsOffThinSet_translate (lc ζ) (i2_w fU _root_.id (lc ζ) continuous_id fun _ _ => rfl).2 (Th_and_of_isDomain gD A2))) ?_⟩
  rintro ψ - c ⟨n1, t⟩ _ rfl
  have c' := wr.1 ψ c
  have rz : ∀ ζ : Pt p U, ζ.comp j = 1 → (ψ * ζ).comp j = ψ.comp j := fun ζ z => by rw [MonoidHom.mul_comp, z, mul_one]
  have l1 : TwistedCoboundaries (ψ.comp j) ⊔ ⨆ ζ : Pt p U, ⨆ _ : ζ.comp j = 1, (sat D (ψ * ζ)).map (funLeft _ _ j) ≤ I (ψ.comp j) := sup_le (bI _) (iSup₂_le fun ζ z => map_le_iff_le_comap.2 (by
    rw [(t ⟨ζ, z⟩ trivial).1.2.2, rz ζ z]
    exact inf_le_right))
  have l0 := le_inf (zI _ c') (aI _ c')
  have l2 : ContinuousTwistedCocycles (ψ.comp j) ⊓ commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j) ≤ TwistedCoboundaries (ψ.comp j) ⊔ ⨆ ζ : Pt p U, ⨆ _ : ζ.comp j = 1, (sat D (ψ * ζ)).map (funLeft _ _ j) := by
    refine (gr ψ _ c ⟨(bI _).trans l0, inf_le_left, fun k o => (cs ψ c k o).2⟩).trans (sup_le_sup_left (iSup₂_mono fun ζ z => map_mono fun v o => ?_) _)
    exact eq ▸ (t ⟨ζ, z⟩ trivial).2 ((hA _ _).2 ⟨o.1, (rz ζ z).symm ▸ o.2.2⟩)
  refine ⟨l1.antisymm (l0.trans l2), holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain e2 (i2_e3 ss)) (i2_e1 zc t0 fun _ (o : _ ∈ killingRegularForms I) => o.1)) fun χ _ d w => le_antisymm ?_ (w.1.2 _ c')⟩
  rw [(le_inf (zI _ d) (aI _ d)).antisymm w.1.1, l0.antisymm (l2.trans l1)]
  exact w.2.2 _ c' n1

theorem i2_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) (il : SplittingsLinearSymmetric) (sa : SplittingFromCoveringToBlocks) : I2 := i2_min h.1 h.2.2.2.2.2.2 cx ft il sa
end ProPGrothendieck.VirtuallySolubleAction
