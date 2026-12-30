import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion IntermediateField
open scoped Topology Pointwise
theorem inAll_autCongr {k M Ω Ω' : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [Field Ω'] [Algebra M Ω'] [Algebra.IsIntegral M Ω] (e : Ω ≃ₐ[M] Ω')
    {S : Finset (Place k M)} {γ : Ω ≃ₐ[M] Ω} (h : CurveFundamentalGroupGenerators.InAll S γ) : CurveFundamentalGroupGenerators.InAll S (AlgEquiv.autCongr e γ) := fun N a b c =>
  h (N.comap (AlgEquiv.autCongr e).toMonoidHom) (a.comap _) (b.preimage (continuous_autCongr₂ e)) fun V _ _ u v => c V _ _ u (ine_autCongr e v)
theorem lists_equivFin_places {k M : Type} [Field k] [Field M] [Algebra k M] (S : Finset (Place k M)) : CurveGroupType.Lists (fun i => (S.equivFin.symm i).1) S :=
  ⟨Subtype.val_injective.comp S.equivFin.symm.injective, fun V => ⟨fun h => ⟨S.equivFin ⟨V, h⟩, by simp⟩, fun ⟨c, o⟩ => o ▸ (S.equivFin.symm c).2⟩⟩
theorem card_locallyConstant_hom_of_freeOn {E α : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {T : Finset α} {s : α → E} (h : CurveGroupType.FreeOn T s) (P : Type) [Group P] [Finite P] :
    Nat.card {t : E →* P // IsLocallyConstant t} = Nat.card P ^ T.card := by
  classical
  have b : Function.Bijective fun (t : {t : E →* P // IsLocallyConstant t}) (i : T) => t.1 (s i) := (Function.bijective_iff_existsUnique _).2 fun a => by
    obtain ⟨t, ⟨t1, t2⟩, u⟩ := h P fun i => if m : i ∈ T then a ⟨i, m⟩ else 1
    exact ⟨⟨t, t1⟩, funext fun i => (t2 i i.2).trans (dif_pos i.2), fun s e => Subtype.ext (u _ ⟨s.2, fun i m => (congrFun e ⟨i, m⟩).trans (by simp [m])⟩)⟩
  rw [Nat.card_eq_of_bijective _ b, Nat.card_fun]
  simp
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (M : IntermediateField (Qb p) X.Ω)
def fixingAutInclusion : (X.Ω ≃ₐ[M] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup M).subtype.comp (algEquivMulEquivFixing X M).toMonoidHom
theorem fixingAutInclusion_range : (fixingAutInclusion M).range = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => ⟨fun ⟨g, e⟩ => e ▸ (algEquivMulEquivFixing X M g).2, fun m => ⟨(algEquivMulEquivFixing X M).symm ⟨s, m⟩, rfl⟩⟩
theorem fixingAutInclusion_injective : Function.Injective (fixingAutInclusion M) := Subtype.val_injective.comp (algEquivMulEquivFixing X M).injective
def IsCuspSet (A : CurveWithCusps X) (S : Finset (Place (Qb p) M)) : Prop := ∀ (b : Place (Qb p) M) (V : X.ValuationRings), V.comap (algebraMap M _) = b.1 → (b ∈ S ↔ V ∈ A.C)
variable {M}
theorem exists_intermediateField_genus_group_eq_fixing (A : CurveWithCusps X) : ∃ (M : IntermediateField (Qb p) X.Ω) (g : ℕ), IsFunctionFieldOfGenus (Qb p) M g ∧ A.J = X.PointwiseFixingSubgroup M := by
  obtain ⟨S, f, j, t, m, ht⟩ := A.lv
  lift S to Finset X.Ω using f
  have := isAlgebraic_adjoin_transcendental ht
  obtain ⟨g, h⟩ := exists_genus_of_adjoin_finset _ ht S _ rfl (subset_adjoin _ _ m)
  refine ⟨_, g, h, j.trans (le_antisymm (fun s a => mem_Fx_iff_forall_apply_eq.2 (ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv _ (fun c => mem_Fx_iff_forall_apply_eq.1 a _ (.inr ⟨c, rfl⟩)) fun x o => mem_Fx_iff_forall_apply_eq.1 a x (.inl o)))
    (Fx_le_Fx_of_subset (Set.union_subset (subset_adjoin _ _) ?_)))⟩
  rintro _ ⟨c, rfl⟩
  exact IntermediateField.algebraMap_mem _ c
theorem curveWithCusps_le_refl (A : CurveWithCusps X) : A.IsCoveringWithSameCusps A := ⟨⟨le_rfl, A.lv.imp fun _ h => ⟨h.1, h.2.1.ge⟩, fun _ _ _ _ m _ => m⟩, rfl⟩
variable [Algebra.IsAlgebraic M X.Ω] {A : CurveWithCusps X} (j : A.J = X.PointwiseFixingSubgroup M)
include j
theorem exists_isCuspSet : ∃ S, IsCuspSet M A S := by
  obtain ⟨T, f, h⟩ := A.fin
  have : {b : Place (Qb p) M | ∃ V ∈ A.C, V.comap (algebraMap M _) = b.1}.Finite := by
    refine ((f.image (·.comap (algebraMap M X.Ω))).preimage Subtype.val_injective.injOn).subset fun b ⟨V, c, e⟩ => ?_
    obtain ⟨s, m, o⟩ := h V c
    exact ⟨_, o, ((comap_eq_comap_iff_exists_smul_eq V _).2 ⟨s, j.le m, rfl⟩).trans e⟩
  refine ⟨this.toFinset, fun b V e => this.mem_toFinset.trans ⟨fun ⟨W, c, e'⟩ => ?_, fun c => ⟨V, c, e⟩⟩⟩
  obtain ⟨s, m, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq W V).1 (e.trans e'.symm)
  exact (A.st W c).2 s (j.ge m)
variable {S : Finset (Place (Qb p) M)} (hS : IsCuspSet M A S)
include hS
theorem op_map_fixingAutInclusion_of_isOpen {N : Subgroup (X.Ω ≃ₐ[M] X.Ω)} (o : IsOpen (N : Set (X.Ω ≃ₐ[M] X.Ω))) (h : ∀ b O δ, b ∉ S → Ine b O δ → δ ∈ N) : A.IsCoveringGroup (N.map (fixingAutInclusion M)) := by
  refine ⟨(N.map_le_range _).trans ((fixingAutInclusion_range M).trans j.symm).le, ?_, fun V v c s m e => ?_⟩
  · obtain ⟨T, a⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (o.mem_nhds N.one_mem)
    obtain ⟨R, f, r, -⟩ := A.lv
    refine ⟨T ∪ R, T.finite_toSet.union f, fun s m => ?_⟩
    obtain ⟨g, rfl⟩ := (fixingAutInclusion_range M).ge (j.le (r.ge (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)))
    exact ⟨g, a g fun x u => mem_Fx_iff_forall_apply_eq.1 m x (.inl (.inl u)), rfl⟩
  obtain ⟨g, rfl⟩ := (fixingAutInclusion_range M).ge (j.le m)
  obtain ⟨b, a⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 v
  exact ⟨g, h b V g (mt (hS b V a).1 c) ⟨a, fun z => (smul_valuationSubring_eq_iff₂.1 e z).symm⟩, rfl⟩
theorem isOpen_comap_fixingAutInclusion {H : Subgroup X.Au} (o : A.IsCoveringGroup H) : IsOpen (H.comap (fixingAutInclusion M) : Set (X.Ω ≃ₐ[M] X.Ω)) ∧ ∀ γ, CurveFundamentalGroupGenerators.InAll S γ → γ ∈ H.comap (fixingAutInclusion M) := by
  have := isGalois_of_isAlgebraic_ambient (L := M)
  have u : IsOpen (H.comap (fixingAutInclusion M) : Set (X.Ω ≃ₐ[M] X.Ω)) := by
    obtain ⟨T, f, a⟩ := o.2.1
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨f.toFinset, fun g e => a _ (mem_Fx_iff_forall_apply_eq.2 fun x k => k.elim (fun k => e x (f.mem_toFinset.2 k)) ?_)⟩)
    rintro ⟨c, rfl⟩
    exact g.commutes (algebraMap (Qb p) M c)
  refine ⟨u, fun γ h => (H.comap (fixingAutInclusion M)).normalCore_le (h _ inferInstance ?_ fun b O δ n i g => ?_)⟩
  · have := Subgroup.quotient_finite_of_isOpen _ u
    have := Subgroup.finiteIndex_of_finite_quotient (H := H.comap (fixingAutInclusion M))
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ u))
  have m : ∀ g, fixingAutInclusion M g ∈ A.J := fun g => j.ge ((fixingAutInclusion_range M).le ⟨g, rfl⟩)
  refine o.2.2 (fixingAutInclusion M g • O) (Pl_smul_valuationSubring ((pl_iff_exists_place_comap_eq₂ O).2 ⟨b, i.1⟩) _) (fun c => n ((hS b O i.1).2 ?_)) _ (m _) ?_
  · simpa using (A.st _ c).2 _ (inv_mem (m g))
  rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, (smul_valuationSubring_eq_iff₂ (s := fixingAutInclusion M δ)).2 fun z => (i.2 z).symm]
theorem exists_ncard_zmod_hom_level_eq_pow (lv : ∀ A₁, A.IsCoveringWithSameCusps A₁ → ∀ H, A₁.IsCoveringGroup H ↔ A.IsCoveringGroup H ∧ H ≤ A₁.J) {g r : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) (ne : S.Nonempty) (hr : 2 * g + S.card = r + 1) {A₁ : CurveWithCusps X} (le : A.IsCoveringWithSameCusps A₁) :
    ∃ c, c + A₁.J.relIndex A.J = A₁.J.relIndex A.J * r + 1 ∧ ∀ m, m ≠ 0 → {l : X.Au → ZMod m | A₁.IsHomExtendedByZero (pure 0) l}.ncard = m ^ c := by
  classical
  obtain ⟨_, _, _, rfl⟩ := gn
  have := isGalois_of_isAlgebraic_ambient (L := M)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds (Qb p) M X.Ω S
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) X.Ω
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds (Qb p) M E _ _ S (ρ.comp (AlgEquiv.autCongr e).toMonoidHom) (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p).le (lists_equivFin_places S)
    ⟨hc.comp (continuous_autCongr₂ e), hs.comp (AlgEquiv.autCongr e).surjective, fun γ => (hk _).trans ⟨fun h => by
      have h2 := inAll_autCongr e.symm h
      rw [← AlgEquiv.autCongr_symm] at h2
      exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2, inAll_autCongr e⟩⟩
  obtain ⟨a, ha⟩ := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr E _ _ α β x ne.card_pos hE
  obtain rfl : r = _ := (Nat.sub_eq_of_eq_add hr).symm
  have op : ∀ H, A.IsCoveringGroup H → IsOpen ((H.comap (fixingAutInclusion M)).map ρ : Set E) ∧ ((H.comap (fixingAutInclusion M)).map ρ).comap ρ = H.comap (fixingAutInclusion M) := fun H o => by
    obtain ⟨u, v⟩ := isOpen_comap_fixingAutInclusion j hS o
    have w := Subgroup.comap_map_eq_self (f := ρ) (H := H.comap (fixingAutInclusion M)) fun γ h => v γ ((hk γ).1 h)
    exact ⟨(hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by rw [← Subgroup.coe_comap, w]; exact u), w⟩
  obtain ⟨u1, u2⟩ := op _ le.1
  generalize (A₁.J.comap (fixingAutInclusion M)).map ρ = U at u1 u2
  obtain ⟨-, -, s, T, -, -, -, ct, fr⟩ := CurveGroupType.schreierBasis_holds E _ a U (fun P _ _ b => by simpa using ha P b) u1
  have ix : A₁.J.relIndex A.J = U.index := by rw [← U.index_comap_of_surjective hs, u2, Subgroup.index_comap, fixingAutInclusion_range, ← j]
  rw [Fintype.card_fin] at ct
  rw [ix]
  refine ⟨_, ct, fun m m0 => ?_⟩
  have : NeZero m := ⟨m0⟩
  let κ : A₁.J →* (X.Ω ≃ₐ[M] X.Ω) := (algEquivMulEquivFixing X M).symm.toMonoidHom.comp (Subgroup.inclusion (le.1.1.trans j.le))
  let σ : A₁.J →* U := (ρ.comp κ).codRestrict U fun s => u2.ge (show fixingAutInclusion M (κ s) ∈ A₁.J from s.2)
  have su : Function.Surjective σ := fun ⟨y, h⟩ => by
    obtain ⟨γ, rfl⟩ := hs y
    exact ⟨⟨fixingAutInclusion M γ, u2.le h⟩, rfl⟩
  let Φ : {t : U →* Multiplicative (ZMod m) // IsLocallyConstant t} → X.Au → ZMod m := fun t s => if h : s ∈ A₁.J then (t.1 (σ ⟨s, h⟩)).toAdd else 0
  have hΦ : ∀ t (s : A₁.J), Φ t s = (t.1 (σ s)).toAdd := fun t s => dif_pos s.2
  have ij : Φ.Injective := fun t t' h => Subtype.ext (MonoidHom.ext (su.forall.2 fun s => (hΦ t s).symm.trans ((congrFun h s).trans (hΦ t' s))))
  have := card_locallyConstant_hom_of_freeOn fr (Multiplicative (ZMod m))
  rw [show Nat.card (Multiplicative (ZMod m)) = m from Nat.card_zmod m] at this
  rw [← this, ← Set.ncard_range_of_injective ij]
  refine congrArg _ (Set.ext fun l => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩)
  · obtain ⟨H, o, h⟩ := h3 {0} rfl
    obtain ⟨v1, v2⟩ := op H ((lv _ le H).1 o).1
    let l' : A₁.J →* Multiplicative (ZMod m) := .mk' (fun s => .ofAdd (l s)) fun s s' => h1 s s.2 s' s'.2
    have z : ∀ s, (σ s).1 ∈ (H.comap (fixingAutInclusion M)).map ρ → l' s = 1 := fun s k => h s (v2.le (show κ s ∈ _ from k))
    let t := σ.liftOfSurjective su ⟨l', fun s (k : σ s = 1) => z s (k ▸ one_mem _)⟩
    have ht : ∀ s, t (σ s) = l' s := fun s => σ.liftOfRightInverse_comp_apply _ _ _ s
    refine ⟨⟨t, (IsLocallyConstant.iff_continuous _).2 (continuous_of_continuousAt_one t (tendsto_nhds_of_eventually_eq ?_))⟩, funext fun s => ?_⟩
    · refine mem_of_superset ((v1.preimage continuous_subtype_val).mem_nhds ((H.comap (fixingAutInclusion M)).map ρ).one_mem) (su.forall.2 fun s k => ?_)
      exact ((ht s).trans (z s k)).trans (map_one t).symm
    by_cases k : s ∈ A₁.J
    exacts [(hΦ _ ⟨s, k⟩).trans (congrArg Multiplicative.toAdd (ht _)), (dif_neg k).trans (h2 s k).symm]
  rintro ⟨t, rfl⟩
  refine ⟨fun s k s' k' => ?_, fun s k => dif_neg k, fun W w => ⟨((t.1.ker.map U.subtype).comap ρ).map (fixingAutInclusion M), (lv _ le _).2 ⟨op_map_fixingAutInclusion_of_isOpen j hS ?_ fun b O δ n i => ?_, ?_⟩, ?_⟩⟩
  · rw [hΦ t ⟨s, k⟩, hΦ t ⟨s', k'⟩, ← toAdd_mul, ← map_mul, ← map_mul]
    exact hΦ t (⟨s, k⟩ * ⟨s', k'⟩)
  · exact (u1.isOpenMap_subtype_val _ (t.2.isOpen_fiber 1)).preimage hc
  · rw [Subgroup.mem_comap, (hk δ).2 fun N _ _ h => h b O δ n i]
    exact one_mem _
  · rintro _ ⟨γ, ⟨y, -, k⟩, rfl⟩
    exact u2.le (show ρ γ ∈ U from k ▸ y.2)
  rintro _ ⟨γ, ⟨y, y1, k⟩, rfl⟩
  have k' : fixingAutInclusion M γ ∈ A₁.J := u2.le (show ρ γ ∈ U from k ▸ y.2)
  rw [hΦ t ⟨_, k'⟩, show σ ⟨_, k'⟩ = y from Subtype.ext k.symm, show t.1 y = 1 from y1]
  exact w
theorem eulerRank_iff_two_mul_genus_add_card (lv : ∀ A₁, A.IsCoveringWithSameCusps A₁ → ∀ H, A₁.IsCoveringGroup H ↔ A.IsCoveringGroup H ∧ H ≤ A₁.J) {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) (ne : S.Nonempty) (r : ℕ) : A.HasEulerRank r ↔ 2 * g + S.card = r + 2 := by
  refine ⟨fun h => ?_, fun h q hq k A₁ le => ?_⟩
  · have := ne.card_pos
    obtain ⟨c, a, b⟩ := exists_ncard_zmod_hom_level_eq_pow j hS lv gn ne (r := 2 * g + S.card - 1) (by omega) (curveWithCusps_le_refl A)
    have e := (h 2 Nat.prime_two 1 A (curveWithCusps_le_refl A)).symm.trans (b _ (by simp))
    rw [Subgroup.relIndex_self] at e a
    have := Nat.pow_right_injective le_rfl e
    omega
  obtain ⟨c, a, b⟩ := exists_ncard_zmod_hom_level_eq_pow j hS lv gn ne h le
  rw [b _ (pow_ne_zero _ hq.ne_zero), ← pow_mul, show c = r * A₁.J.relIndex A.J + 1 by linarith]
theorem exists_class_stabilizer_apply_eq_one {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) {b b' : Place (Qb p) M} (m : b ∈ S) (m' : b' ∈ S) (n : b' ≠ b) {V : X.ValuationRings} (v : V.comap (algebraMap M _) = b.1) (q : ℕ) [Fact q.Prime] :
    ∃ l, A.IsPadicClass q l ∧ ∃ s ∈ A.J, s • V = V ∧ l s = 1 := by
  classical
  obtain ⟨_, _, _, rfl⟩ := gn
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, G⟩, h⟩ := curveGroupExists_holds q (Qb p) M X.Ω S
  obtain ⟨pro, h⟩ := h F π G
  have : ∀ c : Place (Qb p) M, ∃ O γ, NuO q ε c O γ ∧ (c = b → O = V) := fun c => by
    by_cases e : c = b
    · obtain ⟨γ, k⟩ := h ε hε c V (e ▸ v)
      exact ⟨V, γ, k, fun _ => rfl⟩
    obtain ⟨O, o⟩ := (inertia_image_finite_pGroup_holds q (Qb p) M X.Ω ε c hε).1
    obtain ⟨γ, k⟩ := h ε hε c O o
    exact ⟨O, γ, k, fun a => (e a).elim⟩
  choose O γ h1 h2 using this
  obtain ⟨_, e, fr, -⟩ := curveGroup_freeness_holds q (Qb p) M X.Ω F π S G ⟨b, m⟩
  obtain ⟨l, ⟨l1, l2⟩, l3⟩ := (padic_cusp_character_values_holds q F _ _ e _ pro fr (cuspCharacterValues_holds q (Qb p) M X.Ω F π S ε _ _ (fun c => π (γ (S.equivFin.symm c))) G hε
    ⟨(lists_equivFin_places S).1, (lists_equivFin_places S).2, fun c => ⟨_, ⟨_, h1 _⟩, .refl _⟩⟩).1 (Pi.single (S.equivFin ⟨b, m⟩) 1 - Pi.single (S.equivFin ⟨b', m'⟩) 1)).2 (by simp)
  have l4 : l (π (γ b)) = 1 := by simpa [n.symm] using l3 (S.equivFin ⟨b, m⟩)
  have lc : Continuous l := continuousOn_univ.1 l1
  have l0 : l 1 = 0 := by simpa using l2 1 trivial 1 trivial
  have rg := (fixingAutInclusion_range M).trans j.symm
  have ex : ∀ δ, Function.extend (fixingAutInclusion M) (l ∘ π) 0 (fixingAutInclusion M δ) = l (π δ) := (fixingAutInclusion_injective M).extend_apply _ _
  refine ⟨Function.extend (fixingAutInclusion M) (l ∘ π) 0, ⟨fun s k s' k' => ?_, fun s k => Function.extend_apply' _ _ _ fun a => k (rg.le a), fun W w => ?_⟩, _, rg.le ⟨γ b, rfl⟩,
    smul_valuationSubring_eq_iff₂.2 fun z => h2 b rfl ▸ ((h1 b).1.2 z).symm, (ex _).trans l4⟩
  · obtain ⟨s, rfl⟩ := rg.ge k
    obtain ⟨s', rfl⟩ := rg.ge k'
    rw [← map_mul, ex, ex, ex, map_mul, l2 _ trivial _ trivial]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_interior.preimage lc) (show l 1 ∈ interior W from l0 ▸ mem_interior_iff_mem_nhds.2 w)
  refine ⟨_, op_map_fixingAutInclusion_of_isOpen j hS (N := N.toSubgroup.comap π) (N.isOpen.preimage G.1) fun b O δ n i => ?_, ?_⟩
  · rw [Subgroup.mem_comap, (G.2.2 δ).2 fun N _ _ _ h => h b O δ n i]
    exact one_mem _
  rintro _ ⟨δ, k, rfl⟩
  exact ex δ ▸ interior_subset (hN k)
omit j hS
theorem eulerRankExistsUnique_of_levelsRanksParameters (lv : LevelsRanksParameters) : EulerRankExistsUnique := by
  classical
  intro p _ X p2 A ⟨W, w⟩
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  obtain ⟨b', e'⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) W).1 (A.st W w).1
  have m' := (hS b' W e').2 w
  have L := fun (A A₁ : CurveWithCusps X) le => ((lv p X p2 A).2.1 A₁ le).2.2.2
  have i := eulerRank_iff_two_mul_genus_add_card j hS (fun B le => (L A B le).2) gn ⟨b', m'⟩
  refine ⟨fun n => ?_, fun A₁ V j1 c h => ?_⟩
  · have := Finset.card_pos.2 ⟨b', m'⟩
    refine ⟨2 * g + S.card - 2, (i _).2 (by_contra fun a => n (le_antisymm (sInf_le (curveWithCusps_le_refl A).1) (le_sInf fun H o => ?_))), fun r h => by have := (i r).1 h; omega⟩
    obtain ⟨B, le, rfl⟩ := (lv p X p2 A).1 H o
    obtain ⟨c, u, -⟩ := exists_ncard_zmod_hom_level_eq_pow j hS (fun B le => (L A B le).2) gn ⟨b', m'⟩ (r := 0) (by omega) le
    have := (L A B le).1
    exact Subgroup.relIndex_eq_one.1 (by omega)
  obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (A₁.st V ((h V).2 (.inr ⟨1, one_mem _, one_smul _ _⟩))).1
  have m := mt (hS b V e).1 c
  have hS1 : IsCuspSet M A₁ (insert b S) := fun d U u => by
    rw [Finset.mem_insert, h, hS d U u, j, ← comap_eq_comap_iff_exists_smul_eq, u, e, or_comm]
    exact or_congr_right Subtype.ext_iff
  refine ⟨fun r => ?_, fun q _ => j1 ▸ exists_class_stabilizer_apply_eq_one (j1.trans j) hS1 gn (S.mem_insert_self b) (Finset.mem_insert_of_mem m') (fun a => m (a ▸ m')) e q⟩
  rw [i, eulerRank_iff_two_mul_genus_add_card (j1.trans j) hS1 (fun B le => (L A₁ B le).2) gn ⟨b, S.mem_insert_self b⟩, Finset.card_insert_of_notMem m]
  omega
end ProPGrothendieck.CurvesOverTowers
