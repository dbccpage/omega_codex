import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Residues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion IntermediateField
open scoped Topology Pointwise
section
variable {E : Type} [Group E] [TopologicalSpace E] {g n : ℕ} {a b : Fin g → E} {x : Fin n → E} (h : ProfiniteSurfaceGroupLocal.PreAll a b x)
include h
theorem ev_ab (l : 2 * g + n ≤ 2) {P : Type} [Group P] [Finite P] (t : E →* P) (c : IsLocallyConstant t) (u v : E) : t u * t v = t v * t u := by
  have k : ∀ i j, Commute (Sum.elim a (Sum.elim b x) i) (Sum.elim a (Sum.elim b x) j) := by
    have r := h.1
    obtain ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ : g = 0 ∧ (n = 0 ∨ n = 1 ∨ n = 2) ∨ g = 1 ∧ n = 0 := by omega
    · simp
    · simp
    · simpa [eq_inv_of_mul_eq_one_right (show x 0 * x 1 = 1 by simpa [CuspedSurfaceGroupWeights.rel] using r)] using Commute.refl (x 0)
    · have : Commute (a 0) (b 0) := by simpa [CuspedSurfaceGroupWeights.rel, mul_inv_eq_iff_eq_mul, commute_iff_eq] using r
      simp [this, this.symm]
  have s {f} (o : ∀ i, Commute (t (Sum.elim a (Sum.elim b x) i)) f) u : Commute (t u) f := Subgroup.mem_centralizer_singleton_iff.1 (ProfiniteSurfaceGroupLocal.CuspValues.map_mem_of_generators_mem h t c (Subgroup.centralizer {f})
    (fun i => Subgroup.mem_centralizer_singleton_iff.2 (o (.inl i))) (fun i => Subgroup.mem_centralizer_singleton_iff.2 (o (.inr (.inl i)))) (fun i => Subgroup.mem_centralizer_singleton_iff.2 (o (.inr (.inr i)))) u)
  exact s (fun i => (s (fun j => (k j i).map t) v).symm) u
theorem card_locallyConstant_hom_closed_surface_group (e : n = 0) (P : Type) [CommGroup P] [Finite P] : Nat.card {t : E →* P // IsLocallyConstant t} = Nat.card P ^ (2 * g) := by
  subst e
  have k : Function.Bijective fun t : {t : E →* P // IsLocallyConstant t} => (t.1 ∘ a, t.1 ∘ b) := (Function.bijective_iff_existsUnique _).2 fun y => by
    obtain ⟨t, ⟨t1, t2, t3, -⟩, u⟩ := h.2 P y.1 y.2 1 (by simp [CuspedSurfaceGroupWeights.rel])
    exact ⟨⟨t, t1⟩, Prod.ext (funext t2) (funext t3), fun s e => Subtype.ext (u _ ⟨s.2, congrFun (congrArg Prod.fst e), congrFun (congrArg Prod.snd e), (·.elim0)⟩)⟩
  rw [Nat.card_eq_of_bijective _ k, Nat.card_prod, Nat.card_fun, two_mul, pow_add]
  simp
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X}
theorem level_genus_bound_and_ncard_zmod_classes {M : IntermediateField (Qb p) X.Ω} [Algebra.IsAlgebraic M X.Ω] (j : A.J = X.PointwiseFixingSubgroup M) {S} (hS : IsCuspSet M A S) {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) :
    (A.IsHyperbolic₂ → 3 ≤ 2 * g + S.card) ∧ (S.card = 0 → ∀ m, m ≠ 0 → {l : X.Au → ZMod m | A.IsHomExtendedByZero (pure 0) l}.ncard = m ^ (2 * g)) := by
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
  have op : ∀ H, A.IsCoveringGroup H → IsOpen ((H.comap (fixingAutInclusion M)).map ρ : Set E) ∧ ((H.comap (fixingAutInclusion M)).map ρ).comap ρ = H.comap (fixingAutInclusion M) := fun H o => by
    obtain ⟨u, v⟩ := isOpen_comap_fixingAutInclusion j hS o
    have w := Subgroup.comap_map_eq_self (f := ρ) (H := H.comap (fixingAutInclusion M)) fun γ h => v γ ((hk γ).1 h)
    exact ⟨(hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by rw [← Subgroup.coe_comap, w]; exact u), w⟩
  have rg := (fixingAutInclusion_range M).trans j.symm
  have mJ γ : fixingAutInclusion M γ ∈ A.J := rg.le ⟨γ, rfl⟩
  refine ⟨fun h => by_contra fun l => ?_, fun z m m0 => ?_⟩
  · obtain ⟨H, o, r, -, a, a1, b, b1, n⟩ := h 2 Nat.prime_two
    obtain ⟨a, rfl⟩ := rg.ge a1
    obtain ⟨b, rfl⟩ := rg.ge b1
    obtain ⟨u, v⟩ := op H o
    have : (H.comap (fixingAutInclusion M)).Normal := ⟨fun s m γ => by simpa using (show _ ∈ H from r.conj_mem ⟨_, mJ s⟩ m ⟨_, mJ γ⟩)⟩
    have := this.map ρ hs
    have := Subgroup.quotient_finite_of_isOpen _ u
    have := QuotientGroup.discreteTopology u
    suffices a * b * a⁻¹ * b⁻¹ ∈ H.comap (fixingAutInclusion M) from n (by simpa using this)
    refine v.le (Subgroup.mem_comap.2 ((QuotientGroup.eq_one_iff _).1 ?_))
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_iff_eq_mul, one_mul]
    exact ev_ab hE (by omega) (QuotientGroup.mk' _) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (ρ a) (ρ b)
  have : NeZero m := ⟨m0⟩
  let Φ (t : {t : E →* Multiplicative (ZMod m) // IsLocallyConstant t}) : X.Au → ZMod m := Function.extend (fixingAutInclusion M) (fun γ => (t.1 (ρ γ)).toAdd) 0
  have hΦ t γ : Φ t (fixingAutInclusion M γ) = (t.1 (ρ γ)).toAdd := (fixingAutInclusion_injective M).extend_apply ..
  have ij : Φ.Injective := fun t t' h => Subtype.ext (MonoidHom.ext (hs.forall.2 fun s => (hΦ t s).symm.trans ((congrFun h _).trans (hΦ t' s))))
  have := card_locallyConstant_hom_closed_surface_group hE z (Multiplicative (ZMod m))
  rw [show Nat.card (Multiplicative (ZMod m)) = m from Nat.card_zmod m] at this
  rw [← this, ← Set.ncard_range_of_injective ij]
  refine congrArg _ (Set.ext fun l => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩)
  · obtain ⟨H, o, h⟩ := h3 {0} rfl
    obtain ⟨v1, v2⟩ := op H o
    let l' : (X.Ω ≃ₐ[M] X.Ω) →* Multiplicative (ZMod m) := .mk' (fun s => .ofAdd (l (fixingAutInclusion M s))) fun s s' => (congrArg l (map_mul _ s s')).trans (h1 _ (mJ s) _ (mJ s'))
    have z : ∀ s, ρ s ∈ (H.comap (fixingAutInclusion M)).map ρ → l' s = 1 := fun s k => h _ (v2.le k)
    let t := ρ.liftOfSurjective hs ⟨l', fun s (k : ρ s = 1) => z s (k ▸ one_mem _)⟩
    have ht : ∀ s, t (ρ s) = l' s := fun s => ρ.liftOfRightInverse_comp_apply _ _ _ s
    refine ⟨⟨t, (IsLocallyConstant.iff_continuous _).2 (continuous_of_continuousAt_one t (tendsto_nhds_of_eventually_eq ?_))⟩, funext fun s => ?_⟩
    · exact mem_of_superset (v1.mem_nhds (one_mem _)) (hs.forall.2 fun s k => ((ht s).trans (z s k)).trans (map_one t).symm)
    by_cases k : s ∈ A.J
    · obtain ⟨s, rfl⟩ := rg.ge k
      exact (hΦ _ s).trans (congrArg Multiplicative.toAdd (ht _))
    · exact (Function.extend_apply' _ _ _ fun a => k (rg.le a)).trans (h2 s k).symm
  rintro ⟨t, rfl⟩
  refine ⟨fun s k s' k' => ?_, fun s k => Function.extend_apply' _ _ _ fun a => k (rg.le a), fun W w => ⟨_, op_map_fixingAutInclusion_of_isOpen j hS (N := t.1.ker.comap ρ) ((t.2.isOpen_fiber 1).preimage hc) fun b O δ n i => ?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := rg.ge k
    obtain ⟨s', rfl⟩ := rg.ge k'
    rw [← map_mul, hΦ, hΦ, hΦ, map_mul, map_mul, toAdd_mul]
  · rw [Subgroup.mem_comap, (hk δ).2 fun N _ _ h => h b O δ n i]
    exact one_mem _
  rintro _ ⟨γ, k, rfl⟩
  rw [hΦ, show t.1 (ρ γ) = 1 from k]
  exact w
theorem ev_up {M : IntermediateField (Qb p) X.Ω} {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) (b : Place (Qb p) M) : ∃ W : X.ValuationRings, W.comap (algebraMap M _) = b.1 := by
  have := isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  have := Fact.mk Nat.prime_two
  exact (inertia_image_finite_pGroup_holds 2 (Qb p) M X.Ω _ b (curveGroupExists_holds 2 (Qb p) M X.Ω ∅).1.choose_spec).1
def evP (hp : p ≠ 2) (_ : A.C = ∅) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : A.IsCoveringWithSameCusps A₁) : CurveWithCusps X := ⟨A₁.J, {W | ∃ s ∈ A.J, s • V = W}, A₁.lv, by
  rintro _ ⟨s, m, rfl⟩
  exact ⟨Pl_smul_valuationSubring v s, fun u o => ⟨u * s, mul_mem (l.1.1 o) m, mul_smul ..⟩⟩, by
  have : Finite (A.J ⧸ A₁.J.subgroupOf A.J) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_Op hp l.1)
  refine ⟨_, Set.finite_range fun c : A.J ⧸ A₁.J.subgroupOf A.J => c.out.1⁻¹ • V, ?_⟩
  rintro _ ⟨s, m, rfl⟩
  exact ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (((⟨s, m⟩ : A.J)⁻¹ : A.J) : A.J ⧸ A₁.J.subgroupOf A.J))), (⟨s, m⟩⁻¹ : A.J), by simp [mul_smul]⟩⟩
theorem cuspSet_card_eq_relIndex (hp : p ≠ 2) (e : A.C = ∅) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : A.IsCoveringWithSameCusps A₁) {M : IntermediateField (Qb p) X.Ω} [Algebra.IsAlgebraic M X.Ω] (j : A₁.J = X.PointwiseFixingSubgroup M) {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) M g) {S} (hS : IsCuspSet M (evP hp e v l) S) :
    S.card = A₁.J.relIndex A.J := by
  choose f hf using fun c : A.J ⧸ A₁.J.subgroupOf A.J => (pl_iff_exists_place_comap_eq₂ (L := M) _).1 (Pl_smul_valuationSubring v c.out.1⁻¹)
  refine (Nat.card_eq_finsetCard S).symm.trans (Nat.card_eq_of_bijective (fun c => (⟨f c, (hS _ _ (hf c)).2 ⟨_, inv_mem c.out.2, rfl⟩⟩ : S)) ⟨fun c d o => ?_, fun b => ?_⟩).symm
  · obtain ⟨u, m, q⟩ := (comap_eq_comap_iff_exists_smul_eq _ _).1 ((hf d).trans ((congrArg (·.1.1) o).symm.trans (hf c).symm))
    have := l.1.2.2 _ (Pl_smul_valuationSubring v c.out.1⁻¹) (by simp [e]) _ (mul_mem (mul_mem (inv_mem c.out.2) d.out.2) (l.1.1 (j.ge m))) (by rw [mul_smul, q, mul_smul, smul_inv_smul])
    exact c.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ((mul_mem_cancel_right (j.ge m)).1 this))).trans d.out_eq')
  · obtain ⟨W, w⟩ := ev_up gn b.1
    obtain ⟨s, m, rfl⟩ := (hS _ W w).1 b.2
    refine ⟨(⟨s, m⟩⁻¹ : A.J), Subtype.ext (Subtype.ext ((hf _).symm.trans (.trans ((comap_eq_comap_iff_exists_smul_eq _ _).2 ⟨_, j.le (Subgroup.mem_subgroupOf.1
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' (((⟨s, m⟩ : A.J)⁻¹ : A.J) : A.J ⧸ A₁.J.subgroupOf A.J)))), by simp [mul_smul]⟩) w)))⟩
theorem ev_holds : CuspOrbitProperty := by
  intro p _ X hp A
  refine ⟨fun h => ?_, fun r c A₁ e l q hq k A₂ l' => ?_⟩
  swap
  · rw [e q hq k A₂ ⟨((Op_iff_of_Le l _).1 l'.1).1, l'.2.trans l.2⟩, ← Subgroup.relIndex_mul_relIndex _ _ _ l'.1.1 l.1.1, mul_assoc r, mul_comm (A₁.J.relIndex _)]
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  have b := (level_genus_bound_and_ncard_zmod_classes j hS gn).1 h
  rcases S.eq_empty_or_nonempty with rfl | ne
  swap
  · exact ⟨2 * g + S.card - 2, 1, by omega, (eulerRank_iff_two_mul_genus_add_card j hS (fun _ => Op_iff_of_Le) gn ne _).2 (by omega)⟩
  have em {B : CurveWithCusps X} {M : IntermediateField (Qb p) X.Ω} [Algebra.IsAlgebraic M X.Ω] {g} (gn : IsFunctionFieldOfGenus (Qb p) M g) {S} (hS : IsCuspSet M B S) : S = ∅ ↔ B.C = ∅ := by
    refine ⟨fun o => Set.eq_empty_of_forall_notMem fun V m => ?_, fun o => Finset.eq_empty_of_forall_notMem fun b m => ?_⟩
    · obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) V).1 (B.st V m).1
      simpa [o] using (hS b V e).2 m
    · obtain ⟨W, w⟩ := ev_up gn b
      simpa [o] using (hS b W w).1 m
  have e := (em gn hS).1 rfl
  obtain ⟨t, ht, -⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨V, v, -⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  refine ⟨2 * g - 2, 2, by simp at b; omega, fun q hq k A₁ l => ?_⟩
  obtain ⟨M₁, g₁, gn₁, j₁⟩ := exists_intermediateField_genus_group_eq_fixing A₁
  have := isAlgebraic_of_gn gn₁
  obtain ⟨S₁, h₁⟩ := exists_isCuspSet j₁
  rw [(level_genus_bound_and_ncard_zmod_classes j₁ h₁ gn₁).2 (by rw [(em gn₁ h₁).2 (l.2.trans e)]; rfl) _ (pow_ne_zero _ hq.ne_zero), ← pow_mul]
  obtain ⟨T, hT⟩ := exists_isCuspSet (A := evP hp e v (curveWithCusps_le_refl A)) j
  obtain ⟨T₁, hT₁⟩ := exists_isCuspSet (A := evP hp e v l) j₁
  have c0 := (cuspSet_card_eq_relIndex hp e v _ j gn hT).trans A.J.relIndex_self
  have c1 := cuspSet_card_eq_relIndex hp e v _ j₁ gn₁ hT₁
  have i0 := relIndex_ne_zero_of_Op hp l.1
  obtain ⟨c, c2, c3⟩ := exists_ncard_zmod_hom_level_eq_pow (A := evP hp e v (curveWithCusps_le_refl A)) j hT (fun _ => Op_iff_of_Le) gn (r := 2 * g) (Finset.card_pos.1 (by omega)) (by omega) (A₁ := evP hp e v l)
    ⟨⟨l.1.1, l.1.2.1, fun W w _ => l.1.2.2 W w (by simp [e])⟩, rfl⟩
  obtain ⟨c', c4, c5⟩ := exists_ncard_zmod_hom_level_eq_pow (A := evP hp e v l) j₁ hT₁ (fun _ => Op_iff_of_Le) gn₁ (r := 2 * g₁ + T₁.card - 1) (Finset.card_pos.1 (by omega)) (by omega) (curveWithCusps_le_refl _)
  obtain rfl : c = c' := Nat.pow_right_injective le_rfl ((c3 2 two_ne_zero).symm.trans (c5 2 two_ne_zero))
  rw [Subgroup.relIndex_self] at c4
  change c + A₁.J.relIndex A.J = A₁.J.relIndex A.J * _ + 1 at c2
  obtain ⟨d, rfl⟩ : ∃ d, g = d + 1 := ⟨g - 1, by simp at b; omega⟩
  rw [show 2 * (d + 1) - 2 = 2 * d by omega, show 2 * g₁ = 2 * d * A₁.J.relIndex A.J + 2 by
    have : A₁.J.relIndex A.J * (2 * (d + 1)) = 2 * d * A₁.J.relIndex A.J + 2 * A₁.J.relIndex A.J := by ring
    omega]
theorem ev_of : CuspOrbitProperty := ev_holds
end ProPGrothendieck.CurvesOverTowers
