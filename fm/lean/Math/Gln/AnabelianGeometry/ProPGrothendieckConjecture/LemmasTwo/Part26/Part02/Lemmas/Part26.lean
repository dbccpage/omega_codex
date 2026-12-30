import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.MotivicMarkedExtensions.T1.H
open ProPGrothendieck.CurveTowers.T.B (mem_fixedField_iff_forall_action lt_top lt_alg lt_der lt_grp)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {C : Subgroup P}
omit hp [IsTopologicalGroup P] [CompactSpace P] in
theorem lt_mk {d : P} : d ∈ ProPQuotientKernel p C ↔ ∃ m : d ∈ C, ∀ O : Subgroup C, IsOpenNormalOfPrimePowerIndex p O → ⟨d, m⟩ ∈ O :=
  ⟨fun ⟨a, b, e⟩ => ⟨e ▸ a.2, fun O o => by cases e; exact Subgroup.mem_sInf.1 b O o⟩, fun ⟨m, h⟩ => ⟨⟨d, m⟩, Subgroup.mem_sInf.2 h, rfl⟩⟩
omit hp [CompactSpace P] in
theorem proPQuotientKernel_normal [n : C.Normal] : (ProPQuotientKernel p C).Normal := ⟨fun k m u => lt_mk.2 ⟨n.conj_mem _ (lt_mk.1 m).1 u, fun O o => by
  let f : C →* C := (MulAut.conjNormal u : MulAut C).toMonoidHom
  have c : Continuous f := Continuous.subtype_mk (by fun_prop : Continuous fun y : C => u * y.1 * u⁻¹) _
  exact (lt_mk.1 m).2 (O.comap f) ⟨o.1.preimage c, o.2.1.comap _, Subgroup.index_comap_of_surjective O (f := f) (MulAut.conjNormal u : MulAut C).surjective ▸ o.2.2⟩⟩⟩
omit hp [CompactSpace P] in
theorem lt_cl (o : IsOpen (C : Set P)) : IsClosed (ProPQuotientKernel p C : Set P) := by
  rw [ProPQuotientKernel, Subgroup.coe_map]
  refine (C.isClosed_of_isOpen o).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [Subgroup.coe_sInf]
  exact isClosed_biInter fun O h => O.isClosed_of_isOpen h.1
theorem character_eq_one_of_mem_proPQuotientKernel (st : ∀ U : OpenSubgroup P, ∀ O ≤ U, IsOpenNormalOfPrimePowerIndex p (O.toSubgroup.subgroupOf U) → ProPQuotientKernel p O.toSubgroup = ProPQuotientKernel p U.toSubgroup) (o : IsOpen (C : Set P)) (O : OpenSubgroup P) (l : ProPQuotientKernel p C ≤ O) (e : O.toSubgroup →* Multiplicative ℤ_[p]) (c : Continuous e) (d : O.toSubgroup) (m : d.1 ∈ ProPQuotientKernel p C) : e d = 1 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 (C.isClosed_of_isOpen o).isCompact
  have : Nonempty {V : Subgroup C // IsOpenNormalOfPrimePowerIndex p V} := ⟨⊤, isOpen_univ, inferInstance, 0, by simp⟩
  obtain ⟨V, hV⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((O.isOpen.preimage (continuous_subtype_val (p := (· ∈ C)))).isClosed_compl.isCompact) (fun V : {V : Subgroup C // IsOpenNormalOfPrimePowerIndex p V} => (V.1 : Set C)) (fun V => V.1.isClosed_of_isOpen V.2.1)
    (Set.eq_empty_of_forall_notMem fun a ⟨u, v⟩ => u (l (lt_mk.2 ⟨a.2, fun W w => Set.mem_iInter.1 v ⟨W, w⟩⟩))) fun ⟨A, a1, a2, i, a3⟩ ⟨B, b1, b2, j, b3⟩ => ⟨⟨A ⊓ B, a1.inter b1, inferInstance, by
      have : (A ⊓ B).index ∣ p ^ (i + j) := by
        rw [← Subgroup.relIndex_mul_index (inf_le_right : A ⊓ B ≤ B), Subgroup.inf_relIndex_right, pow_add, ← a3, ← b3]
        exact mul_dvd_mul_right (Subgroup.relIndex_dvd_index_of_normal A B) _
      exact ((Nat.dvd_prime_pow hp.out).1 this).imp fun _ h => h.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  let W : OpenSubgroup P := ⟨V.1.map C.subtype, o.isOpenMap_subtype_val _ V.2.1⟩
  have le : W.toSubgroup ≤ O.toSubgroup := by
    rintro _ ⟨a, u, rfl⟩
    exact by_contra fun n => hV.le (show a ∈ _ from ⟨n, u⟩)
  have q := st ⟨C, o⟩ W (Subgroup.map_subtype_le _) (by
    rw [show W.toSubgroup.subgroupOf C = V.1 from Subgroup.comap_map_eq_self_of_injective C.subtype_injective _]; exact V.2)
  exact continuous_hom_eq_one_on_kn W.isOpen (e.comp (Subgroup.inclusion le)) (c.comp (continuous_subtype_val.subtype_mk _)) ⟨d, Subgroup.map_subtype_le _ (q.ge m)⟩ (q.ge m)
theorem lt_co (H : OpenSubgroup P) : IsOpen (H.toSubgroup.normalCore : Set P) :=
  have := H.toSubgroup.finiteIndex_of_finite_quotient
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)
end
open Polynomial in
theorem derivation_eq_zero_of_isAlgebraic_adjoin {F : Type} [Field F] [Algebra (Qb p) F] (E : Derivation (Qb p) F F) {x : F} (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (h : E x = 0) : E = 0 := Derivation.ext fun a => by
  have z : ∀ m : (Qb p)⟮x⟯, E m = 0 := fun m => adjoin_induction _ (s := {x}) (p := fun z _ => E z = 0) (fun _ u => by rw [u]; exact h) E.map_algebraMap (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun _ _ a => by rw [E.leibniz_inv, a, smul_zero])
    (fun _ _ _ _ a b => by rw [E.leibniz, a, b, smul_zero, smul_zero, add_zero]) m.2
  let E' : Derivation (Qb p)⟮x⟯ F F := .mk' ⟨⟨E, map_add E⟩, fun m y => by simp [Algebra.smul_def, z]⟩ E.leibniz
  have := E'.map_aeval (minpoly _ a) a
  have cz : CharZero (Qb p)⟮x⟯ := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  rw [minpoly.aeval, map_zero, smul_eq_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((Algebra.IsSeparable.isSeparable _ a).aeval_derivative_ne_zero (minpoly.aeval _ a))
variable {X : Fr p} {N : Subfield X.T.KK}
theorem lt_no (md : X.IsModelOverPadicField N) {σ : RingAut X.T.KK} (h : ∀ a ∈ N, σ a = a) (d : X.P) : ∃ d', X.T.af d' = σ⁻¹ * X.T.af d * σ := by
  obtain ⟨-, ⟨B, hB⟩, ad, -⟩ := md
  have c : ∀ a : Qb p, ∃ b, σ (algebraMap _ _ a) = algebraMap _ _ b := fun a => by_contra fun n => transcendental_of_ne_algebraMap₂ (fun b e => n ⟨b, e⟩) (
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).ringHom_of_comp_eq (algebraMap ℚ_[p] (Qb p)) ((σ : X.T.KK →+* X.T.KK).comp (algebraMap _ _)) (RingHom.injective _)
      (RingHom.ext fun t => (h _ (hB ▸ Subfield.subset_closure (.inr ⟨t, rfl⟩))).symm))
  refine (exists_mem_closed_subgroup_eq_of_fixes X.T.lin.2 ⊤ isClosed_univ _ fun z m => ?_).imp fun _ a => a.2
  refine (RingEquiv.symm_apply_eq σ).2 (adjoin_induction _ (p := fun z _ => X.T.af d (σ z) = σ z) (fun a u => ?_) (fun a => ?_) (fun _ _ _ _ a b => by rw [map_add, map_add, a, b]) (fun _ _ a => by rw [map_inv₀, map_inv₀, a])
    (fun _ _ _ _ a b => by rw [map_mul, map_mul, a, b]) (ad.ge ((tower_mem_fixedField_iff X.T _ _).2 m)))
  · rw [h a u, (tower_mem_fixedField_top_iff X.T _).1 (ad.le (subset_adjoin _ _ u))]
  · obtain ⟨b, e⟩ := c a
    rw [e, X.T.lin.1]
theorem exists_subgroup_eq_inertialCentralizingMaps (md : X.IsModelOverPadicField N) (K : Subgroup X.P) (B : Set (Qb p)) : ∃ Z : Subgroup (RingAut X.T.KK), (Z : Set _) = InertialCentralizingMaps X N K B := ⟨⟨⟨⟨InertialCentralizingMaps X N K B, fun {σ τ} a b => ⟨fun z m => by rw [RingAut.mul_apply, b.1 z m, a.1 z m],
    fun z m => by rw [RingAut.mul_apply, b.2.1 z m, a.2.1 z m], fun d => let ⟨k, u, e⟩ := b.2.2 d; let ⟨k', u', e'⟩ := a.2.2 (d * k); ⟨k * k', mul_mem u u', by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc, mul_assoc]⟩⟩⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun d => ⟨1, one_mem _, by simp⟩⟩, fun {σ} a => ⟨fun z m => (RingEquiv.symm_apply_eq σ).2 (a.1 z m).symm, fun z m => (RingEquiv.symm_apply_eq σ).2 (a.2.1 z m).symm, fun d => by
      obtain ⟨d', e⟩ := lt_no md a.1 d
      obtain ⟨k, u, f⟩ := a.2.2 d'
      obtain rfl : d = d' * k := X.T.inj (mul_right_cancel (b := σ) (by rw [← f, e]; group))
      exact ⟨k⁻¹, inv_mem u, by rw [mul_inv_cancel_right, e]; group⟩⟩⟩, rfl⟩
theorem circle_derivation_eq_smul {w D Φ H S b n} (md : X.IsModelOverPadicField N) (q : IsCircleWithCoordinate X w D N Φ H S b n) : S ∈ fx (Qb p) X.T.af ⊤ ∧ ∃ u ∈ fx (Qb p) X.T.af ⊤, u ≠ 0 ∧ D = u • X.D := by
  obtain ⟨g, d1, pn, m, ⟨b', ω, e, o, l⟩, -⟩ := q
  have b0 : b ≠ 0 := fun z => by
    rw [z, div_zero, zero_sub, norm_neg, (pow_eq_one_iff_of_nonneg (norm_nonneg ω) fun z : n = 0 => pn (z ▸ dvd_zero p)).1 (by rw [← norm_pow, o.pow_eq_one, norm_one])] at l
    exact lt_irrefl _ l
  have s : S ∈ fx (Qb p) X.T.af ⊤ := by simpa [b0] using (fx (Qb p) X.T.af ⊤).smul_mem (md.2.2.1.le (subset_adjoin _ _ m)) (x := b⁻¹)
  have k : D = D X.x • X.D := sub_eq_zero.1 (derivation_eq_zero_of_isAlgebraic_adjoin _ (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_coordinate X)) (by simp [X.gd.2.2.1]))
  have e1 : D X.x * X.D S = 1 := by rw [← d1]; exact (congrArg (fun E : Derivation _ _ _ => E S) k).symm
  exact ⟨s, D X.x, eq_inv_of_mul_eq_one_left e1 ▸ inv_mem (X.gd.2.2.2.1.2.2.2.2 S s).1, left_ne_zero_of_mul_eq_one e1, k⟩
set_option maxHeartbeats 800000 in
theorem lt_of (st : ST) (sm : H.InertiaFieldSmooth) : LocalTowerFormsPass := by
  rintro p _ X ζ N Φ c₀ H hζ ph - w D S b n I B mq hI - -
  obtain ⟨-, u, mu, u0, rfl⟩ := circle_derivation_eq_smul ph.1 mq
  obtain ⟨I', e', ci, pr, -⟩ := sm p X w S mq.1
  obtain rfl : I' = I := SetLike.coe_injective (e'.trans hI.symm)
  have oc := lt_co H
  have nK := proPQuotientKernel_normal (p := p) (C := H.toSubgroup.normalCore)
  have cK := lt_cl (p := p) oc
  have ki := character_eq_one_of_mem_proPQuotientKernel (fun U => (st p X U).2.1) oc
  generalize ProPQuotientKernel p H.toSubgroup.normalCore = K at nK cK ki
  have : CompactSpace I' := isCompact_iff_compactSpace.1 ci.isCompact
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨F, hF⟩ : ∃ F, F = fx (Qb p) X.T.af K := ⟨_, rfl⟩
    have mF : ∀ z, z ∈ F ↔ ∀ d ∈ K, X.T.af d z = z := fun z => hF ▸ tower_mem_fixedField_iff X.T K z
    have st : ∀ (d : I') (a : F), X.T.af d a ∈ F := fun d a => (mF _).2 fun k m => by
      have := (mF _).1 a.2 _ (nK.conj_mem k m d.1⁻¹)
      rw [inv_inv, map_mul, map_mul, map_inv, RingAut.mul_apply, RingAut.mul_apply] at this
      exact (RingEquiv.symm_apply_eq _).1 this
    have iv : ∀ (d : I') (a : X.T.KK), X.T.af (d⁻¹ : I') (X.T.af d a) = a := fun d a => by rw [← RingAut.mul_apply, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, RingAut.one_apply]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : I' →* RingAut F, ∀ d a, (ρ d a).1 = X.T.af d a := ⟨MonoidHom.mk' (fun d => ⟨⟨fun a => ⟨_, st d a⟩, fun a => ⟨_, st d⁻¹ a⟩, fun a => Subtype.ext (iv d a), fun a => Subtype.ext (by simpa using iv d⁻¹ a)⟩,
      fun a b => Subtype.ext (map_mul (X.T.af d) a.1 b.1), fun a b => Subtype.ext (map_add (X.T.af d) a.1 b.1)⟩) fun a b => RingEquiv.ext fun z => Subtype.ext (show X.T.af (a.1 * b.1) z = X.T.af a (X.T.af b z) by rw [map_mul]; rfl), fun _ _ => rfl⟩
    obtain ⟨_, _, op⟩ := lt_top ρ fun a => by
      simp only [Subtype.ext_iff, hρ]
      exact (X.T.lin.2 a.1).preimage continuous_subtype_val
    have lin : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin (Qb p) (QuotientGroup.kerLift ρ) := ⟨fun g c => QuotientGroup.induction_on g fun d => Subtype.ext ((hρ d _).trans (X.T.lin.1 d c)), op⟩
    have hx' := (tower_mem_fixedField_top_iff X.T _).1 X.gd.2.2.2.1.1.1
    let x' : F := ⟨X.x, (mF _).2 fun d _ => hx' d⟩
    obtain ⟨D', hD'⟩ := lt_der (u • X.D) F fun a m => (mF _).2 fun k o => by rw [Derivation.smul_apply, smul_eq_mul, map_mul, (tower_mem_fixedField_top_iff X.T _).1 mu, ← derivation_action_comm₂, (mF _).1 m k o]
    obtain ⟨Z₀, hZ⟩ := exists_subgroup_eq_inertialCentralizingMaps ph.1 K B
    obtain ⟨Γ, hΓ⟩ := lt_grp F.val Z₀
    let Z : T.L.Su p :=
      { Q := I' ⧸ ρ.ker, nn _ := 2, odd := X.odd, sf _ := le_rfl
        pro V := by
          rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective ρ.ker)]
          exact pr ⟨_, V.isOpen.preimage QuotientGroup.continuous_mk⟩ }
    let T' : T.L.LocalGaloisTower (Qb p) Z.Q :=
      { KK := F, af := QuotientGroup.kerLift ρ, lin := lin, inj := QuotientGroup.kerLift_injective ρ
        alg := ⟨x', (mem_fixedField_iff_forall_action lin _ _).2 fun g _ => QuotientGroup.induction_on g fun d => Subtype.ext ((hρ d _).trans (hx' d)), lt_alg F.val x' (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_coordinate X))⟩ }
    exact ⟨{ Y := Z, T := T', π := QuotientGroup.mk' _, ι := F.val, v := w.comp F.val.toRingHom.injective, D' := D', Γ := Γ
             ok := ⟨QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _, (fieldRange_val F).trans hF, fun a => ⟨fun d => hρ d a, rfl, hD' a⟩, hZ ▸ hΓ⟩ }⟩
  obtain ⟨c1, c2, c3, c4, -⟩ := c.ok
  have rg : ∀ z, z ∈ fx (Qb p) X.T.af K ↔ ∃ a, c.ι a = z := fun z => by rw [← c3]; rfl
  have ke : ∀ d, c.π d = 1 → d.1 ∈ K := fun d e => by
    obtain ⟨k, m, f⟩ := exists_mem_closed_subgroup_eq_of_fixes X.T.lin.2 K cK (X.T.af d) fun z hz => by
      obtain ⟨a, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff X.T _ z).2 hz)
      rw [← (c4 a).1, e, map_one, RingAut.one_apply]
    exact X.T.inj f ▸ m
  refine ⟨c2.forall.2 fun d a h => ?_, SetLike.ext fun z => ⟨?_, fun m => ?_⟩, fun O e O' kl ce₀ hO => ?_⟩
  · rw [(c4 _).2.1, map_sub, (c4 a).1]
    exact hI.le d.2 _ ((c4 a).2.1 ▸ h)
  · rintro ⟨a, m, rfl⟩
    exact (tower_mem_fixedField_iff X.T _ _).2 (sup_le (c := (MulAction.stabilizer _ (c.ι a)).comap X.T.af) (fun d o => ((c4 a).1 ⟨d, o⟩).symm.trans (congrArg c.ι ((mem_fixedField_iff_forall_action c.T.lin _ _).1 m _ trivial)))
      fun d o => (tower_mem_fixedField_iff X.T _ _).1 ((rg _).2 ⟨a, rfl⟩) d o)
  · rw [tower_mem_fixedField_iff] at m
    obtain ⟨a, rfl⟩ := (rg z).1 ((tower_mem_fixedField_iff X.T _ _).2 fun d o => m d (Subgroup.mem_sup_right o))
    exact ⟨a, (mem_fixedField_iff_forall_action c.T.lin _ _).2 (c2.forall.2 fun d _ => c.ι.injective (((c4 a).1 d).trans (m d (Subgroup.mem_sup_left d.2)))), rfl⟩
  have kh : c.π.ker ≤ O.toSubgroup.subgroupOf I' := fun d o => kl (ke d o)
  have mO : ∀ d, d ∈ O.toSubgroup.subgroupOf I' ↔ c.π d ∈ O' := fun d => by rw [hO, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self kh]
  let j : O.toSubgroup.subgroupOf I' →* O.toSubgroup := (I'.subtype.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2
  obtain ⟨e', ce, he⟩ := A.P.exists_continuous_hom_descend c1 c2 (O.isClosed.preimage continuous_subtype_val) mO (e.comp j) (ce₀.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) fun d o => ki O kl e ce₀ _ (ke _ o)
  have on : ∀ d' : O', ∃ d : O.toSubgroup.subgroupOf I', d'.1 = c.π d := fun d' => (c2 d').elim fun d o => ⟨⟨d, (mO d).2 (o ▸ d'.2)⟩, o.symm⟩
  have km : ∀ m y, Km X.T ζ e m y → ∃ y', c.ι y' = y ∧ T.L.Km c.T ζ e' m y' := fun m y h => by
    obtain ⟨a, rfl⟩ := (rg y).1 ((tower_mem_fixedField_iff X.T _ _).2 fun d o => (h.2 ⟨d, kl o⟩).trans (by rw [ki O kl e ce₀ _ o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simp), pow_zero, one_smul]))
    refine ⟨a, rfl, fun o => h.1 (by rw [o, map_zero]), fun d' => c.ι.injective ?_⟩
    obtain ⟨d, o⟩ := on d'
    show c.ι _ = c.ι _
    rw [he d d' o, o, (c4 a).1, map_smul]
    exact h.2 (j d)
  refine ⟨hO ▸ A.P.isOpen_map_of_ker_le c1 c2 (O.comap I'.subtype continuous_subtype_val) kh, by rw [hO, Subgroup.index_map_eq _ c2 kh]; rfl, exists_kummer_root_of_isPrimitiveRoot hζ ce₀, e', ce,
    fun d d' h a b => (he ⟨d, show d.1 ∈ O from b ▸ h.2⟩ d' a).trans (congrArg e (Subtype.ext b.symm)), km, fun ξ ρ ld => ?_⟩
  obtain ⟨m₀, h₀⟩ := ld.2.exists
  obtain ⟨y₀, k₀⟩ := exists_kummer_root_of_isPrimitiveRoot hζ ce₀ m₀
  obtain ⟨a₀, rfl, -⟩ := km _ _ k₀
  have im : ∀ (m : ℕ) a, c.ι (p ^ m * c.D' a / a) = p ^ m * (u • X.D) (c.ι a) / c.ι a := fun m a => by rw [map_div₀, map_mul, map_pow, map_natCast, (c4 a).2.2]
  have l₀ := h₀ _ k₀
  obtain ⟨Y, ι, cι, iι, rι, lw⟩ := exists_local_inertia_pullbackTower O sm hζ mq.1
  have sc : ∀ (m : ℕ) y, w (p ^ m * X.D y / y - ξ / u) < ρ / w u ↔ w (p ^ m * (u • X.D) y / y - ξ) < ρ := fun m y => by
    rw [lt_div_iff₀ (w.pos u0), ← map_mul, Derivation.smul_apply, smul_eq_mul, sub_mul, div_mul_cancel₀ _ u0]
    ring_nf
  have L := leafData_pullbackTower (V := ⊤) (e := e) (e' := (e.comp ι).comp (Subgroup.subtype _)) (fun d => ⟨(ι d).2, rfl⟩) lw isOpen_univ ⟨ce₀, ld.2.mono fun m a y k => (sc m y).2 (a y k)⟩
  refine ⟨_, (im m₀ a₀).symm ▸ l₀, ce, L.2.mono fun m h y' hy => ?_⟩
  have g := (sc m _).1 (h (c.ι y') ⟨(map_ne_zero _).2 hy.1, fun d => by
    let d₁ : O.toSubgroup.subgroupOf I' := ⟨⟨ι d, hI.ge ((rι _).2 ⟨d, rfl⟩)⟩, (ι d).2⟩
    have := congrArg c.ι (hy.2 ⟨_, (mO _).1 d₁.2⟩)
    rwa [(c4 _).1, map_smul, he d₁ _ rfl] at this⟩)
  rw [(c4 _).2.1, map_sub, im, im, ← sub_sub_sub_cancel_right _ _ ξ]
  exact (val_sub_le_max mq.1.1 _ _).trans_lt (max_lt g l₀)
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
