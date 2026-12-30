import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ContinuityOfReductions

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField

theorem exists_index_eq_prime_pow_of_op_top_eq_bot {p : ℕ} [hp : Fact p.Prime] {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N] (h : ProPResidual₃ p (⊤ : Subgroup N) = ⊥) (U : Subgroup N)
    (u : IsOpen (U : Set N)) : ∃ e, U.index = p ^ e := by
  have : CompactSpace (⊤ : Subgroup N) := isCompact_iff_compactSpace.1 isCompact_univ
  let T := {W : Subgroup (⊤ : Subgroup N) | W.Normal ∧ IsOpen (W : Set (⊤ : Subgroup N)) ∧ ∃ e, W.index = p ^ e}
  have : Nonempty T := ⟨⊤, inferInstance, isOpen_univ, 0, by simp⟩
  have h' : sInf T = ⊥ := (map_eq_bot_iff_of_injective _ (subtype_injective _)).1 h
  have c : IsCompact ((U.subgroupOf ⊤ : Set (⊤ : Subgroup N))ᶜ) := (u.preimage continuous_subtype_val).isClosed_compl.isCompact
  obtain ⟨⟨W, w1, w2, e, he⟩, w⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (c) (fun W : T => (W.1 : Set (⊤ : Subgroup N))) (fun W => W.1.isClosed_of_isOpen W.2.2.1)
    (Set.eq_empty_of_forall_notMem fun x m => m.1 (by
      have : x ∈ sInf T := Subgroup.mem_sInf.2 fun W w => Set.mem_iInter.1 m.2 ⟨W, w⟩
      rw [h', Subgroup.mem_bot] at this
      exact this ▸ one_mem _)) (by
      rintro ⟨A, a1, a2, a, a3⟩ ⟨B, b1, b2, b, b3⟩
      refine ⟨⟨A ⊓ B, inferInstance, a2.inter b2, ?_⟩, Set.inter_subset_left, Set.inter_subset_right⟩
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (a3 ▸ relIndex_dvd_index_of_normal A B)
      exact ⟨i + b, by rw [← relIndex_mul_index (inf_le_right : A ⊓ B ≤ B), inf_relIndex_right, hi, b3, pow_add]⟩)
  have l : W ≤ U.subgroupOf ⊤ := fun x m => by_contra fun o => w.le ⟨o, m⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (he ▸ index_dvd_of_le l)
  exact ⟨i, by rw [← hi, ← relIndex_top_right]; rfl⟩

theorem pj_of_fe {p : ℕ} [Fact p.Prime] {E I : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (Γ : Subgroup E) (x : I → E) (h : AbsoluteGenusZero.IsFreeProPOn p Γ x) : ProjectiveWithCharacterBasis Γ p := by
  intro N _ _ _ r o rc rr
  have : MeasureValuedCocycles.Pf N := {}
  subst rr
  have : CompactSpace r.range := isCompact_iff_compactSpace.1 (isCompact_range rc)
  have : MeasureValuedCocycles.Pf r.range := {}
  choose v hv using h.1
  obtain ⟨σ, ⟨s1, s2⟩, -⟩ := AbsoluteGenusZero.fp_holds p E N I _ x v (fun U => exists_index_eq_prime_pow_of_op_top_eq_bot o _ U.isOpen) h
  have r1 : Continuous r.rangeRestrict := rc.subtype_mk _
  have := (AbsoluteGenusZero.fp_holds p E r.range I _ x (fun i => ⟨x i, h.1 i⟩) (fun U => by
    rw [← index_comap_of_surjective _ r.rangeRestrict_surjective]
    exact exists_index_eq_prime_pow_of_op_top_eq_bot o _ (U.isOpen.preimage r1)) h).unique (y₁ := r.rangeRestrict.comp σ) (y₂ := .id _)
    ⟨r1.comp s1, fun i y e => Subtype.ext (by rw [MonoidHom.comp_apply, s2 i y e]; exact hv i)⟩ ⟨continuous_id, fun i y e => Subtype.ext e⟩
  exact ⟨σ, s1, fun u => congrArg Subtype.val (DFunLike.congr_fun this u)⟩

theorem isLocallyConstant_of_comp_surjective {G E X : Type} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace E] [T2Space E] {h : G → E} (c : Continuous h) (s : Function.Surjective h) {t : E → X}
    (l : IsLocallyConstant (t ∘ h)) : IsLocallyConstant t := fun A => (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 (l A)

theorem fe_image_of_existsUnique_hom_to_pGroup {p : ℕ} {G E I : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [T2Space E] {Γ : Subgroup E} (h : G →* Γ) (c : Continuous h)
    (s : Function.Surjective h) (a : I → G) (f : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : I → P, ∃! t : G →* P, IsLocallyConstant t ∧ h.ker ≤ t.ker ∧ t ∘ a = α) :
    AbsoluteGenusZero.IsFreeProPOn p Γ fun i => h (a i) := by
  refine ⟨fun i => (h (a i)).2, fun D _ _ d v => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3⟩, t4⟩ := f D d v
  have k := h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨t, t2⟩
  refine ⟨_, ⟨isLocallyConstant_of_comp_surjective c s (by convert t1 using 1; exact funext k), fun i y e => ?_⟩, fun u hu => MonoidHom.ext (s.forall.2 fun g => ?_)⟩
  · rw [show y = h (a i) from Subtype.ext e, k]
    exact congrFun t3 i
  · exact (DFunLike.congr_fun (t4 (u.comp h) ⟨hu.1.comp_continuous c, fun z m => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, m, map_one], funext fun i => hu.2 i _ rfl⟩) g).trans (k g).symm

theorem profinite_of_continuous_surjective {G E : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : G →* E) (jc : Continuous j)
    (js : Function.Surjective j) : MeasureValuedCocycles.Pf E := by
  have := js.compactSpace jc
  obtain ⟨F, _, _, _, φ, -, φk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq j.ker inferInstance (isClosed_eq jc continuous_const)
  obtain ⟨f, fc, hf⟩ := exists_continuous_factor_of_ker_le₃ j φ.toMonoidHom jc js φ.continuous φk.ge
  have : TotallyDisconnectedSpace E := ⟨isTotallyDisconnected_of_image fc.continuousOn ((injective_iff_map_eq_one f).2 (js.forall.2 fun s h => φk.le ((hf s).symm.trans h)))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact {}

theorem transcendental_coordinate₂ (K : Type) [Field K] : Transcendental K (tt K) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc K) (RatFuncAlgebraicClosure₃ K)).injective).2 RatFunc.transcendental_X

theorem isAlgebraic_adjoin_tt_om (K : Type) [Field K] : Algebra.IsAlgebraic K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := by
  let f := IsScalarTower.toAlgHom K (RatFunc K) (RatFuncAlgebraicClosure₃ K)
  have m : ∀ c, f c ∈ K⟮tt K⟯ := fun c => by
    have : K⟮(RatFunc.X : RatFunc K)⟯ ≤ K⟮tt K⟯.comap f := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K (tt K))
    exact this (RatFunc.adjoin_X (K := K) ▸ IntermediateField.mem_top)
  let _ : Algebra (RatFunc K) K⟮tt K⟯ := (f.toRingHom.codRestrict K⟮tt K⟯ m).toAlgebra
  have : IsScalarTower (RatFunc K) K⟮tt K⟯ (RatFuncAlgebraicClosure₃ K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := RatFunc K) _

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₆ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (y : Ω) : V.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ V := by
  rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or]

theorem exists_root_valuation_sub_lt_one {F Ω : Type} [Field F] [IsAlgClosed F] [Field Ω] (ι : F →+* Ω) (V : ValuationSubring Ω) {n : ℕ} (n0 : n ≠ 0) (c : F) {ρ : Ω}
    (h : V.valuation (ρ ^ n - ι c) < 1) : ∃ α, α ^ n = c ∧ V.valuation (ρ - ι α) < 1 := by
  by_contra! o
  have e := congrArg (eval₂RingHom ι ρ) ((IsAlgClosed.splits (X ^ n - C c)).eq_prod_roots_of_monic (monic_X_pow_sub_C c n0))
  rw [map_multiset_prod, Multiset.map_map, map_sub, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C] at e
  rw [e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun z m => ?_)
  obtain ⟨α, a, rfl⟩ := Multiset.mem_map.1 m
  have := o α (by simpa [sub_eq_zero] using (mem_roots'.1 a).2)
  simpa using this

theorem exists_compatible_pow_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} (p0 : 0 < p) (z : Ω) : ∃ ρ : ℕ → Ω, (∀ n, ρ n ^ p ^ n = z) ∧ ∀ n, ρ (n + 1) ^ p = ρ n := by
  choose f hf using fun y : Ω => IsAlgClosed.exists_pow_nat_eq y p0
  refine ⟨fun n => f^[n] z, fun n => ?_, fun n => by simp only [Function.iterate_succ_apply', hf]⟩
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ' p n, pow_mul, Function.iterate_succ_apply', hf] using ih

theorem isLocallyConstant_algEquiv_apply₅ {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (z : Ω) : IsLocallyConstant fun s : Ω ≃ₐ[L] Ω => s z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun s => ⟨_, (stabilizer_isOpen_of_isIntegral (K := L) z).preimage (continuous_const_mul s⁻¹), ?_, fun t m => ?_⟩
  · simp
  · have : s⁻¹ (t z) = z := m
    conv_rhs => rw [← this]
    simp

section
variable {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E]
  {e : K →+* Qb p} {ι : Qb p →+* Ω} {j : (Ω ≃ₐ[L] Ω) →* E} {q : E →* G0 p}

theorem units_eq_of_map_eq {a b : (Qb p)ˣ} (h : ι a = ι b) : a = b := Units.ext (ι.injective h)

theorem exists_kummer_isCrossedMap [T2Space E] [Algebra.IsAlgebraic L Ω] [CompactSpace (Ω ≃ₐ[L] Ω)] (o : IsActionOnConstants e ι j q) (jc : Continuous j) (js : Function.Surjective j) {ρ : Ω} {n : ℕ} (n0 : n ≠ 0) (r0 : ρ ≠ 0)
    (m : ρ ^ n ∈ L) (k : ∀ s ∈ j.ker, s ρ = ρ) : ∃ κ : E → (Qb p)ˣ, (∀ s, ι (κ (j s)) = s ρ / ρ) ∧ IsCrossedMap₂ q κ ∧ ∀ y, κ y ^ n = 1 := by
  have a : ∀ s : Ω ≃ₐ[L] Ω, (s ρ / ρ) ^ n = 1 := fun s => by
    rw [div_pow, ← map_pow, show s (ρ ^ n) = ρ ^ n from s.commutes ⟨_, m⟩, div_self (pow_ne_zero _ r0)]
  have b : ∀ y, ∃ z : (Qb p)ˣ, ∀ s, j s = y → ι z = s ρ / ρ := js.forall.2 fun s => by
    obtain ⟨z, hz⟩ := (o.2.1 (s ρ / ρ)).2 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0) (a s ▸ isAlgebraic_one))
    refine ⟨Units.mk0 z fun z0 => ?_, fun t h => hz.trans ?_⟩
    · rw [z0, map_zero] at hz
      exact div_ne_zero ((map_ne_zero s).2 r0) r0 hz.symm
    · have := congrArg s (k (s⁻¹ * t) (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]))
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
      rw [this]
  choose κ hκ using b
  have h : ∀ s, ι (κ (j s)) = s ρ / ρ := fun s => hκ _ s rfl
  refine ⟨κ, h, ⟨isLocallyConstant_of_comp_surjective jc js (IsLocallyConstant.desc _ (fun z : (Qb p)ˣ => ι z) ?_ fun _ _ => units_eq_of_map_eq), js.forall₂.2 fun s t => units_eq_of_map_eq (ι := ι) ?_⟩, js.forall.2 fun s => units_eq_of_map_eq (ι := ι) ?_⟩
  · convert (isLocallyConstant_algEquiv_apply₅ (L := L) ρ).comp (· / ρ) using 1
    exact funext h
  · rw [← map_mul, h, Units.val_mul, map_mul, h]
    refine Eq.trans ?_ (congrArg _ (o.2.2.2.1 s (κ (j t))).symm)
    rw [h, map_div₀, AlgEquiv.mul_apply, mul_comm, div_mul_div_cancel₀ ((map_ne_zero s).2 r0)]
  · rw [Units.val_pow_eq_pow_val, map_pow, h, a, Units.val_one, map_one]

theorem apply_root_eq_kummer_mul (o : IsActionOnConstants e ι j q) {ρ : Ω} (r0 : ρ ≠ 0) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) {α z : Qb p} (h : V.valuation (ρ - ι α) < 1) {s : Ω ≃ₐ[L] Ω} (k : SurfaceActionWeightCriterion.PreservesValuationSubring₃ s V)
    (hz : ι z = s ρ / ρ) : q (j s) α = z * α := by
  have h1 : V.valuation (s (ρ - ι α)) < 1 := by rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem₆, ← map_inv₀, k, map_eq_zero, ← valuation_lt_one_iff_eq_zero_or_inv_notMem₆]
  have h2 : V.valuation (ι z * (ρ - ι α)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (v.2 _ ((o.2.1 _).1 ⟨z, rfl⟩)))).trans_lt h
  have h3 := V.valuation.map_sub_lt h2 h1
  rw [show ι z * (ρ - ι α) - s (ρ - ι α) = ι (q (j s) α - z * α) by
    rw [map_sub, map_sub, map_mul, o.2.2.2.1, mul_sub, hz, div_mul_cancel₀ _ r0]
    ring, valuation_lt_one_iff_eq_zero_or_inv_notMem₆, ← map_inv₀, map_eq_zero, sub_eq_zero] at h3
  exact h3.resolve_right fun n => n (v.2 _ ((o.2.1 _).1 ⟨_, rfl⟩))

theorem geometricGroup_eq_comap_ker (o : IsActionOnConstants e ι j q) : Ge L = q.ker.comap j := le_antisymm (map_le_iff_le_comap.1 o.2.2.2.2.1.ge) fun s h => (_root_.mem_fixingSubgroup_iff _).2 fun y m => by
  obtain ⟨z, rfl⟩ := (o.2.1 y).2 m
  exact (o.2.2.2.1 s z).symm.trans (by rw [show q (j s) = 1 from h]; rfl)
end

theorem kummerAction_of_free_proP : NormalClosedSubgroupCover → PuncturedLineFreeProP → LinearFactorRootsInTower → KummerCocyclesExist := by
  intro pg fr kb p hp k _ _ _ S e ι q p2 _ o
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero k⟮tt k⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have al := isAlgebraic_adjoin_tt_om k
  have : IsAlgClosure k⟮tt k⟯ (RatFuncAlgebraicClosure₃ k) := ⟨inferInstance, al⟩
  have : IsGalois k⟮tt k⟯ (RatFuncAlgebraicClosure₃ k) := {}
  have : MeasureValuedCocycles.Pf (Au k) := {}
  obtain ⟨n1, n2, -⟩ := pg p k _ _ S p2 ⟨e.toRingHom⟩ (transcendental_coordinate₂ k) al (pb S) (monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b).ne_zero
  obtain ⟨a, fr⟩ := fr p k _ _ S p2 ⟨e.toRingHom⟩ (transcendental_coordinate₂ k) al
  have kb := kb p k _ _ S p2 ⟨e.toRingHom⟩ (transcendental_coordinate₂ k) al
  have : IsClosed ((PuncturedLineProPKernel p (tt k) (pb S)).normalCore : Set (Au k)) := (normalCore_eq_self (PuncturedLineProPKernel p (tt k) (pb S))).symm ▸ n2
  have jk : (mq p (pb S)).ker = PuncturedLineProPKernel p (tt k) (pb S) := (QuotientGroup.ker_mk' _).trans (normalCore_eq_self _)
  have jc : Continuous (mq p (pb S)) := QuotientGroup.continuous_mk
  have js : Function.Surjective (mq p (pb S)) := QuotientGroup.mk_surjective
  generalize mq p (pb S) = j at *
  have := profinite_of_continuous_surjective j jc js
  have : CompactSpace (Ge k⟮tt k⟯) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (geometricGroup_eq_comap_ker o ▸ isClosed_eq (o.1.comp jc) continuous_const))
  let h : Ge k⟮tt k⟯ →* q.ker := (j.comp (Subgroup.subtype _)).codRestrict _ fun s => (geometricGroup_eq_comap_ker o).le s.2
  have hc : Continuous h := (jc.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective h := fun u => let ⟨s, m, c⟩ := o.2.2.2.2.1.le u.2; ⟨⟨s, m⟩, Subtype.ext c⟩
  have hk : (PuncturedLineProPKernel p (tt k) (pb S)).subgroupOf _ = h.ker :=
    Subgroup.ext fun s => ⟨fun m => Subtype.ext (jk.ge m), fun m => jk.le (congrArg Subtype.val m)⟩
  rw [hk] at fr
  refine ⟨pj_of_fe _ _ (fe_image_of_existsUnique_hom_to_pGroup h hc hs a fr), ?_⟩
  choose ρ r1 r2 using fun b : S => exists_compatible_pow_roots hp.out.pos (tt k - algebraMap k (RatFuncAlgebraicClosure₃ k) b)
  have pn : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero n hp.out.ne_zero
  have r0 : ∀ b n, ρ b n ≠ 0 := fun b n z => transcendental_coordinate₂ k (by
    have := r1 b n
    rw [z, zero_pow (pn n), eq_comm, sub_eq_zero] at this
    exact this ▸ isAlgebraic_algebraMap _)
  choose κ k1 k2 k3 using fun b n => exists_kummer_isCrossedMap o jc js (pn n) (r0 b n) (r1 b n ▸ sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
    fun s m => (kb n (ρ · n) (r1 · n)).1 b s (jk.le m)
  refine ⟨κ, fun n => ⟨fun b => ⟨(k2 b n).1.comp_continuous continuous_subtype_val, js.forall.2 fun s m => ⟨by simpa using k3 b 0 (j s), units_eq_of_map_eq (ι := ι) ?_, fun v _ => ?_⟩⟩, fun f f1 f2 => ?_⟩,
    fun b n => ⟨k2 b n, k3 b n, fun x V G s x1 v c => ?_⟩⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, k1, k1, div_pow, ← map_pow, r2]
  · rw [(k2 b n).2, show q (j s) = 1 from m, one_smul]
  · refine (existsUnique_congr fun i => ?_).1 ((kb n (ρ · n) (r1 · n)).2 ((ι : Qb p →* RatFuncAlgebraicClosure₃ k).comp ((Units.coeHom _).comp (f.comp h))) ((f1.comp_continuous hc).comp fun z : (Qb p)ˣ => ι z)
      (hk ▸ fun u m => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, m, map_one, map_one, map_one]) fun u => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_pow, ← map_pow, MonoidHom.comp_apply, f2, map_one, map_one])
    rw [hs.forall]
    refine forall_congr' fun u => ?_
    rw [← Units.val_inj, ← ι.injective.eq_iff, Units.coe_prod, map_prod]
    simp only [Units.val_pow_eq_pow_val, map_pow, ← k1]
    rfl
  · obtain ⟨α, a1, a2⟩ := exists_root_valuation_sub_lt_one ι V (pn n) (x - e.toRingHom b) (ρ := ρ b n) (by rw [r1, map_sub ι, o.2.2.1, sub_sub_sub_cancel_right]; exact v.2)
    refine ⟨Units.mk0 α fun z => x1 ⟨b, b.2, ?_⟩, a1, fun g => ?_⟩
    · rw [z, zero_pow (pn n), eq_comm, sub_eq_zero] at a1
      exact a1.symm
    · obtain ⟨g1, t, t1, t2⟩ := c.2 g
      have := apply_root_eq_kummer_mul o (r0 b n) v.1 a2 t1 (k1 b n t)
      rw [t2, g1] at this
      exact eq_div_iff_mul_eq'.2 (Units.ext this.symm)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
