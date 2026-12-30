import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.NonabelianLevel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements Filter
variable {p : ℕ} [hp : Fact p.Prime]
theorem surface_group_character_eq_one_of_torsion {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {a b : Fin g → G} {x : Fin 0 → G} (h : CurveSurfaceGroup.Pre p a b x) (χ : G →* Multiplicative (ZMod p)) (c : IsLocallyConstant χ)
    {u : G} {k : ℕ} (k0 : k ≠ 0) (e : u ^ k = 1) : χ u = 1 := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p k.succ_ne_zero) (ZMod p)
  choose s hs using ZMod.ringHom_surjective f
  obtain ⟨t, ⟨t0, t1, t2, -⟩, -⟩ := h.2 (Multiplicative (ZMod (p ^ (k + 1)))) (IsPGroup.of_card (n := k + 1) (by simp)) (fun i => .ofAdd (s (χ (a i)).toAdd)) (fun i => .ofAdd (s (χ (b i)).toAdd)) Fin.elim0
    ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators _ _ _).trans (by simp [ProPGrothendieck.rel]))
  have q : f.toAddMonoidHom.toMultiplicative.comp t = χ := (h.2 (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) (χ ∘ a) (χ ∘ b) Fin.elim0 ((ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators _ _ _).trans (by simp [ProPGrothendieck.rel]))).unique
    ⟨t0.comp f.toAddMonoidHom.toMultiplicative, fun i => by rw [MonoidHom.comp_apply, t1]; exact congrArg Multiplicative.ofAdd (hs _),
      fun i => by rw [MonoidHom.comp_apply, t2]; exact congrArg Multiplicative.ofAdd (hs _), fun c => c.elim0⟩ ⟨c, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (t u).toAdd
  have e1 := congrArg (fun y => (t y).toAdd) e
  simp only [map_pow, toAdd_pow, map_one, toAdd_one, ← hm, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at e1
  have d : p ∣ m := by_contra fun n => (Nat.le_of_dvd (Nat.pos_of_ne_zero k0) ((((Nat.Prime.coprime_iff_not_dvd hp.1).2 n).pow_left _).dvd_of_dvd_mul_right e1)).not_gt
    (k.lt_succ_self.trans (Nat.lt_pow_self hp.1.one_lt))
  rw [← q]
  show Multiplicative.ofAdd (f (t u).toAdd) = .ofAdd 0
  rw [← hm, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 d]
theorem exists_zmod_character_ne_one₂ {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal] {e : ℕ} (i : N.index = p ^ e) {x : Γ} (n : x ∉ N) : ∃ (O : Subgroup Γ) (χ : O →* Multiplicative (ZMod p)), N ≤ O ∧ (∃ m, χ ⟨x, m⟩ ≠ 1) ∧
    ∀ t : O, (t.1 ∈ N → χ t = 1) ∧ (χ t ≠ 1 → ∃ j : ℕ, t.1 ^ j * x⁻¹ ∈ N) := by
  have : N.FiniteIndex := ⟨i ▸ pow_ne_zero _ hp.1.ne_zero⟩
  obtain ⟨q, q1, q2⟩ : ∃ q : Γ →* Γ ⧸ N, (∀ y, q y = 1 ↔ y ∈ N) ∧ True := ⟨QuotientGroup.mk' N, QuotientGroup.eq_one_iff, trivial⟩
  have pg : IsPGroup p (Γ ⧸ N) := .of_card i
  let y : Subgroup.zpowers (q x) := ⟨q x, Subgroup.mem_zpowers _⟩
  have hy : ∀ z, z ∈ Subgroup.zpowers y := by rintro ⟨_, m, rfl⟩; exact ⟨m, rfl⟩
  have o : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have d : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf y := by rw [o, ← Subgroup.orderOf_coe]; exact pg.dvd_orderOf (mt (q1 x).1 n)
  have g := monoidHomOfForallMemZpowers_apply_gen hy d
  generalize monoidHomOfForallMemZpowers hy d = χ at g
  refine ⟨_, χ.comp (q.subgroupComap _), fun z m => Subgroup.mem_comap.2 (by rw [(q1 z).2 m]; exact one_mem _), ⟨y.2, fun c => by simpa using g.symm.trans c⟩, fun t => ⟨fun m => ?_, fun c => ?_⟩⟩
  · exact (congrArg χ (Subtype.ext ((q1 _).2 m))).trans χ.map_one
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.2 (hy (q.subgroupComap _ t))
  replace hm : y ^ m = _ := hm
  obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.1 pg (q x)
  rw [MonoidHom.comp_apply, ← hm, map_pow, g, Ne, ← orderOf_dvd_iff_pow_eq_one, o] at c
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := q x) (hr ▸ (((Nat.Prime.coprime_iff_not_dvd hp.1).2 c).pow_left r).symm)
  refine ⟨j, (q1 _).1 ?_⟩
  rw [map_mul, map_pow, show q t.1 = q x ^ m from (congrArg Subtype.val hm).symm, hj, map_inv, mul_inv_cancel]
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
theorem pow_mem_inertiaElements {C} {t : ProPGrothendieck.Ge L} (m : t ∈ klJ L C) (j : ℕ) : t ^ j ∈ klJ L C := by
  obtain ⟨V, a, b, c⟩ := m
  refine ⟨V, a, b, ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    intro z hz
    have := V.valuation.map_add_lt (ih _ ((ProPGroupsOfCurves.mem_valuationSubring_iff_map_mem V (t.1 : Ω →+* Ω) c z).1 hz)) (c z hz)
    rw [pow_succ]
    exact (congrArg V.valuation (sub_add_sub_cancel _ _ _)).symm.trans_lt this
variable [Algebra.IsAlgebraic L Ω]
theorem isClosed_klJ (o : 1 ∈ klJ L ∅) : IsClosed (klJ L ∅) := isClosed_iff_ultrafilter.2 fun t 𝒰 le m => by
  choose! V a _ c using fun s (h : s ∈ klJ L ∅) => h
  let W : ValuationSubring Ω := { carrier := {z | ∀ᶠ s in (𝒰 : Filter (ProPGrothendieck.Ge L)), z ∈ V s}, mul_mem' := fun u v => (Eventually.and u v).mono fun _ h => mul_mem h.1 h.2, one_mem' := .of_forall fun _ => one_mem _, add_mem' := fun u v => (Eventually.and u v).mono fun _ h => add_mem h.1 h.2, zero_mem' := .of_forall fun _ => zero_mem _, neg_mem' := fun u => Eventually.mono u fun _ h => neg_mem h, mem_or_inv_mem' := fun z => Ultrafilter.eventually_or.1 (.of_forall fun s => (V s).mem_or_inv_mem z) }
  have nu : ∀ (V : ValuationSubring Ω) z, V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := fun V z => by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  have k : ∀ z ∈ W, W.valuation (t.1 z - z) < 1 := fun z hz => (nu _ _).2 (or_iff_not_imp_left.2 fun n q => by
    have e : ∀ᶠ s in (𝒰 : Filter (ProPGrothendieck.Ge L)), (t⁻¹ * s).1 z = z := le (((isOpen_stabilizer_algEquiv L z).preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))).mem_nhds (by simp))
    obtain ⟨s, s1, s2, s3, s4⟩ := (e.and (Eventually.and hz (Eventually.and q m))).exists
    have := c s s4 z s2
    rw [show s.1 z = t.1 z from t.1.symm_apply_eq.1 s1, nu] at this
    exact this.elim n (· s3))
  by_cases w : W = ⊤
  · exact (show t = 1 from Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 (((nu _ _).1 (k z (w.ge trivial))).resolve_right (· (w.ge trivial))))) ▸ o
  exact ⟨W, ⟨w, fun z hz => Eventually.mono m fun s h => (a s h).2 z hz⟩, id, k⟩
variable [CharZero K] [IsAlgClosed Ω] (d : Algebra.trdeg K L = 1)
include d
theorem one_mem_inertiaElements_empty : 1 ∈ klJ L ∅ := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨x, -, hx, _⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨V, v, -⟩ := (exists_inertia_moving_root_of_coordinate 2 hx rfl).1 0
  exact ⟨V, ⟨v.1, fun z hz => v.2 z ((isAlgebraic_algebraicClosure_iff_base z).2 hz)⟩, id, by simp⟩
theorem unramified_character_eq_one_of_pow_mem (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (χ : ProPGrothendieck.Ge L →* Multiplicative (ZMod p)) (c : Continuous χ) (z : ∀ t ∈ klJ L ∅, χ t = 1)
    {u : ProPGrothendieck.Ge L} {k : ℕ} (k0 : k ≠ 0) (e : u ^ k ∈ NuS L ∅ {p}) : χ u = 1 := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure (algebraicClosure K Ω) Ω) := charZero_of_injective_algebraMap (algebraMap (algebraicClosure K Ω) _).injective
  have : IsAlgClosed (algebraicClosure (algebraicClosure K Ω) Ω) := IsAlgClosure.isAlgClosed (algebraicClosure K Ω)
  obtain ⟨D, ρ, cv, r1, r2, r0, r3⟩ := exists_curve_over_closed_constants (p := p) f d Set.finite_empty
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨G, _, _, _, _, j, j1, j2, j3⟩ := mvQ (nuS_normal₂ (L := L) (C := ∅) {p}) (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have kk : (j.comp ρ).ker = MaxProPUnramifiedKernel (GeometricFunctionField L) ∅ p := SetLike.ext fun s => (SetLike.ext_iff.1 j3 (ρ s)).trans
    ⟨fun m => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 ((r3 s).2 m) U ⟨u.1, u.2.1, u.2.2.1, fun V a _ => u.2.2.2 V a id⟩, fun m => by
      rw [klP] at m
      exact (klE L ∅ _).ge (klA (J := klJ L ∅) (J' := klJ _ ∅) ρ r1 (fun t ⟨V, v, _, b⟩ => ⟨V, ⟨v.1, fun z hz => v.2 z ((isAlgebraic_algebraicClosure_iff_base z).2 hz)⟩, id, fun z hz => r0 t z ▸ b z hz⟩) m)⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt (GeometricFunctionField L) (C := ∅) ⟨j1.comp r1, j2.comp r2, kk.ge, kk ▸ normal_map_Nu _ _ p⟩
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p _ Ω (GeometricFunctionField L) ∅ ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Set.finite_empty⟩
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  have := SenTheoryCharts.isTorsionFree_of_field_algebra (algebraicClosure K Ω) (algebraicClosure (algebraicClosure K Ω) Ω)
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := (j.comp ρ).comp ψ.toMonoidHom) (ι.map fun i => (i.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom).comp
    (IsAlgClosed.lift : _ →ₐ[algebraicClosure K Ω] algebraicClosure K Ω).toRingHom) gn ⟨(j1.comp r1).comp hψ, (j2.comp r2).comp ψ.surjective, fun γ => by rw [← hN, ← kk]; rfl⟩
  obtain ⟨χ', c1, c2⟩ := hs_via (.id G) j χ continuous_id j1 c j2 fun s m =>
    ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_of_card_eq_pow (n := 1) (by simp) (.id _) (isOpen_discrete _) (klA (J := {1}) (J' := klJ L ∅) χ c z ((klE L ∅ _).le (j3.le m)))
  exact (c2 _ u rfl).symm.trans (surface_group_character_eq_one_of_torsion h χ' ((IsLocallyConstant.iff_continuous _).2 c1) k0 ((map_pow j u k).symm.trans (j3.ge e)))
omit d
theorem powerSurvivesOnCompletedLevel_of_trivialCentraliser (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) : ProPGrothendieck.HyperbolicCurves.PowerSurvivesOnCompletedLevel := (fun (_ : TrivialCentraliserInfiniteImageUp) (_ : TrivialActionPreservesCusps) => by
  intro p _ P K Ω _ _ _ _ _ L _ C _ _ g f d c _ x H M le fM fx
  have := compactSpace_Ge L
  have := isGalois_of_isAlgClosed_of_charZero L
  have : T2Space (Ω ≃ₐ[L] Ω) := krullTopology_t2
  have o1 := one_mem_inertiaElements_empty d
  have nn := proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C (p := p) Fact.out
  obtain ⟨N, ⟨n1, n2, ⟨e, n3⟩, n4⟩, n5⟩ : ∃ N : Subgroup (ProPGrothendieck.Ge L), (N.Normal ∧ IsOpen (N : Set (ProPGrothendieck.Ge L)) ∧ (∃ e, N.index = p ^ e) ∧ NuS L C {p} ≤ N) ∧ ∀ t ∈ klJ L ∅, t * x⁻¹ ∉ N := by
    let I := {N : Subgroup (ProPGrothendieck.Ge L) // N.Normal ∧ IsOpen (N : Set (ProPGrothendieck.Ge L)) ∧ (∃ e, N.index = p ^ e) ∧ NuS L C {p} ≤ N}
    have : Nonempty I := ⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, le_top⟩
    obtain ⟨N, hN⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((isClosed_klJ o1).isCompact) (fun N : I => {t | t * x⁻¹ ∈ N.1}) (fun N => (N.1.isClosed_of_isOpen N.2.2.1).preimage (continuous_id.mul continuous_const))
      (Set.eq_empty_of_forall_notMem fun t ⟨⟨V, a, _, b⟩, m⟩ => H V a t b (nn.ge (Subgroup.mem_sInf.2 fun U u => Set.mem_iInter.1 m ⟨U, u.1, u.2.1, u.2.2.1, nn.le.trans (sInf_le u)⟩)))
      fun ⟨U, u1, u2, u3, u4⟩ ⟨V, v1, v2, v3, v4⟩ => ⟨⟨U ⊓ V, inferInstance, u2.inter v2, exists_index_inf_eq_prime_pow Fact.out u3 v3, le_inf u4 v4⟩, fun _ h => h.1, fun _ h => h.2⟩
    exact ⟨N, N.2, fun t a b => hN.le ⟨a, b⟩⟩
  obtain ⟨O, χ, c1, ⟨xO, c2⟩, c3⟩ := exists_zmod_character_ne_one₂ n3 (x := x) fun m => n5 1 o1 (by simpa using m)
  obtain ⟨R, oR, r⟩ := ProPGroupsOfCurves.exists_open_subgroup_comap_eq (j := (ProPGrothendieck.Ge L).subtype) continuous_subtype_val Subtype.val_injective (Subgroup.isOpen_mono c1 n2)
  obtain ⟨A, a⟩ := id f
  obtain ⟨B, M₀, l, m, -, b⟩ := OpenImageReduction.sh_fld a.symm R oR
  have f0 : M₀.FG := ⟨B, m.symm⟩
  have := hs_alg l
  have d0 := (hs_tr M₀).trans ((hs_tr L).symm.trans d)
  have fO : ∀ s ∈ O, ∀ y ∈ M₀, s.1 y = y := fun s hs y hy => by
    obtain ⟨t, e⟩ := b.ge (show s.1 ∈ R from r.ge hs)
    exact e ▸ t.commutes ⟨y, hy⟩
  obtain ⟨ρ, r1, -, r0, r3, r4⟩ := klR (C := ∅) (fun _ => .rfl) (inclusion l : L →+* M₀) fun _ => rfl
  have rO : ∀ t, ρ t ∈ O := fun t => r.le (b.le ⟨t.1, AlgEquiv.ext fun y => (r0 t y).symm⟩)
  obtain ⟨u, rfl⟩ := r4 x (fO x xO)
  obtain ⟨U, oU, hU⟩ := klO (L := L) fM
  have := U.quotient_finite_of_isOpen oU
  obtain ⟨k, k0, -, hk⟩ := U.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (ρ u).1
  have fs : ∀ s : ProPGrothendieck.Ge L, s ∈ O → (∀ y ∈ M, s.1 y = y) → ∀ y ∈ M ⊔ M₀, s.1 y = y := fun s a b => sup_def M M₀ ▸ hs_fix s.1 fun y h => h.elim (b y) (fO s a y)
  refine ⟨M ⊔ M₀, k, ⟨hsU (ρ u ^ k).1 (fs _ (pow_mem xO k) (hU _ hk)), (hs_mem _).2 ((hs_mem _).1 (ρ u ^ k).2)⟩, le_sup_left, fg_sup fM f0, fun s hs => fs s (c1 (n4 hs)) (fx s hs), fun _ => rfl, fun q => c2 ?_⟩
  refine unramified_character_eq_one_of_pow_mem d0 (gs p K K g).1 f0 (χ.comp (ρ.codRestrict O rO)) (continuous_of_continuousAt_one _ (continuousAt_const.congr (f := 1) ?_)) (fun t ht => by_contra fun n => ?_) k0.ne'
    (mem_unramifiedKernel_of_extension f0 d0 Set.finite_empty le_sup_right (fg_sup fM f0) (fun _ => id) _ _ (fun y => (r0 _ y).symm.trans (by rw [map_pow]; rfl)) q)
  · exact Eventually.mono ((n2.preimage r1).mem_nhds (by simp)) fun t ht => ((c3 ⟨_, rO t⟩).1 ht).symm
  · obtain ⟨j, hj⟩ := (c3 ⟨_, rO t⟩).2 n
    exact n5 _ (pow_mem_inertiaElements (r3.ge ht) j) hj) sm cf
end ProPGrothendieck.HyperbolicCurves
