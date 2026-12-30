import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part35
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime]
open Multiplicative
theorem ker_mem_closed_of_order_prime_pow {P D : Type} [Group P] [TopologicalSpace P] [Group D] [TopologicalSpace D] [T2Space D] (c : Multiplicative ℤ_[p] →ₜ* P) (φ : P →ₜ* D) {e : ℕ} (o : orderOf (φ (c (ofAdd 1))) = p ^ e) :
    φ (c (ofAdd (p ^ e))) = 1 ∧ ∀ H : Subgroup P, IsClosed (H : Set P) → c (ofAdd (p ^ e)) ∈ H → ∀ t, φ (c t) = 1 → c t ∈ H := by
  have n : ∀ m : ℕ, φ (c (ofAdd m)) = φ (c (ofAdd 1)) ^ m := fun m => by rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  have a : φ (c (ofAdd (p ^ e))) = 1 := by rw [← Nat.cast_pow, n, ← o, pow_orderOf_eq_one]
  have ml : ∀ H : Subgroup P, IsClosed (H : Set P) → c (ofAdd (p ^ e)) ∈ H → ∀ s, c (ofAdd (p ^ e * s)) ∈ H := fun H u m s =>
    padicLine_mem_closed_of_generator_mem (c.comp ⟨(AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ e)).toMultiplicative, continuous_const_mul ((p : ℤ_[p]) ^ e)⟩) H u (show c (ofAdd (p ^ e * 1)) ∈ H by rwa [mul_one]) (ofAdd s)
  refine ⟨a, fun H u m t w => ?_⟩
  obtain ⟨s, b⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec e t.toAdd)
  replace b : t = ofAdd (p ^ e * s + (t.toAdd.appr e : ℕ)) := sub_eq_iff_eq_add.1 b
  generalize t.toAdd.appr e = k at b
  rw [b, ofAdd_add, map_mul, map_mul, show φ _ = 1 from ml φ.toMonoidHom.ker (isClosed_eq φ.continuous continuous_const) a s, one_mul, n, ← orderOf_dvd_iff_pow_eq_one, o] at w
  obtain ⟨d, rfl⟩ := w
  rw [b, Nat.cast_mul, Nat.cast_pow, ← mul_add]
  exact ml H u m _
set_option maxHeartbeats 800000 in
theorem towerQuotientOffBranchPoints_holds : TowerQuotientOffBranchPoints := by
  rintro p hp Y E' _ _ _ j κ r ⟨p2, -, cj, ij, cr, ro, rj, -, ev, pw⟩ T Φ auxiliaryFullCondition ⟨hΦ, hO⟩ hΦj fa
  classical
  replace hΦj : ∀ q, Φ (j q) = T.af q := DFunLike.congr_fun hΦj
  replace rj : ∀ q, r (j q) = 1 := DFunLike.congr_fun rj
  have hi : Injective Φ := (injective_iff_map_eq_one Φ).2 fun e o => fa e (AlgEquiv.ext fun c => (algebraMap _ T.KK).injective (by rw [← hΦ e, o]; rfl)) o
  obtain ⟨k, hk⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), k.fixingSubgroup = r.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨r.range, r.range.isClosed_of_isOpen ro⟩⟩
  have fd : FiniteDimensional ℚ_[p] k := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [hk]; exact ro)
  obtain ⟨π, sπ, πr⟩ : ∃ π : E' →* (PadicAlgCl p ≃ₐ[k] PadicAlgCl p), Surjective π ∧ ∀ e y, π e y = r e y := ⟨k.fixingSubgroupEquiv.toMonoidHom.comp (r.codRestrict _ fun e => hk.ge ⟨e, rfl⟩),
    k.fixingSubgroupEquiv.surjective.comp fun σ => (hk.le σ.2).imp fun _ => Subtype.ext, fun _ _ => rfl⟩
  obtain ⟨Ω, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω), IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω := ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let _ : Algebra (PadicAlgCl p) Ω := ((algebraMap T.KK Ω).comp (algebraMap _ _)).toAlgebra
  let θ := IsScalarTower.toAlgHom k (PadicAlgCl p) Ω
  obtain ⟨M, i, hM, cv, ci, si, hie, -, hπ, hG⟩ := exists_galois_presentation_of_tower sπ T Φ hi (fun e c => by rw [hΦ, πr]) hΦj hO θ fun _ => rfl
  obtain ⟨N, D, y, hN, mN, ye⟩ := exists_Mc_compatible_with_action p2 (F := PadicAlgCl p) (j := .id Y.Q) (π := 1) (fun σ => ⟨1, AlgEquiv.ext fun c => (σ.commutes c).symm⟩) T T.af T.inj (fun e c => by rw [← hΦj, hΦ, rj]; rfl) (fun _ => rfl)
    (fun z => by simpa only [Set.preimage_ofPred_eq, hΦj] using (hO z).preimage cj) (Algebra.ofId _ Ω) (fun _ => rfl) ⟨.id _⟩ continuous_id injective_id (MonoidHom.ker_one.trans (MonoidHom.range_eq_top.2 surjective_id).symm) (P := {p})
    (.inl ⟨_, Y.a, Y.b, ⟨p2, rfl, ⟨Y.sf.1, Y.sf.2.1, fun G _ _ o => Y.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => o _ a b))⟩, fun U q a b =>
      (Y.pro U.toOpenSubgroup).elim fun e o => (Nat.prime_dvd_prime_iff_eq a hp.1).1 (a.dvd_of_dvd_pow (b.trans o.dvd))⟩, auxiliaryFullCondition⟩)
  have := cv.2.2.2.1
  have := mN.1.2.2.2.1
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have : Pf Y.Q := {}
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨R, cR, hR⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := N) fun z m => (hN z).2 (((hM z).1 m).imp fun w o => ⟨o.1, fun d => hΦj d ▸ o.2 _⟩)
  replace hR : ∀ s z, R s z = s z := fun s => DFunLike.congr_fun (hR s)
  have rG : ∀ s, s ∈ Ge M ↔ r (i s) = 1 := fun s => (hG s).trans ⟨fun o => AlgEquiv.ext fun c => (πr _ c).symm.trans (DFunLike.congr_fun o c), fun o => AlgEquiv.ext fun c => (πr _ c).trans (DFunLike.congr_fun o c)⟩
  have ri : ∀ s : Ge N, i (R s.1) = j (y s) := fun s => hi (RingEquiv.ext fun z => (algebraMap T.KK Ω).injective (by rw [hie, hΦj, ye, hR]))
  have up : ∀ s d, i s = j d → ∃ u : Ge N, R u.1 = s ∧ y u = d := fun s d o => by
    let u : Ge N := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => ((hN z).1 z.2).elim fun w m => show s z = z by rw [← m.1, ← hie, o, hΦj, m.2], algEquiv_mem_geometricGroup _⟩
    have : R u.1 = s := AlgEquiv.ext (hR _)
    exact ⟨u, this, ij (by rw [← ri, this, o])⟩
  have pl : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V ↔ IsPlaceTrivialOnConstants (PadicAlgCl p) V := fun V => and_congr_right fun _ => forall_congr' fun x => imp_congr_left (SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base x).symm
  have i0 : ∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ω ≃ₐ[M] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → i s ∈ j.range → i s = 1 := fun V v s w ⟨d, o⟩ => by
    obtain ⟨u, rfl, rfl⟩ := up s d o.symm
    obtain ⟨O, e⟩ := mN.2.2.2.2.2.ge ⟨V, (pl V).1 v, rfl⟩
    rw [ri, auxiliaryFullCondition.2 O _ (e.le ⟨u, fun x m => hR _ x ▸ w x m, rfl⟩), map_one]
  obtain ⟨C₀, c0, u0⟩ := exists_Cv_inertia_mem_nhds cv (ci.tendsto' 1 1 (map_one i) ev)
  obtain ⟨C, le, cC, na, V₀, v0, m0⟩ := exists_Cv_commutator_not_le_Nu (p := p) c0 ⟨k, _, _, fg_of_noetherian _, ⟨.id k⟩⟩
  obtain ⟨P, E, _, _, _, _, _, _, j₀, π₀, h, i₀, 𝓘, cj₀, ij₀, -, -, kπ, mc, ci₀, si₀, hj, hr⟩ := exists_curve_group_presentation θ cC na
  have pe : ∀ s c, r (i s) c = π₀ (i₀ s) c := fun s c => θ.injective (by rw [← πr]; exact (hπ s c).trans (hr s c).symm)
  obtain ⟨f, cf, fi⟩ := CurveSurfaceGroup.as_lift i₀ i ci₀ si₀ ci fun s o => by_contra fun n => by
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := i s)) (Ne.symm n)
    have m := (rG s).2 (AlgEquiv.ext fun c => (pe s c).trans (by rw [o, map_one]; rfl))
    let U := W.toSubgroup.comap (i.comp (Ge M).subtype)
    have oU : IsOpen (U : Set (Ge M)) := W.isOpen.preimage (ci.comp continuous_subtype_val)
    have := U.quotient_finite_of_isOpen oU
    obtain ⟨e, b⟩ := Y.pro (W.toOpenSubgroup.comap j cj)
    refine w (Subgroup.mem_sInf.1 ((mc.2.2.2.1.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.1)).le (ij₀ ((hj ⟨s, m⟩).trans (o.trans (map_one j₀).symm)))) U ⟨inferInstance, oU, IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun g => ?_),
      fun V v c t a => show i t.1 ∈ W.toSubgroup from (i0 V v _ a (u0 V v (mt (le ·) c) _ a ((rG _).1 t.2))).symm ▸ one_mem _⟩) rfl
    obtain ⟨a, d, l⟩ := pw _ ((rG _).1 g.2)
    refine ⟨a + e, (QuotientGroup.eq_one_iff (g ^ p ^ (a + e))).2 (show i (g.1 ^ p ^ (a + e)) ∈ W.toSubgroup from ?_)⟩
    rw [map_pow, pow_add, pow_mul, ← l, ← map_pow, ← b]
    exact (W.toSubgroup.comap j).pow_index_mem d
  replace fi : ∀ s, f (i₀ s) = i s := fi
  have fs : Surjective f := si.forall.2 fun s => ⟨_, fi s⟩
  have rk : (r.comp f).ker = j₀.range := kπ ▸ Subgroup.ext (si₀.forall.2 fun s => show r (f _) = 1 ↔ π₀ _ = 1 by
    rw [fi]; exact ⟨fun o => AlgEquiv.ext fun c => (pe s c).symm.trans (DFunLike.congr_fun o c), fun o => AlgEquiv.ext fun c => (pe s c).trans (DFunLike.congr_fun o c)⟩)
  have : j₀.range.Normal := kπ ▸ inferInstance
  obtain ⟨κ₀, kj⟩ : ∃ κ₀ : E →* MulAut P, ∀ e q, j₀ (κ₀ e q) = e * j₀ q * e⁻¹ := ⟨(MulAut.congr (MonoidHom.ofInjective ij₀).symm).toMonoidHom.comp (MulAut.conjNormal (H := j₀.range)), fun e q => MonoidHom.apply_ofInjective_symm ij₀ _⟩
  have key : ∀ (s : Ω ≃ₐ[M] Ω) e, (∀ c, θ (r (f e) c) = s (θ c)) → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * κ₀ e (h u) * q⁻¹ := fun s e o =>
    (rk.le (show r (f (i₀ s * e⁻¹)) = 1 by rw [map_mul, map_mul, map_inv, map_inv, fi, mul_inv_eq_one]; exact AlgEquiv.ext fun c => θ.injective (by rw [pe]; exact (hr s c).trans (o c).symm))).imp fun q a u v w => ij₀ (by
      rw [map_mul, map_mul, map_inv, kj, a, hj, hj, w, map_mul, map_mul, map_inv]; group)
  have ro' : IsOpen ((r.comp f).range : Set (padicAbsGaloisGroup p)) := by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 fs, ← MonoidHom.range_eq_map]; exact ro
  have rj' : (r.comp f).comp j₀ = 1 := MonoidHom.ext fun q => rk.ge ⟨q, rfl⟩
  obtain ⟨Γ, X, _, _, _, π', ψ, g, n, S, oΓ, πc, πs, h1, cE, cu, ⟨ex, n0⟩, hx⟩ := exists_galois_lift_compatible_with_conj p2 mc θ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n0 V₀ v0 m0)
  obtain ⟨u, v, uv⟩ := mc.2.2.2.2.1
  have h3 := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S (u := h u) (v := h v) fun o => uv (mc.2.2.2.1.le (by simpa using o))
  let φ : P →ₜ* r.ker := ⟨(f.comp j₀).codRestrict _ fun q => rk.ge ⟨q, rfl⟩, (cf.comp cj₀).subtype_mk _⟩
  have φh : ∀ s, (φ (h s)).1 = i s.1 := fun s => (congrArg f (hj s)).trans (fi _)
  have c1 : ∀ x ∈ ⋃₀ 𝓘, (φ x).1 ∈ j.range → φ x = 1 := by
    rintro _ ⟨_, m, x⟩ o
    obtain ⟨V, w, rfl⟩ := mc.2.2.2.2.2.le m
    obtain ⟨s, a, rfl⟩ := x
    exact Subtype.ext ((φh s).trans (i0 V w _ a (φh s ▸ o)))
  choose e he using fun l => (pw _ (φ (S.c l (ofAdd 1))).2).elim fun a o => ((Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one ((map_pow φ _ _).symm.trans (c1 (S.c l (ofAdd 1) ^ p ^ a)
    (cu ⟨l, 1, Subgroup.le_topologicalClosure _ (by simp)⟩) (by rw [map_pow]; exact o))))).imp (q := fun e => orderOf (φ (S.c l (ofAdd 1))) = p ^ e) fun _ => And.right
  refine ⟨g, n, P, E, _, _, ‹_›, _, _, ‹_›, S, j₀, κ₀, r.comp f, f, ⟨p2, fun U o _ => S.pro ⟨U, o⟩, cj₀, ij₀, cr.comp cf, ro', rj', kj, .of_forall fun e o => rk.le o, fun e o => ⟨0, pow_mem (rk.le o) _⟩⟩,
    ⟨rk, ⟨by omega, ?_⟩, cf, rfl, φ, fun l => p ^ e l, ⟨fun ⟨x, o⟩ => ?_, Set.Subset.antisymm (mc.2.2.1.forall.2 fun s o => by_contra fun z => ?_) (closure_minimal (Subgroup.normalClosure_le_normal (N := φ.toMonoidHom.ker)
      (Set.range_subset_iff.2 fun l => (ker_mem_closed_of_order_prime_pow _ φ (he l)).1)) (isClosed_eq φ.continuous continuous_const))⟩, fun _ => rfl, fun l => pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)⟩,
    (MarkedSurfaceGroups.arithmeticGroup_holds p P E j₀ κ₀ (r.comp f) p2 cj₀ ij₀ (cr.comp cf) ro' rj' kj (fun e o => (rk.le o).imp fun q a => MulEquiv.ext fun x => ij₀ ((kj _ _).trans (by simp [a]))) 𝓘
      ⟨k, fd, Ω, _, _, ‹_›, M, C, θ, h, mc, fun s σ c a ⟨e, _, b, d⟩ => d ▸ key s e fun x => (congrArg θ (congrFun b x).symm).trans (a x)⟩).1⟩
  · filter_upwards [(cr.comp cf).tendsto' 1 1 (map_one (r.comp f)) (oΓ.mem_nhds Γ.one_mem)] with e m l
    obtain ⟨x, o⟩ := πs ⟨_, m⟩
    obtain ⟨s, s1, s2⟩ := hx x
    rw [o] at s1
    obtain ⟨q, a⟩ := key s e s1
    have := ((MarkedSurfaceGroups.om_comp_eq_cyclotomicChar_mul S π' ψ p2 h3 oΓ πc πs h1 (h1.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv)) cE).2.2 x (MulAut.conj q * κ₀ e) ((((cj₀.isClosedEmbedding ij₀).isInducing.continuous_iff.2
      (((cj₀.const_mul _).mul_const _).congr fun x => (kj e x).symm)).const_mul q).mul_const q⁻¹) (mc.2.2.1.forall.2 fun u => (congrArg (fun x => (ψ x : X)) (a u ⟨_, (Ge_normal₃ M).conj_mem _ u.2 s⟩ rfl).symm).trans (s2 u _ rfl))).1 l
    rw [o] at this
    exact this.trans (isConj_iff.2 ⟨q, rfl⟩).symm
  · obtain ⟨x, rfl⟩ := fs x
    exact (rk.le o).imp fun q a => Subtype.ext (congrArg f a)
  let Z := (Subgroup.normalClosure (Set.range fun l => S.c l (ofAdd (p ^ e l)))).topologicalClosure
  have : Z.Normal := Subgroup.is_normal_topologicalClosure _
  have cZ : IsClosed (Z : Set P) := isClosed_closure
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cZ.isOpen_compl.preimage (f := fun x => h s * x⁻¹) (by fun_prop)) (show h s * 1⁻¹ ∉ Z by rw [inv_one, mul_one]; exact z)
  let ρ' : Ge N →* Ge M := (R.comp (Ge N).subtype).codRestrict _ fun t => (rG _).2 ((congrArg r (ri t)).trans (rj _))
  let ρ := h.comp ρ'
  have oW := Subgroup.isOpen_mono (le_sup_right (a := Z)) W.isOpen
  obtain ⟨a, b⟩ := (S.pro ⟨_, oW⟩).elim fun a b => exists_eq_pow_of_dvd_prime_pow hp.1 ((Subgroup.index_comap _ ρ).dvd.trans ((Subgroup.relIndex_dvd_index_of_normal (Z ⊔ W.toSubgroup) _).trans b.dvd))
  obtain ⟨t, t1, t2⟩ := up s.1 1 ((φh s).symm.trans ((congrArg Subtype.val o).trans (map_one j).symm))
  obtain ⟨x, x1, x', x2, x3⟩ := Subgroup.mem_sup_of_normal_right.1 (a0_main y Y.pro mN.2.1 mN.2.2.2.1 ⊤ ((Z ⊔ W.toSubgroup).comap ρ) a isOpen_univ (oW.preimage (mc.2.1.comp ((cR.comp continuous_subtype_val).subtype_mk _))) inferInstance
    (by rw [Subgroup.comap_top, Subgroup.relIndex_top_right, b]) (fun V v _ d m => Subgroup.mem_sup_left (by
      have m' : ρ d ∈ ⋃₀ 𝓘 := ⟨_, mc.2.2.2.2.2.ge ⟨V, (pl V).2 v, rfl⟩, _, fun x o => (hR d.1 x).symm ▸ m x o, rfl⟩
      have := c1 _ m' ⟨_, (ri d).symm.trans (φh (ρ' d)).symm⟩
      rcases ex _ m' with o | ⟨l, q, c, o⟩ <;> rw [o] at this ⊢
      · exact one_mem _
      exact Subgroup.Normal.conj_mem ‹_› _ ((ker_mem_closed_of_order_prime_pow _ φ (he l)).2 Z cZ (subset_closure (Subgroup.subset_normalClosure ⟨l, rfl⟩)) c (by simpa using this)) q)) t2)
  exact w x2 (show h s * x'⁻¹ ∈ Z by rwa [← show ρ t = h s from congrArg h (Subtype.ext t1), ← x3, mul_inv_cancel_right])
end ProPGrothendieck.MotivicMarkedExtensions.W
