import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.WeightZeroWalls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Filter Topology
section
variable {G Q : Type} [Group G] [Group Q] {Γ : Subgroup G} [Γ.Normal] {h h' : Γ →* Q} {κ κ' : G →* MulAut Q}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TopologicalSpace Q] [T2Space Q] [(h'.ker.map Γ.subtype).Normal]
theorem p0_phi (hs : Function.Surjective h) (hκ : ∀ s u, κ s (h u) = h (MulAut.conjNormal s u)) (hs' : Function.Surjective h') (hκ' : ∀ s u, κ' s (h' u) = h' (MulAut.conjNormal s u))
    (ce : Function.Injective (MulAut.conj : Q →* _)) (cl : IsClosed (Γ : Set G)) (hc : Continuous h) (hc' : Continuous h') (H : ∀ s, ∃ t, t * s⁻¹ ∈ Γ ∧ κ s = κ' t) :
    ∃ φ : G →* G ⧸ h'.ker.map Γ.subtype, Continuous φ ∧ Function.Surjective φ ∧ ∀ s t : G, φ s = t ↔ t * s⁻¹ ∈ Γ ∧ κ s = κ' t := by
  have U : ∀ {s t t' : G}, t * s⁻¹ ∈ Γ ∧ κ s = κ' t → ((t : G ⧸ h'.ker.map Γ.subtype) = t' ↔ t' * s⁻¹ ∈ Γ ∧ κ s = κ' t') := fun {s t t'} a => by
    rw [QuotientGroup.eq]
    refine ⟨fun ⟨u, m, e⟩ => ?_, fun b => ?_⟩
    · obtain rfl : t' = t * u := (mul_inv_cancel_left t t').symm.trans (congrArg _ e.symm)
      refine ⟨by simpa [mul_assoc] using mul_mem (‹Γ.Normal›.conj_mem _ u.2 t) a.1, ?_⟩
      rw [map_mul, action_eq_conj_of_mem₂ hs' hκ', show h' u = 1 from m, map_one, mul_one, a.2]
    · have m : t⁻¹ * t' ∈ Γ := ‹Γ.Normal›.mem_comm (by simpa using mul_mem b.1 (inv_mem a.1))
      refine ⟨⟨_, m⟩, ce ?_, rfl⟩
      rw [← action_eq_conj_of_mem₂ hs' hκ', map_mul, map_inv, map_one, inv_mul_eq_one, ← a.2, b.2]
  choose τ hτ using H
  have cj : ∀ (f : Γ →* Q) (k : G →* MulAut Q), Continuous f → Function.Surjective f → (∀ s u, k s (f u) = f (MulAut.conjNormal s u)) → ∀ q, Continuous fun s : G => k s q :=
    fun f k c o e => o.forall.2 fun u => by
      simp only [e]
      exact c.comp (((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _)
  have C : IsClosed {x : G × G | x.2 * x.1⁻¹ ∈ Γ ∧ κ x.1 = κ' x.2} := by
    refine (cl.preimage (f := fun x : G × G => x.2 * x.1⁻¹) (by fun_prop)).inter ?_
    show IsClosed {x : G × G | κ x.1 = κ' x.2}
    simp only [MulEquiv.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq ((cj h κ hc hs hκ q).comp continuous_fst) ((cj h' κ' hc' hs' hκ' q).comp continuous_snd)
  refine ⟨.mk' (fun s => τ s) fun s t => (U (hτ _)).2 ⟨by simpa [mul_assoc] using mul_mem (‹Γ.Normal›.conj_mem _ (hτ t).1 (τ s)) (hτ s).1, by rw [map_mul, map_mul, (hτ s).2, (hτ t).2]⟩,
    continuous_iff_isClosed.2 fun F f => ?_, QuotientGroup.mk_surjective.forall.2 fun t => ?_, fun s t => U (hτ s)⟩
  · convert ((C.inter (f.preimage (QuotientGroup.continuous_mk.comp continuous_snd))).isCompact.image continuous_fst).isClosed using 1
    refine Set.ext fun s => ⟨fun m => ⟨(s, τ s), ⟨hτ s, m⟩, rfl⟩, ?_⟩
    rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (s := F) ((U (hτ _)).2 a) b
  · obtain ⟨u, e⟩ := hs (h' ⟨_, (hτ t).1⟩)
    refine ⟨u.1⁻¹ * t, (U (hτ _)).2 ⟨by simp, ?_⟩⟩
    rw [map_mul, map_inv, action_eq_conj_of_mem₂ hs hκ, e, ← action_eq_conj_of_mem₂ hs' hκ']
    show (κ' (τ t * t⁻¹))⁻¹ * κ t = _
    rw [(hτ t).2, ← map_inv, ← map_mul]
    simp
end
section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.MarkedLine
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {V : ValuationSubring Ω}
theorem p0_dec (f : L.FG) (d : Algebra.trdeg K L = 1) (v : IsPlaceTrivialOnConstants K V) : ∀ᶠ s : Ω ≃ₐ[L] Ω in 𝓝 1, ∃ d ∈ ProPGrothendieck.Ge L, ∀ x, (d * s) x ∈ V ↔ x ∈ V := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have al := isAlgebraic_constant_extension (L := L)
  obtain ⟨t, ht⟩ := f
  obtain ⟨x, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨n, hn⟩ := exists_genus_of_adjoin_finset x hx t _ (adjoin_algebraicClosure_eq ht) (subset_adjoin _ _ hxL)
  have hS : {W : Place (algebraicClosure K Ω) (GeometricFunctionField L) | W.1.comap (geometricFunctionFieldInclusion L) ∈ ({V.comap (algebraMap L Ω)} : Set _)}.Finite := by
    let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
    exact finite_places_comap_mem hn _ (Set.finite_singleton _)
  have : CharZero (GeometricFunctionField L) := charZero_of_injective_algebraMap (algebraMap (algebraicClosure K Ω) _).injective
  have a := (eventually_all_finite hS (l := 𝓝 (1 : Ω ≃ₐ[L] Ω)) (p := fun W s => (V.comap (s.symm : Ω →+* Ω)).comap (algebraMap (GeometricFunctionField L) Ω) = W.1 → W.1 = V.comap (algebraMap (GeometricFunctionField L) Ω))).2 fun W _ => by
    by_cases w : W.1 = V.comap (algebraMap (GeometricFunctionField L) Ω)
    · exact .of_forall fun _ _ => w
    obtain ⟨x, hx⟩ := not_forall.1 (mt (ValuationSubring.ext _ _) w)
    filter_upwards [(isOpen_stabilizer_algEquiv L x.1).mem_nhds rfl] with s m q
    refine (hx ?_).elim
    rw [← q]
    exact iff_of_eq (congrArg (· ∈ V) (s.symm_apply_eq.2 (Eq.symm m)))
  filter_upwards [a] with s hs
  obtain ⟨g, hg⟩ := exists_algEquiv_of_valuation_comap_eq (GeometricFunctionField L) al _ V (hs ⟨(V.comap (s.symm : Ω →+* Ω)).comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (((mem_algebraicClosure_iff.1 c.2).algHom (s.symm.restrictScalars K).toAlgHom) :),
    fun q => v.1 (eq_top_iff.2 fun y _ => s.symm_apply_apply y ▸ ((valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) (V.comap (s.symm : Ω →+* Ω)) fun a => q.ge trivial).ge trivial : s y ∈ V.comap (s.symm : Ω →+* Ω)))⟩
    (comap_algEquiv_comap_algebraMap_eq L V s.symm) rfl)
  refine ⟨.ofRingEquiv (f := g.toRingEquiv) fun z => g.commutes (geometricFunctionFieldInclusion L z), (hs_mem _).2 fun y o => g.commutes (algebraMap (algebraicClosure K Ω) _ ⟨y, mem_algebraicClosure_iff.2 o⟩), fun x => (hg _).trans ?_⟩
  exact iff_of_eq (congrArg (· ∈ V) (s.symm_apply_apply x))
theorem p0_con (f : L.FG) (d : Algebra.trdeg K L = 1) (v : IsPlaceTrivialOnConstants K V) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)) : ∃ S : Set Ω, S.Finite ∧ (∀ x ∈ S, IsAlgebraic K x) ∧
    ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∃ e ∈ U, e * s⁻¹ ∈ ProPGrothendieck.Ge L ∧ ∀ x, e x ∈ V ↔ x ∈ V := by
  have := hs_gal L
  have := Ge_normal₃ L
  let H : Subgroup (Ω ≃ₐ[L] Ω) := ⟨⟨⟨{s | ∀ x, s x ∈ V ↔ x ∈ V}, fun a b x => (a _).trans (b x)⟩, fun _ => .rfl⟩, fun {s} a x => (a _).symm.trans (iff_of_eq (congrArg (· ∈ V) (s.apply_symm_apply x)))⟩
  have cH : IsClosed (H : Set (Ω ≃ₐ[L] Ω)) := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s n => by
    obtain ⟨x, hx⟩ := not_forall.1 n
    filter_upwards [((isOpen_stabilizer_algEquiv L x).preimage (continuous_const_mul s⁻¹)).mem_nhds (s.symm_apply_apply x)] with t m o
    exact hx ((s.symm_apply_eq.1 m : t x = s x) ▸ o x))
  have o : IsOpen ((ProPGrothendieck.Ge L ⊔ (U.toSubgroup ⊓ H) : Subgroup _) : Set (Ω ≃ₐ[L] Ω)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [eventually_exists_mem_inf_mul_inv_mem (ProPGrothendieck.Ge L) H U (isClosed_Ge L) cH U.isOpen (p0_dec f d v)] with s ⟨e, a, b⟩
    exact Subgroup.mem_sup_of_normal_left.2 ⟨_, inv_mem b, e, a, by simp⟩)
  obtain ⟨T, hT⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o.isClosed_compl.isCompact) (fun x : {x : Ω // IsAlgebraic K x} => (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x.1 : Set (Ω ≃ₐ[L] Ω)))
    (fun x => Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_algEquiv L x.1)) (Set.eq_empty_of_forall_notMem fun s ⟨a, b⟩ =>
      a (Subgroup.mem_sup_left ((hs_mem _).2 fun x q => (Set.mem_iInter.1 b ⟨x, q⟩ :))))
  refine ⟨Subtype.val '' T, T.finite_toSet.image _, fun _ ⟨x, _, e⟩ => e ▸ x.2, fun s m => ?_⟩
  obtain ⟨a, a1, e, e1, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (by_contra fun n => hT.le ⟨n, Set.mem_iInter₂.2 fun x q => m _ ⟨x, q, rfl⟩⟩)
  exact ⟨e, e1.1, by simpa using a1, e1.2⟩
theorem p0_rat (H : ∀ s : Ω ≃ₐ[L] Ω, ∃ e, e * s⁻¹ ∈ ProPGrothendieck.Ge L ∧ ∀ x, e x ∈ V ↔ x ∈ V) (W : ValuationSubring Ω) (h : W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω)) :
    ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x ∈ W ↔ x ∈ V := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨s, hs⟩ := exists_algEquiv_of_valuation_comap_eq L inferInstance V W h.symm
  obtain ⟨e, a, b⟩ := H s
  exact ⟨_, inv_mem a, fun x => (hs (e.symm x)).trans ((b _).symm.trans (iff_of_eq (congrArg (· ∈ V) (e.apply_symm_apply x))))⟩
attribute [local instance] Ge_normal₃
theorem p0_two {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (g : IsGaloisOverSubPadic p K) (f : L.FG) (d : Algebra.trdeg K L = 1) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L ∅ {p}) (iu : HasInfiniteOuterImage₂ {p} L ∅)
    (v : IsPlaceTrivialOnConstants K V) {w : ValuationSubring L} {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {ρ ρ' : ProPGrothendieck.Ge L →* Q} {κ κ' : (Ω ≃ₐ[L] Ω) →* MulAut Q}
    (c : Continuous ρ) (o : Function.Surjective ρ) (k : ρ.ker = NuS L (insert (V.comap (algebraMap L Ω)) ∅) {p}) (hκ : ∀ s u, κ s (ρ u) = ρ (MulAut.conjNormal s u))
    (c' : Continuous ρ') (o' : Function.Surjective ρ') (k' : ρ'.ker = NuS L (insert w ∅) {p}) (hκ' : ∀ s u, κ' s (ρ' u) = ρ' (MulAut.conjNormal s u))
    (H : ∀ s, ∃ t, t * s⁻¹ ∈ ProPGrothendieck.Ge L ∧ κ s = κ' t) (ag : ∀ u u', ρ u = ρ' u' → u' * u⁻¹ ∈ NuS L ∅ {p}) : w = V.comap (algebraMap L Ω) := by
  have := isGalois_of_isAlgClosed_of_charZero L
  have : T2Space (Ω ≃ₐ[L] Ω) := krullTopology_t2
  have ι := (auxiliaryStatement_holds₃ p K K g).1
  have fi : ∀ a : ValuationSubring L, (insert a (∅ : Set _)).Finite := fun a => Set.finite_empty.insert a
  have up := fun a => trivialCentraliserInfiniteImageUp_holds p {p} K Ω L ∅ p2 rfl g f d Set.finite_empty na L le_rfl _ f (fun _ => False.elim) (fi a)
  have : (ρ'.ker.map (ProPGrothendieck.Ge L).subtype).Normal := k' ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L _ _
  have : IsClosed (ρ'.ker.map (ProPGrothendieck.Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage c')
  have ce : Function.Injective (MulAut.conj : Q →* _) := (injective_iff_map_eq_one _).2 (o'.forall.2 fun s e => k'.ge (mem_proP_kernel_of_commutator_mem fixed_tower_holds p2 ι f d (fi w) (up w).1 Set.finite_empty s fun u _ => k'.le (by
    have := DFunLike.congr_fun e (ρ' u)
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc _ (ρ' u), ← this]
    simp)))
  obtain ⟨φ, f1, f2, f3⟩ := p0_phi o hκ o' hκ' ce (isClosed_Ge L) c c' H
  obtain ⟨A, a1, a2⟩ := ModelsAndCentres.dn_mod f (fi (V.comap (algebraMap L Ω)))
  obtain ⟨l, ⟨θ, t1, t2, t3⟩, -⟩ := nn_head.2.2.1 p {p} K Ω Ω _ L L _ A .refl φ (QuotientGroup.mk' _) p2 rfl g a1 f d (fi w) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
      ((QuotientGroup.ker_mk' _).trans (by rw [k'])) (up w).1 f1 (by rw [MonoidHom.range_eq_top.2 f2]; exact isOpen_univ) (fun V v1 v2 s i => by
        obtain ⟨u, m, rfl⟩ := a2 {p} V v1 v2 s i
        exact (f3 u 1).2 ⟨by simp, by rw [action_eq_conj_of_mem₂ o hκ, show ρ u = 1 from k.ge m, map_one, map_one]⟩) (fun s r e x y q => by
        have := (mem_Ge_iff_fixes_algebraic _ _).1 ((f3 s r).1 e).1 _ (isAlgebraic_algEquiv_apply L s (mem_algebraicClosure_iff.1 x.2))
        exact q.trans ((congrArg r (s.symm_apply_apply _).symm).trans this)) ((up w).2.1 iu)
  let η : Ω ≃ₐ[K] Ω := .ofBijective θ (ModelsAndCentres.dn_bij ((hs_tr L).symm.trans d) θ)
  have e1 : ∀ x, IsAlgebraic K x → η x = x := fun x m => t1 ⟨x, mem_algebraicClosure_iff.2 m⟩
  have e2 : ∀ u r : ProPGrothendieck.Ge L, (∀ x, η (r.1 x) = u.1 (η x)) → ρ u = ρ' r := fun u r e => ce (by rw [← action_eq_conj_of_mem₂ o hκ, ← action_eq_conj_of_mem₂ o' hκ']; exact ((f3 _ _).1 (t3 _ _ e).symm).2)
  have e3 : ∀ z : L, η z = z := fun z => fixes_tower_of_trivial_on_open_subgroup fixed_tower_holds p2 ι f d Set.finite_empty na Set.finite_empty η.toRingEquiv e1 (fun u _ => by
    obtain ⟨r, r1, r2⟩ := exists_conj_algEquiv_of_mapsTo η (fun y m => (t2 ⟨y, m⟩).symm ▸ (l _).2) u.1
    exact ⟨⟨r, r2 u.2⟩, fun x => (r1 x).symm, ag _ _ (e2 _ _ r1)⟩) _ fun u _ => u.1.commutes z
  let a : ProPGrothendieck.Ge L := ⟨.ofRingEquiv (f := η.toRingEquiv) e3, (hs_mem _).2 e1⟩
  by_contra n
  refine u4_ne f d (fi _) (up _).1 v (Set.mem_insert _ _) (le_antisymm (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun W b _ => u.2.2.2 W b id⟩)
    (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun W b _ s i => ?_⟩))
  by_cases q : W.comap (algebraMap L Ω) = V.comap (algebraMap L Ω)
  · refine Subgroup.mem_sInf.1 (k.le ((e2 s (a⁻¹ * s * a) fun x => a.1.apply_symm_apply _).trans (k'.ge ((nuS_normal₂ _).conj_mem' _ ?_ a)))) U u
    exact Subgroup.mem_sInf.2 fun T t => t.2.2.2 W b (fun m => m.elim (fun e => n (e.symm.trans q)) id) s i
  · exact u.2.2.2 W b (fun m => m.elim q id) s i
theorem p0_main (rx : GenericPunctureSpecialization) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (g : IsGaloisOverSubPadic p K) (f : L.FG) (d : Algebra.trdeg K L = 1) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L ∅ {p}) (iu : HasInfiniteOuterImage₂ {p} L ∅)
    {W : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (w : IsPlaceTrivialOnConstants K W) (H : ∀ s : Ω ≃ₐ[L] Ω, ∃ e, e * s⁻¹ ∈ ProPGrothendieck.Ge L ∧ (∀ x, e x ∈ V ↔ x ∈ V) ∧ ∃ n ∈ NuS L ∅ {p}, ∀ x, n.1 (e x) ∈ W ↔ x ∈ W) :
    ∃ g ∈ ProPGrothendieck.Ge L, ∀ x, g x ∈ W ↔ x ∈ V := by
  have rV := p0_rat (V := V) fun s => (H s).imp fun e a => ⟨a.1, a.2.1⟩
  have rW := p0_rat (V := W) fun s => let ⟨e, a, _, n, _, b⟩ := H s; ⟨n.1 * e, by rw [mul_assoc]; exact mul_mem n.2 a, b⟩
  obtain ⟨Ω', _, _, _, J, h⟩ := u0_of auxiliaryStatement_holds₃ trivialCentraliserInfiniteImageUp_holds tracesFixedStatement_holds p {p} K Ω L ∅ p2 rfl g f d Set.finite_empty na
  obtain ⟨M, D, pu⟩ := h L le_rfl
  obtain ⟨Q, _, _, _, _, h, h1, h2, h3⟩ := mvQ (nuS_normal₂ (L := M) (C := D) {p}) (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have R := rx p {p} K Ω L ∅ p2 rfl g f d Set.finite_empty na (.inl rfl) Ω' L J M D pu
  obtain ⟨ρ, c, o, k, j, l⟩ := R V Q h v id (fun W _ => rV W) h1 h2 h3
  obtain ⟨ρ', c', o', k', j', l'⟩ := R W Q h w id (fun W _ => rW W) h1 h2 h3
  obtain ⟨κ, hκ⟩ := exists_mulAut_action_conjNormal o (k ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L _ _)
  obtain ⟨κ', hκ'⟩ := exists_mulAut_action_conjNormal o' (k' ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L _ _)
  refine rV W (p0_two p2 g f d na iu v c o k hκ c' o' k' hκ' (fun s => ?_) fun u u' e => ?_)
  · obtain ⟨e, a, b, n, n1, n2⟩ := H s
    obtain ⟨τ, t1, t2, t3⟩ := l e b
    obtain ⟨τ', s1, s2, s3⟩ := l' (n.1 * e) n2
    obtain ⟨η, e1, e2, e3⟩ := (j_u2 p {p} K Ω L ∅ p2 rfl g f d Set.finite_empty na (.inl rfl) Ω' L J M D pu n).2 n1
    obtain ⟨m, hm⟩ := exists_geometric_eq_of_genericPuncture pu ((η.symm.trans τ.symm).trans τ') (fun x => by
      obtain ⟨z, rfl⟩ := (n.1 * e).surjective x
      show τ' (τ.symm (η.symm _)) = _
      rw [show η.symm (algebraMap Ω Ω' ((n.1 * e) z)) = _ from η.symm_apply_eq.2 (e1 (e z)).symm, ← t1, τ.symm_apply_apply, s1]) fun z q => by
      show τ' (τ.symm (η.symm _)) = _
      rw [η.symm_apply_eq.2 (e2 z q).symm, τ.symm_apply_eq.2 (t2 z q).symm, s2 z q]
    have hm' : ∀ x, m.1 (η (τ x)) = τ' x := fun x => (hm _).trans (by simp)
    have key : κ' (n.1 * e) = MulAut.conj (h m) * κ e := MulEquiv.ext (h2.forall.2 fun y => by
      obtain ⟨y1, q1⟩ := exists_geometric_eq_of_genericPuncture pu ((τ.symm.trans y.1.toRingEquiv).trans τ) (fun x => by
        obtain ⟨z, rfl⟩ := e.surjective x
        show τ (y.1 (τ.symm _)) = _
        rw [← t1, τ.symm_apply_apply, (fixes_constants_and_image_of_pu pu y).1]) fun z q => by
        show τ (y.1 (τ.symm _)) = _
        rw [τ.symm_apply_eq.2 (t2 z q).symm, (fixes_constants_and_image_of_pu pu y).2 z q, t2 z q]
      replace q1 : ∀ x, y1.1 (τ x) = τ (y.1 x) := fun x => (q1 _).trans (congrArg (fun z => τ (y.1 z)) (τ.symm_apply_apply x))
      obtain ⟨y2, _, q2, q3, -⟩ := e3 y1
      obtain ⟨u, hu⟩ := o (h y)
      obtain ⟨u', hu'⟩ := o' (h y)
      rw [← h3, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at q3
      rw [MulAut.mul_apply, MulAut.conj_apply, ← hu', hκ', s3 u' _ y (m * y2 * m⁻¹) rfl (fun x => ?_) hu', hu', ← hu, hκ, t3 u _ y y1 rfl q1 hu, map_mul, map_mul, map_inv, q3]
      rw [← hm', ← hm', ← q1, ← (q2 _).1]
      exact congrArg (fun z => m.1 (y2.1 z)) (m.1.symm_apply_apply _))
    obtain ⟨r, hr⟩ := o' (h m * ρ ⟨_, a⟩)⁻¹
    refine ⟨r.1 * (n.1 * e), by simpa only [mul_assoc] using mul_mem r.2 (mul_mem n.2 a), ?_⟩
    rw [map_mul, key, action_eq_conj_of_mem₂ o' hκ', hr, map_inv, map_mul, ← action_eq_conj_of_mem₂ o hκ]
    simp [mul_assoc]
  · obtain ⟨y, q⟩ := h2 (ρ u)
    refine (nuS_normal₂ _).mem_comm (mem_unramifiedKernel_of_fixes_fixedField_via_galois f d Set.finite_empty _ fun z m => u.1.symm_apply_eq.2 (J.injective ?_))
    exact (j' u' y (e ▸ q.symm) z m).symm.trans (j u y q.symm z m)
end
theorem p0_of (rx : ProPGrothendieck.HyperbolicCurves.GenericPunctureSpecialization) : ProPGrothendieck.HyperbolicCurves.P0 := by
  rintro p _ P K Ω _ _ _ _ _ L _ _ p2 - g f d - na rfl iu V W U v w H
  obtain ⟨S, fS, aS, hS⟩ := p0_con f d v U
  let M := L ⊔ adjoin K S
  have le : L ≤ M := le_sup_left
  have := hs_alg le
  have fM : M.FG := fg_sup f (fg_adjoin_of_finite fS)
  have fx : ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∀ z ∈ M, s z = z := fun s a z m => hs_fix s (S := L ∪ S) (fun x q => q.elim (fun q => s.commutes ⟨x, q⟩) (a x)) z (by rwa [adjoin_union, adjoin_self])
  have fg : ∀ s ∈ ProPGrothendieck.Ge L, ∀ z ∈ M, s z = z := fun s a => fx s fun x q => (hs_mem _).1 a x (aS x q)
  obtain ⟨nM, iM, -⟩ := trivialCentraliserInfiniteImageUp_holds p {p} K Ω L ∅ p2 rfl g f d Set.finite_empty na M le ∅ fM (fun _ => id) Set.finite_empty
  obtain ⟨-, -, -, kl, -⟩ := kl_main p {p} K Ω L M le ∅ ∅ f fM d Set.finite_empty rfl
  obtain ⟨a, a1, a2⟩ := p0_main rx p2 g fM (by rw [hs_tr, ← hs_tr L, d]) nM (iM iu) v w fun s => by
    obtain ⟨e, e1, e2, e3⟩ := hS (hsC (M1 := L) 1 le s) fun x q => s.commutes ⟨x, (le_sup_right : _ ≤ M) (subset_adjoin _ _ q)⟩
    obtain ⟨n, n1, n2⟩ := H e e1 e3
    refine ⟨hsU e fun z m => (congrArg e (s.symm.commutes ⟨z, m⟩).symm).trans (fg _ e2 z m), (hs_mem _).2 ((hs_mem _).1 e2), e3,
      ⟨hsU n.1 (fg _ n.2), (hs_mem _).2 ((hs_mem _).1 n.2)⟩, (kl _ n fun _ => rfl).2 rfl (fun u _ => fg _ u.2) n1, n2⟩
  exact ⟨hsC (M1 := L) 1 le a, (hs_mem _).2 ((hs_mem _).1 a1), a2⟩
end ProPGrothendieck.HyperbolicCurves
