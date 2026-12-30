import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
namespace ArtinSoluble.L.Crys.Root.KuriharaTheta
open Lines Filter
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {T : Lev D.K}

theorem proj_apply (h : L.T ⊆ T.S) (g) : L.proj T (toTorus _ _ g) = L.tor g := by
  have := L.zpFinite.isTopologicalGroup; have := L.zpFinite.compactSpace; have := L.zpFinite.totallyDisconnectedSpace
  obtain ⟨E, hE⟩ := Cl.exists_lift (S := T.S) (fun a n =>
    let ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := a)) n.symm
    ⟨U.toOpenSubgroup, fun m => hU m rfl, IsFiniteZpModule.exists_pow_mem _⟩) L.tor fun w hw x hx => L.tor_unr x ⟨w, (hw <| h ·), hx⟩
  exact Classical.epsilon_spec (p := fun φ : Torus D.K.toSubgroup T.S →ₜ* L.G => ∀ g, φ (toTorus _ _ g) = L.tor g) ⟨Torus.lift E, hE⟩ g

theorem isHom (h : L.T ⊆ T.S) : (T.edge D.B).IsHom L.E (L.proj T) := by
  refine ⟨fun d hd => L.units ▸ ?_, fun d _ => ?_⟩
  · refine (iSup₂_le fun w hw => ?_ : unitsIn (toTorus D.K.toSubgroup T.S) (pPlaces p) ≤ (unitsIn L.tor (pPlaces p)).comap (L.proj T).toMonoidHom) hd
    rintro _ ⟨g, hg, rfl⟩
    exact Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, hg, (proj_apply L h g).symm⟩)
  · obtain ⟨g, rfl⟩ := toTorus_surjective d
    rw [proj_apply L h, L.ell, Base.edge_ℓ, Base.HasEll.ellOn_apply]

theorem exists_padic (R : Root p C A) : ∃ c : ℤ_[p] →+* R.Λ, ∀ a, R.ι (c a) = algebraMap C A (algebraMap ℚ_[p] C a) := by
  have hp := PComplete.mem_maximalIdeal p R.Λ
  obtain ⟨c⟩ := padicHom_nonempty hp
  obtain ⟨M, r, r0, r1, h⟩ := R.point
  have : Continuous (R.ι.comp c) := continuous_of_tendsto_nhds_zero _ <| Metric.tendsto_nhds_nhds.2 fun ε pos => by
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const ((mul_zero M).trans_lt pos)).exists
    refine ⟨p ^ (-k : ℤ), zpow_pos (mod_cast (Fact.out : p.Prime).pos) _, fun x lt => ?_⟩
    rw [dist_zero_right] at lt ⊢
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 ((x.norm_le_pow_iff_mem_span_pow k).1 lt.le)
    exact (h k _ (by simpa using Ideal.mul_mem_right (c y) _ (Ideal.pow_mem_pow hp k))).trans_lt hk
  exact ⟨c, fun a => PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq this ((continuous_algebraMap C A).comp ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val))) (by simp)⟩

theorem pR_subset_level : D.pR ⊆ L.T := Set.union_subset L.level.pPlaces_subset L.modulus.R_subset

theorem wide (h : L.T ⊆ T.S) : Multivectors.Wide D.B Z.X.S₀ (1 : Fam.Ch D.K) T.S := by
  obtain ⟨f, e⟩ : ∃ f : Cl D.K.toSubgroup T.S →ₜ* L.G, ∀ g, f (toCl _ _ g) = L.tor g := ⟨(L.proj T).comp (Torus.ofCl _ _), proj_apply L h⟩
  obtain ⟨l, ne, hl⟩ := L.tame
  refine ⟨Z.carries.level.trans ((pR_subset_level L).trans h), fun _ _ _ _ => rfl, fun l => ?_, l.comp f,
    fun z => ne (DFunLike.ext _ _ (L.onto.forall.2 fun g => e g ▸ DFunLike.congr_fun z (toCl _ _ g))), fun v u => (congrArg l (e _)).trans (hl v _)⟩
  obtain ⟨F, hF⟩ := CrystallineBlocks.full L.site l
  exact ⟨F.comp f, fun v u => (congrArg F (e _)).trans (hF v u)⟩

section
variable {a b : D.GK} (h : a.1⁻¹ * b.1 ∈ ramKer D.K D.pR)
include h

theorem toCl_eq : toCl _ (pPlaces p) a = toCl _ _ b := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer (ramKer_mono le_rfl Set.subset_union_left h)

theorem ell_eq : D.B.ellRestrict D.K a = D.B.ellRestrict D.K b := by
  have : Fact _ := ⟨isLevel_pPlaces D.K.toSubgroup⟩
  have := congrArg (D.B.ellOn (toCl D.K.toSubgroup (pPlaces p))) (toCl_eq h)
  rwa [Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply] at this

theorem poly_eq : Z.ρ.poly b = Z.ρ.poly a := by
  let H : Subgroup D.GK :=
    { carrier := {g | ∀ h, Z.ρ.poly (g * h) = Z.ρ.poly h}
      one_mem' h := by rw [one_mul]
      mul_mem' a b h := by rw [mul_assoc, a, b]
      inv_mem' a h := by rw [← a, mul_inv_cancel_left] }
  have : IsClosed {g | ∀ h, Z.ρ.poly (g * h) = Z.ρ.poly h} := by
    simp only [Polynomial.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun i => ((Z.isDet.cont i).comp (continuous_id.mul continuous_const)).isClosed_eq (.const _)
  simpa using mem_of_mem_ramKer D.isGoodModulus_basePlaces.stable (H := H) this Z.isDet.unr (g := b * a⁻¹) (by simpa using conj_mem_ramKer a.2 h) a
end

theorem poly_map (g : D.GK) : (Z.ρ.poly g).map Z.f = (R.ρ.res L.le g).charpolyRev := congrArg (·.poly g) (Z.ρ_eq L.le)

variable {L} in
theorem line (h : L.geo.AreLines Q) (i) :
    D.Good (Q i).w ∧ (Z.H (Q i).w).eval 1 = 0 ∧ IsUnit (R.ι (Z.f (-(Z.H (Q i).w).derivative.eval 1))) := by
  obtain ⟨-, a, ha, k⟩ := h.frob i
  obtain ⟨m, ne⟩ := L.good a ha
  have fr := (h.deep i).isFrob
  rw [inK_of_mem fr.1] at k
  have out := mt (pR_subset_level L ·) (h.not_mem i)
  have good : D.Good (Q i).w := ⟨out ∘ .inl, _, fr.mem_D, fr.1, (congrArg (D.classGroupToMinusQuotient _) (toCl_eq (a := ⟨_, m⟩) k)).symm.trans_ne ne⟩
  rw [← Z.frob _ (out ∘ .inr) good (h.deep i).deep ⟨_, fr.1⟩ fr, poly_eq Z (a := ⟨_, m⟩) k]
  refine ⟨good, inK_of_mem m ▸ Z.root a ha, ?_⟩
  have e := (ArtinSoluble.D.FamilyExistence₇.reflect_at_one _ _ (R.ρ R.γ).charpoly_natDegree_eq_dim.le).2
  rw [R.root, mul_zero, ← ArtinSoluble.D.FamilyExistence₇.charpolyRev_eq] at e
  rw [map_neg, ← Polynomial.eval_one_map, ← Polynomial.derivative_map, poly_map Z L,
    show R.ρ.res L.le ⟨_, m⟩ = R.ρ (⟨a, ha⟩ * R.γ * ⟨a, ha⟩⁻¹) from rfl, map_mul, Amitsur.charpolyRev_mul_comm, ← map_mul, inv_mul_cancel_left,
    neg_eq_of_add_eq_zero_right e]
  exact R.simple

theorem isUnit_of_red {a : A} (h : IsJet.r (C := C) a ≠ 0) : IsUnit a := by
  simpa using (IsJet.nil (C := C) (a - algebraMap C A (IsJet.r a)) (by simp)).isUnit_add_left_of_commute (h.isUnit.map (algebraMap C A)) (.all _ _)

abbrev lev : Lev D.K := ⟨L.T, L.level⟩

theorem exists_free (h : L.T ⊆ T.S) {χ} (c : χ ∈ L.clean) : ∃ U, Lead.Free T U D.B ∧ ∀ w ∈ U.S \ T.S, ∀ φ, w.IsFrob D.K φ →
    (Z.H w).eval₂ (L.geo.ι₀.comp Z.f) (χ (L.tor (inK _ φ))) ≠ 0 := by
  obtain ⟨g, g1, -, g3⟩ := Lead.exists_unit T (Lead.tori D.K) D.B
  obtain ⟨v, hv, hτ⟩ := L.τ_mem
  have ram (a : D.GK) (m : ℕ) : a.1⁻¹ * (a * L.τ ^ m).1 ∈ ramKer D.K D.pR := by simpa using pow_mem (I_le_ramKer _ hv.2 ⟨hτ, L.τ.2⟩) m
  let P (a : D.GK) : C := (Z.ρ.poly a).eval₂ (L.geo.ι₀.comp Z.f) (χ (L.tor a))
  have far (a : D.GK) : ∀ᶠ n : ℤ in cofinite, ∀ᶠ m : ℕ in cofinite, D.B.ellRestrict D.K (a * (g ^ n * L.τ ^ m)) ≠ 1 ∧ P (a * (g ^ n * L.τ ^ m)) ≠ 0 := by
    filter_upwards [Lead.eventually_inf (fun f => g3 f.eq_one') (D.B.ellRestrict D.K a)] with n e
    rw [← map_zpow, ← map_mul] at e
    simp only [← mul_assoc]
    generalize a * g ^ n = a at e
    have ne : (Z.ρ.poly a).map (L.geo.ι₀.comp Z.f) ≠ 0 := ne_of_apply_ne (Polynomial.eval 0) (by rw [← Polynomial.map_map, poly_map Z L]; simp)
    filter_upwards [(Units.val_injective.comp ((mul_right_injective (χ (L.tor a))).comp (injective_pow_iff_not_isOfFinOrder.2
      (L.clean_τ χ c)))).tendsto_cofinite.eventually (Polynomial.finite_setOf_isRoot ne).eventually_cofinite_notMem] with m k
    refine ⟨fun z => e ((ell_eq (ram a m)).trans z ▸ .one), ?_⟩
    simp only [P, poly_eq Z (ram a m), map_mul, map_pow, ← Polynomial.eval_map]; exact k
  obtain ⟨Y, h1, h2, h3⟩ := Aux.exists_onto L.site.odd L.geo.complex T.level
    (𝒜 := Subtype.val '' {a : D.GK | D.B.ellRestrict D.K a ≠ 1 ∧ P a ≠ 0}) <| .of_mul fun a ha => by
      obtain ⟨n, e, e'⟩ := ((far 1).and (far ⟨a, ha.1⟩)).exists
      obtain ⟨m, e, e'⟩ := (e.and e').exists
      exact ⟨g.1 ^ n * L.τ.1 ^ m, mul_mem (Subgroup.zpow_mem _ (by exact ⟨g.2, g1⟩) n)
        (pow_mem (by exact ⟨L.τ.2, Place.eps_eq_one_of_mem_I (hv.2 ∘ .inl) hτ⟩) m), ⟨_, e, one_mul _⟩, _, e', rfl⟩
  have out (w) (m : w ∈ Y) : w ∉ T.S := by simpa only [one_smul] using h1.avoid _ m 1
  have e : (ArtinSoluble.L.Lead.add T h1.primeSet).S \ T.S = Y := Set.union_diff_cancel_left fun w m => out w m.2 m.1
  suffices ∀ w ∈ Y, w ∈ Lead.gen D.K D.B ∧ ∀ φ, w.IsFrob D.K φ → (Z.H w).eval₂ (L.geo.ι₀.comp Z.f) (χ (L.tor (inK _ φ))) ≠ 0 by
    refine ⟨ArtinSoluble.L.Lead.add T h1.primeSet, ⟨Set.subset_union_left, ?_, ?_⟩, ?_⟩ <;> rw [e]
    exacts [fun w m => (this w m).1, h3, fun w m => (this w m).2]
  intro w m
  obtain ⟨q, q1, q2, q3, -, ⟨_, ⟨a, a1, rfl⟩, -, a3⟩, -⟩ := h1.frob w m
  have d : q.IsDeep D.K := ⟨q3, h2 _ q1⟩
  have sub := (pR_subset_level L).trans h
  have k := ramKer_mono le_rfl sub a3
  have l : D.B.ell q.φ ≠ 0 := (ell_eq (b := ⟨_, d.isFrob.1⟩) k).symm.trans_ne a1.1
  have o := mt (@sub _) (out _ q1)
  have tor (a b : D.GK) (k : a.1⁻¹ * b.1 ∈ ramKer D.K T.S) : L.tor a = L.tor b := by
    have := L.zpFinite.totallyDisconnectedSpace
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact mem_of_mem_ramKer T.level.stable (H := L.tor.toMonoidHom.ker) ((isClosed_singleton (x := 1)).preimage L.tor.continuous)
      (fun g m => L.tor_unr g (inertiaOff_anti h m)) k
  refine ⟨⟨q, d, q2, l⟩, fun φ hφ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := q2
  rw [← Z.H_eq true, (Z.θ true).H_smul _ o s hs, Z.H_eq,
    ← Z.frob _ (o ∘ .inr) (Lead.good_of_gen ⟨q, d, Place.mem_prime_self _ _, l⟩ (o ∘ .inl)).1 d.deep ⟨_, d.isFrob.1⟩ d.isFrob, poly_eq Z (b := ⟨_, d.isFrob.1⟩) k,
    inK_of_mem hφ.1, ← tor (⟨s, hs⟩ * ⟨_, d.isFrob.1⟩ * ⟨s, hs⟩⁻¹) ⟨_, hφ.1⟩ (I_le_ramKer _ (out _ m) ((d.isFrob.smul hs).isFrob_iff.1 hφ)),
    map_mul L.tor, map_mul L.tor, map_inv, mul_inv_cancel_comm, ← tor a ⟨_, d.isFrob.1⟩ a3]
  exact a1.2

theorem exists_free_unit (h : L.geo.AreLines Q) {χ} (c : χ ∈ L.clean) :
    ∃ T, Lead.Free (Lead.plus (lev L) Q) T D.B ∧ L.Covers Q T ∧ IsUnit (ev R.ι (Z.eul L Q T) χ) := by
  obtain ⟨T, f, k⟩ := exists_free Z L (T := Lead.plus (lev L) Q) Set.subset_union_left c
  have le : L.T ⊆ T.S := Set.subset_union_left.trans f.le
  have good (w) (m : w ∈ T.S) (n : w ∉ pPlaces p) : D.Good w ∧ w.IsDeep D.K := by
    obtain (a | a) | a := em (w ∈ (Lead.plus (lev L) Q).S)
    · exact ⟨L.modulus.good w a n, L.modulus.deep w a n⟩
    · obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 a
      exact ⟨(D.good_smul (D.K_le_F hg)).2 (line Z h i).1, (h.deep i).deep.smul hg⟩
    · exact Lead.good_of_gen (f.gen ⟨m, a⟩) n
  refine ⟨T, f, ⟨le, ⟨⟨T.level, L.modulus.R_subset.trans le⟩, fun w m n => (good w m n).1, fun w m n => (good w m n).2⟩,
    fun i => f.le (Lead.mem_plus i)⟩, ?_⟩
  let U := (IsUnit.submonoid A).comap (R.point.evHom χ)
  refine U.mul_mem (?_ : IsUnit (ev _ _ _)) (finprod_mem_induction (· ∈ U) U.one_mem (fun _ _ => U.mul_mem) fun v m => isUnit_of_red (C := C) ?_)
  · rw [ev_algebraMap, map_prod]; exact IsUnit.prod_univ_iff.2 fun i => (line Z h i).2.2
  · refine Eq.trans_ne ?_ (k _ m _ (Classical.epsilon_spec (v.out.exists_isFrob D.K)))
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1
    · ext a; simp only [RingHom.comp_apply, IsPoint.evHom_apply]; rw [ev_algebraMap]; rfl
    · rw [IsPoint.evHom_apply, ev_of]; simp

theorem exists_chart (h : L.geo.AreLines Q) {χ} (c : χ ∈ L.clean) : ∃ T, L.Covers Q T ∧ IsUnit (ev R.ι (Z.eul L Q T) χ) ∧
    ∀ x y : n → ℤ_[p], ∃ l, IsTame (T := T) l ∧ dirMono Q l = Expansion.mono x y := by
  obtain ⟨T, f, cov, u⟩ := exists_free_unit Z L h c
  refine ⟨T, cov, u, fun x y => ?_⟩
  have this (k : n ⊕ n) : ∃ a, IsTame (T := T) a ∧
      ∀ j : n ⊕ n, (a (toTorus _ _ (inK _ (j.elim (Q · |>.τ) (Q · |>.φ))))).toAdd = if j = k then 1 else 0 := by
    obtain ⟨a, a1, a2, a3⟩ := Lead.exists_coord (S := lev L) (Lead.tori D.K) f.onto Set.diff_subset h.toIsNew Lead.mem_plus k fun i _ => cov.mem i
    refine ⟨a, fun v s => a3 _ (D.B.place_mem v.emb) _ ((L.geo.dec_range v _).2 ⟨s, rfl⟩), fun j => ?_⟩
    have m : j.elim (Q · |>.τ) (Q · |>.φ) ∈ D.K.toSubgroup := j.rec (fun i => (h.deep i).isTau.1.2) fun i => (h.deep i).isFrob.1
    rw [inK_of_mem m, ← Torus.ofCl_toCl, ← cl_coe]
    split_ifs with e
    exacts [by subst e; exact a1, a2 j e]
  choose a tame e using this
  obtain ⟨l, hl⟩ : ∃ l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p], ∀ g, l g = .ofAdd (∑ k, Sum.elim x (-y) k * (a k g).toAdd) :=
    ⟨⟨.mk' (fun g => .ofAdd (∑ k, Sum.elim x (-y) k * (a k g).toAdd)) fun _ _ => by simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, ofAdd_add],
      IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at e
  exact ⟨l, fun v s => by simp [hl, tame _ v s], by simp only [dirMono, hl, toAdd_ofAdd]; simp [e]⟩

end ArtinSoluble.L.Crys.Root.KuriharaTheta
