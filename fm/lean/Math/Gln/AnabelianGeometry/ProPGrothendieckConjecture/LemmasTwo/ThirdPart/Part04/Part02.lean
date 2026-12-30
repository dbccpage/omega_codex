import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Topology Filter IntermediateField OnePoint ProPGrothendieck.SurfaceActionLimitTower.A Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_monoidHom_openNormal_norm_lt {G : Type} [Group G] [TopologicalSpace G] {l : ℕ} [Fact l.Prime] {S : Set G} {v} (m : v ∈ AbsoluteGenusZero.PadicComplexHoms l S) : ∃ f : G →* Multiplicative ℂ_[l], (∀ x, v x = (f x).toAdd) ∧ ∀ ε > 0, ∃ U : OpenNormalSubgroup G, ∀ x, x ∈ U ↔ ‖v x‖ < ε :=
  ⟨.mk' (ofAdd <| v ·) m.2.1, fun _ => rfl, fun _ e => ⟨⟨⟨(IsUltrametricDist.ball_openAddSubgroup ℂ_[l] e).toAddSubgroup.toSubgroup.comap (.mk' (ofAdd <| v ·) m.2.1), Metric.isOpen_ball.preimage m.1⟩, Subgroup.Normal.comap inferInstance _⟩, fun _ => mem_ball_zero_iff⟩⟩
variable {k F : Type} [Field k] [Field F] [Algebra k F] {ι : k →+* ℂ} {t : F} [IsAlgClosed k] [IsAlgClosed F] [Countable k] (tr : Transcendental k t)
include tr
theorem exists_place_stabilizer_iff_inertiaOverPoint [Algebra.IsAlgebraic k⟮t⟯ F] {a V s} (m : s ∈ InertiaOverPoint t a V) : ∃ P : SphereValuedPlaces F ι, P.1 t = ι a ∧ ∀ g : F ≃ₐ[k⟮t⟯] F, g • P = P ↔ g ∈ InertiaOverPoint t a V := by
  have := ι.charZero
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  obtain ⟨P, e⟩ := surjective_sphereValuedPlace_apply (ι := ι) tr (ι a)
  obtain ⟨W, h⟩ := exists_stabilizer_iff_inertiaOverPoint tr e
  have o := (h 1).1 rfl
  obtain ⟨c, q⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ W V (place_comap_adjoin_eq_of_same_residue tr o.1 m.1 o.2.1 m.2.1)
  refine ⟨c • P, (dn_t ..).trans e, fun g => ?_⟩
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, h]
  exact and_congr (iff_of_true o.1 m.1) (and_congr (iff_of_true o.2.1 m.2.1) (c.surjective.forall.trans (forall_congr' fun x => imp_congr (q x) (by rw [← valuation_algEquiv_lt_one_iff₂ c q]; simp))).symm)
set_option maxHeartbeats 800000 in
theorem exists_transfer_vanishing_on_inertia (lp : OneLoopForEachPoint) (ln : PuncturedLineGroupFree) (xt : ClassesExtendFromDenseGroup) {C : IntermediateField k F} (c : Cv C ∅) (tC : t ∈ C) {l m : ℕ} [Fact l.Prime] [hm : Fact m.Prime] (μ : ℂ_[l] →+ ℂ_[m]) {v} (hv : v ∈ AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel C ∅ l : Set (Ge C))) : ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms m (∅ : Set (Ge C)),
    (∀ P (u : Ge C), PathJoinedEmbeddings ι P (P ∘ u.1) → w u = μ (v u)) ∧ ∀ V, IsPlaceTrivialOnConstants k V → t ∈ V → ∀ s : Ge C, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → w s = 0 := by
  classical
  have := ι.charZero
  obtain ⟨_, _, r, o, e⟩ := (dn_r c).2 t tC tr
  obtain ⟨S, hS⟩ := dn_b (ι := ι) tr o.isOpen_range ⟨1, r.map_one⟩
  obtain ⟨H, _, _, _, ρ, x, ρ1, ρ2, ρ3, fr, cy⟩ := ln k F ι t S tr ‹_›
  obtain ⟨f, hf, nb⟩ := exists_monoidHom_openNormal_norm_lt hv
  have vz u (P : SphereValuedPlaces F ι) a (p : P.1 t = ι a) (q : r u • P = P) : v u = 0 := (exists_stabilizer_iff_inertiaOverPoint tr p).elim fun V h => hv.2.2 u (Subgroup.mem_sInf.2 fun U b => b.2.2.2 V ((h _).1 q).1 id u fun x w => e u x ▸ ((h _).1 q).2.2 x w)
  have off (P : SphereValuedPlaces F ι) {a} (n : a ∉ S) (p : P.1 t = ι a) : P.1 t ∈ (↑) '' (ι '' S)ᶜ := ⟨_, fun ⟨b, w⟩ => n (ι.injective w.2 ▸ w.1), p.symm⟩
  have kr γ (q : ρ γ = 1) : ∃ u, r u = γ ∧ v u = 0 := by
    have z ε (p : 0 < ε) : ∃ u, ‖v u‖ < ε ∧ r u = γ := by
      obtain ⟨U, u⟩ := nb ε p
      have op : IsOpen (U.toSubgroup.map r : Set (F ≃ₐ[k⟮t⟯] F)) := o.isOpenMap _ U.isOpen
      have := (U.toSubgroup.map r).quotient_finite_of_isOpen op
      have := (U.toSubgroup.map r).finiteIndex_of_finite_quotient
      refine (Subgroup.normalCore_le _ ((ρ3 γ).1 q ⟨⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ op))⟩, inferInstance⟩ fun a n V g w b => ?_)).imp fun y => .imp_left (u y).1
      obtain ⟨P, p1, p2⟩ := exists_place_stabilizer_iff_inertiaOverPoint (ι := ι) tr w
      have j : (b * g * b⁻¹) • b • P = b • P := by simp [mul_smul, (p2 g).2 w]
      exact (hS _ _ (off _ n ((dn_t ..).trans p1)) j).imp fun y i => ⟨(u y).2 (by simpa [vz y _ a ((dn_t ..).trans p1) (i ▸ j)]), i⟩
    obtain ⟨u, -, rfl⟩ := z 1 one_pos
    exact ⟨u, rfl, norm_le_zero_iff.1 (le_of_forall_gt fun ε p => (z ε p).elim fun y i => o.injective i.2 ▸ i.1)⟩
  have fx g (P : SphereValuedPlaces F ι) (p : P.1 t ∈ (↑) '' (ι '' S)ᶜ) (q : g • P = P) : ρ g = 1 := by
    obtain ⟨u, n, p⟩ := p
    obtain ⟨a, rfl⟩ | i := _root_.em (u ∈ Set.range ι)
    · exact (exists_stabilizer_iff_inertiaOverPoint tr p.symm).elim fun V h => (ρ3 g).2 fun N b => b a (fun w => n ⟨a, w, rfl⟩) V ((h g).1 q)
    obtain ⟨φ, h, rfl⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range ⟨u, i, p⟩
    rw [inv_eq_one.1 (AlgEquiv.ext fun z => φ.injective (coe_eq_coe.1 (congrFun (congrArg Subtype.val q) z)) : g⁻¹ = 1), map_one]
  obtain ⟨Z, _, _, _, _, _, q, ϖ, q1, q2, q3⟩ := exists_quotient_forallOrbitFibration (dn_c t) (surjective_sphereValuedPlace_apply tr) (sphereValuedPlace_apply_eq_iff_exists_smul tr) ρ1 ρ2 fx
  have st g P (w : ρ g • q P = q P) : ∃ n, ρ n = 1 ∧ (n * g) • P = P := (((q2 _).2.2 _).1 (((q2 P).2.1 g).trans w)).imp fun n => .imp_right (mul_smul n g P).trans
  obtain ⟨_, j⟩ := (dn_holds k F ι C c).1
  obtain ⟨φ₀, rfl, h₀⟩ := j.mem.1
  replace j := (dn_j tr h₀ h₀).1 j
  generalize em φ₀ h₀ = P₀ at j
  obtain ⟨g, g1, g2⟩ := q3 _ lp _ (S.map ⟨ι, ι.injective⟩) isOpenEmbedding_coe (by simp) (q P₀)
  obtain ⟨g, g1, g2⟩ : ∃ g : S → H, (∀ a : S, ∃ P : SphereValuedPlaces F ι, P.1 t = ι a ∧ g a • q P = q P) ∧ ∀ γ, JoinedAmongEmbeddings t P₀ (γ • P₀) → ρ γ ∈ Subgroup.closure (Set.range g) := ⟨fun a => g ⟨_, Finset.mem_map_of_mem _ a.2⟩,
    fun a => (q1.surjective.exists.1 (g1 ⟨_, Finset.mem_map_of_mem _ a.2⟩)).imp fun P => .imp_left (q2 P).1.symm.trans, fun γ w => Subgroup.closure_mono (by rintro _ ⟨⟨_, b⟩, rfl⟩; obtain ⟨a, b', rfl⟩ := Finset.mem_map.1 b; exact ⟨⟨a, b'⟩, rfl⟩)
      (g2 _ ((q2 P₀).2.1 γ ▸ (w.map q1.continuous.continuousOn).mono (by rintro _ ⟨P, ⟨u, n, p⟩, rfl⟩; exact ⟨u, fun ⟨b, w⟩ => n ⟨b, w.2⟩, p.trans (q2 P).1.symm⟩)))⟩
  have dn : Dense (Subgroup.closure (Set.range g) : Set H) := ρ2.forall.2 fun b => mem_closure_iff.2 fun W w p =>
    (dn_g tr (j.sm b) j (w.preimage (f := fun n => ρ (n⁻¹ * b)) (by fun_prop)) (by simpa)).elim fun n i => ⟨_, i.1, g2 _ (by rw [mul_smul]; exact i.2)⟩
  replace fr (Q : Type) [Group Q] [Finite Q] (ξ : S → Q) : ∃ f : H →* Q, IsLocallyConstant f ∧ f ∘ g = ξ := by
    choose f a _ using fr Q
    let : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    exact (Finite.surjective_of_injective (f := fun ξ => f ξ ∘ g) (fun ξ η w => by
      rw [← (a ξ).2, (a ξ).1.continuous.ext_on dn (a η).1.continuous (MonoidHom.eqOn_closure (Set.forall_mem_range.2 (congrFun w))), (a η).2]) ξ).elim fun η w => ⟨_, (a η).1, w⟩
  let O : OpenSubgroup H := ⟨(ρ.comp r).range, ((ρ.isOpenMap_of_sigmaCompact ρ2 ρ1).comp o.isOpenMap).isOpen_range⟩
  have iv u : v (invFun (ρ.comp r) (ρ (r u))) = v u := (kr (r (u⁻¹ * invFun (ρ.comp r) (ρ (r u)))) (by rw [map_mul, map_mul, show ρ (r (invFun _ (ρ (r u)))) = ρ (r u) from invFun_eq (f := ρ.comp r) ⟨u, rfl⟩]; simp)).elim fun y i => by
    rw [← mul_inv_cancel_left u (invFun _ _), hv.2.1, ← o.injective i.1, i.2, add_zero]
  obtain ⟨w, hw, w1⟩ := xt H _ O m (fun h => μ (v (invFun (ρ.comp r) h))) ((Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range g⟩) dn (fun Q _ _ φ => (fr Q fun a => φ ⟨g a, Subgroup.subset_closure ⟨a, rfl⟩⟩).imp fun f => .imp_right fun i d =>
    Subgroup.closure_induction (p := fun x h => f x = φ ⟨x, h⟩) (by rintro _ ⟨a, rfl⟩; exact congrFun i a) (f.map_one.trans φ.map_one.symm) (fun x y _ _ a b => by rw [map_mul, a, b, ← map_mul]; rfl) (fun x _ a => by rw [map_inv, a, ← map_inv]; rfl) d.2)
    (by rintro _ ⟨-, a, rfl⟩ _ ⟨-, b, rfl⟩; simp only [← map_mul, MonoidHom.comp_apply, iv, hv.2.1, map_add])
  obtain ⟨f', hf', -⟩ := exists_monoidHom_openNormal_norm_lt hw
  let R : Ge C →* O := (ρ.comp r).rangeRestrict
  replace w1 u i : w (R u) = μ (v u) := (w1 (R u) i).trans (congrArg μ (iv u))
  refine ⟨w ∘ R, ⟨hw.1.comp ((ρ1.comp o.continuous).subtype_mk _), fun a b => by simp [hw.2.1], by simp⟩, fun P u i => ?_, fun V p tV s i => ?_⟩
  · obtain ⟨φ, rfl, h⟩ := i.mem.1
    replace i : JoinedAmongEmbeddings t (em φ h) ((r u)⁻¹ • em φ h) := (dn_j tr (ψ := φ.comp (r u)) h (h ▸ RingHom.ext fun c => congrArg φ ((r u).commutes (algebraMap k _ c)))).1 ((funext (e u)).symm ▸ i :)
    obtain ⟨_, ⟨n, rfl⟩, b⟩ := dn_g tr (i.trans i.symm) j o.isOpen_range ⟨1, r.map_one⟩
    have := b.sm (r (n⁻¹ * u * n))⁻¹
    rw [show _ • _ • em φ h = (r n)⁻¹ • (r u)⁻¹ • em φ h by simp [mul_smul]] at this
    simpa [hf, hf'] using w1 (n⁻¹ * u * n) (inv_mem_iff.1 (ρ.map_inv _ ▸ g2 _ ((b.trans (i.sm _)).trans (JoinedIn.symm this))))
  obtain ⟨a, b⟩ := place_exists_residue t p tV
  have s1 : r s ∈ InertiaOverPoint t a V := ⟨p, b, fun x y => (e s x).symm ▸ i x y⟩
  obtain ⟨P, p1, p2⟩ := exists_place_stabilizer_iff_inertiaOverPoint (ι := ι) tr s1
  replace p2 := (p2 _).2 s1
  by_cases n : a ∈ S
  swap
  · simp [show R s = 1 from Subtype.ext (fx _ P (off P n p1) p2), hf']
  obtain ⟨V₁, y, y1⟩ := cy a n
  obtain ⟨P₁, p3, p4⟩ := exists_place_stabilizer_iff_inertiaOverPoint (ι := ι) tr (y1.ge (subset_closure (one_mem _))).choose_spec.1
  obtain ⟨P₂, p5, p6⟩ := g1 ⟨a, n⟩
  obtain ⟨h, rfl⟩ := (sphereValuedPlace_apply_eq_iff_exists_smul tr ..).1 (p5.trans p1.symm)
  obtain ⟨_, ⟨u, rfl⟩, d1⟩ := dn_g tr (j.sm h) j o.isOpen_range ⟨1, r.map_one⟩
  rw [← mul_smul] at d1
  obtain ⟨d, rfl⟩ : ∃ d, h = r u * d := ⟨_, (mul_inv_cancel_left ..).symm⟩
  rw [inv_mul_cancel_left] at d1
  obtain ⟨z, z1⟩ := (sphereValuedPlace_apply_eq_iff_exists_smul tr _ (d • P₂)).1 (p3.trans (p5.symm.trans (dn_t ..).symm))
  have cl b (i : b • q (d • P₂) = q (d • P₂)) {T : Set H} (c : IsClosed T) (p : ∀ n : ℤ, (ρ z * y * (ρ z)⁻¹) ^ n ∈ T) : b ∈ T := by
    obtain ⟨b, rfl⟩ := ρ2 b
    obtain ⟨n, n1, n2⟩ := st (z⁻¹ * b * z) P₁ (by rw [← z1, (q2 _).2.1] at i; simp [mul_smul, i])
    simpa [n1, mul_assoc] using (c.preimage (f := fun b => ρ z * b * (ρ z)⁻¹) (by fun_prop)).closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; simpa using p n) (y1.le ⟨_, (p4 _).1 n2, rfl⟩)
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨L, L1, L2⟩ : ∃ L : H → O, Continuous L ∧ ∀ b, (L b).1 = b ^ O.toSubgroup.normalCore.index := ⟨fun b => ⟨_, Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ b)⟩, by fun_prop, fun _ => rfl⟩
  have L3 b (n : ℤ) : w (L (b ^ n)) = n * w (L b) := by rw [show L (b ^ n) = L b ^ n from Subtype.ext (by simp [L2, ← zpow_natCast, zpow_comm])]; simp [hf']
  obtain ⟨χ, χ1, χ2⟩ := fr (Multiplicative (ZMod m)) fun _ => ofAdd 1
  have G1 : (ρ d * g ⟨a, n⟩ * (ρ d)⁻¹) • q (d • P₂) = q (d • P₂) := by simp [(q2 _).2.1, mul_smul, p6]
  have G2 : w (L (ρ d * g ⟨a, n⟩ * (ρ d)⁻¹)) = 0 := by
    obtain ⟨b, i⟩ := (ρ.comp r).rangeRestrict_surjective (L (ρ d * g ⟨a, n⟩ * (ρ d)⁻¹))
    have i' : ρ (r b) = _ := (congrArg Subtype.val i).trans (L2 _)
    obtain ⟨_, n1, n2⟩ := st (r b) (d • P₂) (i' ▸ (MulAction.stabilizer H _).pow_mem G1 _)
    obtain ⟨b', rfl, n3⟩ := kr _ n1
    have := vz (b' * b) _ a ((dn_t ..).trans p5) (r.map_mul .. ▸ n2)
    rw [hv.2.1, n3, zero_add] at this
    exact i ▸ (w1 b (show ρ (r b) ∈ _ from i' ▸ pow_mem (mul_mem (mul_mem (g2 d d1) (Subgroup.subset_closure ⟨_, rfl⟩)) (inv_mem (g2 d d1))) _)).trans (by rw [this, map_zero])
  have G3 := (cl _ G1 ((χ1.isClosed_fiber 1).union (isClosed_eq (hw.1.comp L1).norm (continuous_const (y := ‖w (L (ρ z * y * (ρ z)⁻¹))‖)))) fun n => (_root_.em ((m : ℤ) ∣ n)).imp (by
    rintro ⟨n, rfl⟩; exact (map_zpow ..).trans (toAdd.injective (by simp))) fun i => show ‖w _‖ = _ by
      rw [L3, norm_mul, ← map_intCast (algebraMap ℚ_[m] ℂ_[m]), norm_algebraMap', (Padic.norm_int_le_one n).eq_of_not_lt (mt (Padic.norm_intCast_lt_one_iff).1 i), one_mul]).resolve_left (by simp [show χ (g ⟨a, n⟩) = _ from congrFun χ2 _])
  have G4 : w (L _) = 0 := cl (ρ (r (u⁻¹ * s * u))) (by rw [← (q2 _).2.1, map_mul, map_mul, map_inv, mul_smul, mul_smul, ← mul_smul _ d, p2, mul_smul, inv_smul_smul]) (isClosed_eq (hw.1.comp L1) continuous_const) fun n =>
    (L3 _ n).trans (mul_eq_zero_of_right _ (norm_eq_zero.1 (G3.symm.trans (norm_eq_zero.2 G2))))
  rw [show L (ρ (r (u⁻¹ * s * u))) = R (u⁻¹ * s * u) ^ _ from Subtype.ext (L2 _)] at G4
  simpa [hf', Subgroup.FiniteIndex.index_ne_zero] using G4
omit tr
theorem classesTransferBetweenPrimes_of_padicSimpson (lp : OneLoopForEachPoint) (ln : PuncturedLineGroupFree) (xt : ClassesExtendFromDenseGroup) : ClassesTransferBetweenPrimes := by
  intro k F _ _ _ _ _ _ ι C l m _ hm μ c v hv
  have := ι.charZero
  have := c.2.2.2.1
  have := compactSpace_Ge C
  obtain ⟨t, tC, tr⟩ := (dn_r c).1
  obtain ⟨w, hw, a, b⟩ := exists_transfer_vanishing_on_inertia (ι := ι) tr lp ln xt c tC μ hv
  obtain ⟨w', hw', a', b'⟩ := exists_transfer_vanishing_on_inertia (ι := ι) (fun n => tr (IsAlgebraic.inv_iff.1 n)) lp ln xt c (inv_mem tC) μ hv
  obtain ⟨⟨P, j⟩, dn⟩ := dn_holds k F ι C c
  obtain ⟨f, hf, nb⟩ := exists_monoidHom_openNormal_norm_lt hw
  obtain rfl : w = w' := hw.1.ext_on (s := {u : Ge C | PathJoinedEmbeddings ι P (P ∘ u.1)}) (fun g => mem_closure_iff.2 fun W o i => by
    obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul g)) (by simpa)
    obtain ⟨φ, rfl, h⟩ := j.mem.1
    exact (dn (φ ∘ g.1) φ N.toOpenSubgroup (.refl ⟨φ.comp g.1, rfl, h ▸ RingHom.ext fun c => congrArg φ (g.1.commutes (algebraMap k _ c))⟩) j).elim fun u q => ⟨g * u, n q.1, q.2⟩) hw'.1 fun u q => (a P u q).trans (a' P u q).symm
  refine ⟨w, ⟨hw.1, hw.2.1, fun x n => norm_le_zero_iff.1 (le_of_forall_gt fun ε e => (nb ε e).elim fun U u => (u x).1 (Subgroup.mem_sInf.1 n U.toSubgroup ⟨inferInstance, U.isOpen, ?_, fun V p _ s i => (u s).2 ?_⟩))⟩, a⟩
  · have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    exact IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun y => (exists_norm_prime_pow_smul_lt (w y) e).imp fun n o => (QuotientGroup.eq_one_iff (y ^ _)).2 ((u _).2 (by simpa [hf] using o)))
  simpa [(V.mem_or_inv_mem t).elim (b V p · s i) (b' V p · s i)]
theorem classesTransferBetweenPrimes_holds : ClassesTransferBetweenPrimes := classesTransferBetweenPrimes_of_padicSimpson (lp_of liftsExist_holds) puncturedLineGroupFree_holds liftingStatement_holds
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
