import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q}
  {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring Ω}
omit [IsAlgClosed Ω] in
theorem mem_isInducedByPadicInertia_iff_conj_cusp (m : brM h S V) (U i) (s : Ge M) (o : ∀ z, s.1 z ∈ U ↔ z ∈ V i) (y) : y ∈ AbsoluteGenusZero.InertiaImage h U ↔ ∃ t, h s * S.c i t * (h s)⁻¹ = y := by
  rw [iv_eq_conj_image s o, (m.1 i).2.1, ← Set.range_comp]; rfl
theorem level_is_curve_group₂ (G : HyperbolicCurves.IsProPCurveGroup p C h) (m : brM h S V) {O : OpenSubgroup Y.Q} {P : Type} [Group P] [TopologicalSpace P] [Pf P] {n a : ℕ} {z : Fin (n + 2) → P} {q : O.toSubgroup →* P} (fe : A.IsFreeProPOn₂ p z) (qc : Continuous q)
    (qs : Function.Surjective q) {X : Set Y.Q} {K} (qk : q.ker.map O.toSubgroup.subtype = K) (kx : K ≤ (Subgroup.closure X).topologicalClosure) (hX : ∀ w ∈ X, w ∈ K ∧ ∃ i o t, o * S.c i t * o⁻¹ = w ∧ ∀ t, (o * S.c i t * o⁻¹) ^ p ^ a ∈ K)
    (nc : ¬ commutator P ≤ (Subgroup.closure (q '' {d | ∃ i o t, d.1 = o * S.c i t * o⁻¹})).topologicalClosure) : ∃ (L : IntermediateField (Qb p) Ω) (j : Ge L →* Ge M) (κ : Ge L →* O.toSubgroup),
    (∀ z, z ∈ L ↔ ∀ u, h u ∈ O → u.1 z = z) ∧ (∀ v z, (j v).1 z = v.1 z) ∧ (∀ v, (κ v).1 = h (j v)) ∧ (∀ u, h u ∈ O → ∃ v, j v = u) ∧ (∃ C 𝓙, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓙 L C (q.comp κ)) ∧ (¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p) ∧
      ∀ U y, y ∈ AbsoluteGenusZero.InertiaImage (q.comp κ) U ↔ ∃ d : O.toSubgroup, d.1 ∈ AbsoluteGenusZero.InertiaImage h U ∧ q d = y := by
  subst qk
  obtain ⟨cv, hc, hs, hk⟩ := G
  have := cv.2.2.2.1
  have oO := O.isOpen
  obtain ⟨L, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ (O.toSubgroup.comap h) (oO.preimage hc)
  have cy : Cv L ∅ := cv_of_isOpen_fixing cv le (by convert oO.preimage hc using 1; exact Set.ext fun s => (hy s).symm)
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := L)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = O.toSubgroup.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oO.preimage hc using 1; exact congrArg SetLike.coe rg⟩
  obtain ⟨κ, ke⟩ : ∃ κ : Ge L →* O.toSubgroup, ∀ v, (κ v).1 = h (j v) := ⟨(h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩, fun _ => rfl⟩
  have lf : ∀ u, h u ∈ O → ∃ v, j v = u := fun u o => rg.ge o
  obtain ⟨k, ek⟩ : ∃ k, k = q.comp κ := ⟨_, rfl⟩
  have kc : Continuous k := ek ▸ qc.comp (continuous_induced_rng.2 ((hc.comp jc).congr fun v => (ke v).symm))
  have ks : Function.Surjective k := ek ▸ qs.comp fun y => by
    obtain ⟨u, e⟩ := hs y.1
    obtain ⟨v, rfl⟩ := lf u (e ▸ y.2)
    exact ⟨v, Subtype.ext ((ke v).trans e)⟩
  have iv : ∀ U y, y ∈ AbsoluteGenusZero.InertiaImage k U ↔ ∃ d : O.toSubgroup, d.1 ∈ AbsoluteGenusZero.InertiaImage h U ∧ q d = y := fun U y => ek ▸ ⟨fun ⟨v, l, e⟩ => ⟨κ v, ⟨j v, fun x o => je v x ▸ l x o, (ke v).symm⟩, e⟩, by
    rintro ⟨d, ⟨s, l, e⟩, rfl⟩
    obtain ⟨v, rfl⟩ := lf s (e ▸ d.2)
    exact ⟨v, fun x o => je v x ▸ l x o, congrArg q (Subtype.ext ((ke v).trans e))⟩⟩
  have on : ∀ U, (∀ y ∈ AbsoluteGenusZero.InertiaImage k U, y = 1) → AbsoluteGenusZero.InertiaImage k U = {1} := fun U o => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => by simp, map_one k⟩, o⟩
  have o1 : ∀ U, AbsoluteGenusZero.InertiaImage h U = {1} → AbsoluteGenusZero.InertiaImage k U = {1} := fun U o => on U fun y l => let ⟨d, l, e⟩ := (iv U y).1 l; by rw [← e, show d = 1 from Subtype.ext (o.le l), map_one]
  have cj := mem_isInducedByPadicInertia_iff_conj_cusp m
  have ob := (place_comap_and_exists_conj ⊤ isClosed_univ L.val forall_top_fixed_iff_mem_range_val).2
  let C' : Set (ValuationSubring L) := {W | ∃ U, IsPlaceTrivialOnConstants (Qb p) U ∧ U.comap (algebraMap L Ω) = W ∧ AbsoluteGenusZero.InertiaImage k U ≠ {1}}
  have of : ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage k U = {1} → U.comap (algebraMap L Ω) ∉ C' := fun U u o ⟨U', u', e, l⟩ => by
    obtain ⟨s, -, f⟩ := (ob U u).2 U' u' (SetLike.ext_iff.1 e.symm)
    exact l (by simp [iv_eq_conj_image s f, o])
  have nn : ¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p := fun o => nc (Subgroup.commutator_le.2 fun x _ y _ => by
    obtain ⟨u, rfl⟩ := ks x
    obtain ⟨v, rfl⟩ := ks y
    have := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure {y : P | ∃ d : O.toSubgroup, (∃ i o t, d.1 = o * S.c i t * o⁻¹) ∧ q d = y})
    have := Nu_le_comap_of_Iv_subset fe.1 kc ks _ (Subgroup.isClosed_topologicalClosure (Subgroup.normalClosure {y : P | ∃ d : O.toSubgroup, (∃ i o t, d.1 = o * S.c i t * o⁻¹) ∧ q d = y})) (fun U u _ y l => by
      obtain o | ⟨i, s, o⟩ := m.2 U u
      · exact (o1 U o).le l ▸ one_mem _
      · obtain ⟨d, l, e⟩ := (iv U y).1 l
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨d, ⟨i, _, ((cj U i s o _).1 l).imp fun _ => Eq.symm⟩, e⟩)) (o (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))
    rw [Subgroup.mem_comap, map_commutatorElement] at this
    refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono fun w l => ?_) this
    obtain ⟨_, ⟨b, ⟨i, o, t, e⟩, rfl⟩, l⟩ := Group.mem_conjugatesOfSet_iff.1 l
    obtain ⟨c, rfl⟩ := isConj_iff.1 l
    obtain ⟨c, rfl⟩ := qs c
    exact ⟨c * b * c⁻¹, ⟨i, c * o, t, by simp [e, mul_assoc]⟩, by simp⟩)
  refine ⟨L, j, κ, fun z => ⟨fun o u l => (hy u).1 l z o, hz z⟩, je, ke, lf, ek ▸ ⟨C', _, ⟨cy.1, cy.2.1, cy.2.2.1, cy.2.2.2.1, ?_⟩, kc, ks, ?_, ?_, rfl⟩, nn, ek ▸ iv⟩
  · let _ : Algebra M L := (inclusion le).toRingHom.toAlgebra
    have : IsScalarTower M L Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic M L := .tower_bot_of_injective (A := Ω) (algebraMap L Ω).injective
    obtain ⟨g, gn⟩ := exists_genus_of_Cv cy
    refine ((finite_places_comap_mem gn _ (Set.finite_range fun i => (V i).comap (algebraMap M Ω))).image Subtype.val).subset ?_
    rintro _ ⟨U, u, rfl, l⟩
    obtain ⟨i, s, o⟩ := (m.2 U u).resolve_left (mt (o1 U) l)
    exact ⟨⟨_, SurfaceActionLimitTower.A.place_algebraMap_mem (ob U u).1, (ob U u).1.1⟩, ⟨i, SetLike.ext fun z : M => (o z).symm.trans (iff_of_eq (congrArg (· ∈ U) (s.1.commutes z)))⟩, rfl⟩
  · rw [q2_nu]
    refine le_antisymm (fun v o => Subgroup.mem_sInf.2 fun U u => ?_) (Nu_le_comap_of_Iv_subset fe.1 kc ks ⊥ isClosed_singleton fun U u l => (show AbsoluteGenusZero.InertiaImage k U = {1} from not_not.1 fun o => l ⟨U, u, rfl, o⟩).le)
    obtain ⟨u1, u2, ⟨b, u3⟩, u4⟩ := u
    have i : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → AbsoluteGenusZero.InertiaImage k W = {1} → ∀ s : Ge M, h s ∈ O → (∀ x ∈ W, W.valuation (s.1 x - x) < 1) → s ∈ U.map j := fun W w e s f l => by
      obtain ⟨t, rfl⟩ := lf s f
      exact ⟨t, u4 W w (of W w e) t fun x m => je t x ▸ l x m, rfl⟩
    have a1 := a0_main h Y.pro hc (hk.trans (q2_nu M C).symm) _ (U.map j) b oO (jo.isOpenMap _ u2) (by
      rw [← rg]
      refine ⟨fun ⟨_, x, r⟩ m ⟨_, y, r'⟩ => ?_⟩
      subst r r'
      exact ⟨y * x * y⁻¹, u1.conj_mem x ((Subgroup.mem_map_iff_mem ji).1 m) y, by simp⟩)
      (by rw [← rg, j.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right, u3])
      fun W w e s l => i W w (o1 W e) s (by rw [e.le ⟨s, l, rfl⟩]; exact O.one_mem) l
    rw [← Subgroup.mem_map_iff_mem ji, ← Subgroup.comap_map_eq_self a1]
    refine Subgroup.topologicalClosure_minimal _ (t := (U.map j).map h) ((Subgroup.closure_le _).2 fun w l => ?_) (((U.isClosed_of_isOpen u2).isCompact.image jc).image hc).isClosed
      (kx ⟨κ v, (ek ▸ o :), ke v⟩)
    obtain ⟨l, c, d, t, rfl, x⟩ := hX w l
    obtain ⟨s, rfl⟩ := hs d
    obtain ⟨W, w, e⟩ := exists_place_apply_mem_iff (m.1 c).1 s
    obtain ⟨u, l', f⟩ := (cj W _ s e _).2 ⟨t, rfl⟩
    refine ⟨u, i W w (on W fun y l => free_eq_one_of_pow_prime_pow_eq_one (a := a) fe ?_) u (f ▸ Subgroup.map_subtype_le _ l) l', f⟩
    obtain ⟨d, l₂, rfl⟩ := (iv W y).1 l
    obtain ⟨t, e⟩ := (cj W _ s e _).1 l₂
    exact (map_pow q d _).symm.trans ((Subgroup.mem_map_iff_mem (x := d ^ p ^ a) Subtype.val_injective).1 (e ▸ x t :))
  · by_contra! o
    exact nn (Subgroup.commutator_le.2 fun x _ y _ => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 ((q2_nu L C').le (o x y)) U ⟨u.1, u.2.1, u.2.2.1, fun W w _ => u.2.2.2 W w id⟩)
variable (S) in
def obC (y : Fin (r + 1) × Y.Q) : Multiplicative ℤ_[p] →* Y.Q := (MulAut.conj y.2).toMonoidHom.comp (S.c y.1).toMonoidHom
theorem continuous_cusp_hom (y) : Continuous (obC S y) := (continuous_const.mul (S.c y.1).continuous).mul continuous_const
theorem cusp_hom_pow_mem_of_isClosed {H : Subgroup Y.Q} (c : IsClosed (H : Set Y.Q)) {y n} (o : cu S y.1 y.2 ^ n ∈ H) (t) : obC S y t ^ (n : ℕ) ∈ H :=
  PadicInt.denseRange_natCast.induction_on (p := fun t => obC S y (ofAdd t) ^ n ∈ H) t.toAdd (c.preimage (((continuous_cusp_hom y).comp continuous_ofAdd).pow n)) fun k => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow, pow_right_comm]; exact pow_mem o k
theorem classes_two_poles_separate_cusps (rc : ClassesWithTwoPoles) (U : OpenSubgroup Y.Q) (u : ∀ i q, cu S i q ∈ U) {y y'} (n : ¬ CuspRelationOverLayer U.toSubgroup y y') : ∃ H : Subgroup Y.Q, IsClosed (H : Set Y.Q) ∧ ∀ w t,
    (¬ CuspRelationOverLayer U.toSubgroup w y → ¬ CuspRelationOverLayer U.toSubgroup w y' → obC S w t ∈ H) ∧ (CuspRelationOverLayer U.toSubgroup w y → obC S w t ∈ H → t = 1) := by
  obtain ⟨e, c, he⟩ := ((rc p Y r S U).2 u).2 _ _ _ _ n
  have k : IsClosed (e.ker.map U.toSubgroup.subtype : Set Y.Q) := U.isClosed.isClosedMap_subtype_val _ (isClosed_eq c continuous_const)
  have m : ∀ w t, obC S w t ∈ U.toSubgroup := fun w t => by simpa using cusp_hom_pow_mem_of_isClosed (n := 1) U.isClosed (by simpa using u w.1 w.2) t
  refine ⟨_, k, fun w t => ⟨fun a b => by simpa only [pow_one] using cusp_hom_pow_mem_of_isClosed (n := 1) k ⟨⟨_, u w.1 w.2⟩, (he _ _ _ rfl).2 a b, (pow_one _).symm⟩ t, fun a ⟨d, b, o⟩ => ?_⟩⟩
  obtain rfl : d = ⟨_, m w t⟩ := Subtype.ext o
  exact (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (e.comp ((obC S w).codRestrict _ (m w))) (.id _) (c.comp ((continuous_cusp_hom w).subtype_mk _)) continuous_id ((he _ _ _ rfl).1 a)) t).symm.trans b
theorem exists_generators_conj_cusp_pow_mem (rc : ClassesWithTwoPoles) (l : Lw S) (g0 : l.G 0 = (0, 1)) {𝓘 𝓨 : Set (Set Y.Q)} (i1 : ∀ y, Set.range (obC S y) ∈ 𝓘) (i2 : ∀ H ∈ 𝓘, H = {1} ∨ ∃ y, H = Set.range (obC S y)) {Z} (cv : l.Cv Z) (y1 : ∀ H ∈ 𝓨, ∃ y ∈ Z, H = Set.range (obC S y)) :
    IsCuspModifiedLevel 𝓘 𝓨 (Set.range (obC S (0, 1))) (p ^ l.a) l.U l.K ∧ ∃ X, l.K ≤ (Subgroup.closure X).topologicalClosure ∧ ∀ w ∈ X, w ∈ l.K ∧ ∃ i o t, o * S.c i t * o⁻¹ = w ∧ ∀ t, (o * S.c i t * o⁻¹) ^ p ^ l.a ∈ l.K := by
  obtain ⟨-, sc, -, -, -, s1, cl⟩ := l.cl
  obtain ⟨x2, uq, ⟨m₀, hm⟩, -⟩ := l.cs
  have u : ∀ i q, cu S i q ∈ l.U := fun i q => let ⟨d, e, _⟩ := cl i q; e ▸ d.2
  have rf : ∀ (U : Subgroup Y.Q) (y : Fin (r + 1) × Y.Q), CuspRelationOverLayer U y y := fun U y => ⟨rfl, by simp⟩
  have ne : ∀ {w a b}, a ≠ b → CuspRelationOverLayer l.U.toSubgroup w (l.G a) → ¬ CuspRelationOverLayer l.U.toSubgroup w (l.G b) := fun n a b => n ((uq _).unique a b)
  let F := fun R : Fin l.ν → Prop => {H | ∃ w m, R m ∧ CuspRelationOverLayer l.U.toSubgroup w (l.G m.succ) ∧ H = Set.range (obC S w)}
  have st : ∀ R, ∀ v ∈ l.U, ∀ H ∈ F R, MulAut.conj v '' H ∈ F R := by
    rintro R v o _ ⟨w, m, a, b, rfl⟩
    exact ⟨(w.1, v * w.2), m, a, ⟨b.1, mul_assoc v _ _ ▸ mul_mem o b.2⟩, by rw [← Set.range_comp]; congr 1; ext t; simp [obC, mul_assoc]⟩
  have df : ∀ y, CuspRelationOverLayer l.U.toSubgroup y (l.G 0) ∨ (∃ m ∈ l.𝓜, CuspRelationOverLayer l.U.toSubgroup y (l.G m.succ)) → Set.range (obC S y) ∉ F (· ∉ l.𝓜) := by
    rintro y o ⟨w, m, a, b, e⟩
    obtain ⟨t, e⟩ := e.le ⟨ofAdd 1, rfl⟩
    have d : ∀ k ∈ l.𝓜, m.succ ≠ k.succ := fun k c e => a (Fin.succ_injective _ e ▸ c)
    refine one_ne_zero (α := ℤ_[p]) (show ofAdd (1 : ℤ_[p]) = 1 from ?_)
    rcases o with o | ⟨k, c, o⟩
    · obtain ⟨H, -, z⟩ := classes_two_poles_separate_cusps rc _ u (ne (Fin.succ_ne_zero m₀).symm (rf _ _))
      exact (z y _).2 o (e ▸ (z w t).1 (ne (Fin.succ_ne_zero m) b) (ne (d _ hm) b))
    · obtain ⟨H, -, z⟩ := classes_two_poles_separate_cusps rc _ u (ne (Fin.succ_ne_zero k) (rf _ _))
      exact (z y _).2 o (e ▸ (z w t).1 (ne (d _ c) b) (ne (Fin.succ_ne_zero m) b))
  have k1 : ∀ w m t, CuspRelationOverLayer l.U.toSubgroup w (l.G m.succ) → obC S w t ^ (if m ∈ l.𝓜 then p ^ l.a else 1) ∈ l.K := fun w m t b => cusp_hom_pow_mem_of_isClosed (Subgroup.isClosed_topologicalClosure _) (Subgroup.le_topologicalClosure _ (by
    exact ⟨_, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self m.succ.succ)) ⟨_, b.2⟩, by
      simp only [Fin.cons_succ, ← conj_pow, map_pow]; congr 1; simp [x2, cu, b.1, mul_assoc]⟩)) t
  have k2 : l.K ≤ (Subgroup.closure (⋃₀ F (· ∉ l.𝓜) ∪ (· ^ p ^ l.a) '' ⋃₀ F (· ∈ l.𝓜))).topologicalClosure := Subgroup.topologicalClosure_mono (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 fun w o => by
    obtain ⟨_, ⟨i, rfl⟩, o⟩ := Group.mem_conjugatesOfSet_iff.1 o
    obtain ⟨c, rfl⟩ := isConj_iff.1 o
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
    · simp
    rcases i.eq_zero_or_eq_succ with rfl | ⟨m, rfl⟩
    · simp
    have b := fun R a => st R _ c.2 _ ⟨_, m, a, rf _ _, rfl⟩
    refine Subgroup.subset_closure ((em (m ∈ l.𝓜)).symm.imp (fun a => ⟨_, b _ a, _, ⟨ofAdd 1, rfl⟩, ?_⟩) fun a => ⟨_, ⟨_, b _ a, _, ⟨ofAdd 1, rfl⟩, rfl⟩, ?_⟩) <;> simp [a, x2, cu, obC]))
  have k3 : ∀ w ∈ ⋃₀ F (· ∉ l.𝓜) ∪ (· ^ p ^ l.a) '' ⋃₀ F (· ∈ l.𝓜), w ∈ l.K ∧ ∃ y m t, CuspRelationOverLayer l.U.toSubgroup y (l.G (Fin.succ m)) ∧ obC S y t = w ∧ ∀ t, obC S y t ^ p ^ l.a ∈ l.K := by
    rintro _ (⟨_, ⟨w, m, a, b, rfl⟩, t, rfl⟩ | ⟨_, ⟨_, ⟨w, m, a, b, rfl⟩, t, rfl⟩, rfl⟩) <;> have := (k1 w m · b) <;> simp only [a, if_true, if_false, pow_one] at this
    exacts [⟨this t, w, m, t, b, rfl, fun t => pow_mem (this t) _⟩, ⟨this t, w, m, _, b, map_pow _ _ _, this⟩]
  refine ⟨⟨_, _, ?_, by rintro _ (⟨w, -, -, -, rfl⟩ | ⟨w, -, -, -, rfl⟩) <;> exact i1 w, fun v o H => ⟨st _ v o H, st _ v o H⟩, Set.disjoint_left.2 fun H o => let ⟨y, a, e⟩ := y1 H o; e ▸ df y (cv y a), df _ (.inl (g0 ▸ rf _ _)), ?_,
    k2.antisymm (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun w o => (k3 w o).1) (Subgroup.isClosed_topologicalClosure _))⟩, _, k2, fun w o => (k3 w o).imp_right fun ⟨y, _, t, _, e⟩ => ⟨y.1, y.2, t, e⟩⟩
  · rintro w ⟨H, a, b⟩
    obtain rfl | ⟨y, rfl⟩ := i2 H a
    · exact b ▸ l.U.one_mem
    · obtain ⟨t, rfl⟩ := b
      simpa using cusp_hom_pow_mem_of_isClosed (n := 1) l.U.isClosed (by simpa using u y.1 y.2) t
  rintro _ ⟨⟨t, rfl⟩, o⟩
  let σ := (PadicInt.toZModPow 1).toAddMonoidHom.toMultiplicative.comp l.s
  let U : OpenSubgroup Y.Q := ⟨σ.ker.map l.U.toSubgroup.subtype, l.U.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {1}).preimage (f := σ) ((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp sc) 1).continuous)⟩
  have le : U.toSubgroup ≤ l.U.toSubgroup := Subgroup.map_subtype_le _
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  obtain ⟨H, c, z⟩ := classes_two_poles_separate_cusps (S := S) rc U (fun i q => let ⟨d, e, _, f⟩ := cl i q; ⟨d, by simp [σ, f], e⟩) (y := (0, 1)) (y' := (0, (l.x 1)⁻¹)) fun ⟨_, d, a, e⟩ => by
    obtain rfl : d = l.x 1 := Subtype.ext (by simpa using e)
    simp [σ, s1] at a
  refine (congrArg _ ((z _ t).2 (rf _ _) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le H).2 fun w o => ?_) c (k2 o)))).trans (map_one _)
  obtain ⟨-, y, m, t, b, rfl, -⟩ := k3 w o
  have := g0 ▸ ne (Fin.succ_ne_zero m) b
  exact (z y t).1 (fun a => this ⟨a.1, le a.2⟩) fun a => this ⟨a.1, by simpa using mul_mem (le a.2) (l.x 1)⁻¹.2⟩
theorem genusOneOrbitLemma_of_metabelianQuotients (rc : ClassesWithTwoPoles) (mb : LeadingTermExists) (br : GenusOneConnectingLemma) : T.GenusOneOrbitLemma := by
  classical
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 p2 fe mc g1 Z hZ
  have : Pf Q := {}
  obtain ⟨G, x0, y0, ne⟩ := q2_gh mc
  obtain ⟨g, n, S, V, T, ε, m, t, gn⟩ := exists_surface_tower_genus p2 G
  obtain ⟨rfl, n0⟩ := genus_eq_one_and_cusps_ne_zero G ne m g1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  let Y : Su p := { Q := Q, g := 1, nn := fun _ => 2, odd := p2, pro := S.pro, sf := ⟨fun _ => le_rfl, (CuspidalExtension.unitriangular_CU_holds p 1 _ Q S (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S.dense⟩ }
  obtain ⟨Z', z1, z2⟩ := fieldMapsAct_holds p Ω Q M C r x h 𝓘 p2 fe mc
  obtain ⟨N, md, nz⟩ := exists_Md_containing (Y := Y) G t (Z ∪ Z') (fun z o => (Finset.mem_union.1 o).elim (hZ z) (z1 z)) fun γ g a b => (z2 γ g (fun z o => a z (Finset.mem_union_right _ o)) b).imp fun _ o => o.2.1
  have := G.1.2.2.2.1
  obtain ⟨o1, o2⟩ := place_comap_and_exists_conj h.ker (isClosed_eq G.2.1 continuous_const) ε t.2
  have mk : B.IsGenusOneWithCusps (Y := Y) T S := ⟨gn, fun i => (V i).comap ε.toRingHom, fun i => ⟨(o2 _ (m.1 i).1).1, fun d => by rw [Kv_iff_mem_Iv (Y := Y) G t (m.1 i).1 fun _ => .rfl, (m.1 i).2.1]⟩, fun W d w d1 o => by
    obtain ⟨U, u, l⟩ := o1 W w
    obtain k | ⟨i, s, k⟩ := m.2 U u
    · exact (d1 (k.le ((Kv_iff_mem_Iv (Y := Y) G t u l d).1 o))).elim
    · exact ⟨i, h s, fun a => by rw [← l, t.1, k]; rfl⟩⟩
  obtain ⟨N', le, md', mb⟩ := mb p Y T N md n S mk
  obtain ⟨e, e0, br⟩ := br p Y T N' md' n S mk
  have cj := mem_isInducedByPadicInertia_iff_conj_cusp (Y := Y) m
  have i1 : ∀ y, Set.range (obC (Y := Y) S y) ∈ 𝓘 := fun ⟨i, q⟩ => by
    obtain ⟨s, rfl⟩ := G.2.2.1 q
    obtain ⟨W, w, o⟩ := exists_place_apply_mem_iff (m.1 i).1 s
    exact mc.2.2.2.2.2.ge ⟨W, w, (Set.ext (cj W i s o)).symm⟩
  have i3 : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → AbsoluteGenusZero.InertiaImage h W = {1} ∨ ∃ y, AbsoluteGenusZero.InertiaImage h W = Set.range (obC (Y := Y) S y) := fun W w => (m.2 W w).imp_right fun ⟨i, s, o⟩ => ⟨(i, h s), Set.ext (cj W i s o)⟩
  have i2 : ∀ H ∈ 𝓘, H = {1} ∨ ∃ y, H = Set.range (obC (Y := Y) S y) := fun H o => let ⟨W, w, f⟩ := mc.2.2.2.2.2.le o; f ▸ i3 W w
  refine ⟨_, ⟨i1 (0, 1), fun o => one_ne_zero (α := ℤ_[p]) (((CuspidalExtension.unitriangular_CU_holds p 1 _ Q S (by omega)).2.2 0).1 (a₁ := ofAdd 1) (a₂ := 1) (by simpa [obC] using o.le ⟨ofAdd 1, rfl⟩))⟩, fun 𝓨 f y0 => ?_⟩
  choose! c hc using fun H (o : H ∈ 𝓨) => (i2 H (y0 o).1).resolve_left (y0 o).2
  refine (mb e e0 (f.toFinset.image c)).mono ?_
  rintro _ ⟨l, rfl, g0, cv, b⟩
  obtain ⟨P, hP⟩ := br l b
  obtain ⟨mv, X, x1, x2⟩ := exists_generators_conj_cusp_pow_mem rc l g0 i1 i2 cv fun H o => ⟨_, Finset.mem_image_of_mem c (f.mem_toFinset.2 o), hc H o⟩
  obtain ⟨f1, qc, qs, qk, hd⟩ := P.fe
  have : Pf P.P := {}
  obtain ⟨L, j, κ, hL, je, ke, lf, ⟨C', 𝓙, mc'⟩, nn, iv⟩ := level_is_curve_group₂ (Y := Y) G m f1 qc qs qk x1 x2 P.ge
  suffices key : ∀ (O : Subgroup P.P) ψ, B.NontrivialAtCuspsWithTails₂ T N' P O ψ → brA (P.q.comp κ) Z O ψ from ⟨{ O := P.O, P := P.P, r := P.n, x := P.z, q := P.q, L := L, k := P.q.comp κ, fe := ⟨f1, ⟨C', 𝓙, mc'⟩, nn⟩, lk := ⟨hL, fun u v _ e => congrArg P.q (Subtype.ext
    ((congrArg h (Subtype.ext (AlgEquiv.ext fun x => (e x).trans (je v x).symm))).trans (ke v).symm))⟩ }, ⟨l.U, hd.2.2, qk ▸ mv⟩, fun W w => (hP W w).imp fun O o => ⟨o.1, Bl_of_continuous_mulEquiv (.refl _) continuous_id continuous_id (key _) o.2⟩⟩
  rintro O ψ ⟨cp, d, w, b, s, y, dw, d1, d2, y1, tc⟩
  have rp : ∀ v w, ε (T.af (κ v).1 w) = v.1 (ε w) := fun v w => by rw [ke, t.1, je]
  have fd : ∀ z, (∀ v, κ v = 1 → v.1 z = z) → ∃ w, ε w = z := fun z o => (t.2 z).1 fun s a => by
    obtain ⟨v, rfl⟩ := lf s ((show h s = 1 from a) ▸ P.O.one_mem)
    exact (je v z).trans (o v (Subtype.ext ((ke v).trans a)))
  have ks : Function.Surjective κ := fun y => by
    obtain ⟨u, e⟩ := G.2.2.1 y.1
    obtain ⟨v, rfl⟩ := lf u (e ▸ y.2)
    exact ⟨v, Subtype.ext ((ke v).trans e)⟩
  obtain ⟨v, rfl⟩ := ks d
  obtain ⟨w, o⟩ := w
  obtain rfl : w = _ := dw
  have on : ∀ W, (∀ d : P.O.toSubgroup, d.1 ∈ AbsoluteGenusZero.InertiaImage h W → P.q d = 1) → AbsoluteGenusZero.InertiaImage (P.q.comp κ) W = {1} := fun W a =>
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => by simp, map_one _⟩, fun y l => let ⟨d, l, e⟩ := (iv W y).1 l; e ▸ a d l⟩
  refine ⟨fun W w => ?_, v, o, b, s, y, (fx (Qb p) T.af (P.up (ψ.ker.map O.subtype))).map ε, d1, d2, y1, fun z => (mem_map_fx_iff_fixed (Y' := Y) ks rp fd (Subgroup.map_subtype_le _) z).trans
    (forall_congr' fun u => imp_congr_left (Subgroup.mem_map_iff_mem Subtype.val_injective)), CurveTowers.M.hasConjugateTails_map ε (fun τ a => ?_) (fun _ => .rfl) (fun z => (rp v z).symm) tc⟩
  · obtain a | ⟨u, a⟩ := i3 W w
    · exact .inl (on W fun d l => by rw [show d = 1 from Subtype.ext (a.le l), map_one])
    · exact (cp u.1 u.2).imp (fun k => on W fun d l => let ⟨t, e⟩ := a.le l; k d t e.symm) fun ⟨d, w, t, e1, e2, e3⟩ => ⟨w, (iv W _).2 ⟨d, a.ge ⟨t, e1.symm⟩, e2.symm⟩, e3⟩
  have := mc'.1.2.2.2.1
  exact (exists_extension_to_closure_actsByRelation (Y' := Y) (N := N) rp (fun z o => fd z fun v _ => v.1.commutes ⟨z, o⟩) (fun c => md.1.elim fun B e => e.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))) (fun z o => nz z (Finset.mem_union_left _ o)) τ
    ⟨fun z o => (_root_.mem_fixingSubgroup_iff _).1 a.2 z (.inl (.inl (le o))), fun q => (a.1 _ ⟨q, rfl⟩).symm⟩).imp fun γ o => ⟨⟨o.1.1, o.1.2.1, fun u => (o.1.2.2 u).imp fun _ w => ⟨w.1, congrArg P.q w.2⟩⟩, o.2⟩
end ProPGrothendieck.CurveTowers.T.B
