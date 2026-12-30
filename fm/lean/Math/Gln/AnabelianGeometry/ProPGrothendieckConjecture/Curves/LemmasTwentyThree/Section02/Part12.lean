import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q}
  {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring Ω}
theorem mem_inertia_comp_iff_exists_lift (G : HyperbolicCurves.IsProPCurveGroup p C h) (m : brM h S V) {O : OpenSubgroup Y.Q} {P : Type} [Group P] [TopologicalSpace P] [Pf P] {n : ℕ} {z : Fin (n + 2) → P} {q : O.toSubgroup →* P} (fe : A.IsFreeProPOn₂ p z) (qc : Continuous q)
    (qs : Function.Surjective q) {X : Set Y.Q} {K} (qk : q.ker.map O.toSubgroup.subtype = K) (kx : K ≤ (Subgroup.closure X).topologicalClosure) (hX : ∀ w ∈ X, w = 1 ∨ w ∈ K ∧ ∃ i o t, o * S.c i t * o⁻¹ = w ∧ ∃ a : ℕ, ∀ t, (o * S.c i t * o⁻¹) ^ p ^ a ∈ K)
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
  have cj := mem_inertia_iff_conj_cusp m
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
    obtain rfl | ⟨l, c, d, t, rfl, a, x⟩ := hX w l
    · exact Subgroup.one_mem _
    obtain ⟨s, rfl⟩ := hs d
    obtain ⟨W, w, e⟩ := exists_place_apply_mem_iff (m.1 c).1 s
    obtain ⟨u, l', f⟩ := (cj W _ s e _).2 ⟨t, rfl⟩
    refine ⟨u, i W w (on W fun y l => free_eq_one_of_pow_prime_pow_eq_one (a := a) fe ?_) u (f ▸ Subgroup.map_subtype_le _ l) l', f⟩
    obtain ⟨d, l₂, rfl⟩ := (iv W y).1 l
    obtain ⟨t, e⟩ := (cj W _ s e _).1 l₂
    exact (map_pow q d _).symm.trans ((Subgroup.mem_map_iff_mem (x := d ^ p ^ a) Subtype.val_injective).1 (e ▸ x t :))
  · by_contra! o
    exact nn (Subgroup.commutator_le.2 fun x _ y _ => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 ((q2_nu L C').le (o x y)) U ⟨u.1, u.2.1, u.2.2.1, fun W w _ => u.2.2.2 W w id⟩)
theorem exists_hasFormWithZerosAtFirstCusp (G : HyperbolicCurves.IsProPCurveGroup p C h) {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω} (t : brT h T ε) (m : brM h S V) (g1 : Y.g = γ) (g2 : 2 ≤ γ) (gn : ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) γ)
    (oc : ∃ (v : AbsoluteValue Ω ℝ) (D : Derivation (Qb p) Ω Ω) (x : Ω), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ M ∧ D x = 1 ∧ CurveTowers.G.Gd v D M x ∧ CurveTowers.G.HasNoExactRegularForm v D M ∧
      (∀ W V V', CurveTowers.G.IsSpecialFibrePoint₂ p v W → CurveTowers.G.PlaceLiesInResidueDisc M x W V → CurveTowers.G.PlaceLiesInResidueDisc M x W V' → AbsoluteGenusZero.InertiaImage h V ≠ {1} → AbsoluteGenusZero.InertiaImage h V' ≠ {1} → ∀ z ∈ M, z ∈ V ↔ z ∈ V') ∧
      ∃ ξ, CurveTowers.G.ReducesToRegularForm v D M ξ ∧ ∀ W s, CurveTowers.G.IsSpecialFibrePoint₂ p v W → CurveTowers.G.IsParameterAt M W s → W.valuation (ξ / D s) < 1 → CurveTowers.G.PlaceLiesInResidueDisc M x W (V 0)) : ∃ (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : _),
    IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ fx (Qb p) T.af ⊤ ∧ D x = 1 ∧ HasFormWithZerosAtFirstCusp T S v D x fun i => (V i).comap ε.toRingHom := by
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have : Pf Y.Q := {}
  obtain ⟨v', D', x, na, vc, xm, dx, gd, or, sz, ξ, rg, ze⟩ := oc
  obtain ⟨D, hD⟩ := exists_derivation_restrict_of_stable ε D' fun a => (t.2 _).1 fun s o => by rw [← derivation_comm_algEquiv D' (fun a m => (gd.1.2.2.2.2 a m).1), (t.2 _).2 ⟨a, rfl⟩ s o]
  have e := map_fixedField_top_eq G t
  obtain ⟨x, xm', rfl⟩ := e.ge xm
  obtain ⟨ξ, -, rfl⟩ := e.ge rg.1
  obtain ⟨o1, o2⟩ := place_comap_and_exists_conj h.ker (isClosed_eq G.2.1 continuous_const) ε t.2
  have hv : ∀ a, v' (ε a) = v'.comp ε.toRingHom.injective a := fun _ => rfl
  generalize v'.comp ε.toRingHom.injective = v at hv
  have vc' : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖ := fun c => by rw [← hv, ε.commutes, vc]
  have ne : ∀ i, AbsoluteGenusZero.InertiaImage h (V i) ≠ {1} := fun i o => one_ne_zero (α := ℤ_[p]) (((CuspidalExtension.unitriangular_CU_holds p γ _ Y.Q S (by omega)).2.2 i).1 (a₁ := ofAdd 1) (a₂ := 1)
    ((((m.1 i).2.1.symm.trans o).le ⟨_, rfl⟩).trans (map_one _).symm))
  refine ⟨v, D, x, fun a b => by rw [← hv, ← hv, ← hv, map_add]; exact na _ _, vc', xm', ε.injective ((hD x).trans (dx.trans (map_one ε).symm)), g1, g2, gn, Gd_of_Gd_map hv hD na (e.symm ▸ gd),
    Or_of_Or_map hv hD vc' (e.symm ▸ or), ⟨fun i => ⟨(o2 _ (m.1 i).1).1, fun d => by rw [Kv_iff_mem_Iv G t (m.1 i).1 fun _ => .rfl, (m.1 i).2.1]⟩, fun W d w d1 o => ?_⟩, fun i k W w a b => ?_,
    ξ, Rg_of_Rg_map hv hD na (e.symm ▸ rg), fun W s w u z => ?_⟩
  · obtain ⟨U, u, l⟩ := o1 W w
    obtain k | ⟨i, s, k⟩ := m.2 U u
    · exact (d1 (k.le ((Kv_iff_mem_Iv G t u l d).1 o))).elim
    · exact ⟨i, h s, fun a => by rw [← l, t.1, k]; rfl⟩
  · obtain ⟨W', w', l⟩ := exists_Pt_extension hv na w
    have a := Sz_map₂ l (fun _ => .rfl) (m.1 i).1 a
    have b := Sz_map₂ l (fun _ => .rfl) (m.1 k).1 b
    rw [e] at a b
    exact (m.1 i).2.2 k (sz W' _ _ w' a b (ne i) (ne k))
  · obtain ⟨W', w', l⟩ := exists_Pt_extension hv na w
    have := ze W' (ε s) w' (e ▸ isParameterAt_map_field l u) (by rw [← hD]; exact (map_div₀ ε ξ (D s)) ▸ (valuation_map_lt_one_iff l).2 z)
    exact towerFrame_sz l (fun _ => .rfl) (o2 _ (m.1 0).1).1 (e.symm ▸ this)
end ProPGrothendieck.CurveTowers.W
