import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PowerLemma

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y Y' : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q}
  {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V : Fin (r + 1) → ValuationSubring Ω} {a n : ℕ} {I : Set Y.Q} {π : Y.Q →* Y'.Q} {P : OpenSubgroup Y'.Q} {z : Fin (n + 2) → P.toSubgroup}
theorem map_cusp_pow_prime_pow_eq_one (q : IsLevelOfPrimePowerOrder S a I π P z) (i : Fin r) (t) : π (S.c i.succ t ^ p ^ a) = 1 :=
  (congrArg π (map_pow _ _ _)).symm.trans (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (π.comp ((S.c i.succ).toMonoidHom.comp (powMonoidHom (p ^ a)))) 1 (q.1.comp ((S.c _).continuous.comp (continuous_pow _))) continuous_const
    ((congrArg π (map_pow _ _ _)).trans (q.2.2.1.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩))))) t)
theorem level_is_curve_group (G : HyperbolicCurves.IsProPCurveGroup p C h) (m : brM h S V) (q : IsLevelOfPrimePowerOrder S a I π P z) : ∃ (L : IntermediateField (Qb p) Ω) (j : Ge L →* Ge M) (k : Ge L →* P.toSubgroup), (∀ z, z ∈ L ↔ ∀ u, π (h u) ∈ P → u.1 z = z) ∧
    (∀ v z, (j v).1 z = v.1 z) ∧ (∀ v, (k v).1 = π (h (j v))) ∧ (∀ u, π (h u) ∈ P → ∃ v, j v = u) ∧ (∃ C 𝓙, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓙 L C k) ∧ (¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p) ∧
      ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage k U = {1} ∨ ∃ q, ∀ y, y ∈ AbsoluteGenusZero.InertiaImage k U ↔ ∃ t, y.1 = π (q * S.c 0 t * q⁻¹) := by
  have kn := map_cusp_pow_prime_pow_eq_one q
  obtain ⟨πc, πs, πk, -, fe, -, -, -, -, nc, -⟩ := q
  obtain ⟨cv, hc, hs, hk⟩ := G
  have := cv.2.2.2.1
  have : CompactSpace P.toSubgroup := isCompact_iff_compactSpace.1 P.isClosed.isCompact
  have : Pf P.toSubgroup := {}
  have oO : IsOpen (P.toSubgroup.comap π : Set Y.Q) := P.isOpen.preimage πc
  obtain ⟨L, le, hy, hz⟩ := exists_fixedField_of_isOpen₂ ((P.toSubgroup.comap π).comap h) (oO.preimage hc)
  have cy : Cv L ∅ := cv_of_isOpen_fixing cv le (by convert oO.preimage hc using 1; exact Set.ext fun s => (hy s).symm)
  have := cy.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := L)
  obtain ⟨j, jc, je, jr⟩ := exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = (P.toSubgroup.comap π).comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : Topology.IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oO.preimage hc using 1; exact congrArg SetLike.coe rg⟩
  obtain ⟨k, ke⟩ : ∃ k : Ge L →* P.toSubgroup, ∀ v, (k v).1 = π (h (j v)) := ⟨((π.comp h).comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩, fun _ => rfl⟩
  have kc : Continuous k := continuous_induced_rng.2 ((πc.comp (hc.comp jc)).congr fun v => (ke v).symm)
  have lf : ∀ u, π (h u) ∈ P → ∃ v, j v = u := fun u o => rg.ge o
  have ks : Function.Surjective k := fun y => by
    obtain ⟨u, e⟩ := (πs.comp hs) y.1
    obtain ⟨v, rfl⟩ := lf u (show (π ∘ h) u ∈ P from e ▸ y.2)
    exact ⟨v, Subtype.ext ((ke v).trans e)⟩
  have iv : ∀ U y, y ∈ AbsoluteGenusZero.InertiaImage k U ↔ y.1 ∈ π '' AbsoluteGenusZero.InertiaImage h U := fun U y => ⟨fun ⟨v, l, e⟩ => ⟨_, ⟨j v, fun x o => je v x ▸ l x o, rfl⟩, e ▸ (ke v).symm⟩, by
    rintro ⟨_, ⟨s, l, rfl⟩, e⟩
    obtain ⟨v, rfl⟩ := lf s (e ▸ y.2)
    exact ⟨v, fun x o => je v x ▸ l x o, Subtype.ext ((ke v).trans e)⟩⟩
  have on : ∀ U, (∀ y ∈ AbsoluteGenusZero.InertiaImage k U, y = 1) → AbsoluteGenusZero.InertiaImage k U = {1} := fun U o => Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => by simp, map_one k⟩, o⟩
  have o1 : ∀ U, AbsoluteGenusZero.InertiaImage h U = {1} → AbsoluteGenusZero.InertiaImage k U = {1} := fun U o => on U fun y l => Subtype.ext (by simpa [o, eq_comm] using (iv U y).1 l)
  have cj : ∀ U i (s : Ge M), (∀ z, s.1 z ∈ U ↔ z ∈ V i) → ∀ y, y ∈ AbsoluteGenusZero.InertiaImage h U ↔ ∃ t, h s * S.c i t * (h s)⁻¹ = y := fun U i s o y => by
    rw [iv_eq_conj_image s o, (m.1 i).2.1, ← Set.range_comp]; rfl
  have mk : ∀ U (i : Fin r) (s : Ge M), (∀ z, s.1 z ∈ U ↔ z ∈ V i.succ) → AbsoluteGenusZero.InertiaImage k U = {1} := fun U i s o => on U fun y l => free_eq_one_of_pow_prime_pow_eq_one (a := a) fe (Subtype.ext (by
    obtain ⟨w, l, e⟩ := (iv U y).1 l
    obtain ⟨t, rfl⟩ := (cj U _ s o w).1 l
    rw [Subgroup.coe_pow, ← e, ← map_pow, conj_pow, map_mul, map_mul, kn, mul_one, ← map_mul, mul_inv_cancel, map_one]; rfl))
  have cs : ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage k U = {1} ∨ ∃ q, ∀ y, y ∈ AbsoluteGenusZero.InertiaImage k U ↔ ∃ t, y.1 = π (q * S.c 0 t * q⁻¹) := fun U u => by
    obtain o | ⟨i, s, o⟩ := m.2 U u
    · exact .inl (o1 U o)
    induction i using Fin.cases with
    | zero => exact .inr ⟨h s, fun y => (iv U y).trans ⟨fun ⟨w, l, e⟩ => ((cj U _ s o w).1 l).imp fun t f => e.symm.trans (congrArg π f.symm), fun ⟨t, e⟩ => ⟨_, (cj U _ s o _).2 ⟨t, rfl⟩, e.symm⟩⟩⟩
    | succ i => exact .inl (mk U i s o)
  have ob := (place_comap_and_exists_conj ⊤ isClosed_univ L.val forall_top_fixed_iff_mem_range_val).2
  let C' : Set (ValuationSubring L) := {W | ∃ U, IsPlaceTrivialOnConstants (Qb p) U ∧ U.comap (algebraMap L Ω) = W ∧ AbsoluteGenusZero.InertiaImage k U ≠ {1}}
  have of : ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage k U = {1} → U.comap (algebraMap L Ω) ∉ C' := fun U u o ⟨U', u', e, l⟩ => by
    obtain ⟨s, -, f⟩ := (ob U u).2 U' u' (SetLike.ext_iff.1 e.symm)
    exact l (by simp [iv_eq_conj_image s f, o])
  have nn : ¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p := fun o => nc (Subgroup.commutator_le.2 fun x xm y ym => by
    obtain ⟨u, e⟩ := ks ⟨x, xm⟩
    obtain ⟨v, f⟩ := ks ⟨y, ym⟩
    have := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure {y : P.toSubgroup | ∃ q t, y.1 = π (q * S.c 0 t * q⁻¹)})
    have := Nu_le_comap_of_Iv_subset fe.1 kc ks _ (Subgroup.isClosed_topologicalClosure (Subgroup.normalClosure {y : P.toSubgroup | ∃ q t, y.1 = π (q * S.c 0 t * q⁻¹)})) (fun U u _ y l => by
      obtain o | ⟨q, o⟩ := cs U u
      · exact o.le l ▸ one_mem _
      · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨q, (o y).1 l⟩)) (o (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))
    rw [Subgroup.mem_comap, map_commutatorElement, e, f] at this
    refine Subgroup.topologicalClosure_minimal _ (t := Subgroup.comap P.toSubgroup.subtype (Subgroup.topologicalClosure _)) ((Subgroup.closure_le _).2 fun w l => ?_)
      ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val) this
    obtain ⟨b, ⟨q, t, e⟩, l⟩ := Group.mem_conjugatesOfSet_iff.1 l
    obtain ⟨c, rfl⟩ := isConj_iff.1 l
    obtain ⟨d, f⟩ := πs c.1
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(c * b * c⁻¹).2, d * q, t, by simp [e, f, mul_assoc]⟩))
  refine ⟨L, j, k, fun z => ⟨fun o u l => (hy u).1 l z o, hz z⟩, je, ke, lf, ⟨C', _, ⟨cy.1, cy.2.1, cy.2.2.1, cy.2.2.2.1, ?_⟩, kc, ks, ?_, ?_, rfl⟩, nn, cs⟩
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
    have i : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → AbsoluteGenusZero.InertiaImage k W = {1} → ∀ s : Ge M, π (h s) = 1 → (∀ x ∈ W, W.valuation (s.1 x - x) < 1) → s ∈ U.map j := fun W w e s f l => by
      obtain ⟨t, rfl⟩ := lf s (f ▸ P.one_mem)
      exact ⟨t, u4 W w (of W w e) t fun x m => je t x ▸ l x m, rfl⟩
    have a1 := a0_main h Y.pro hc (hk.trans (q2_nu M C).symm) _ (U.map j) b oO (jo.isOpenMap _ u2) (by
      rw [← rg]
      refine ⟨fun ⟨_, x, r⟩ m ⟨_, y, r'⟩ => ?_⟩
      subst r r'
      exact ⟨y * x * y⁻¹, u1.conj_mem x ((Subgroup.mem_map_iff_mem ji).1 m) y, by simp⟩)
      (by rw [← rg, j.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ ji, Subgroup.relIndex_top_right, u3])
      fun W w e s l => i W w (o1 W e) s (by rw [e.le ⟨s, l, rfl⟩, map_one]) l
    rw [← Subgroup.mem_map_iff_mem ji, ← Subgroup.comap_map_eq_self a1]
    refine Subgroup.topologicalClosure_minimal _ (t := (U.map j).map h) ((Subgroup.closure_le _).2 fun w l => ?_) (((U.isClosed_of_isOpen u2).isCompact.image jc).image hc).isClosed
      (πk.le ((ke v).symm.trans (congrArg Subtype.val o)))
    obtain ⟨_, ⟨c, rfl⟩, l⟩ := Group.mem_conjugatesOfSet_iff.1 l
    obtain ⟨d, rfl⟩ := isConj_iff.1 l
    obtain ⟨s, rfl⟩ := hs d
    obtain ⟨W, w, e⟩ := exists_place_apply_mem_iff (m.1 c.succ).1 s
    obtain ⟨t, l, f⟩ := (cj W _ s e _).2 ⟨ofAdd 1 ^ p ^ a, rfl⟩
    rw [map_pow] at f
    exact ⟨t, i W w (mk W c s e) t (by rw [f, map_mul, map_mul, kn, mul_one, ← map_mul, mul_inv_cancel, map_one]) l, f⟩
  · by_contra! o
    exact nn (Subgroup.commutator_le.2 fun x _ y _ => Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 ((q2_nu L C').le (o x y)) U ⟨u.1, u.2.1, u.2.2.1, fun W w _ => u.2.2.2 W w id⟩)
end ProPGrothendieck.CurveTowers.A.P
