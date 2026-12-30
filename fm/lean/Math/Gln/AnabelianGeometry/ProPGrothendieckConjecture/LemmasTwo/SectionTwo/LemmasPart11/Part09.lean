import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part38

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
namespace TailLayer
variable (Z : TailLayer Y)
omit [Pf E] in
theorem du (J : Fin 2) : ∃ ε : Z.O →* Multiplicative ℤ_[p], Continuous ε ∧ ε Z.A = 1 ∧ ∀ j, ∀ m < Z.q, ∀ i < Z.q, (ε (conjNormal (Z.a ^ m)⁻¹ (conjNormal (Z.a ^ i) (![Z.b, Z.x] j)))).toAdd = if j = J ∧ i = m then 1 else 0 := by
  obtain ⟨_, u⟩ := SO.U.monicFamily_exists_ub (p := p)
  obtain ⟨ε, c, v⟩ := exists_continuous_lift_of_free_basis Z.pO Z.fv u.2.2.1 fun j => ofAdd (if j = some (J, 0) then 1 else 0)
  refine ⟨ε, c, v none, fun j m a i b => ?_⟩
  rw [← MulAut.mul_apply, ← map_mul, Z.hc ε (t := Z.a ^ (i - m : ZMod Z.q).val) (by simp [Z.aa, ← ofAdd_nsmul, sub_eq_neg_add])]
  refine (congrArg toAdd (v (some (j, ⟨_, ZMod.val_lt _⟩)))).trans (if_congr ?_ rfl rfl)
  simp [Fin.ext_iff (b := (0 : Fin Z.q)), sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, a, b]
def IsThreeCoordinateMap (l : Z.O →* PadicCoordinateGroup p 3) : Prop := Continuous l ∧ (l (Z.i (Y.c 0))).toAdd = ![0, 0, -2] ∧ (l Z.x).toAdd = ![1, 1, 0] ∧ (l (conjNormal Z.a Z.x)).toAdd 0 = -1 ∧ (∀ (k : Fin 2) (y : Z.O), y.1 ∈ Z.R k → (l y).toAdd k.castSucc = 0) ∧
  ∀ e (h : Z.PreservesLayerAndMarks e) y k, (l (κ h y)).toAdd k = cy p K Ω (X.π e) * (l y).toAdd k
theorem e0 (J : Fin 2) {m} (q : m < Z.q) (c : ℤ_[p]) : ∃ F : Z.O → ℤ_[p], (∀ y z, F (y * z) = F y + F z) ∧ Continuous F ∧ F Z.A = 0 ∧ (∀ e (h : Z.PreservesLayerAndMarks e) y, F (κ h y) = cy p K Ω (X.π e) * F y) ∧ ∀ j, ∀ i < Z.q,
    F (conjNormal (Z.a ^ i) (![Z.b, Z.x] j)) = c * ((if j = J ∧ i = 0 then 1 else 0) - if j = J ∧ i = m then 1 else 0) := by
  obtain ⟨ε, k, -, v⟩ := Z.du J
  have a : conjNormal (Z.a ^ m)⁻¹ Z.A = Z.A := Subtype.ext (by rw [conjNormal_apply, Z.hA]; group)
  refine ⟨fun y => c * ((ε y).toAdd - (ε (conjNormal (Z.a ^ m)⁻¹ y)).toAdd), fun y z => by simp only [map_mul, toAdd_mul]; ring, continuous_const.mul ((continuous_toAdd.comp k).sub (continuous_toAdd.comp (k.comp (Z.cc _)))),
    by simp only [a, sub_self, mul_zero], fun e h y => (congrArg (c * ·) (ce h ε k m y)).trans (mul_left_comm ..), fun j i b => congrArg (c * ·) (congrArg₂ (· - ·) ?_ (v j m q i b))⟩
  simpa only [pow_zero, inv_one, map_one, MulAut.one_apply] using v j 0 (Nat.zero_lt_of_lt q) i b
theorem e1 : ∃ l : Z.O →* PadicCoordinateGroup p 3, ∀ k, (Continuous fun y => (l y).toAdd k) ∧ (l Z.A).toAdd k = 0 ∧ (∀ e (h : Z.PreservesLayerAndMarks e) y, (l (κ h y)).toAdd k = cy p K Ω (X.π e) * (l y).toAdd k) ∧ ∀ j, ∀ i < Z.q,
    (l (conjNormal (Z.a ^ i) (![Z.b, Z.x] j))).toAdd k = ![1, 1, Z.u.1] k * ((if j = ![1, 1, 0] k ∧ i = 0 then 1 else 0) - if j = ![1, 1, 0] k ∧ i = ![1, 2, 1] k then 1 else 0) := by
  have q := Z.q3
  choose F a c using fun k : Fin 3 => Z.e0 (![1, 1, 0] k) (m := ![1, 2, 1] k) (by fin_cases k <;> simp <;> omega) (![1, 1, Z.u.1] k)
  exact ⟨.mk' (fun y => ofAdd (F · y)) fun y z => congrArg ofAdd (funext (a · y z)), c⟩
theorem el : ∃ l, Z.IsThreeCoordinateMap l := by
  obtain ⟨l, H⟩ := Z.e1
  have q := Z.q3
  have V0 (k j) := (H k).2.2.2 j 0 (by omega)
  have V1 (k j) := (H k).2.2.2 j 1 (by omega)
  simp only [pow_zero, pow_one, map_one, MulAut.one_apply] at V0 V1
  let c (k : Fin 3) : Z.O →* Multiplicative ℤ_[p] := .mk' (fun y => ofAdd ((l y).toAdd k)) fun a b => by rw [map_mul]; rfl
  refine ⟨l, continuous_ofAdd.comp (continuous_pi fun k => (H k).1), funext fun k => Z.u.mul_right_inj.1 ?_, funext fun k => (V0 k 1).trans (by fin_cases k <;> simp), (V1 0 1).trans (by simp), fun k y m => ?_, fun e h y k => (H k).2.2.1 e h y⟩
  · refine (padicInt_hom_apply_eq_mul (((c k).comp Z.i).comp (Y.T.c 0).toMonoidHom) (continuous_ofAdd.comp (((H k).1.comp Z.ci).comp (Y.T.c 0).continuous)) _).symm.trans (show (l (Z.i (Y.T.c 0 (ofAdd Z.u.1)))).toAdd k = _ from ?_)
    rw [Z.c0, map_mul, map_inv, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, show (l Z.b).toAdd k = _ from V0 k 0, show (l (conjNormal Z.a Z.b)).toAdd k = _ from V1 k 0]
    fin_cases k <;> simp; ring
  obtain ⟨y', m', e⟩ := Z.rg k (c k.castSucc).ker (isClosed_singleton.preimage (H _).1) (by
    rintro (_ | ⟨j, i⟩) o
    · exact (H _).2.1
    · refine show _ = (0 : ℤ_[p]) from ((H _).2.2.2 j i i.2).trans ?_
      have u : ![1, 1, 0] k.castSucc = (1 : Fin 2) ∧ ![1, 2, 1] k.castSucc = k.1 + 1 := by fin_cases k <;> exact ⟨rfl, rfl⟩
      rw [u.1, u.2, if_neg fun e : j = 1 ∧ _ => (o i (e.1 ▸ rfl)).1 e.2, if_neg fun e : j = 1 ∧ _ => (o i (e.1 ▸ rfl)).2 e.2, sub_self, mul_zero]) m
  obtain rfl : y' = y := Subtype.ext e
  exact m'
omit [Pf E] in
theorem cr {R : Type} [CommRing R] [TopologicalSpace R] [T1Space R] {ψ : Z.O →* R} {f : Z.O → R} (c : Continuous f) (h : ∀ u v, f (u * v) = f u + ψ u * f v) :
    ((∀ j ≠ some (1, 0), f (Z.w j) = 0) → ∀ k (y : Z.O), y.1 ∈ Z.R k → f y = 0) ∧ (f Z.x = 0 → ((∀ k (y : Z.O), y.1 ∈ Z.R k → f y = 0) → ∀ y, f y = 0) ∧ (f (Z.i (Y.c 0)) = 0 → ∀ d, f (Z.i d) = 0)) := by
  refine ⟨fun o k y m => ?_, fun x => ⟨fun o => Z.gn (crossedHomZeroSubgroup h) (isClosed_singleton.preimage c) fun j => ?_, fun o => mem_of_isClosed_of_two_cusp_generators_mem 2 1 ((crossedHomZeroSubgroup h).comap Z.i) (isClosed_singleton.preimage (c.comp Z.ci)) (Fin.forall_fin_two.2 ⟨o, x⟩)⟩⟩
  · obtain ⟨y, m, e⟩ := Z.rg k (crossedHomZeroSubgroup h) (isClosed_singleton.preimage c) (fun j u => o j fun e => (u _ e).1 rfl) m
    exact Subtype.ext e ▸ m
  by_cases u : Z.ok 0 j ∨ Z.ok 1 j
  · exact u.elim (fun u => o _ _ (Z.rw u)) fun u => o _ _ (Z.rw u)
  simp only [ok, not_or, not_forall] at u
  obtain ⟨⟨i, rfl, a⟩, _, ⟨⟩, b⟩ := u
  simpa [w, show i.1 = 0 by simp only [Fin.val_zero, Fin.val_one] at a b; omega] using show Z.x ∈ crossedHomZeroSubgroup h from x
omit [Pf E] in
theorem hz {ψ : Z.O →* ℂ_[p]} {f} (m : f ∈ ContinuousTwistedCocycles ψ) (r : ∀ k (y : Z.O), y.1 ∈ Z.R k → f y = 0) (n : ∀ k ≠ 0, ψ (Z.i (Y.c k)) ≠ 1) : f ∈ VanishingCrossedHoms X ψ (⋃ k, Z.R k) := ⟨m, fun y o e => by
  have h := (mem_Zc_iff_continuous_cocycle.1 m).2
  have C (s y : Z.O) : ψ (s * y * s⁻¹) = ψ y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rcases o with o | o
  · exact (Set.mem_iUnion.1 o).elim (r · y)
  obtain ⟨k, k0, t, o⟩ := (Z.cu _).1 o
  obtain ⟨s, o⟩ := isConj_iff.1 o
  by_cases u : s ∈ Z.O
  · obtain rfl : ⟨s, u⟩ * Z.i (Y.T.c k t) * ⟨s, u⟩⁻¹ = y := Subtype.ext (Z.hi _ ▸ o :)
    rw [C] at e
    have := crossedHom_commutator_eq_zero_relation h (r := Z.i (Y.c k)) (y := Z.i (Y.T.c k t)) (by simp only [LocalTripod.c, ← map_inv, ← map_mul]; simpa using IR.twistedCocycle_one h)
    rw [crossedHom_conj_of_mem_ker h _ e, (mul_eq_zero.1 (this.trans (by simp [e]))).resolve_left (sub_ne_zero.2 (n k k0)), mul_zero]
  · obtain ⟨k', v, w⟩ := Z.rc u
    obtain rfl : v * (v⁻¹ * conjNormal s (Z.i (Y.T.c k t)) * v) * v⁻¹ = y := Subtype.ext (by simpa [mul_assoc, Z.hi] using o)
    rw [crossedHom_conj_of_mem_ker h _ (C .. ▸ e), r _ _ (w _), mul_zero]⟩
end TailLayer
namespace TailLayer
variable (Z : TailLayer Y) [NumberField K] [IsAlgClosure K Ω] {l : Z.O →* PadicCoordinateGroup p 3} (L : Z.IsThreeCoordinateMap l)
theorem g1 : ∀ᶠ e in 𝓝 1, Z.PreservesLayerAndMarks e := by
  have cc : Continuous fun e => (cy p K Ω (X.π e) : ℤ_[p]) := Units.continuous_val.comp ((cyclotomicCharacter.continuous p K Ω).comp X.π.continuous)
  refine ((eventually_all.2 fun i => (Z.lc.comp_continuous (continuous_kernelConj_apply X continuous_id (continuous_const (y := ![Z.a, Z.b, Y.i (Y.c 1)] i)))).eventually_eq 1).mono fun e o => ?_).and (.and ?_ (eventually_all.2 fun k => eventually_all.2 fun n =>
    eventually_cusp_conj_cyclotomic_pow X (Y.i.comp (Y.T.c k)) ((Z.cu _).2 ⟨k, n, _, .refl _⟩) ⟨Z.O, Z.op⟩))
  · exact mem_closed_subgroup_of_basis_mem₂ (pP X) Z.f0 ((Z.α.comp (KernelConj X e).toMonoidHom).eqLocus Z.α) ⟨(Z.lc.comp_continuous (continuous_kernelConj_apply X continuous_const continuous_id)).prodMk Z.lc {z | z.1 ≠ z.2}⟩ fun i => (o i).trans (by simp)
  · exact ((cc.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simp)).mono fun e => (PadicInt.norm_lt_one_iff_dvd _).1
omit [NumberField K] [IsAlgClosure K Ω] in
theorem g2 {e s} (h : Z.PreservesLayerAndMarks e) (o : s ∈ Z.O) : Z.PreservesLayerAndMarks (X.j s * e) := by
  have j1 : X.π (X.j s * e) = X.π e := by rw [map_mul, (X.ex _).2 ⟨s, rfl⟩, one_mul]
  have k (y) : KernelConj X (X.j s * e) y = s * KernelConj X e y * s⁻¹ := by rw [map_mul, kernelConj_j_eq_conj]; rfl
  exact ⟨fun y => by rw [k, map_mul, map_mul, map_inv, mul_inv_cancel_comm, h.1], j1 ▸ h.2.1, fun i n => (h.2.2 i n).elim fun t v => ⟨s * t, mul_mem o v.1, by rw [k, j1, v.2]; group⟩⟩
include L
omit [NumberField K] [IsAlgClosure K Ω] in
theorem g3 {e s} (h : Z.PreservesLayerAndMarks e) (d : ActionSetCondition X (X.j s * e) (Set.range Y.i)) : s ∈ Z.O := inv_mem_iff.1 (by_contra fun n => by
  obtain ⟨k, o, z⟩ := Z.rc n
  obtain ⟨c, y⟩ := (d _ _ ((conj_relation_iff_eq_action X).2 rfl)).1 ⟨Y.c 1, rfl⟩
  have := L.2.2.2.2.1 k _ (z c)
  rw [show conjNormal s⁻¹ (Z.i c) = κ h Z.x from Subtype.ext (by rw [conjNormal_apply, Z.hi, y, map_mul, kernelConj_j_eq_conj, ← Z.hi, MulAut.mul_apply, conj_apply]; group; rfl), map_mul l, map_mul l, map_inv l, inv_mul_cancel_comm, L.2.2.2.2.2, L.2.2.1] at this
  fin_cases k <;> simp at this)
theorem gw : ∃ G : Subgroup E, (G : Set E) ∈ 𝓝 1 ∧ (∀ e ∈ G, Z.PreservesLayerAndMarks e) ∧ ∀ᶠ σ in 𝓝 1, ∃ e ∈ G, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ ∀ k, ActionSetCondition X e (Z.R k) := by
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 Z.g1)
  replace w : ∀ e ∈ W, Z.PreservesLayerAndMarks e := w.trans interior_subset
  obtain ⟨G, hG⟩ : ∃ G : Subgroup E, ∀ e, e ∈ G ↔ ∃ s ∈ Z.O, ∃ v ∈ W, X.j s * v = e := ⟨Z.O.map X.j.toMonoidHom ⊔ W.toSubgroup, fun e => Subgroup.mem_sup_of_normal_right.trans
    ⟨by rintro ⟨_, ⟨s, o, rfl⟩, u⟩; exact ⟨s, o, u⟩, fun ⟨s, o, u⟩ => ⟨_, ⟨s, o, rfl⟩, u⟩⟩⟩
  have go : ∀ e ∈ G, Z.PreservesLayerAndMarks e := fun e m => by
    obtain ⟨s, o, v, u, b⟩ := (hG e).1 m
    rw [← b]; exact Z.g2 (w v u) o
  have N := (isOpenMap_of_surjective_of_compact X.π.toMonoidHom X.π.continuous X.surj).image_mem_nhds W.mem_nhds_one
  rw [map_one] at N
  refine ⟨G, mem_of_superset W.mem_nhds_one fun e m => (hG e).2 ⟨1, one_mem _, e, m, by rw [map_one, one_mul]⟩, go, (Z.lo.and (eventually_restriction_mem_nhds_one ι N)).mono ?_⟩
  rintro σ ⟨⟨e, a, d, t⟩, u⟩
  replace t : ActionSetCondition X e Z.T := t
  obtain ⟨v, m, q⟩ := u (X.π e) a
  obtain ⟨s, r⟩ := (X.ex (e * v⁻¹)).1 (by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 q.symm)
  replace r := eq_mul_inv_iff_mul_eq.1 r
  have M := (hG e).2 ⟨s, Z.g3 L (w v m) (by rwa [r]), v, m, r⟩
  have I {A} (h : ActionSetCondition X e A) : ActionSetCondition X e⁻¹ A := fun x y c => (h y x ((k2_ci X).1 c)).symm
  refine ⟨e, M, a, d, fun k x y c => ⟨fun o => ?_, fun o => ?_⟩⟩
  · rw [(conj_relation_iff_eq_action X).1 c]; exact nr (go _ M) d t k x o
  · rw [(conj_relation_iff_eq_action X).1 ((k2_ci X).2 c)]; exact nr (go _ (inv_mem M)) (I d) (I t) k y o
omit [NumberField K] [IsAlgClosure K Ω] in
theorem fx {e} (h : Z.PreservesLayerAndMarks e) (o : cy p K Ω (X.π e) = 1) : TripodElementCondition (X := X) l e := ⟨nm h, fun x y c => (cj h).1 c ▸ funext fun k => (L.2.2.2.2.2 e h x k).trans (by rw [o]; exact one_mul _)⟩
omit [NumberField K] [IsAlgClosure K Ω] in
theorem ne (k) : l (Z.i (Y.c k)) ≠ 1 ∧ (l (Z.i (Y.c 2))).toAdd 0 = -1 := by
  have a := congrArg (fun d => (l (Z.i d)).toAdd 0) Y.T.one
  have b := congrFun L.2.1
  have c := congrFun L.2.2.1 0
  simp only [LocalTripod.c, x] at b c ⊢
  simp [CuspidalExtension.rel, List.ofFn_succ, b, c] at a
  replace a := eq_neg_of_add_eq_zero_right a
  refine ⟨fun o => ?_, a⟩
  fin_cases k
  exacts [by simpa [show l (Z.i (Y.T.c 0 _)) = 1 from o] using b 2, by simp [show l (Z.i (Y.T.c 1 _)) = 1 from o] at c, by simp [show l (Z.i (Y.T.c 2 _)) = 1 from o] at a]
theorem fr (ku : TwoKummerClasses) (p2 : p ≠ 2) (ex : ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, ∃ f ∈ ContinuousTwistedCocycles (ω.comp l), f Z.x = 1 ∧ ∀ k (y : Z.O), y.1 ∈ Z.R k → f y = 0) : Fr Y l Z.R ![![0, 0, -2], ![1, 1, 0]] := by
  obtain ⟨G, -, go, lo⟩ := Z.gw L
  have c0 (k) : (Z.i (Y.c 0)).1 ∈ Z.R k := Z.tr k (Z.hi _ ▸ Z.cT 1) (Z.i _).2
  refine ⟨⟨Z.op, L.1, Set.range_subset_iff.2 fun d => Z.hi d ▸ (Z.i d).2, fun k y e => ?_⟩, fun k => ⟨(Z.rg k ⊤ isClosed_univ fun _ _ => trivial).trans (Subgroup.map_subtype_le _),
    ⟨(Set.toFinite _).toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩, ⟨k.castSucc, by fin_cases k <;> rfl, L.2.2.2.2.1 k⟩, lo.mono fun σ ⟨e, a, b, c, d⟩ => ⟨e, b, nm (go e a), c, d k⟩⟩,
    LinearIndependent.pair_iff.2 fun s t o => ⟨by simpa using congrFun o 2, by simpa using congrFun o 0⟩, ⟨Finset.univ.image fun k => l (Z.i (Y.c k)), by simp [(Z.ne L _).1], fun ω o _ n => ?_⟩,
    ((exists_inertia_element_moving_rational_root ku p2 ι).and_eventually lo).mono fun σ ⟨⟨u, v⟩, e, a, b, c, _⟩ => ⟨⟨e, b, c, Z.fx L (go e a) (u _ b)⟩, v⟩⟩
  · obtain rfl : y = Z.i _ := Subtype.ext (e.trans (Z.hi _).symm)
    fin_cases k
    exacts [congrArg ofAdd (L.2.1.trans (funext fun i => by fin_cases i <;> simp)), congrArg ofAdd (L.2.2.1.trans (funext fun i => by fin_cases i <;> simp))]
  replace n (k) : ω.comp l (Z.i (Y.c k)) ≠ 1 := n _ (by simp)
  have B {f A} (m : f ∈ VanishingCrossedHoms X (ω.comp l) A) (H : Subgroup P) (h : ↑H ⊆ A) (r : (Z.i (Y.c 0)).1 ∈ H) (y : Z.O) (q : y.1 ∈ H) := crossedHom_commutator_eq_zero_relation (mem_Zc_iff_continuous_cocycle.1 m.1).2 (m.2 (Z.i (Y.c 0) * y * (Z.i (Y.c 0))⁻¹ * y⁻¹)
    (.inl (h (mul_mem (mul_mem (mul_mem r q) (inv_mem r)) (inv_mem q)))) (by simp [MonoidHom.comp_apply, ← map_mul ω]))
  have D (d) : (Z.i d).1 ∈ Y.i.toMonoidHom.range := ⟨d, (Z.hi d).symm⟩
  refine ⟨fun f m => ⟨m.1, fun y _ e => ?_⟩, fun h => ?_⟩
  · have := ((Z.cr (ψ := ω.comp l) (f := fun y => (ω.comp l (Z.i (Y.c 0)) - 1) * f y - (ω.comp l y - 1) * f (Z.i (Y.c 0))) ((continuous_const.mul (mem_Zc_iff_continuous_cocycle.1 m.1).1).sub (((o.continuous.comp L.1).sub continuous_const).mul continuous_const))
      fun u v => by simp only [(mem_Zc_iff_continuous_cocycle.1 m.1).2, map_mul]; ring).2 (sub_eq_zero.2 (B m _ Set.subset_union_left (D _) _ (D _)))).1 (fun k y q => sub_eq_zero.2 (B m _ ((Set.subset_iUnion (fun k => (Z.R k : Set P)) k).trans Set.subset_union_right) (c0 k) y q)) y
    simpa only [e, sub_self, zero_mul, sub_zero, mul_eq_zero, sub_ne_zero.2 (n 0), false_or] using this
  · obtain ⟨f, m, a, b⟩ := ex ω o
    have := B (h (Z.hz m b fun k _ => n k)) _ subset_rfl (D _) _ (D (Y.c 1))
    rw [a, b 0 _ (c0 0), mul_one, mul_zero] at this
    exact n 0 (sub_eq_zero.1 this)
end TailLayer
end ProPGrothendieck.MotivicMarkedExtensions.G
