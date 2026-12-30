import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] [Fintype I] [DecidableEq I] {U O : Subgroup Q} {k s : MulAut Q} {l : I → Q → ℤ_[p]} {x : I → Q}
variable (U l x) in
def IsDualBasisOfForms : Prop := (∀ i, IsZeroExtendedHom U (l i) ∧ x i ∈ U ∧ ∀ j, l i (x j) = if i = j then 1 else 0) ∧ ∀ m : Q → ℂ_[p], IsZeroExtendedHom U m → ∀ y, m y = ∑ i, zC p (l i y) * m (x i)
theorem zC_injective : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem norm_zC (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := norm_algebraMap' ℂ_[p] a.1
theorem isForm_padicComplex_comp {m : Q → ℤ_[p]} (h : IsZeroExtendedHom U m) : IsZeroExtendedHom U (zC p ∘ m) := ⟨SurfaceActionWeightCriterion.continuous_zC.comp h.1, fun y o => by simp [h.2.1 y o], fun y a z b => by simp [h.2.2 y a z b]⟩
theorem isForm_comp_of_isOpenInvariant {A : Type} [AddGroup A] [TopologicalSpace A] {m : Q → A} (h : IsZeroExtendedHom U m) (c : Continuous k) (e : IsOpenInvariant k U) : IsZeroExtendedHom U (m ∘ k) :=
  ⟨h.1.comp c, fun y o => h.2.1 _ (mt (e.2 y).1 o), fun y a z b => (congrArg m (map_mul k y z)).trans (h.2.2 _ ((e.2 y).2 a) _ ((e.2 z).2 b))⟩
theorem Ho_of_mem_span {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m : Q → R} (h : m ∈ Submodule.span R {m | IsZeroExtendedHom U m}) : IsZeroExtendedHom U m := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun y o => by simp [a.2.1 y o, b.2.1 y o], fun y u z v => by simp only [Pi.add_apply, a.2.2 y u z v, b.2.2 y u z v]; ring⟩
  | smul r _ _ a => exact ⟨continuous_const.mul a.1, fun y o => by simp [a.2.1 y o], fun y u z v => by simp only [Pi.smul_apply, smul_eq_mul, a.2.2 y u z v]; ring⟩
theorem IsDualBasisOfForms.z (b : IsDualBasisOfForms U l x) {m : Q → ℤ_[p]} (h : IsZeroExtendedHom U m) (y) : m y = ∑ i, l i y * m (x i) := zC_injective (by simpa using b.2 _ (isForm_padicComplex_comp h) y)
theorem IsOpenInvariant.mul (a : IsOpenInvariant k U) (b : IsOpenInvariant s U) : IsOpenInvariant (k * s) U := ⟨a.1, fun y => (a.2 _).trans (b.2 y)⟩
theorem IsOpenInvariant.inv (a : IsOpenInvariant k U) : IsOpenInvariant k⁻¹ U := ⟨a.1, fun y => by rw [← a.2]; simp⟩
theorem IsOpenInvariant.pow (a : IsOpenInvariant k U) (n : ℕ) : IsOpenInvariant (k ^ n) U := n.rec ⟨a.1, fun _ => .rfl⟩ fun _ q => pow_succ k _ ▸ q.mul a
theorem IsNormalIn.ke (h : IsNormalIn U O) (o : IsOpen (O : Set Q)) {y} (m : y ∈ U) : IsOpenInvariant (conj y) O := ⟨o, fun z => (h.2 m z).symm⟩
theorem continuous_coe_pow (c : Continuous k) (n : ℕ) : Continuous ⇑(k ^ n) := n.rec continuous_id fun _ q => pow_succ k _ ▸ q.comp c
theorem IsFrattiniTrivial.pow (h : IsFrattiniTrivial p k) (n : ℕ) : IsFrattiniTrivial p (k ^ n) := ⟨continuous_coe_pow h.1 n, fun f o => n.rec rfl fun _ q => by rw [pow_succ]; exact (congrArg (· ∘ k) q).trans (h.2 f o)⟩
def mx (l : I → Q → ℤ_[p]) (x : I → Q) (k : MulAut Q) : Matrix I I ℤ_[p] := .of fun i j => l i (k (x j))
theorem IsDualBasisOfForms.one (b : IsDualBasisOfForms U l x) : mx l x 1 = 1 := Matrix.ext fun i => (b.1 i).2.2
theorem IsDualBasisOfForms.mul (b : IsDualBasisOfForms U l x) (c : Continuous k) (e : IsOpenInvariant k U) (s) : mx l x (k * s) = mx l x k * mx l x s :=
  Matrix.ext fun i j => (b.z (isForm_comp_of_isOpenInvariant (b.1 i).1 c e) (s (x j))).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem IsDualBasisOfForms.pow (b : IsDualBasisOfForms U l x) (c : Continuous k) (e : IsOpenInvariant k U) (n : ℕ) : mx l x (k ^ n) = mx l x k ^ n := n.rec b.one fun n q => by rw [pow_succ', b.mul c e, q, pow_succ']
theorem IsDualBasisOfForms.tr (b : IsDualBasisOfForms U l x) (c : Continuous k) (e : IsOpenInvariant k U) : tr p k U = zC p (mx l x k).trace := by
  let v : I → Submodule.span ℂ_[p] {l : Q → ℂ_[p] | IsZeroExtendedHom U l} := fun i => ⟨_, Submodule.subset_span (isForm_padicComplex_comp (b.1 i).1)⟩
  have ex : ∀ m, ∑ i, m.1 (x i) • v i = m := fun m => Subtype.ext (funext fun y => by simp [v, b.2 _ (Ho_of_mem_span m.2) y, mul_comm])
  let β := Module.Basis.mk (v := v) (Fintype.linearIndependent_iff.2 fun g o j => by simpa [v, (b.1 _).2.2, apply_ite] using congrFun (congrArg Subtype.val o) (x j))
    fun m _ => ex m ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have w := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (Submodule.span ℂ_[p] {l : Q → ℂ_[p] | IsZeroExtendedHom U l}) => ∀ l, (A l).1 = l.1 ∘ k)
    ⟨(LinearMap.funLeft _ _ k).restrict fun m o => Submodule.subset_span (isForm_comp_of_isOpenInvariant (Ho_of_mem_span o) c e), fun _ => rfl⟩
  rw [C.tr]
  generalize (Classical.epsilon _ : Module.End ℂ_[p] (Submodule.span ℂ_[p] {l : Q → ℂ_[p] | IsZeroExtendedHom U l})) = A at w ⊢
  rw [LinearMap.trace_eq_matrix_trace _ β, Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, ← ex (A (β i)), show v = β from (Module.Basis.coe_mk _ _).symm, β.repr_sum_self, w, Module.Basis.coe_mk]; rfl
theorem exists_surjective_zmod_le_ker_of_isPGroup {G : Type} [Group G] [Finite G] (h : IsPGroup p G) {H : Subgroup G} (n : H ≠ ⊤) : ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ H ≤ f.ker := by
  obtain ⟨M, c, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left n
  have := h.isNilpotent
  have := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent c
  have : IsSimpleGroup (G ⧸ M) := @IsSimpleGroup.mk _ _ (QuotientGroup.nontrivial_iff.2 c.1) fun K _ => (c.le_iff.1 (QuotientGroup.le_comap_mk' M K)).symm.imp
    (fun o => Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (o.trans (QuotientGroup.ker_mk' M).symm)) fun o => Subgroup.comap_injective (QuotientGroup.mk'_surjective M) o
  let _ : CommGroup (G ⧸ M) := ⟨IsSimpleGroup.comm_iff_isSolvable.2 inferInstance⟩
  obtain ⟨a, e⟩ := IsPGroup.iff_card.1 (h.to_quotient M)
  let i := mulEquivOfPrimeCardEq (G := G ⧸ M) (G' := Multiplicative (ZMod p)) (p := p) (by rw [e, (e ▸ IsSimpleGroup.prime_card : (p ^ a).Prime).eq_one_of_pow, pow_one]) (by simp)
  exact ⟨i.toMonoidHom.comp (QuotientGroup.mk' M), i.surjective.comp (QuotientGroup.mk'_surjective M), fun y m => (congrArg i ((QuotientGroup.eq_one_iff y).2 (le m))).trans (map_one i)⟩
variable [IsTopologicalGroup Q] [CompactSpace Q]
omit [CompactSpace Q] in
theorem normal_of_Cr (h : IsOpenCharacteristicSubgroup O) : O.Normal := ⟨fun y m q => h.2 (conj q) (show Continuous fun z => q * z * q⁻¹ by fun_prop) y m⟩
omit [IsTopologicalGroup Q] in
theorem continuous_inv_mulAut_of_t2 [T2Space Q] (c : Continuous k) : Continuous ⇑k⁻¹ := c.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)
omit [IsTopologicalGroup Q] in
theorem Ke_of_Cr [T2Space Q] (h : IsOpenCharacteristicSubgroup O) (c : Continuous k) : IsOpenInvariant k O := ⟨h.1, fun y => ⟨fun m => by simpa using h.2 _ (continuous_inv_mulAut_of_t2 c) _ m, h.2 k c y⟩⟩
theorem exists_pow_trivial_on_level [O.Normal] (e : IsOpenInvariant k O) : ∃ n ≠ 0, (∀ y, y⁻¹ * (k ^ n) y ∈ O) ∧ (AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q → IsFrattiniTrivial p k → ∃ a, n = p ^ a) := by
  have := O.quotient_finite_of_isOpen e.1
  let c : MulAut (Q ⧸ O) := QuotientGroup.congr O O k (Subgroup.ext fun y => ⟨fun ⟨z, m, o⟩ => o ▸ (e.2 z).2 m, fun m => ⟨k⁻¹ y, (e.inv.2 y).2 m, k.apply_symm_apply y⟩⟩)
  have cn : ∀ (n : ℕ) (y : Q), (c ^ n) y = (k ^ n) y := fun n => n.rec (fun _ => rfl) fun n q y => by rw [pow_succ, pow_succ]; exact q (k y)
  refine ⟨orderOf c, (orderOf_pos c).ne', fun y => QuotientGroup.eq.1 (by rw [← cn, pow_orderOf_eq_one]; rfl), fun pr h => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos c).ne' fun {r} r1 r2 => by_contra fun ne => ?_⟩⟩
  have := Fact.mk r1
  have g : IsPGroup p (Q ⧸ O) := (pr O e.1 ‹_›).elim fun _ => .of_card
  have o := orderOf_pow_orderOf_div (orderOf_pos c).ne' r2
  generalize orderOf c / r = n at o
  obtain ⟨f, f1, f2⟩ := exists_surjective_zmod_le_ker_of_isPGroup g (H := (c ^ n).toMonoidHom.eqLocus (.id _)) fun t => r1.ne_one (o.symm.trans (orderOf_eq_one_iff.2 (MulEquiv.ext fun y => t.ge (Subgroup.mem_top y))))
  have := QuotientGroup.discreteTopology e.1
  have i : ∀ y, f ((c ^ n) y) = f y := (QuotientGroup.mk_surjective).forall.2 fun y => cn n y ▸ congrFun ((h.pow n).2 (fun y => (f y).toAdd) ⟨(continuous_of_discreteTopology (f := fun y => (f y).toAdd)).comp QuotientGroup.continuous_mk, by simp, by simp⟩) y
  obtain ⟨y, hy⟩ := f1 (.ofAdd 1)
  let σ : Function.End f.ker := fun z => ⟨y⁻¹ * (c ^ n) (y * z), by simp [MonoidHom.mem_ker, i, show f z = 1 from z.2]⟩
  have w : ∀ (j : ℕ) z, ((σ ^ j) z).1 = y⁻¹ * ((c ^ n) ^ j) (y * z) := fun j => j.rec (by simp [Function.End.one_def]) fun j q z => by rw [pow_succ, pow_succ]; exact (q _).trans (by simp [σ])
  classical
  have := Fintype.ofFinite f.ker
  have u := Equiv.Perm.card_fixedPoints_modEq (f := σ) (p := r) (n := 1) (funext fun z => Subtype.ext (by rw [w, pow_one, ← o, pow_orderOf_eq_one]; simp [Function.End.one_def]))
  obtain ⟨a, t⟩ := IsPGroup.iff_card.1 (g.to_subgroup f.ker)
  obtain ⟨z, m⟩ : Nonempty (Function.fixedPoints σ) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun q => ne ((Nat.prime_dvd_prime_iff_eq r1 hp.1).1 (r1.dvd_of_dvd_pow (n := a) (by rw [← t, Nat.card_eq_fintype_card]; exact Nat.modEq_zero_iff_dvd.1 (q ▸ u)))))
  have := f2 (show y * z ∈ _ from inv_mul_eq_iff_eq_mul.1 (congrArg Subtype.val m))
  rw [MonoidHom.mem_ker, map_mul, hy, show f z = 1 from z.2, mul_one] at this
  exact one_ne_zero (α := ZMod p) this
variable (Y : ClosedProPSurfaceGroup p)
theorem proP_surfaceGroup : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem exists_Cr_subset_of_isOpen {W : Set Y.Q} (o : IsOpen W) (m : 1 ∈ W) : ∃ N : Subgroup Y.Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Y.Q) ⊆ W := by
  classical
  obtain ⟨C, -, c, d⟩ := TowerLevels₃.exists_antitone_characteristic_openNormal_basis (Q := Y.Q) ⟨Finset.univ.image (Sum.elim Y.a Y.b), top_le_iff.1 (fun y _ => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf _ (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y) |>.symm⟩
  obtain ⟨M, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact (d M.toOpenSubgroup).elim fun n e => ⟨_, ⟨(C n).isOpen, c n⟩, fun _ y => h (e y)⟩
theorem exists_dual_basis_of_isProPSurfaceGroup {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {h : ℕ} {x : Fin h ⊕ Fin h → U} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : ∃ l, IsDualBasisOfForms (p := p) U l (Subtype.val ∘ x) := by
  classical
  have c := U.isClosed_of_isOpen o
  have : CompactSpace U := isCompact_iff_compactSpace.1 c.isCompact
  choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  let L := fun i (y : Y.Q) => if m : y ∈ U then (l i ⟨y, m⟩).toAdd else 0
  have e : ∀ i (y : U), L i y = (l i y).toAdd := fun i y => dif_pos y.2
  have d : ∀ i j, L i (x j) = if i = j then 1 else 0 := fun i j => (e i _).trans (j.rec (h1 i) (h2 i))
  have cL : ∀ i, Continuous fun y : U => L i y := fun i => (cl i).congr fun y => (e i y).symm
  have aL : ∀ i (y z : U), L i (y * z) = L i y + L i z := fun i y z => (e i (y * z)).trans (by rw [e, e, map_mul]; rfl)
  refine ⟨L, fun i => ⟨⟨continuousOn_univ.1 (Set.union_compl_self (U : Set Y.Q) ▸ (continuousOn_iff_continuous_domRestrict.2 (cL i)).union_of_isClosed
    (continuousOn_const.congr fun y m => dif_neg m) c o.isClosed_compl), fun y m => dif_neg m, fun y a z b => aL i ⟨y, a⟩ ⟨z, b⟩⟩, (x i).2, d i⟩, fun m a y => (em (y ∈ U)).elim (fun b => ?_) fun b => by simp [L, b, a.2.1 y b]⟩
  refine SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s ((MonoidHom.mk' (fun y : U => Multiplicative.ofAdd (m y)) fun u v => a.2.2 _ u.2 _ v.2).eqLocus (.mk' (fun y : U => .ofAdd (∑ i, zC p (L i y) * m (x i))) fun u v =>
    congrArg Multiplicative.ofAdd (by simp only [Subgroup.coe_mul, aL, map_add, add_mul, Finset.sum_add_distrib]; rfl))) (isClosed_eq (f := fun y : U => m y) (g := fun y : U => ∑ i, zC p (L i y) * m (x i)) (a.1.comp continuous_subtype_val)
      (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (cL i)).mul continuous_const)) (fun j => ?_) ⟨y, b⟩
  · obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  · rw [Sum.elim_comp_inl_inr]
    exact congrArg Multiplicative.ofAdd (by simp [d, apply_ite])
theorem exists_surface_generators_dual_basis {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : ∃ (h : ℕ) (x : Fin h ⊕ Fin h → U) (l : _), IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) ∧ IsDualBasisOfForms (p := p) U l (Subtype.val ∘ x) := by
  obtain ⟨h, -, -, x, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 o
  exact (exists_dual_basis_of_isProPSurfaceGroup Y o s).elim fun l b => ⟨h, x, l, s, b⟩
variable {Y}
theorem trace_conj_of_isOpenInvariant {U : Subgroup Y.Q} {k s : MulAut Y.Q} (c : Continuous k) (d : Continuous s) (e : IsOpenInvariant k U) (f : IsOpenInvariant s U) : tr p (s * k * s⁻¹) U = tr p k U := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y e.1
  rw [b.tr ((d.comp c).comp (continuous_inv_mulAut_of_t2 d)) ((f.mul e).mul f.inv), b.tr c e, b.mul (k := s * k) (d.comp c) (f.mul e), Matrix.trace_mul_comm, ← b.mul (continuous_inv_mulAut_of_t2 d) f.inv, inv_mul_cancel_left]
end ProPGrothendieck.SO.C
