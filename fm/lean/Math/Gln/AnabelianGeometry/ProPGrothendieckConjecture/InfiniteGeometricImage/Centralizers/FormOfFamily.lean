import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup

noncomputable section
namespace ProPGrothendieck.SO.C
open ProPGrothendieck.IR AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
theorem map_surface_relator₅ {A B : Type} [Group A] [Group B] (F : A →* B) {h : ℕ} (a b : Fin h → A) : rel (fun i => F (a i)) (fun i => F (b i)) = F (rel a b) := by
  rw [rel, rel, map_list_prod, List.map_ofFn]
  simp [Function.comp_def]
def familySymplecticForm {Q : Type} {k : ℕ} (a b : Fin k → Q) (l m : Q → ℤ_[p]) : ℤ_[p] := ∑ i, (l (a i) * m (b i) - l (b i) * m (a i))
theorem pa_as {Q : Type} {k : ℕ} (a b : Fin k → Q) (l m : Q → ℤ_[p]) : familySymplecticForm a b l m = -familySymplecticForm a b m l := by
  simp only [familySymplecticForm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {l m l0 m0 : Y.Q → ℤ_[p]}
theorem isHom_of_Ho_of_le (h : IsZeroExtendedHom U l) (le : O ≤ U) : IsHom p O l := ⟨h.1.continuousOn, fun a u b v => h.2.2 a (le u) b (le v)⟩
theorem Ho_indicator_of_isHom (o : IsOpen (U : Set Y.Q)) (h : IsHom p U l) : IsZeroExtendedHom U ((U : Set Y.Q).indicator l) := by
  refine ⟨?_, fun x hx => Set.indicator_of_notMem hx _, fun x hx y hy => by
    rw [Set.indicator_of_mem (mul_mem hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, h.2 x hx y hy]⟩
  have c : IsClopen (U : Set Y.Q) := ⟨U.isClosed_of_isOpen o, o⟩
  exact continuous_indicator (by simp [c.frontier_eq]) (by rw [c.isClosed.closure_eq]; exact h.1)
theorem index_cast_padicInt_ne_zero (o : IsOpen (U : Set Y.Q)) : (U.index : ℤ_[p]) ≠ 0 := by
  obtain ⟨e, w⟩ := Y.pro ⟨U, o⟩
  exact Nat.cast_ne_zero.2 (w ▸ pow_ne_zero _ hp.1.ne_zero)
theorem exists_familyForm_eq_mul_of_rel {h k : ℕ} {x z : Fin h → U} (s : AbsoluteGrothendieck.SecondMomentDistributions.SurfSys p U h x z) {a b : Fin k → Y.Q} (ha : ∀ i, a i ∈ U) (hb : ∀ i, b i ∈ U) (r : rel a b = 1) :
    ∃ y, ∀ l m, IsHom p U l → IsHom p U m → familySymplecticForm a b l m = y * familySymplecticForm (fun i => (x i).1) (fun i => (z i).1) l m :=
  surfaceForm_proportional p Y.Q U _ _ x z (fun i => ⟨a i, ha i⟩) (fun i => ⟨b i, hb i⟩) s (Subtype.ext ((map_surface_relator₅ U.subtype (fun i => ⟨a i, ha i⟩) fun i => ⟨b i, hb i⟩).symm.trans r))
theorem exists_mem_values_eq_of_Bs {I : Type} [Fintype I] [DecidableEq I] {π : I → Y.Q → ℤ_[p]} {x : I → Y.Q} (o : IsOpen (U : Set Y.Q)) (b : IsDualBasisOfForms U π x) (v : I → ℤ_[p]) : ∃ y ∈ U, ∀ i, π i y = v i := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  let f : Additive U →+ (I → ℤ_[p]) := .mk' (fun y i => π i y.toMul) fun y z => funext fun i => (b.1 i).1.2.2 _ y.toMul.2 _ z.toMul.2
  have c : IsClosed (f.range : Set (I → ℤ_[p])) := (isCompact_range (f := fun y : U => fun i => π i y) (continuous_pi fun i => (b.1 i).1.1.comp continuous_subtype_val)).isClosed
  have w : ∀ (j) (t : ℤ_[p]), t • (Pi.single j 1 : I → ℤ_[p]) ∈ f.range := fun j t => PadicInt.denseRange_natCast.induction_on t (c.preimage (by fun_prop)) fun n => by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (S := f.range) (AddMonoidHom.mem_range.2 ⟨.ofMul ⟨x j, (b.1 j).2.1⟩, funext fun i => ((b.1 i).2.2 j).trans (by rw [Pi.single_apply])⟩) n
  obtain ⟨y, e⟩ := sum_mem (t := Finset.univ) fun j _ => w j (v j)
  exact ⟨_, y.toMul.2, fun i => (congrFun e i).trans (by simp [Pi.single_apply])⟩
variable (l0 m0 U) in
def isDualToNormalisedForm (I : Y.Q → Y.Q → ℤ_[p]) : Prop := (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I y = l) ∧ (∀ y, IsZeroExtendedHom U (I y)) ∧ (∀ y z, I y z = -I z y) ∧ ∀ (k : ℕ) (a b : Fin k → Y.Q), (∀ i, a i ∈ U) → (∀ i, b i ∈ U) → rel a b = 1 →
  ∀ y m, IsZeroExtendedHom U m → U.index * familySymplecticForm a b (I y) m = familySymplecticForm a b l0 m0 * m y
theorem isDualToNormalisedForm.d {I} (g : isDualToNormalisedForm U l0 m0 I) (o : IsOpen (U : Set Y.Q)) {k : ℕ} {a b : Fin k → Y.Q} (ha : ∀ i, a i ∈ U) (hb : ∀ i, b i ∈ U) (r : rel a b = 1) {y} (hy : y ∈ U) (h : IsHom p U m) :
    U.index * familySymplecticForm a b (I y) m = familySymplecticForm a b l0 m0 * m y := by
  simpa [familySymplecticForm, ha, hb, hy] using g.2.2.2 k a b ha hb r y _ (Ho_indicator_of_isHom o h)
variable (hl : IsHom p ⊤ l0) (hm : IsHom p ⊤ m0) (h1 : familySymplecticForm Y.a Y.b l0 m0 = 1)
include hl hm h1
theorem familyForm_eq_unit_mul_index (o : IsOpen (U : Set Y.Q)) {h : ℕ} {a b : Fin h → U} (s : IsProPSurfaceGroup p a b) : ∃ v : ℤ_[p]ˣ, familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) l0 m0 = v * U.index := by
  obtain ⟨v, n, e⟩ := form_eq_unit_mul_index (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) hl hm h1 o (SurfaceActionWeightCriterion.surfSys_of_sf s)
  exact ⟨(PadicInt.isUnit_iff.2 n).unit, e⟩
theorem exists_rel_familyForm_ne_zero (o : IsOpen (U : Set Y.Q)) : ∃ (h : ℕ) (a b : Fin h → Y.Q), (∀ i, a i ∈ U) ∧ (∀ i, b i ∈ U) ∧ rel a b = 1 ∧ familySymplecticForm a b l0 m0 ≠ 0 := by
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨v, e⟩ := familyForm_eq_unit_mul_index hl hm h1 o s
  exact ⟨h, _, _, fun i => Subtype.property _, fun i => Subtype.property _, (map_surface_relator₅ U.subtype _ _).trans (congrArg Subtype.val s.2.1), e ▸ mul_ne_zero v.ne_zero (index_cast_padicInt_ne_zero o)⟩
theorem exists_isDualToNormalisedForm (o : IsOpen (U : Set Y.Q)) : ∃ I, isDualToNormalisedForm U l0 m0 I := by
  obtain ⟨h, x, π, s, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨v, e⟩ := familyForm_eq_unit_mul_index hl hm h1 o s
  let I : Y.Q → Y.Q → ℤ_[p] := fun y z => v * ∑ i, (π (.inr i) y * π (.inl i) z - π (.inl i) y * π (.inr i) z)
  have d : ∀ i j, π i (x j) = if i = j then 1 else 0 := fun i => (b.1 i).2.2
  have i1 : ∀ y i, I y (x (.inl i)) = v * π (.inr i) y := fun y i => by simp [I, d]
  have i2 : ∀ y i, I y (x (.inr i)) = -(v * π (.inl i) y) := fun y i => by simp [I, d]
  have ho : ∀ y, IsZeroExtendedHom U (I y) := fun y => ⟨continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_const.mul (b.1 _).1.1).sub (continuous_const.mul (b.1 _).1.1)),
    fun z n => by simp [I, (b.1 _).1.2.1 z n], fun z u w t => by
      simp only [I, (b.1 _).1.2.2 z u w t, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)⟩
  refine ⟨I, fun l => ⟨fun H => ?_, fun ⟨y, _, e⟩ => e ▸ ho y⟩, ho, fun y z => ?_, fun k a' b' ha hb r y m H => ?_⟩
  · obtain ⟨y, u, w⟩ := exists_mem_values_eq_of_Bs o b (Sum.elim (fun i => -(↑v⁻¹ * l (x (.inr i)))) fun i => ↑v⁻¹ * l (x (.inl i)))
    refine ⟨y, u, funext fun z => ?_⟩
    rw [b.z H, b.z (ho y)]
    exact Finset.sum_congr rfl fun j _ => by cases j <;> simp [i1, i2, w]
  · simp only [I, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  · obtain ⟨c, w⟩ := exists_familyForm_eq_mul_of_rel (SurfaceActionWeightCriterion.surfSys_of_sf s) ha hb r
    have t : familySymplecticForm (fun i => (x (.inl i)).1) (fun i => (x (.inr i)).1) (I y) m = v * m y := by
      rw [b.z H y, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [i1, i2, Function.comp]; ring
    rw [w _ _ (isHom_of_Ho_of_le (ho y) le_rfl) (isHom_of_Ho_of_le H le_rfl), w _ _ (h2_hom_restrict p hl) (h2_hom_restrict p hm), e]
    exact (congrArg (fun z => (U.index : ℤ_[p]) * (c * z)) t).trans (by ring)
theorem form_apply_eq_multiplier_mul {I} (g : isDualToNormalisedForm U l0 m0 I) {k q} (H : HasMultiplier₂ k q) (e : IsOpenInvariant k U) (y z) : I (k y) (k z) = q * I y z := by
  obtain ⟨h, a, b, ha, hb, r, n⟩ := exists_rel_familyForm_ne_zero hl hm h1 e.1
  obtain ⟨c, w⟩ := exists_familyForm_eq_mul_of_rel (isProPSurfaceGroup_surfaceSystem_top Y.sf) (fun _ => trivial) (fun _ => trivial) r
  have f : ∀ l, IsHom p ⊤ l → ∃ f : Y.Q →* Multiplicative ℤ_[p], Continuous f ∧ ∀ y, l y = (f y).toAdd := fun l t =>
    ⟨.mk' (fun y => .ofAdd (l y)) fun a b => t.2 a trivial b trivial, continuousOn_univ.1 t.1, fun _ => rfl⟩
  obtain ⟨L, l1, l2⟩ := f _ hl
  obtain ⟨M, m1, m2⟩ := f _ hm
  have t : familySymplecticForm Y.a Y.b (fun y => l0 (k y)) (fun y => m0 (k y)) = q * familySymplecticForm Y.a Y.b l0 m0 := by simpa only [familySymplecticForm, om, l2, m2, Function.comp] using H.2 L M l1 m1
  have u1 : familySymplecticForm (fun i => k (a i)) (fun i => k (b i)) l0 m0 = c * _ := (w _ _ (h2_hom_comp p H.1 hl) (h2_hom_comp p H.1 hm)).trans (congrArg _ t)
  have u2 : _ = c * familySymplecticForm Y.a Y.b l0 m0 := w _ _ hl hm
  have u3 := g.2.2.2 _ _ _ (fun i => (e.2 _).2 (ha i)) (fun i => (e.2 _).2 (hb i)) ((map_surface_relator₅ k.toMonoidHom a b).trans (by rw [r, map_one])) (k y) _ (isForm_comp_of_isOpenInvariant (g.2.1 z) (continuous_inv_mulAut_of_t2 H.1) e.inv)
  have u4 := g.2.2.2 _ _ _ ha hb r z _ (isForm_comp_of_isOpenInvariant (g.2.1 (k y)) H.1 e)
  have u5 : familySymplecticForm (fun i => k (a i)) (fun i => k (b i)) (I (k y)) (I z ∘ ⇑k⁻¹) = familySymplecticForm a b (I (k y) ∘ k) (I z) := by simp [familySymplecticForm]
  rw [u5, u1, pa_as, Function.comp, MulAut.inv_apply_self, g.2.2.1 z] at u3
  rw [Function.comp] at u4
  apply mul_left_cancel₀ n
  linear_combination -u3 - u4 - q * I y z * u2
omit hl hm h1 in
theorem exists_transfer_isHom (o : IsOpen (O : Set Y.Q)) [Fintype (U ⧸ O.subgroupOf U)] (H : IsZeroExtendedHom O m) :
    ∃ T, IsHom p U T ∧ ∀ z ∈ U, (∀ y ∈ U, y⁻¹ * z * y ∈ O) → T z = ∑ g : U ⧸ O.subgroupOf U, m (g.out.1⁻¹ * z * g.out) := by
  classical
  let t : U → ℤ_[p] := fun u => ∑ g : U ⧸ O.subgroupOf U, m ((u • g).out⁻¹ * u * g.out : U)
  have w : ∀ (u : U) (g : U ⧸ O.subgroupOf U), (((u • g).out⁻¹ * u * g.out : U) : Y.Q) ∈ O := fun u g => by
    rw [← Subgroup.mem_subgroupOf, mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  have := QuotientGroup.discreteTopology (N := O.subgroupOf U) (o.preimage continuous_subtype_val)
  have c : Continuous t := continuous_finsetSum _ fun g _ => H.1.comp (continuous_subtype_val.comp ((((continuous_of_discreteTopology (f := fun q : U ⧸ O.subgroupOf U => q.out⁻¹)).comp
    (continuous_id.smul continuous_const)).mul continuous_id).mul continuous_const))
  refine ⟨fun u => if hu : u ∈ U then t ⟨u, hu⟩ else 0, ⟨continuousOn_iff_continuous_domRestrict.2 (c.congr fun a => Eq.symm (by exact dif_pos a.2)), fun a ha b hb => ?_⟩, fun v hv n => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), t]
    rw [← Equiv.sum_comp (MulAction.toPerm (⟨b, hb⟩ : U)) (fun g : U ⧸ O.subgroupOf U => m (((⟨a, ha⟩ : U) • g).out⁻¹ * (⟨a, ha⟩ : U) * g.out : U)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MulAction.toPerm_apply, ← H.2.2 _ (w _ _) _ (w _ _), ← mul_smul]
    congr 1
    simp [mul_assoc]
  · simp only [dif_pos hv, t]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (⟨v, hv⟩ : U) • g = g := by
      rw [← MulAction.Quotient.mk_smul_out]
      exact ((g.out_eq'.symm.trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa [mul_assoc] using n _ g.out.2))))).symm
    rw [this]; rfl
theorem Co_form_of_le {I J} (g : isDualToNormalisedForm U l0 m0 I) (g' : isDualToNormalisedForm O l0 m0 J) (u : IsOpen (U : Set Y.Q)) (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) {y} (hy : y ∈ O) : IsNormOfForm U O (I y) (J y) := by
  refine ⟨g.2.1 y, g'.2.1 y, fun z hz => ?_⟩
  have ix := Subgroup.relIndex_mul_index le
  have n0 : O.relIndex U ≠ 0 := left_ne_zero_of_mul (ix ▸ Nat.cast_ne_zero.1 (index_cast_padicInt_ne_zero o))
  have := Subgroup.fintypeOfIndexNeZero n0
  obtain ⟨T, t1, t2⟩ := exists_transfer_isHom (U := U) o (g'.2.1 y)
  have zU : z ∈ U := le (by simpa using hz 1 (one_mem _))
  obtain ⟨N, cr, sb⟩ := exists_Cr_subset_of_isOpen Y o (one_mem O)
  have cj : ∀ v ∈ N, ∀ s : Y.Q, s⁻¹ * v * s ∈ O := fun v n s => sb ((normal_of_Cr cr).conj_mem' v n s)
  obtain ⟨h, a, b, ha, hb, r, n⟩ := exists_rel_familyForm_ne_zero hl hm h1 cr.1
  have aU := fun i => le (sb (ha i))
  have bU := fun i => le (sb (hb i))
  have cv : ∀ l, IsHom p U l → ∀ v ∈ U, ∀ s : U, l (s.1⁻¹ * v * s) = l v := fun l H v w s => by simpa using additive_on_subgroup_conj_eq H.2 (inv_mem s.2) w
  have u1 := g.d u aU bU r zU t1
  have u2 : ∀ s : U, O.index * familySymplecticForm a b (fun v => J y (s.1⁻¹ * v * s)) (I z) = familySymplecticForm a b l0 m0 * I z y := fun s => by
    simpa only [familySymplecticForm, cv _ (isHom_of_Ho_of_le (g.2.1 z) le_rfl) _ (aU _), cv _ (isHom_of_Ho_of_le (g.2.1 z) le_rfl) _ (bU _), cv _ (h2_hom_restrict p hl) _ (aU _), cv _ (h2_hom_restrict p hl) _ (bU _),
      cv _ (h2_hom_restrict p hm) _ (aU _), cv _ (h2_hom_restrict p hm) _ (bU _)] using g'.d o (fun i => cj _ (ha i) s) (fun i => cj _ (hb i) s)
      ((map_surface_relator₅ (conj s.1).symm.toMonoidHom a b).trans (by rw [r, map_one])) hy (isHom_of_Ho_of_le (g.2.1 z) le)
  have u3 : familySymplecticForm a b T (I z) = ∑ q : U ⧸ O.subgroupOf U, familySymplecticForm a b (fun v => J y (q.out.1⁻¹ * v * q.out)) (I z) := by
    simp only [familySymplecticForm, t2 _ (aU _) fun s _ => cj _ (ha _) s, t2 _ (bU _) fun s _ => cj _ (hb _) s, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  have u4 := congrArg ((O.index : ℤ_[p]) * ·) u3
  simp only [Finset.mul_sum, u2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at u4
  have u5 : (Nat.card (U ⧸ O.subgroupOf U) : ℤ_[p]) * U.index = O.index := by exact_mod_cast congrArg (Nat.cast (R := ℤ_[p])) ix
  rw [AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, ← t2 z zU hz, g.2.2.1]
  rw [pa_as] at u1
  apply mul_left_cancel₀ (mul_ne_zero (index_cast_padicInt_ne_zero o) n)
  linear_combination O.index * u1 + U.index * u4 + familySymplecticForm a b l0 m0 * I z y * u5
omit hl hm h1 in
theorem intersection_numbers_exist : IntersectionNumbers := by
  intro p _ Y
  obtain ⟨l0, m0, hl, hm, h1⟩ := h2_dual_pair p (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  choose! I g using fun (U : Subgroup Y.Q) o => exists_isDualToNormalisedForm (U := U) hl hm h1 o
  refine ⟨I, fun U o => ⟨(g U o).1, (g U o).2.2.1, fun k q H e => form_apply_eq_multiplier_mul hl hm h1 (g U o) H e, fun O le o' y hy => Co_form_of_le hl hm h1 (g U o) (g O o') o o' le hy, fun h a b s => ?_⟩⟩
  obtain ⟨v, e⟩ := familyForm_eq_unit_mul_index hl hm h1 o s
  refine ⟨-v⁻¹, fun y z => ?_⟩
  have w := (g U o).2.2.2 _ _ _ (fun i => (a i).2) (fun i => (b i).2) ((map_surface_relator₅ U.subtype _ _).trans (congrArg Subtype.val s.2.1)) y _ ((g U o).2.1 z)
  rw [e, mul_comm v.1, mul_assoc] at w
  exact ((congrArg _ (mul_left_cancel₀ (index_cast_padicInt_ne_zero o) w)).trans (by rw [(g U o).2.2.1 z]; simp)).symm
end ProPGrothendieck.SO.C
