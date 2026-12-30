import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ClassTwoFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.Commutation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TransformationFormula

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O V N : Subgroup X.Q} {T : X.F →ₗ[ℂ_[p]] X.F}
theorem sr_op {w ν} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsInducedOperator ν T) (u : IsOpen (O : Set X.Q)) {c f h} (a : SurfaceGroupOuterActions.IsKilledByAugmentationPower O c f) (b : SurfaceGroupOuterActions.IsKilledByAugmentationPower O c h) :
    SurfaceGroupOuterActions.IsKilledByAugmentationPower O c (T f) ∧ T (f * h) = T f * h + f * T h ∧ (IsLocallyConstant f → T f = 0) := by
  obtain ⟨T', o', pl, -⟩ := inducedOperatorExists_holds p X w ν nt
  have e : ∀ c f, SurfaceGroupOuterActions.IsKilledByAugmentationPower O c f → T f = T' f := fun c f m => by
    obtain ⟨k, r, φ, c, -, e, -⟩ := ((openImage_an_holds p X).2 O c u).2.2
    obtain ⟨x, rfl⟩ := e _ m
    rw [o _ r φ c, o' _ r φ c]
  rw [e _ _ a, e _ _ b, e _ _ (polynomial_mul_of_add_eq _ _ _ _ _ rfl a b)]
  exact pl O c f h u a b
theorem sr_ext (o : IsOpen (V : Set X.Q)) {φ : V → ℂ_[p]} (h : FreeProPHodgeTateWeights.isContinuousHomToCp p V φ) : ∃ m : X.F, IsZeroExtendedHom V m ∧ ∀ v : V, m v = φ v := by
  classical
  refine ⟨fun q => if h : q ∈ V then φ ⟨q, h⟩ else 0, ⟨?_, fun x m => dif_neg m, fun x a y b => ?_⟩, fun v => dif_pos v.2⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (V : Set X.Q)]
    exact ContinuousOn.union_of_isClosed (continuousOn_iff_continuous_domRestrict.2 (h.1.congr fun v => (dif_pos (t := fun h => φ ⟨v, h⟩) v.2).symm)) (continuousOn_const.congr fun x m => dif_neg m)
      (V.isClosed_of_isOpen o) o.isClosed_compl
  · simp only [dif_pos a, dif_pos b, dif_pos (V.mul_mem a b)]
    exact h.2 ⟨x, a⟩ ⟨y, b⟩
theorem sr_inv (o : IsOpen (V : Set X.Q)) {P : X.F} (h : IsPolynomialInHomsOn V P) {u v} (a : u ∈ V) (b : v ∈ V) (e : ∀ m : X.F, IsZeroExtendedHom V m → m u = m v) : P u = P v := by
  refine Algebra.adjoin_induction (p := fun φ _ => φ ⟨u, a⟩ = φ ⟨v, b⟩) (fun φ k => ?_) (fun _ => rfl) (fun _ _ _ _ i j => congrArg₂ (· + ·) i j) (fun _ _ _ _ i j => congrArg₂ (· * ·) i j) h
  obtain ⟨m, m1, m2⟩ := sr_ext o k
  rw [← m2, ← m2]
  exact e m m1
theorem sr_res (l : O ≤ V) {P : X.F} (h : IsPolynomialInHomsOn V P) : IsPolynomialInHomsOn O P :=
  Algebra.adjoin_induction (p := fun φ _ => φ ∘ Subgroup.inclusion l ∈ Algebra.adjoin ℂ_[p] {φ : O → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p O φ})
    (fun _ k => Algebra.subset_adjoin ⟨k.1.comp (continuous_subtype_val.subtype_mk _), fun u v => k.2 (Subgroup.inclusion l u) (Subgroup.inclusion l v)⟩)
    (fun r => algebraMap_mem _ r) (fun _ _ _ _ i j => add_mem i j) (fun _ _ _ _ i j => mul_mem i j) h
theorem sr_kill {w ν} (nt : IsNaturalTensorDerivation X.χ w ν) (op : IsInducedOperator ν T) (k1 : K1 T) (o : IsOpen (V : Set X.Q)) {P : X.F} (h : IsPolynomialInHomsOn V P) (s : ∀ x ∉ V, P x = 0) : T P = 0 := by
  obtain ⟨F, -, a, b, c⟩ : ∃ F ∈ kfS V, (∀ x ∉ V, F x = 0) ∧ T F = 0 ∧ ∀ v : V, F v = P v := by
    refine Algebra.adjoin_induction (p := fun φ _ => ∃ F ∈ kfS V, (∀ x ∉ V, F x = 0) ∧ T F = 0 ∧ ∀ v : V, F v = φ v) (fun φ k => ?_) (fun r => ?_) ?_ ?_ h
    · obtain ⟨m, m1, m2⟩ := sr_ext o k
      exact ⟨m, ⟨2, polynomial_two_of_isOpen_of_isZeroExtendedHom o m1⟩, m1.2.1, k1 V m o m1, m2⟩
    · exact ⟨r • subgroupIndicator V, Submodule.smul_mem _ _ ⟨1, (subgroupIndicator_locallyConstant o).2⟩, fun x m => by simp [subgroupIndicator_of_notMem m], by rw [map_smul, (sr_op nt op o (subgroupIndicator_locallyConstant o).2 (subgroupIndicator_locallyConstant o).2).2.2 (subgroupIndicator_locallyConstant o).1, smul_zero],
        fun v => by simp [subgroupIndicator_of_mem v.2]⟩
    · rintro _ _ - - ⟨F, f1, f2, f3, f4⟩ ⟨G, g1, g2, g3, g4⟩
      exact ⟨F + G, add_mem f1 g1, fun x m => by simp [f2 x m, g2 x m], by rw [map_add, f3, g3, add_zero], fun v => by simp [f4, g4]⟩
    · rintro _ _ - - ⟨F, ⟨c, f1⟩, f2, f3, f4⟩ ⟨G, ⟨d, g1⟩, g2, g3, g4⟩
      exact ⟨F * G, ⟨_, polynomial_mul_of_add_eq _ _ _ _ _ rfl f1 g1⟩, fun x m => by simp [f2 x m], by
        rw [(sr_op nt op o (polynomialOnSubgroup_mono f1 le_rfl (c.le_add_right d)) (polynomialOnSubgroup_mono g1 le_rfl (d.le_add_left c))).2.1, f3, g3, zero_mul, mul_zero, add_zero], fun v => by simp [f4, g4]⟩
  rwa [show P = F from funext fun x => (em (x ∈ V)).elim (fun m => (c ⟨x, m⟩).symm) fun m => (s x m).trans (a x m).symm]
theorem sr_per {t : X.Q} (a : t ∈ V) {k : ℕ} (k0 : k ≠ 0) (c : ℕ) : ∀ h : X.F, SurfaceGroupOuterActions.IsKilledByAugmentationPower V c h → (∀ y ∈ V, h (t ^ k * y) = h y) → ∀ y ∈ V, h (t * y) = h y := by
  induction c with
  | zero => intro h u _ _ _; rw [show h = 0 from u.2 [] rfl (by simp)]; rfl
  | succ c i =>
    intro h u e y b
    have d := i _ (kf_df u a) fun y b => by
      show h (t * _) - h _ = h _ - h _
      rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, e _ (V.mul_mem a b), e _ b]
    have n : ∀ n : ℕ, ∀ y ∈ V, h (t ^ n * y) = h y + n * (h (t * y) - h y) := fun n => by
      induction n with
      | zero => simp
      | succ n j =>
        intro y b
        have : h (t * (t * y)) - h (t * y) = h (t * y) - h y := d y b
        rw [pow_succ, mul_assoc, j _ (V.mul_mem a b), this]; push_cast; ring
    have := n k y b
    rw [e y b, left_eq_add, mul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 k0)
theorem additive_conj_eq₄ {m : X.F} (h : IsZeroExtendedHom N m) {n} (a : n ∈ N) (z) : m (n⁻¹ * z * n) = m z := by
  by_cases b : z ∈ N
  · have := h.2.2 n a _ (N.mul_mem (N.mul_mem (N.inv_mem a) b) a)
    rw [← mul_assoc, mul_inv_cancel_left, h.2.2 z b n a] at this
    linear_combination -this
  · rw [h.2.1 z b, h.2.1 _ (by rwa [N.mul_mem_cancel_right a, N.mul_mem_cancel_left (N.inv_mem a)])]
def sr_K (V : Subgroup X.Q) : Subgroup X.Q where
  carrier := {v | v ∈ V ∧ ∀ m : X.F, IsZeroExtendedHom V m → m v = 0}
  one_mem' := ⟨V.one_mem, fun m h => map_one_eq_zero_of_additive_on_subgroup V m h.2.2⟩
  mul_mem' a b := ⟨V.mul_mem a.1 b.1, fun m h => by rw [h.2.2 _ a.1 _ b.1, a.2 m h, b.2 m h, add_zero]⟩
  inv_mem' {x} a := ⟨V.inv_mem a.1, fun m h => by
    have := h.2.2 _ a.1 _ (V.inv_mem a.1)
    rwa [mul_inv_cancel, map_one_eq_zero_of_additive_on_subgroup V m h.2.2, a.2 m h, zero_add, eq_comm] at this⟩
theorem conj_mem_commonKernel {t v} (a : t ∈ V) (b : v ∈ sr_K V) : t⁻¹ * v * t ∈ sr_K V := ⟨V.mul_mem (V.mul_mem (V.inv_mem a) b.1) a, fun m h => (additive_conj_eq₄ h a v).trans (b.2 m h)⟩
theorem sr_mono (o : IsOpen (N : Set X.Q)) (l : N ≤ O) : sr_K N ≤ sr_K O := fun v a => ⟨l a.1, fun m h => by
  have := a.2 (subgroupIndicator N * m) ⟨(subgroupIndicator_locallyConstant o).1.continuous.mul h.1, fun x n => by simp [subgroupIndicator_of_notMem n], fun x s y t => by simp [subgroupIndicator_of_mem, s, t, N.mul_mem s t, h.2.2 x (l s) y (l t)]⟩
  simpa [subgroupIndicator_of_mem a.1] using this⟩
theorem additive_list_prod_eq_sum (S : Subgroup X.Q) (g : X.F) (h : ∀ x ∈ S, ∀ y ∈ S, g (x * y) = g x + g y) {ι : Type} (u : ι → X.Q) (a : ∀ i, u i ∈ S) (l : List ι) : g (l.map u).prod = (l.map fun i => g (u i)).sum := by
  induction l with
  | nil => exact map_one_eq_zero_of_additive_on_subgroup S g h
  | cons i l j => rw [List.map_cons, List.prod_cons, h _ (a i) _ (S.list_prod_mem (by simp [a])), j]; rfl
theorem sr_tr (o : IsOpen (N : Set X.Q)) [n : N.Normal] (l : N ≤ V) (g : X.F) (h : ∀ x ∈ sr_K V, ∀ y ∈ sr_K V, g (x * y) = g x + g y) (z : ∀ v ∈ sr_K N, g v = 0)
    {v} (a : v ∈ sr_K V) (b : v ∈ N) (c : ∀ t ∈ V, g (t⁻¹ * v * t) = g v) : g v = 0 := by
  have := N.quotient_finite_of_isOpen o
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (V ⧸ N.subgroupOf V)
  let u : V ⧸ N.subgroupOf V → X.Q := fun q => q.out.1⁻¹ * v * q.out
  have := z (Finset.univ.toList.map u).prod ⟨N.list_prod_mem (by simp [u, n.conj_mem' v b]), fun m k => by
    rw [additive_list_prod_eq_sum N m k.2.2 u fun q => n.conj_mem' v b _, Finset.sum_map_toList]
    obtain ⟨f, ⟨f1, f2⟩, -⟩ := invariantHomomorphismsExtend_holds X.Q ℂ_[p] N V (fun x => ∑ q : V ⧸ N.subgroupOf V, m (q.out.1⁻¹ * x * q.out)) o n l ⟨continuous_finsetSum _ fun q _ => k.1.comp (by fun_prop),
      fun x s => Finset.sum_eq_zero fun q _ => k.2.1 _ fun r => s (by simpa [mul_assoc] using n.conj_mem _ r q.out), fun x s y t => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by rw [← k.2.2 _ (n.conj_mem' x s _) _ (n.conj_mem' y t _)]; simp [mul_assoc]⟩ fun y s x => by
      rw [← Equiv.sum_comp (MulAction.toPerm (⟨y, s⟩ : V))]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨r, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf V) (⟨y, s⟩ * q.out)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, e, ← additive_conj_eq₄ k r.2 (_ * x * _)]
      simp [mul_assoc]
    exact (f2 v b).symm.trans (a.2 f f1)⟩
  rw [additive_list_prod_eq_sum _ g h u fun q => conj_mem_commonKernel q.out.2 a, Finset.sum_map_toList] at this
  simpa [u, c _ (Quotient.out _ : V).2] using this
theorem sr_holds : SR := by
  intro p _ X w ν T nt op O V k1 o l c
  refine ⟨c + 1, fun a s => ⟨s.1.trans l, fun f f1 f2 f3 v v1 v2 => sub_eq_zero.1 ?_⟩⟩
  have oV : IsOpen (V : Set X.Q) := Subgroup.isOpen_mono l o
  have := O.quotient_finite_of_isOpen o
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have oN : IsOpen (O.normalCore : Set X.Q) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.normalCore_isClosed (O.isClosed_of_isOpen o))
  have f0 := polynomialOnSubgroup_mono f1 le_rfl c.le_succ
  let g : X.F := fun v => T f v - a.sum fun y x => x * (f (y * v) - f y)
  have u := fun (O : Subgroup X.Q) o => (sr_op (O := O) nt op o (subgroupIndicator_locallyConstant o).2 (subgroupIndicator_locallyConstant o).2).2.2 (subgroupIndicator_locallyConstant o).1
  have z : ∀ v ∈ sr_K O, g v = 0 := fun v m => by
    have fo := polynomialOnSubgroup_mono f0 l le_rfl
    have := s.2 (subgroupIndicator O * f) (polynomial_mul_of_add_eq _ _ _ _ _ (add_comm 1 c) (subgroupIndicator_locallyConstant o).2 (polynomialOnSubgroup_mono f1 l le_rfl)) (fun x n => by simp [subgroupIndicator_of_notMem n])
      (fun y n => by
        have := sr_res l (f3 y (l n))
        unfold IsPolynomialInHomsOn at this ⊢
        convert this using 2 with x
        simp [subgroupIndicator_of_mem, O.mul_mem x.2 n]) v m.1 m.2
    rw [(sr_op nt op o (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl (by omega)) fo).2.1, u O o, zero_mul, zero_add, Pi.mul_apply, subgroupIndicator_of_mem m.1, one_mul] at this
    refine sub_eq_zero.2 (this.trans (Finsupp.sum_congr fun y n => ?_))
    simp [subgroupIndicator_of_mem, show y ∈ O from s.1 n, O.mul_mem (s.1 n) m.1]
  have r : ∀ z ∈ V, ∀ x ∈ sr_K V, ∀ y ∈ V, f (z * x * y) - f (z * x) = f (z * y) - f z := fun z b x m y n =>
    sr_inv oV (f3 y n) (V.mul_mem b m.1) b fun k h => by rw [h.2.2 z b x m.1, m.2 k h, add_zero]
  have ad : ∀ x ∈ sr_K V, ∀ y ∈ V, g (x * y) = g x + g y := fun x m y n => by
    have e1 : T (fun v => f (v * y)) = T f := by
      rw [← sub_eq_zero, ← map_sub]
      exact sr_kill nt op k1 oV (f3 y n) fun x m => by simp [f2 x m, f2 _ (mt (V.mul_mem_cancel_right n).1 m)]
    have e2 : (fun v => f (x * v)) = f + (f x - f 1) • subgroupIndicator V := funext fun y => by
      by_cases n : y ∈ V
      · have := r 1 V.one_mem x m y n
        simp only [one_mul, Pi.add_apply, Pi.smul_apply, subgroupIndicator_of_mem n, smul_eq_mul] at this ⊢
        linear_combination this
      · simp [subgroupIndicator_of_notMem n, f2 y n, f2 _ (mt (V.mul_mem_cancel_left m.1).1 n)]
    simp only [g]
    rw [(cm_of openImage_an_holds layerCohomology_holds p X w ν T V c f nt op oV f1).2, e1, e2, map_add, map_smul, u V oV, smul_zero, add_zero, sub_add_sub_comm, ← Finsupp.sum_add]
    congr 1
    exact Finsupp.sum_congr fun z b => by rw [← mul_assoc z, ← r z (l (s.1 b)) x m y n]; ring
  have ad' := fun x m y (n : y ∈ sr_K V) => ad x m y n.1
  have pg : SurfaceGroupOuterActions.IsKilledByAugmentationPower V (c + 1) g := by
    have : g = T f - ∑ y ∈ a.support, a y • ((fun v => f (y * v)) - f + f - fun _ => f y) := funext fun v => by simp [g, Finsupp.sum]
    rw [this]
    exact (evP V _).sub_mem (sr_op nt op oV f0 f0).1 (Submodule.sum_mem _ fun y n => Submodule.smul_mem _ _ ((evP V _).sub_mem
      ((evP V _).add_mem (polynomialOnSubgroup_mono (kf_df f0 (l (s.1 n))) le_rfl c.le_succ) f0) (polynomialOnSubgroup_mono (A.polynomial_const _) le_top (by omega))))
  obtain ⟨N, n, oN, NO⟩ : ∃ N : Subgroup X.Q, N.Normal ∧ IsOpen (N : Set X.Q) ∧ N ≤ O := ⟨_, inferInstance, oN, O.normalCore_le⟩
  have := N.quotient_finite_of_isOpen oN
  have i0 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have b1 := pow_mem (show v ∈ sr_K V from ⟨v1, v2⟩) N.index
  have b2 := N.pow_index_mem v
  suffices g (v ^ N.index) = 0 by rwa [map_pow_eq_nsmul_of_additive_on_subgroup _ g ad' ⟨v1, v2⟩, nsmul_eq_mul, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 i0)] at this
  generalize v ^ N.index = v at b1 b2
  have cj : ∀ t ∈ V, g (t * v) - g t = g (t⁻¹⁻¹ * v * t⁻¹) := fun t m => by
    rw [sub_eq_iff_eq_add, ← ad _ (conj_mem_commonKernel (V.inv_mem m) b1) t m]; simp
  refine sr_tr oN (NO.trans l) g ad' (fun v m => z v (sr_mono oN NO m)) b1 b2 fun t m => ?_
  have := sr_per (V.inv_mem m) i0 _ _ ((evP V _).sub_mem (polynomial_mul_right_translate pg v) pg) (fun y k => ?_) 1 V.one_mem
  · simpa only [Pi.sub_apply, cj _ (V.inv_mem m), mul_one, inv_inv, one_mul, z 1 (one_mem _), sub_zero] using this
  have q := N.pow_index_mem t⁻¹
  generalize t⁻¹ ^ N.index = e at q
  have x1 := n.conj_mem' v b2 y⁻¹
  have x2 : e * (y⁻¹⁻¹ * v * y⁻¹) * e⁻¹ * (y⁻¹⁻¹ * v * y⁻¹)⁻¹ ∈ sr_K N := ⟨N.mul_mem (n.conj_mem _ x1 e) (N.inv_mem x1), fun j h => by
    have := additive_conj_eq₄ h (N.inv_mem q) (y⁻¹⁻¹ * v * y⁻¹)
    rw [inv_inv e] at this
    rw [h.2.2 _ (n.conj_mem _ x1 e) _ (N.inv_mem x1), this, ← h.2.2 _ x1 _ (N.inv_mem x1), mul_inv_cancel, map_one_eq_zero_of_additive_on_subgroup N j h.2.2]⟩
  have := ad _ (sr_mono oN (NO.trans l) x2) _ (l (NO x1))
  rw [z _ (sr_mono oN NO x2), zero_add] at this
  simp only [Pi.sub_apply]
  rw [cj y k, cj _ (V.mul_mem (l (NO q)) k), ← this]
  simp [mul_assoc]
end ProPGrothendieck.IR
