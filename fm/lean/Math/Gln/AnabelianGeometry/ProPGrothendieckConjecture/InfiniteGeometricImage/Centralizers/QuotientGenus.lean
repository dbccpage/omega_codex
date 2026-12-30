import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInductionCapping

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover AbsoluteGrothendieck.UniformWeights
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime]
theorem aeval_funLeft_apply_eq_sum_iterate {R A G : Type} [CommRing R] [AddCommGroup A] [Module R A] (u : G → G) (P : R[X]) (f : G → A) (y : G) :
    aeval (LinearMap.funLeft R A u : Module.End R _) P f y = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • f (u^[j] y) := by
  have : ∀ j : ℕ, (LinearMap.funLeft R A u ^ j : Module.End R _) = LinearMap.funLeft R A u^[j] := fun j => j.rec rfl fun j q => by rw [pow_succ', q]; rfl
  simp [aeval_eq_sum_range, this]
omit hp in
theorem Chn_subgroupOf {G : Type} [Group G] {Z A B V : Subgroup G} (h : IndexPCharacterChain p Z A B) (l : A ≤ V) : B ≤ V ∧ IndexPCharacterChain p (Z.subgroupOf V) (A.subgroupOf V) (B.subgroupOf V) := by
  induction h with
  | refl h => exact ⟨l, .refl (Subgroup.comap_mono h)⟩
  | step B B' f _ a b c d i => exact ⟨c.trans i.1, .step _ _ (f.comp (Subgroup.subgroupOfEquivOfLe i.1).toMonoidHom) i.2 (a.comp (MulEquiv.surjective _)) (fun y o => b _ o) (Subgroup.comap_mono c) fun y => d ⟨y.1.1, y.2⟩⟩
theorem exists_crossedHom_extension {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {N : Subgroup G} (n : N.Normal) (u : G →* G) (c : Continuous u) (m : ∀ y, y⁻¹ * u y ∈ N)
    {P : ℤ_[p][X]} (p1 : P.eval 1 ≠ 0) (H : ∀ (A : Type) [AddCommGroup A] [Module ℤ_[p] A], (∀ a : A, IsLocallyConstant fun r : ℤ_[p] => r • a) → ∀ X : Subgroup G, IsOpen (X : Set G) → N ≤ X → ∀ γ : G → A, IsLocallyConstant γ →
      (∀ y ∈ X, ∀ z ∈ X, γ (y * z) = γ y + γ z) → ∀ y ∈ N, aeval (LinearMap.funLeft ℤ_[p] A u : Module.End _ _) P γ y = 0) : ∃ e, BB p N e := by
  refine ⟨(P.eval 1).valuation, fun A _ _ _ ⟨k, hk⟩ ho ht β hl ha he => ?_⟩
  let _ : Module (ZMod (p ^ k)) A := AddCommGroup.zmodModule hk
  let _ : Module ℤ_[p] A := Module.compHom A (PadicInt.toZModPow k)
  have uN : ∀ y ∈ N, u y ∈ N := fun y o => mul_inv_cancel_left y (u y) ▸ mul_mem o (m y)
  have m' : ∀ y, u y * y⁻¹ ∈ N := fun y => by simpa using n.conj_mem _ (m y) y
  have ua : ∀ y (a : A), u y • a = y • a := fun y a => by rw [← mul_inv_cancel_left y (u y), mul_smul, ht _ (m y)]
  let S : Submodule ℤ_[p] (G → A) :=
    { carrier := {f | IsLocallyConstant (fun y : N => f y) ∧ (∀ y ∈ N, ∀ z ∈ N, f (y * z) = f y + f z) ∧ ∀ y : G, ∀ z ∈ N, f (y * z * y⁻¹) = y • f z}
      add_mem' := fun a b => ⟨a.1.add b.1, fun y o z w => by simp only [Pi.add_apply, a.2.1 y o z w, b.2.1 y o z w]; abel, fun y z w => by simp only [Pi.add_apply, a.2.2 y z w, b.2.2 y z w, smul_add]⟩
      zero_mem' := ⟨.const 0, by simp, by simp⟩
      smul_mem' := fun r f a => ⟨a.1.comp (r • ·), fun y o z w => by simp only [Pi.smul_apply, a.2.1 y o z w, smul_add],
        fun y z w => (congrArg (r • ·) (a.2.2 y z w)).trans (ZMod.map_smul (DistribSMul.toAddMonoidHom A y) (PadicInt.toZModPow k r) (f z)).symm⟩ }
  obtain ⟨R, e⟩ := X_sub_C_dvd_sub_C_eval (p := C ((PadicInt.unitCoeff p1)⁻¹ : ℤ_[p]ˣ).1 * P) (a := 1)
  obtain ⟨s1, s2, s3⟩ := aeval_apply_smul_mem_of_le_comap (q := S) ⟨hl, ha, he⟩ R (LinearMap.funLeft ℤ_[p] A u) fun f a =>
    ⟨a.1.comp_continuous (f := fun y : N => (⟨u y, uN _ y.2⟩ : N)) ((c.comp continuous_subtype_val).subtype_mk _), fun y o z w => (congrArg f (map_mul u y z)).trans (a.2.1 _ (uN y o) _ (uN z w)),
      fun y z w => (congrArg f (by simp)).trans ((a.2.2 (u y) _ (uN z w)).trans (ua ..))⟩
  obtain ⟨X, γ, x1, x2, -, x4, x5, -, x7⟩ := equivariant_hom_extends_to_open_subgroup N n ho ht β hl ha he
  have z : ∀ y ∈ N, aeval (LinearMap.funLeft ℤ_[p] A u : Module.End _ _) P β y = 0 := fun y o => by
    rw [← H A (fun a => (MM.isLocallyConstant_toZModPow₄ p k).comp (· • a)) X x1 x2 γ x4 x5 y o, aeval_funLeft_apply_eq_sum_iterate, aeval_funLeft_apply_eq_sum_iterate]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (x7 _ (Set.MapsTo.iterate uN j o)).symm
  have e' := congrArg (aeval (LinearMap.funLeft ℤ_[p] A u : Module.End _ _) · β) e
  simp only [map_sub, map_mul, aeval_C, aeval_X, eval_mul, eval_C] at e'
  generalize aeval (LinearMap.funLeft ℤ_[p] A u : Module.End _ _) R = T at s1 s2 s3 e'
  refine ⟨fun y => -T β (u y * y⁻¹), (s1.comp_continuous (f := fun y => (⟨_, m' y⟩ : N)) ((c.mul continuous_inv).subtype_mk _)).neg, fun y w => ?_, fun y o => ?_⟩
  · beta_reduce
    rw [show u (y * w) * (y * w)⁻¹ = u y * (u w * w⁻¹) * (u y)⁻¹ * (u y * y⁻¹) by simp [mul_assoc], s2 _ (n.conj_mem _ (m' w) _) _ (m' y), s3 _ _ (m' w), ua, smul_neg]
    abel
  have := congrFun e' y
  rw [← map_mul, (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec p1)] at this
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, z y o, smul_zero, one_smul, zero_sub, LinearMap.funLeft_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
  beta_reduce
  rw [← neg_eq_iff_eq_neg.2 this.symm, neg_inj, eq_sub_iff_add_eq, ← s2 _ (m' y) y o, inv_mul_cancel_right]
variable {Y : ClosedProPSurfaceGroup p} {V W N : Subgroup Y.Q}
theorem isForm_indicator_of_isHom (o : IsOpen (V : Set Y.Q)) {l : Y.Q → ℤ_[p]} (h : IsHom p V l) : IsZeroExtendedHom V (Set.indicator V l) :=
  ⟨continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ (h.1.congr fun y m => Set.indicator_of_mem m l).union_of_isClosed (continuousOn_const.congr fun y m => Set.indicator_of_notMem m l) (V.isClosed_of_isOpen o) o.isClosed_compl),
    fun y => (Set.indicator_of_notMem · l), fun y a z b => by rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (V.mul_mem a b), h.2 y a z b]⟩
theorem finrank_forms_eq_two_mul_genus (o : IsOpen (V : Set Y.Q)) (le : N ≤ V) {g : ℕ} (h : IsProPSurfaceQuotient p V N g) {S : Submodule ℤ_[p] (Y.Q → ℤ_[p])} (e : ∀ l, l ∈ S ↔ IsZeroExtendedHom V l ∧ ∀ y ∈ N, l y = 0) (r : 2 < Module.finrank ℤ_[p] S) : Module.finrank ℤ_[p] S = 2 * g := by
  classical
  obtain ⟨Γ, _, _, _, _, _, _, π, a, b, q, f⟩ := h
  choose s hs using q.2.1
  let L := (LinearMap.funLeft ℤ_[p] ℤ_[p] fun j => (s (Sum.elim a b j).1).1).domRestrict S
  have i : Function.Injective L := (injective_iff_map_eq_zero _).2 fun l z => Subtype.ext (funext fun y => (em (y ∈ V)).elim (fun m => zC_injective ((congrFun (DemushkinWeights.zero_quo o q f (fun v => zC p (l.1 v))
    ⟨(isForm_padicComplex_comp ((e _).1 l.2).1).1.comp continuous_subtype_val, fun u v => (isForm_padicComplex_comp ((e _).1 l.2).1).2.2 _ u.2 _ v.2⟩ (fun v m => by simp [((e _).1 l.2).2 _ m])
    fun j => ⟨_, hs _, (congrArg (zC p) (congrFun z j)).trans (map_zero _)⟩) ⟨y, m⟩).trans (map_zero _).symm)) (((e _).1 l.2).1.2.1 y))
  have u := LinearMap.finrank_le_finrank_of_injective i
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at u
  have := Module.Finite.of_injective L i
  obtain ⟨d, d1, d2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p (⟨by omega, f⟩ : SurfSys p ⊤ g a b)
  choose m m1 m2 using fun j => exists_extension_of_quotient_hom p (N := N) (d j ∘ π) le ⟨⟨((continuousOn_univ.1 (d1 j).1).comp q.1).continuousOn, fun y _ z _ => (congrArg (d j) (map_mul π y z)).trans ((d1 j).2 _ trivial _ trivial)⟩,
    fun y w => (congrArg (d j) ((q.2.2 y).2 w)).trans (by simpa using (d1 j).2 1 trivial 1 trivial)⟩
  let v : _ → S := fun j => ⟨_, (e _).2 ⟨isForm_indicator_of_isHom o (m1 j).1, fun y w => (Set.indicator_of_mem (le w) _).trans ((m1 j).2 y w)⟩⟩
  have w : ∀ j k, L (v j) k = if k = j then 1 else 0 := fun j k => (Set.indicator_of_mem (s _).2 _).trans ((m2 j _).trans ((congrArg (d j) (hs _)).trans (d2 ..)))
  have := (Fintype.linearIndependent_iff.2 fun c z k => by simpa [w, -Fintype.sum_sum_type] using congrFun (congrArg L z) k : LinearIndependent ℤ_[p] v).fintype_card_le_finrank
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega
theorem Ke_of_inv_mul_apply_mem {u : MulAut Y.Q} (o : IsOpen (V : Set Y.Q)) (o' : IsOpen (W : Set Y.Q)) (h : ∀ y ∈ V, y⁻¹ * u y ∈ W) (le : W ≤ V) : IsOpenInvariant u W := by
  have := V.quotient_finite_of_isOpen o
  have := V.finiteIndex_of_finite_quotient
  have e : V = V.comap u.toMonoidHom := (show V ≤ _ from fun y m => show u y ∈ V from mul_inv_cancel_left y (u y) ▸ mul_mem m (le (h y m))).eq_of_not_lt fun l =>
    (Subgroup.index_strictAnti l).ne (V.index_comap_of_surjective u.surjective)
  refine ⟨o', fun y => (em (y ∈ V)).elim (fun m => ?_) fun m => iff_of_false (fun w => m (e.ge (le w))) fun w => m (le w)⟩
  rw [← mul_inv_cancel_left y (u y), W.mul_mem_cancel_right (h y m)]
theorem aeval_funLeft_mem_powerFixedForms {t : MulAut Y.Q} {n : ℕ} (n0 : n ≠ 0) (c : Continuous t) (k : IsOpenInvariant (t ^ n) W) {P : ℤ_[p][X]} (h : EqOnHomology W (aeval (pb (t ^ n)) (((X - 1) * P).map (zC p))) 0) {m} (o : IsZeroExtendedHom W m) :
    aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (t ^ n) : Module.End _ _) P m ∈ PowerFixedForms p t W := by
  refine ⟨Ho_of_mem_span (aeval_apply_smul_mem_of_le_comap (q := .span ℤ_[p] {m | IsZeroExtendedHom W m}) (Submodule.subset_span o) P _ (Submodule.span_le.2 fun f a => by exact Submodule.subset_span (isForm_comp_of_isOpenInvariant a (continuous_coe_pow c n) k))), n, n0, funext fun y => zC_injective (sub_eq_zero.1 ?_)⟩
  have := congrFun (h _ (isForm_padicComplex_comp o)) y
  rw [Polynomial.map_mul, map_mul, show aeval (pb (t ^ n)) ((X - 1 : ℤ_[p][X]).map (zC p)) = pb (t ^ n) - 1 by simp] at this
  simpa [aeval_funLeft_apply_eq_sum_iterate, natDegree_map_eq_of_injective zC_injective] using this
theorem fixed_rank_eq_two_mul_genus_of (pa : IntersectionNumbers) (nm : FixedRankIndexFormula) (m0 : M0) (t1 : T1) (t2 : T2) (pm : FixedFormsVanish) : FixedRankEqTwiceGenus := by
  intro p hp Y s t q hs hq ht cm ps pt
  classical
  obtain ⟨I, pa⟩ := pa p Y
  obtain ⟨m, nm⟩ := nm p Y s t q hs hq ht cm ps pt
  replace m0 := m0 p Y s t q hs hq ht cm ps pt
  replace t1 := t1 p Y s t q hs hq ht cm ps pt
  replace t2 := t2 p Y s t q hs hq ht cm ps pt
  replace pm := pm p Y s t q hs hq ht cm ps pt
  have nt : fx p t ⊤ = 2 * (1 + m) := by simpa using nm ⊤ isOpen_univ
  have m1 : 1 ≤ m := by omega
  obtain ⟨F, hF⟩ : ∃ F : Subgroup Y.Q → ℕ → Subgroup Y.Q, F = fun V i => (nx p s t)^[i] V := ⟨_, rfl⟩
  have f0 : ∀ V, F V 0 = V := fun V => by rw [hF]; rfl
  have f1 : ∀ V i, F V (i + 1) = nx p s t (F V i) := fun V i => by rw [hF]; exact Function.iterate_succ_apply' ..
  have f2 : ∀ V i j, F (F V i) j = F V (j + i) := fun V i j => by rw [hF]; exact (Function.iterate_add_apply ..).symm
  have fh : ∀ V y, y ∈ hh p s t V ↔ ∀ i, y ∈ F V i := fun V y => by rw [hF]; exact Subgroup.mem_iInf
  have le : ∀ V i, hh p s t V ≤ F V i := fun V i y o => (fh V y).1 o i
  have l0 : ∀ V, hh p s t V ≤ V := fun V => (le V 0).trans_eq (f0 V)
  have op : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ i, IsOpen (F V i : Set Y.Q) := fun V o i => i.rec ((f0 V).symm ▸ o) fun i h => (f1 V i).symm ▸ (t1 _ h).1
  have dec : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ i, F V (i + 1) < F V i := fun V o i => (f1 V i).symm ▸ (t1 _ (op V o i)).2.1
  have an := fun V o => (strictAnti_nat_of_succ_lt (dec V o)).antitone
  have lV : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ i, F V i ≤ V := fun V o i => (an V o i.zero_le).trans_eq (f0 V)
  have cj : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ y, IsOpenInvariant (MulAut.conj y) V → ∀ i, IsOpenInvariant (MulAut.conj y) (F V i) := fun V o y k i =>
    i.rec ((f0 V).symm ▸ k) fun i h => (f1 V i).symm ▸ (t1 _ h.1).2.2.2.1 _ (Subgroup.mem_sup_right ⟨y, rfl⟩) h
  have cl : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsClosed (hh p s t V : Set Y.Q) := fun V o => by
    rw [show (hh p s t V : Set Y.Q) = ⋂ i, F V i from Set.ext fun y => (fh V y).trans Set.mem_iInter.symm]
    exact isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (op V o i)
  have cof : ∀ V O : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpen (O : Set Y.Q) → hh p s t V ≤ O → ∃ i, F V i ≤ O := fun V O o o' h =>
    CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (F V i : Set Y.Q)) (an V o).directed_ge (fun i => Subgroup.isClosed_of_isOpen _ (op V o i)) fun y w => o'.mem_nhds (h ((fh V y).2 (Set.mem_iInter.1 w)))
  have mo : ∀ W V : Subgroup Y.Q, IsOpen (W : Set Y.Q) → IsOpen (V : Set Y.Q) → hh p s t W ≤ V → hh p s t W ≤ hh p s t V := fun W V o o' h y w => (fh V y).2 fun j => by
    obtain ⟨i, a⟩ := cof W V o o' h
    have : F (F W i) j ≤ F V j := j.rec (by rwa [f0, f0]) fun j b => by rw [f1, f1]; exact (t1 _ (op V o' j)).2.2.1 _ b (op _ (op W o i) j)
    exact this (f2 W i j ▸ le W _ w)
  have fi : ∀ W V : Subgroup Y.Q, IsOpen (W : Set Y.Q) → IsOpen (V : Set Y.Q) → hh p s t W ≤ V → ∀ l, IsZeroExtendedHom V l → (∀ y ∈ hh p s t W, l y = 0) → l ∈ PowerFixedForms p t V := fun W V o o' h l a b => by
    obtain ⟨n, -, n0, -, u, -⟩ := t2 W o
    obtain ⟨O, cr, c⟩ := exists_Cr_subset_of_isOpen Y o' V.one_mem
    have := normal_of_Cr cr
    obtain ⟨e, e0, fe, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr ht.1)
    have k := (Ke_of_inv_mul_apply_mem o' o' (fun y _ => c (fe y)) le_rfl).pow n
    have it : ∀ j : ℕ, ∀ y ∈ W ⊓ V, ((t ^ n) ^ j) y ∈ W ⊓ V ∧ l (((t ^ n) ^ j) y) = l y := fun j y w => j.rec ⟨w, rfl⟩ fun j i => by
      rw [pow_succ', MulAut.mul_apply, ← mul_inv_cancel_left (((t ^ n) ^ j) y) ((t ^ n) _)]
      exact ⟨mul_mem i.1 (le_inf (l0 W) h (u _ i.1.1)), by rw [a.2.2 _ i.1.2 _ (h (u _ i.1.1)), b _ (u _ i.1.1), add_zero, i.2]⟩
    refine ⟨a, e * n, mul_ne_zero e0 n0, ?_⟩
    rw [pow_mul]
    exact funext fun y => zC_injective (sub_eq_zero.1 (congrFun ((Ho_indicator_and_eq_zero_of_restrict (Ho_of_mem_span (sub_mem (Submodule.subset_span (isForm_padicComplex_comp (isForm_comp_of_isOpenInvariant a (continuous_coe_pow (continuous_coe_pow ht.1 e) n) k))) (Submodule.subset_span (isForm_padicComplex_comp a)))) (o.inter o')
      (inf_le_right : W ⊓ V ≤ V)).2 (fun y w => sub_eq_zero.2 (congrArg (zC p) (pow_right_comm t n e ▸ (it e y w).2)))) y))
  have sp : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ l, l ∈ Submodule.span ℤ_[p] (PowerFixedForms p t V) ↔ IsZeroExtendedHom V l ∧ ∀ y ∈ hh p s t V, l y = 0 := fun V o l =>
    ⟨fun h => ⟨(mem_powerFixedForms_of_mem_span h).1, pm V o l (mem_powerFixedForms_of_mem_span h)⟩, fun h => Submodule.subset_span (fi V V o o (l0 V) l h.1 h.2)⟩
  have sq : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsProPSurfaceQuotient p V (hh p s t V) (1 + V.index * m) := fun V o => by
    have := V.quotient_finite_of_isOpen o
    have r : 2 < Module.finrank ℤ_[p] (Submodule.span ℤ_[p] (PowerFixedForms p t V)) := (by have := Nat.mul_pos (Nat.pos_of_ne_zero V.index_ne_zero_of_finite) m1; omega : 2 < 2 * (1 + V.index * m)).trans_eq (nm V o).symm
    suffices h : ∃ g, IsProPSurfaceQuotient p V (hh p s t V) g from h.elim fun g h => Nat.eq_of_mul_eq_mul_left two_pos ((finrank_forms_eq_two_mul_genus o (l0 V) h (sp V o) r).symm.trans (nm V o)) ▸ h
    have pr : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ProP p U := fun U o N n _ => by
      obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
      exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
    have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
    obtain ⟨n, P, n0, p1, u, eo⟩ := t2 V o
    replace eo : ∀ i, EqOnHomology (F V i) (aeval (pb (t ^ n)) (((X - 1) * P).map (zC p))) 0 := by rw [hF]; exact eo
    have k := fun i => Ke_of_inv_mul_apply_mem o (op V o i) (fun y w => le V i (u y w)) (lV V o i)
    have kV := f0 V ▸ k 0
    have nn := fun i (y : V) => (cj V o y (IsNormalIn.ke ⟨le_rfl, V.le_normalizer⟩ o y.2) i).2
    have nN : ((hh p s t V).subgroupOf V).Normal := ⟨fun z w y => (fh V _).2 fun i => (nn i y z).2 (le V i w)⟩
    have co : ∀ O : Subgroup V, IsOpen (O : Set V) → (hh p s t V).subgroupOf V ≤ O → ∃ i, (F V i).subgroupOf V ≤ O := fun O a b =>
      (cof V (O.map V.subtype) o (o.isOpenMap_subtype_val _ a) fun y w => ⟨⟨y, l0 V w⟩, b w, rfl⟩).imp fun i c y w => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (c w)
    let v : V →* V := ((t ^ n).toMonoidHom.comp V.subtype).codRestrict V fun y => (kV.2 _).2 y.2
    obtain ⟨c, bb⟩ := exists_crossedHom_extension nN v (((continuous_coe_pow ht.1 n).comp continuous_subtype_val).subtype_mk _) (fun y => u y y.2) p1 fun A _ _ lc X a b γ g1 g2 y w => by
      obtain ⟨i, e⟩ := co X a b
      obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y (op V o i)
      let _ : TopologicalSpace A := ⊥
      have : DiscreteTopology A := ⟨rfl⟩
      have : CompactSpace (F V i) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (op V o i)).isCompact
      let ι := Subgroup.inclusion (lV V o i)
      have ex : ∀ z : F V i, γ (ι z) = ∑ j, l j z • γ (ι (x j)) := SurfaceGroupOuterActions.M.mk_dense (pr _ (op V o i)) sf ((MonoidHom.mk' (fun z => Multiplicative.ofAdd (γ (ι z))) fun a b => by exact g2 (ι a) (e (show _ from a.2)) (ι b) (e (show _ from b.2))).eqLocus
        (.mk' (fun z => .ofAdd (∑ j, l j z • γ (ι (x j)))) fun a b => congrArg Multiplicative.ofAdd (by simp only [Subgroup.coe_mul, (B.1 _).1.2.2 _ a.2 _ b.2, add_smul, Finset.sum_add_distrib]; rfl)))
        (isClosed_eq (f := fun z => γ (ι z)) (g := fun z : F V i => ∑ j, l j z • γ (ι (x j))) (g1.continuous.comp (continuous_inclusion (lV V o i))) (continuous_finsetSum _ fun j _ => (lc _).continuous.comp ((B.1 j).1.1.comp continuous_subtype_val)))
        fun j => by
          rw [Sum.elim_comp_inl_inr]
          exact congrArg Multiplicative.ofAdd (by simp [show ∀ i, l i (x j) = _ from fun i => (B.1 i).2.2 j, -Fintype.sum_sum_type])
      have it : ∀ j, (v^[j] y).1 = (t ^ n)^[j] y := fun j => Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) j y
      have mm : ∀ j, (v^[j] y).1 ∈ F V i := fun j => it j ▸ Set.MapsTo.iterate (fun z => ((k i).2 z).2) j (le V i w)
      have ey : ∀ j, γ (v^[j] y) = _ := fun j => ex ⟨_, mm j⟩
      simp only [aeval_funLeft_apply_eq_sum_iterate, ey, Finset.smul_sum, smul_smul, it]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := pm _ (op V o i) _ (aeval_funLeft_mem_powerFixedForms n0 ht.1 (k i) (eo i) (B.1 j).1) y ((fh _ _).2 fun j => (f2 V i j).symm ▸ le V _ w)
      rw [aeval_funLeft_apply_eq_sum_iterate] at this
      rw [← Finset.sum_smul]
      exact (congrArg (· • _) this).trans (zero_smul _ _)
    obtain ⟨h, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
    obtain ⟨i1, -, i3, -, i5⟩ := pa V o
    obtain ⟨e, he⟩ := i5 h _ _ sf
    obtain ⟨l, l1, z, l2⟩ : ∃ l ∈ Submodule.span ℤ_[p] (PowerFixedForms p t V), ∃ z, l z ≠ 0 := by
      by_contra! w
      rw [(Submodule.eq_bot_iff _).2 fun l a => funext (w l a)] at r
      simp at r
    obtain ⟨l1, l3⟩ := (sp V o l).1 l1
    obtain ⟨y, y1, rfl⟩ := (i1 l).1 l1
    have zV : z ∈ V := by_contra fun w => l2 (l1.2.1 z w)
    have M := aeval_funLeft_mem_powerFixedForms n0 ht.1 kV (f0 V ▸ eo 0) ((i1 _).2 ⟨z, zV, rfl⟩)
    have dn : ∀ l ∈ PowerFixedForms p t V, IsContinuousHomKilling p ⊤ ((hh p s t V).subgroupOf V) fun y : V => l y := fun l a => ⟨⟨(a.1.1.comp continuous_subtype_val).continuousOn, fun y _ z _ => a.1.2.2 _ y.2 _ z.2⟩, fun y w => pm V o l a y w⟩
    have hu : HasMultiplier₂ (t ^ n) 1 := by simpa using hasMultiplier_pow ht n
    have st : ∀ j : ℕ, ∃ w ∈ V, I V y w = I V y z ∧ ∀ a, I V z ((t ^ n)^[j] a) = I V w a := fun j => j.rec ⟨z, zV, rfl, fun _ => rfl⟩ fun j ⟨w, a, b, d⟩ => by
      have a' := (kV.inv.2 w).2 a
      refine ⟨_, a', ?_, fun f => ?_⟩
      · have := l1.2.2 _ a' _ (l0 V (u _ a'))
        rw [l3 _ (u _ a'), mul_inv_cancel_left, add_zero] at this
        rw [← this, ← b, MulAut.apply_inv_self]
      · simpa [d] using i3 _ _ hu kV ((t ^ n)⁻¹ w) f
    obtain ⟨⟨g2, Γ, _, _, _, _, _, _, π, a2, b2, hq, hs⟩, -⟩ := groupProperty_holds₄ p (freeQuotientIsSurfaceGroup_holds₂ p) V h _ _ _ (fun i => (F V i).subgroupOf V) c (pr V o) (isProPSurfaceGroup_surfaceSystem_top sf)
      ⟨nN, (cl V o).preimage continuous_subtype_val, (congrArg (·.subgroupOf V) (f0 V)).trans V.subgroupOf_self, fun i => ⟨⟨fun z w y => (nn i y z).2 w⟩, (op V o i).preimage continuous_subtype_val, Subgroup.comap_mono (dec V o i).le, Subgroup.comap_mono (le V i)⟩, co⟩
      (fun i w => (dec V o i).not_ge fun y a => w.ge (show (⟨y, lV V o i a⟩ : V) ∈ (F V i).subgroupOf V from a))
      (fun i => V.subgroupOf_self ▸ (Chn_subgroupOf (show IndexPCharacterChain p (F V (i + 1)) V (F V i) from i.rec (by rw [f0]; exact .refl (lV V o _)) fun i a => by
        rw [f1 V (i + 1), f1 V i]; exact (t1 _ (op V o i)).2.2.2.2 V _ (f1 V i ▸ a) rfl) le_rfl).2) bb ⟨0, by
        rw [f0, V.subgroupOf_self]
        refine ⟨h, _, _, _, _, isProPSurfaceGroup_surfaceSystem_top sf, dn _ (mem_powerFixedForms_of_mem_span ((sp V o _).2 ⟨l1, l3⟩)), dn _ M, fun w => mul_ne_zero p1 l2 ?_⟩
        choose w' _ b d using st
        rw [← mul_zero (e : ℤ_[p]), ← w, eval_eq_sum_range, Finset.sum_mul, Finset.sum_congr rfl fun j _ => by rw [← b j, he]]
        simp only [AbsoluteGrothendieck.SecondMomentModules.om, aeval_funLeft_apply_eq_sum_iterate, d, Finset.mul_sum, smul_eq_mul, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Function.comp_apply]; ring⟩
    exact ⟨g2, Γ, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom, a2, b2, ⟨hq.1.comp (Continuous.subtype_mk continuous_id _),
      hq.2.1.comp (Subgroup.topEquiv (G := V)).symm.surjective, fun v => hq.2.2 _⟩, hs⟩
  have g1 := w98_Core p (familyAlmostInvariantElements_holds₂ p) (w98_Nrm p) Y.odd Y.Q Y.g m _ _ (hh p s t) (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) m1
    (fun V o => ⟨cl V o, l0 V, fun y k z w => (fh V _).2 fun i => ((cj V o y ⟨o, k⟩ i).2 z).2 (le V i w), sq V o⟩) fun W V o o' h => ⟨mo W V o o' h, fun l a => ⟨a.1, fun y w =>
      (Set.indicator_of_mem (l0 V w) l).symm.trans (pm V o' _ (fi W V o o' h _ (isForm_indicator_of_isHom o' a.1) fun z b => (Set.indicator_of_mem (h b) l).trans (a.2 z b)) y w)⟩⟩
  obtain ⟨l, B⟩ := exists_dual_basis_of_isProPSurfaceGroup Y (U := ⊤) (x := Sum.elim (tp Y.a) (tp Y.b)) isOpen_univ (let h := isProPSurfaceGroup_surfaceSystem_top Y.sf; ⟨h.1, h.2.1, fun P _ _ a α β r => by simp only [funext_iff]; exact h.2.2 P a α β r⟩)
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val ∘ Sum.elim (tp Y.a) (tp Y.b))).domRestrict (Submodule.span ℤ_[p] (PowerFixedForms p t ⊤)))
    ((injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (funext fun y => (B.z (mem_powerFixedForms_of_mem_span f.2).1 y).trans (Finset.sum_eq_zero fun i _ => (congrArg _ (congrFun z i)).trans (mul_zero _))))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  change fx p t ⊤ ≤ _ at this
  omega
end ProPGrothendieck.SO.C
