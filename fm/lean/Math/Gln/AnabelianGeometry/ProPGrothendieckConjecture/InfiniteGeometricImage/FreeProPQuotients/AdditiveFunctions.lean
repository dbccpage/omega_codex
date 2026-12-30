import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Topology
section
variable {G Γ C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] (q : G →* Γ)
omit [IsTopologicalGroup G] in
theorem tt_all {I : Type} {x : I → G} (d : Dense (Subgroup.closure (Set.range x) : Set G)) (S : Subgroup G) (c : IsClosed (S : Set G)) (h : ∀ i, x i ∈ S) (y : G) : y ∈ S :=
  closure_minimal (show (Subgroup.closure (Set.range x) : Set G) ⊆ S from (closure_le S).2 (Set.range_subset_iff.2 h)) c (d y)
theorem tt_tr {I : Type} [Field C] [Fintype I] [DecidableEq I] (φ : (I → C) →ₗ[C] (I → C)) : LinearMap.trace C _ φ = ∑ i, φ (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace C (Pi.basisFun C I)]
  simp [Matrix.trace]
variable [NormedField C] [IsUltrametricDist C]
variable (C) in
def ttP : Submodule C (G → C) where
  carrier := {f | Continuous f ∧ ∀ v, q v = 1 → ∀ y, f (v * y) = f v + f y}
  add_mem' a b := ⟨a.1.add b.1, fun v h y => by simp only [Pi.add_apply, a.2 v h, b.2 v h]; ring⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun v h y => by simp only [Pi.smul_apply, a.2 v h, smul_add]⟩
variable {q}
omit [IsTopologicalGroup G] [IsUltrametricDist C] in
theorem tt_one (f : ttP C q) : f.1 1 = 0 := by simpa using f.2.2 1 (map_one q) 1
omit [IsTopologicalGroup G] [IsUltrametricDist C] in
theorem tt_dif (f : ttP C q) {z w : G} (h : q z = q w) (y : G) : f.1 (z * y) - f.1 z = f.1 (w * y) - f.1 w := by
  have e := f.2.2 (z * w⁻¹) (by simp [h])
  have e1 := e (w * y)
  have e2 := e w
  rw [show z * w⁻¹ * (w * y) = z * y by group] at e1
  rw [show z * w⁻¹ * w = z by group] at e2
  rw [e1, e2]; ring
theorem tt_bd {I : Type} {x : I → G} (d : Dense (Subgroup.closure (Set.range x) : Set G)) {f : G → C} (cf : Continuous f) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i z, ‖f (z * x i) - f z‖ ≤ c) (y z : G) : ‖f (z * y) - f z‖ ≤ c :=
  tt_all d
    { carrier := {y | ∀ z, ‖f (z * y) - f z‖ ≤ c}
      mul_mem' := fun {a b} u w z => by
        rw [show f (z * (a * b)) - f z = (f (z * a * b) - f (z * a)) + (f (z * a) - f z) by rw [mul_assoc]; ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (w _) (u _))
      one_mem' := fun z => by simpa using c0
      inv_mem' := fun {a} u z => by simpa [norm_sub_rev] using u (z * a⁻¹) }
    (by
      show IsClosed {y | ∀ z, ‖f (z * y) - f z‖ ≤ c}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const) h y z
theorem tt_core [Fintype Γ] [DecidableEq Γ] (lq : IsLocallyConstant q) (sq : Function.Surjective q) (a : G →* G) (ca : Continuous a) (qa : ∀ y, q (a y) = q y) {r : ℕ} {x : Fin r → G}
    (d : Dense (Subgroup.closure (Set.range x) : Set G)) (hs : ∀ i, ∃ f : ttP C q, ∀ z j, f.1 (z * x j) - f.1 z = if j = i ∧ q z = 1 then 1 else 0)
    {H : Type} [AddCommGroup H] [Module C H] [FiniteDimensional C H] (A : H →ₗ[C] H) (ev : H →ₗ[C] (G → C)) (e1 : ∀ l, Continuous (ev l) ∧ ∀ v, q v = 1 → ∀ w, q w = 1 → ev l (v * w) = ev l v + ev l w)
    (e2 : ∀ l l', (∀ v, q v = 1 → ev l v = ev l' v) → l = l') (e3 : ∀ f : ttP C q, ∃ l, ∀ v, q v = 1 → ev l v = f.1 v) (e4 : ∀ l v, q v = 1 → ev (A l) v = ev l (a v)) :
    ‖LinearMap.trace C H A - 1‖ ≤ ‖(Fintype.card Γ : C)‖ := by
  obtain ⟨s, s1, hs'⟩ : ∃ s : Γ → G, s 1 = 1 ∧ ∀ γ, q (s γ) = γ := ⟨Function.update (Function.surjInv sq) 1 1, by simp, fun γ => by
    by_cases h : γ = 1
    · simp [h]
    · simp [h, Function.surjInv_eq]⟩
  have cs : Continuous fun y => s (q y) := (lq.comp s).continuous
  choose f hf using hs
  choose rs hr using e3
  let T : G → ttP C q → ttP C q := fun z g => ⟨fun y => g.1 (z * y) - g.1 z, by have := g.2.1; fun_prop, fun v h y => by
    have e := g.2.2 (z * v * z⁻¹) (by simp [h])
    have e1 := e (z * y)
    have e2 := e z
    rw [show z * v * z⁻¹ * (z * y) = z * (v * y) by group] at e1
    rw [show z * v * z⁻¹ * z = z * v by group] at e2
    simp only [e1, e2]; ring⟩
  let co : ttP C q →ₗ[C] (Fin r × Γ → C) :=
    { toFun := fun g k => g.1 (s k.2 * x k.1) - g.1 (s k.2)
      map_add' := fun _ _ => by funext k; simp; ring
      map_smul' := fun _ _ => by funext k; simp; ring }
  have cT : ∀ k, co (T (s k.2)⁻¹ (f k.1)) = Pi.single k 1 := fun k => funext fun j => by
    show (f k.1).1 ((s k.2)⁻¹ * (s j.2 * x j.1)) - _ - ((f k.1).1 ((s k.2)⁻¹ * s j.2) - _) = _
    rw [sub_sub_sub_cancel_right, ← mul_assoc, hf, Pi.single_apply]
    simp [hs', Prod.ext_iff, inv_mul_eq_one, eq_comm]
  have bj : Function.Bijective co := by
    refine ⟨(injective_iff_map_eq_zero co).2 fun g h => Subtype.ext (funext fun y => ?_), fun v => ⟨∑ k, v k • T (s k.2)⁻¹ (f k.1), ?_⟩⟩
    · simpa [tt_one] using tt_bd d g.2.1 le_rfl (fun i z => by rw [tt_dif g (hs' (q z)).symm]; exact (norm_eq_zero.2 (congrFun h (i, q z))).le) y 1
    · simp only [map_sum, map_smul, cT]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
  let e := LinearEquiv.ofBijective co bj
  have : FiniteDimensional C (ttP C q) := e.symm.finiteDimensional
  let AP : ttP C q →ₗ[C] ttP C q :=
    { toFun := fun g => ⟨fun y => g.1 (a y), g.2.1.comp ca, fun v h y => by simp only [map_mul]; exact g.2.2 _ (by rw [qa, h]) _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have t1 : LinearMap.trace C _ AP = Fintype.card Γ * ∑ i, (f i).1 (a (x i)) := by
    rw [← LinearMap.trace_conj' AP e, tt_tr, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun γ _ => show _ = (f i).1 (a (x i)) from ?_]
    · simp
    · rw [LinearEquiv.conj_apply_apply, show e.symm (Pi.single (i, γ) 1) = T (s γ)⁻¹ (f i) from e.symm_apply_eq.2 (cT (i, γ)).symm]
      show (f i).1 ((s γ)⁻¹ * a (s γ * x i)) - _ - ((f i).1 ((s γ)⁻¹ * a (s γ)) - _) = _
      rw [sub_sub_sub_cancel_right, map_mul, ← mul_assoc, tt_dif (f i) (w := 1) (by simp [qa]), one_mul, tt_one, sub_zero]
  let res : ttP C q →ₗ[C] H :=
    { toFun := rs
      map_add' := fun _ _ => e2 _ _ fun v h => by simp [hr _ v h]
      map_smul' := fun _ _ => e2 _ _ fun v h => by simp [hr _ v h] }
  let sec : H →ₗ[C] ttP C q :=
    { toFun := fun l => ⟨fun y => ev l (y * (s (q y))⁻¹), (e1 l).1.comp (continuous_id.mul cs.inv), fun v h y => by
        simp only [map_mul, h, one_mul, s1, inv_one, mul_one, mul_assoc]
        exact (e1 l).2 v h _ (by simp [hs'])⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by simp)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp) }
  let ι : (Γ → C) →ₗ[C] ttP C q :=
    { toFun := fun h => ⟨fun y => h (q y) - h 1, ((lq.comp h).continuous).sub continuous_const, fun v h y => by simp [h]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by simp; ring)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp; ring) }
  let κ : ttP C q →ₗ[C] (Γ → C) := LinearMap.funLeft C C s ∘ₗ (ttP C q).subtype
  have t2 : AP = (AP ∘ₗ sec) ∘ₗ res + ι ∘ₗ κ := LinearMap.ext fun g => Subtype.ext (funext fun y => by
    show g.1 (a y) = ev (rs g) (a y * (s (q (a y)))⁻¹) + (g.1 (s (q y)) - g.1 (s 1))
    rw [hr _ _ (by simp [hs']), s1, tt_one, sub_zero, qa, ← g.2.2 _ (by simp [hs', qa]), inv_mul_cancel_right])
  have t3 : res ∘ₗ AP ∘ₗ sec = A := LinearMap.ext fun l => e2 _ _ fun v h => by
    show ev (rs _) v = _
    rw [hr _ v h, e4 l v h]
    show ev l (a v * (s (q (a v)))⁻¹) = _
    rw [qa, h, s1, inv_one, mul_one]
  have t4 : LinearMap.trace C _ (κ ∘ₗ ι) = Fintype.card Γ - 1 := by
    rw [tt_tr, Finset.sum_congr rfl fun γ _ => show _ = 1 - (Pi.single γ 1 : Γ → C) 1 from ?_]
    · simp [Pi.single_apply]
    · show (Pi.single γ 1 : Γ → C) (q (s γ)) - _ = _
      rw [hs', Pi.single_eq_same]
  rw [t2, map_add, LinearMap.trace_comp_comm', t3, LinearMap.trace_comp_comm', t4] at t1
  rw [show LinearMap.trace C H A - 1 = Fintype.card Γ * (∑ i, (f i).1 (a (x i)) + -1) by linear_combination t1, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_) (by simp)))
  simpa [tt_one] using tt_bd d (f i).2.1 zero_le_one (fun j z => by rw [hf]; split_ifs <;> simp) (a (x i)) 1
end
open PadicInt
variable {p : ℕ} [Fact p.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] [DecidableEq Γ] {q : G →* Γ}
theorem continuous_padicInt_coe : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
omit [IsTopologicalGroup G] in
theorem tt_ex (lq : IsLocallyConstant q) {r : ℕ} {x : Fin r → G} (d : Dense (Subgroup.closure (Set.range x) : Set G))
    (h : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M), IsSmoothPrimaryTorsion p ρ → ∀ a, ∃ d, Z1 ⊤ ρ d ∧ d ∘ x = a) (i : Fin r) :
    ∃ f : ttP ℂ_[p] q, ∀ z j, f.1 (z * x j) - f.1 z = if j = i ∧ q z = 1 then 1 else 0 := by
  have : ∀ k, ∃ c : G → Γ → ZMod (p ^ k), IsLocallyConstant c ∧ (∀ y z γ, c (y * z) γ = c y γ + c z (γ * q y)) ∧ ∀ j γ, c (x j) γ = if j = i ∧ γ = 1 then 1 else 0 := fun k => by
    obtain ⟨c, u, w⟩ := h (Γ → ZMod (p ^ k)) { toFun := fun y => LinearMap.funLeft ℤ _ (· * q y), map_one' := by ext; simp, map_mul' := fun _ _ => by ext; simp [mul_assoc] }
      (fun m => ⟨lq {γ | LinearMap.funLeft ℤ _ (· * γ) m = m}, k, funext fun γ => by rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl⟩) fun j γ => if j = i ∧ γ = 1 then 1 else 0
    exact ⟨c, (z1_top.1 u).1, fun y z γ => congrFun ((z1_top.1 u).2 y z) γ, fun j γ => congrFun (congrFun w j) γ⟩
  choose c lc mc xc using this
  have c1 : ∀ k γ, c k 1 γ = 0 := fun k γ => by simpa using mc k 1 1 γ
  have ci : ∀ k y γ, c k y⁻¹ γ = -c k y (γ * (q y)⁻¹) := fun k y γ => by
    have := mc k y⁻¹ y γ
    rw [inv_mul_cancel, c1, map_inv] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  obtain ⟨Φ, cΦ, e⟩ := AbsoluteGenusZero.exists_continuous_padicInt_of_compatible (fun k y => c k y 1) (fun k => (lc k).comp (· 1)) fun k y => tt_all d
    { carrier := {y | ∀ γ, ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) (c (k + 1) y γ) = c k y γ}
      mul_mem' := fun {a b} u w γ => by rw [mc, mc, map_add, u, w]
      one_mem' := fun γ => by rw [c1, c1, map_zero]
      inv_mem' := fun {a} u γ => by rw [ci, ci, map_neg, u] }
    ⟨((lc (k + 1)).prodMk (lc k)) {o | ∀ γ, ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) (o.1 γ) = o.2 γ}ᶜ⟩ (fun j γ => by rw [xc, xc]; split_ifs; exacts [map_one _, map_zero _]) y 1
  refine ⟨⟨fun y => zC p (Φ y), continuous_padicInt_coe.comp cΦ, fun v h y => ?_⟩, fun z j => ?_⟩
  · rw [← map_add]
    exact congrArg _ (ext_of_toZModPow.1 fun k => by rw [map_add, e, e, e, mc, h, mul_one])
  · show zC p _ - zC p _ = _
    rw [← map_sub, show Φ (z * x j) - Φ z = if j = i ∧ q z = 1 then 1 else 0 from ext_of_toZModPow.1 fun k => ?_]
    · split_ifs <;> simp
    · rw [map_sub, e, e, mc, add_sub_cancel_left, xc, one_mul]
      split_ifs <;> simp
section
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
variable {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B]
omit [MeasureValuedCocycles.Pf B] in
theorem mem_homomorphismSpan_iff {V : Subgroup B} {l : B → ℂ_[p]} : l ∈ HomomorphismSpan p V ↔ IsZeroExtendedHom V l := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, fun _ _ => rfl, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun x h => by simp [a.2.1 x h, b.2.1 x h], fun x h y k => by simp only [Pi.add_apply, a.2.2 x h y k, b.2.2 x h y k]; ring⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, fun x h => by simp [a.2.1 x h], fun x h y k => by simp only [Pi.smul_apply, a.2.2 x h y k, smul_add]⟩
theorem tt_div (fz : FZ) {s : Finset B} (pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B)) {F V : Subgroup B} (oF : IsOpen (F : Set B)) [nF : F.Normal] (fq : IsFreeProPQuotient p (⊥ : Subgroup F))
    (oV : IsOpen (V : Set B)) [nV : V.Normal] (l : V ≤ F) [FiniteDimensional ℂ_[p] (HomomorphismSpan p V)] (x : B) (h : ∀ y ∈ F, (x⁻¹ * y * x)⁻¹ * y ∈ V) : ‖tk p V x - 1‖ ≤ ‖(V.relIndex F : ℂ_[p])‖ := by
  classical
  obtain ⟨r, y, dy, -, -, -, hy⟩ := property_of_open_subgroup fz pp d oF fq
  have o : IsOpen (V.subgroupOf F : Set F) := oV.preimage continuous_subtype_val
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F oF)
  have := (V.subgroupOf F).quotient_finite_of_isOpen o
  have := Fintype.ofFinite (F ⧸ V.subgroupOf F)
  have := QuotientGroup.discreteTopology o
  have lq : IsLocallyConstant (QuotientGroup.mk' (V.subgroupOf F)) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have kq : ∀ v : F, QuotientGroup.mk' (V.subgroupOf F) v = 1 ↔ v.1 ∈ V := fun v => QuotientGroup.eq_one_iff v
  have sp := Classical.epsilon_spec (p := fun A : Module.End ℂ_[p] (HomomorphismSpan p V) => ∀ l, (A l).1 = fun y => l.1 (x⁻¹ * y * x))
    ⟨{ toFun := fun l => ⟨fun y => l.1 (x⁻¹ * y * x), mem_homomorphismSpan_iff.2 ⟨(mem_homomorphismSpan_iff.1 l.2).1.comp (by fun_prop), fun y m => (mem_homomorphismSpan_iff.1 l.2).2.1 _ fun k => m (by simpa [mul_assoc] using nV.conj_mem _ k x),
        fun y m z k => by rw [← (mem_homomorphismSpan_iff.1 l.2).2.2 _ (nV.conj_mem' _ m x) _ (nV.conj_mem' _ k x)]; group⟩⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  rw [relIndex, index, Nat.card_eq_fintype_card]
  refine tt_core lq (QuotientGroup.mk'_surjective _) (MonoidHom.mk' (fun y => ⟨x⁻¹ * y * x, nF.conj_mem' _ y.2 x⟩) fun a b => Subtype.ext (by simp [mul_assoc])) (Continuous.subtype_mk (by fun_prop) _)
    (fun z => QuotientGroup.eq.2 (h z z.2)) dy (tt_ex lq dy fun M _ ρ sh => (hy M ρ sh).1) _ (LinearMap.funLeft _ _ Subtype.val ∘ₗ (HomomorphismSpan p V).subtype)
    (fun l => ⟨(mem_homomorphismSpan_iff.1 l.2).1.comp continuous_subtype_val, fun v a w b => (mem_homomorphismSpan_iff.1 l.2).2.2 _ ((kq v).1 a) _ ((kq w).1 b)⟩) (fun l l' e => Subtype.ext (funext fun z => ?_)) (fun f => ?_) fun l v _ => congrFun (sp l) v
  · by_cases m : z ∈ V
    · exact e ⟨z, ‹V ≤ F› m⟩ ((kq _).2 m)
    · rw [(mem_homomorphismSpan_iff.1 l.2).2.1 z m, (mem_homomorphismSpan_iff.1 l'.2).2.1 z m]
  · refine ⟨⟨fun z => if m : z ∈ V then f.1 ⟨z, l m⟩ else 0, mem_homomorphismSpan_iff.2 ⟨?_, fun z m => dif_neg m, fun a m b k => ?_⟩⟩, fun v m => dif_pos ((kq v).1 m)⟩
    · rw [← continuousOn_univ, ← Set.union_compl_self (V : Set B)]
      refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr fun z m => dif_neg m) (isClosed_of_isOpen V oV) oV.isClosed_compl
      rw [continuousOn_iff_continuous_domRestrict]
      exact (f.2.1.comp (continuous_inclusion l)).congr fun z => by
        show _ = dite _ _ _
        rw [dif_pos (show z.1 ∈ V from z.2)]; rfl
    · simp only [dif_pos m, dif_pos k, dif_pos (V.mul_mem m k)]
      exact f.2.2 ⟨a, l m⟩ ((kq _).2 m) ⟨b, l k⟩
theorem tt_mean {U O : Subgroup B} (o : IsOpen (O : Set B)) {a b : ℂ_[p]} {c : U ⧸ O.subgroupOf U → ℂ_[p]} (h : O.relIndex U * a = ∑ᶠ q, c q) (e : ∀ q, c q = b) : a = b := by
  have := finiteIndex_of_isOpen_subgroup o
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => e q, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') h
end
theorem tt_of (fz : FZ) (ta : TA) : TT := by
  intro p _ B _ _ _ s pp d F oF nF fq g t _ ct ug nu
  obtain ⟨k, hk⟩ := pp F oF nF
  have k0 : k ≠ 0 := by
    rintro rfl
    exact nu g (index_eq_one.1 hk ▸ trivial) ug
  have pw : ∀ x, x ^ p ^ k ∈ F := fun x => hk ▸ F.pow_index_mem x
  let V : ℕ → Subgroup B := fun n => F ⊓ ((toZModPow n).toAddMonoidHom.toMultiplicative.comp t).ker
  have mV : ∀ n y, y ∈ V n ↔ y ∈ F ∧ (p : ℤ_[p]) ^ n ∣ (t y).toAdd := fun n y => and_congr_right fun _ => by
    rw [← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl
  have oV : ∀ n, IsOpen (V n : Set B) := fun n => oF.inter (((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ n).comp_continuous (continuous_toAdd.comp ct)).isOpen_fiber 0)
  have nV : ∀ n, (V n).Normal := fun n => inferInstance
  have tp : ∀ (U : Subgroup B) [U.Normal] x, x ∈ normalizer (U : Set B) := fun U _ x => normalizer_eq_top U ▸ trivial
  have key : ∀ x, IsUnit (t x).toAdd → tk p (V k) x = 1 := fun x ⟨u, hu⟩ => by
    have h1 : ∀ m, ‖tk p (V k) x - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ m := fun m => by
      have le : V (k + m) ≤ V k := fun y h => (mV _ _).2 ⟨h.1, (pow_dvd_pow _ le_self_add).trans ((mV _ _).1 h).2⟩
      obtain ⟨fd, -, T⟩ := ta p B s pp d (V k) _ le (oV _) fun y _ => tp _ y
      rw [tt_mean (oV _) (T x ⟨tp _ x, tp _ x⟩).1 (b := tk p (V (k + m)) x) fun q => ?_]
      · refine (tt_div fz pp d oF fq (oV _) inf_le_left x fun y h => (mV _ _).2 ⟨mul_mem (inv_mem (nF.conj_mem' _ h x)) h, by simp⟩).trans ?_
        have := ((mV _ _).1 ((V (k + m)).pow_relIndex_mem (pw x))).2
        rw [map_pow t, map_pow t, toAdd_pow, toAdd_pow, ← hu, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, pow_add, mul_left_comm,
          mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), Units.dvd_mul_right] at this
        obtain ⟨c, hc⟩ := this
        rw [← map_natCast (zC p), hc, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (by positivity) ((norm_algebraMap' ℂ_[p] c.1).trans_le c.2)
      · obtain ⟨m1, c, hc⟩ := (mV _ _).1 q.out.2
        obtain ⟨-, T1, -⟩ := T (x * q.out.1) ⟨tp _ _, tp _ _⟩
        obtain ⟨-, -, T2, -⟩ := T x ⟨tp _ _, tp _ _⟩
        rw [← T1 (q.out.1⁻¹ * (x ^ p ^ k) ^ (c * (u⁻¹ : ℤ_[p]ˣ).1).appr m) ((mV _ _).2 ⟨mul_mem (inv_mem m1) (pow_mem (pw x) _), ?_⟩), mul_assoc, mul_inv_cancel_left, ← pow_mul, ← pow_succ', T2]
        · rw [Nat.dvd_add_right ((dvd_pow_self p k0).mul_right _), Nat.dvd_one]
          exact (Fact.out : p.Prime).ne_one
        · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (appr_spec m (c * (u⁻¹ : ℤ_[p]ˣ).1))
          refine ⟨-w * u.1, ?_⟩
          rw [map_mul t, map_inv t, map_pow t, map_pow t, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_pow, hc, ← hu, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
          linear_combination (p : ℤ_[p]) ^ k * c * u.inv_mul - (p : ℤ_[p]) ^ k * u.1 * hw
    have : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) this) h1))
  refine tt_mean (oV k) ((ta p B s pp d F (V k) inf_le_left (oV k) fun y _ => tp _ y).2.2 g ⟨tp _ g, tp _ g⟩).1 fun q => key _ ?_
  rw [map_mul t, toAdd_mul]
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := _) (b := -(t q.out.1).toAdd) (by simpa using ug)).resolve_right (by simpa using nu _ q.out.2)
end ProPGrothendieck.SO.V
