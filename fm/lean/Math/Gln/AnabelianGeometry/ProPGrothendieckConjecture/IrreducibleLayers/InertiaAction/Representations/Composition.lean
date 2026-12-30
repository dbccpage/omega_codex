import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.Part02

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open scoped Classical
section
open Polynomial
variable {C W Q : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup Q] [Module C Q]
theorem exists_eigen_decomposition_of_aeval_prod_eq_zero (U : End C W) (N : Submodule C W) (h : ∀ v ∈ N, U v ∈ N) (s : Finset C) : ∀ v ∈ N, aeval U (∏ b ∈ s, (X - Polynomial.C b)) v = 0 →
    ∃ d : C → W, v = ∑ b ∈ s, d b ∧ ∀ b ∈ s, d b ∈ N ∧ U (d b) = b • d b := by
  induction s using Finset.induction_on with
  | empty => intro v _ e; exact ⟨0, by simpa using e, by simp⟩
  | insert a s n i =>
    intro v m e
    rw [Finset.prod_insert n, mul_comm, map_mul, End.mul_apply, show aeval U (X - Polynomial.C a) v = U v - a • v by simp [Module.algebraMap_end_apply]] at e
    obtain ⟨d, d1, d2⟩ := i _ (N.sub_mem (h v m) (N.smul_mem a m)) e
    have ne : ∀ b ∈ s, b ≠ a := fun b o q => n (q ▸ o)
    refine ⟨fun b => if b = a then v - ∑ b ∈ s, (b - a)⁻¹ • d b else (b - a)⁻¹ • d b, ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun b o => ?_⟩⟩
    · rw [Finset.sum_insert n, if_pos rfl, Finset.sum_congr rfl fun b o => if_neg (ne b o), sub_add_cancel]
    · simp only [if_true]
      refine ⟨N.sub_mem m (N.sum_mem fun b o => N.smul_mem _ (d2 b o).1), ?_⟩
      rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, d1, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b o => by rw [map_smul, (d2 b o).2, smul_comm a, ← smul_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 (ne b o))]
    · simp only [if_neg (ne b o)]
      exact ⟨N.smul_mem _ (d2 b o).1, by rw [map_smul, (d2 b o).2, smul_comm]⟩
theorem exists_nonzero_roots_aeval_prod_eq_zero_of_separable [IsAlgClosed C] {P : C[X]} (p1 : P.Separable) (p2 : P.eval 0 ≠ 0) : ∃ s : Finset C, 0 ∉ s ∧ ∀ (U : End C W) v, aeval U P v = 0 → aeval U (∏ b ∈ s, (X - Polynomial.C b)) v = 0 := by
  refine ⟨⟨P.roots, nodup_roots p1⟩, fun o => p2 (isRoot_of_mem_roots o), fun U v e => ?_⟩
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C, End.mul_apply, Module.algebraMap_end_apply] at e
  exact (smul_eq_zero.1 e).resolve_left (leadingCoeff_ne_zero.2 p1.ne_zero)
theorem exists_eigen_decomposition_comp [IsAlgClosed C] {T Z : End C W} (c : Commute T Z) {P R : C[X]} (p1 : P.Separable) (p2 : P.eval 0 ≠ 0) (r1 : R.Separable) (r2 : R.eval 0 ≠ 0) (r3 : aeval Z R = 0)
    (N : Submodule C W) (h : ∀ v ∈ N, Z (T v) ∈ N) {v : W} (m : v ∈ N) (e : aeval T P v = 0) : ∃ (s : Finset C) (d : C → W), v = ∑ b ∈ s, d b ∧ ∀ b ∈ s, b ≠ 0 ∧ d b ∈ N ∧ Z (T (d b)) = b • d b := by
  obtain ⟨s, s1, s2⟩ := exists_nonzero_roots_aeval_prod_eq_zero_of_separable (W := W) p1 p2
  obtain ⟨t, t1, t2⟩ := exists_nonzero_roots_aeval_prod_eq_zero_of_separable (W := W) r1 r2
  obtain ⟨d, d1, d2⟩ := exists_eigen_decomposition_of_aeval_prod_eq_zero (Z * T) N h (Finset.image₂ (· * ·) s t) v m (by
    obtain ⟨x, rfl, x2⟩ := exists_eigen_decomposition_of_aeval_prod_eq_zero T ⊤ (fun _ _ => trivial) s v trivial (s2 T v e)
    rw [map_sum]
    refine Finset.sum_eq_zero fun a o => ?_
    obtain ⟨y, y1, y2⟩ := exists_eigen_decomposition_of_aeval_prod_eq_zero Z (T.eigenspace a) (fun w k => End.mem_eigenspace_iff.2 ((LinearMap.congr_fun c w).trans (by rw [End.mul_apply, End.mem_eigenspace_iff.1 k, map_smul])))
      t (x a) (End.mem_eigenspace_iff.2 (x2 a o).2) (t2 Z _ (by rw [r3]; rfl))
    rw [y1, map_sum]
    refine Finset.sum_eq_zero fun b k => ?_
    rw [End.aeval_apply_of_mem_apply_eq_smul (μ := a * b) (by rw [End.mul_apply, End.mem_eigenspace_iff.1 (y2 b k).1, map_smul, (y2 b k).2, smul_smul]), eval_prod,
      Finset.prod_eq_zero (Finset.mem_image₂_of_mem o k) (by simp), zero_smul])
  refine ⟨_, d, d1, fun b o => ⟨?_, d2 b o⟩⟩
  obtain ⟨a, i, b, j, rfl⟩ := Finset.mem_image₂.1 o
  exact mul_ne_zero (fun q => s1 (q ▸ i)) fun q => t1 (q ▸ j)
variable [Module.Finite C W]
theorem minpoly_eval_zero_ne_zero_of_unit (z : (End C W)ˣ) : (minpoly C z.1).eval 0 ≠ 0 := fun e => by
  obtain ⟨v, e⟩ := (End.hasEigenvalue_iff_isRoot.2 e).exists_hasEigenvector
  exact e.2 ((LinearMap.congr_fun z.inv_val v).symm.trans (by rw [End.mul_apply, e.apply_eq_smul, zero_smul, map_zero]))
theorem isSemisimple_unit_inv {z : (End C W)ˣ} (s : z.1.IsSemisimple) : z.inv.IsSemisimple := by
  have a := minpoly_eval_zero_ne_zero_of_unit z
  have e := minpoly.aeval C z.1
  rw [← coeff_zero_eq_eval_zero] at a
  rw [← X_mul_divX_add (minpoly C z.1), map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at e
  replace e := congrArg (z.inv * ·) e
  simp only [← mul_assoc, z.inv_val, one_mul, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at e
  have := s.aeval (minpoly C z.1).divX
  rwa [e, End.isSemisimple_neg, End.IsSemisimple_smul_iff a] at this
omit [Module.Finite C W] in
theorem aeval_lcomp_apply₃ (u : End C W) (P : C[X]) (f : W →ₗ[C] Q) : aeval (LinearMap.lcomp C Q u : End C (W →ₗ[C] Q)) P f = f ∘ₗ aeval u P := by
  induction P using Polynomial.induction_on with
  | C a => ext; simp
  | add _ _ a b => rw [map_add, LinearMap.add_apply, a, b, map_add, LinearMap.comp_add]
  | monomial n a i => rw [pow_succ', mul_left_comm, map_mul, End.mul_apply, i, aeval_X, mul_comm X, map_mul (aeval u) _ X, aeval_X]; rfl
theorem hz_isSemisimple [PerfectField C] [Module.Finite C Q] {z : (End C W)ˣ} {t : (End C Q)ˣ} (a : z.1.IsSemisimple) (b : t.1.IsSemisimple) : (hz z t).1.IsSemisimple :=
  End.IsSemisimple.mul_of_commute (f := LinearMap.llcomp C W Q Q t.1) (g := LinearMap.lcomp C Q z.inv) rfl
    (End.isSemisimple_of_squarefree_aeval_eq_zero b.minpoly_squarefree (LinearMap.ext fun f => LinearMap.ext fun w =>
      (map_aeval_of_intertwining₃ (LinearMap.applyₗ w) (θ := t.1) (fun _ => rfl) _ f).trans (by rw [minpoly.aeval]; rfl)))
    (End.isSemisimple_of_squarefree_aeval_eq_zero (isSemisimple_unit_inv a).minpoly_squarefree (LinearMap.ext fun f => by rw [aeval_lcomp_apply₃, minpoly.aeval, LinearMap.comp_zero]; rfl))
variable (C W Q) in
def leftRightComp : End C Q →ₗ[C] End C W →ₗ[C] End C (W →ₗ[C] Q) := LinearMap.mk₂ C (fun a b => LinearMap.llcomp C W Q Q a ∘ₗ LinearMap.lcomp C Q b)
  (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) fun _ _ _ => by ext; simp
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {τ : X.F → End ℂ_[p] Q} {z : (End ℂ_[p] W)ˣ} {t : (End ℂ_[p] Q)ˣ} {c c' d d' : X.F → W}
theorem eq_of_forall_dual_eq₂ {a b : W} (h : ∀ l : Dual ℂ_[p] W, l a = l b) : a = b := sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by rw [map_sub, h, sub_self])
theorem isAdmissibleCocycle_congr (h : IsAdmissibleCocycle O ρ c) (e : ∀ y ∈ O, d y = c y) : IsAdmissibleCocycle O ρ d :=
  ⟨⟨h.1.1, h.1.2.imp fun _ o => ⟨o.1, fun l => Set.mem_of_eq_of_mem (Set.indicator_congr fun y m => congrArg l (e y m)) (o.2 l)⟩⟩, fun x m y m' => by rw [e x m, e y m', e _ (mul_mem m m'), h.2 x m y m']⟩
theorem aeval_functionalOperator_eq_zero_on (pz : IsSemisimplePoint ζ) {f : X.F → ℂ_[p]} (h : ∀ y ∈ O, f y = 0) (P : Polynomial ℂ_[p]) : ∀ y ∈ O, Polynomial.aeval (FunctionalOperator ζ) P f y = 0 := by
  induction P using Polynomial.induction_on with
  | C a => intro y m; simp [h y m]
  | add P R a b => intro y m; simp only [map_add, LinearMap.add_apply, Pi.add_apply, a y m, b y m, add_zero]
  | monomial k a i => intro y m; rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X]; exact (functionalOperator_congr_on pz (h := 0) i y m).trans (by rw [map_zero]; rfl)
variable (pz : IsSemisimplePoint ζ) (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4)
include hp k3 in
theorem isAdmissibleFunction_restrict (h : IsAdmissibleFunction O c) (o : O' ≤ O) : IsAdmissibleFunction O' c := ((k3 p g n X O hp W W ℂ_[p] c c).2 h).1 O' o
include hp k3 in
theorem Pr_mono_subgroup (h : IsSemisimpleConjugatingPair ζ O ρ z) (o : O' ≤ O) : IsSemisimpleConjugatingPair ζ O' ρ z := ⟨⟨isAdmissibleFunction_restrict hp k3 h.1.1 o, h.1.2.1, fun x m y m' => h.1.2.2 x (o m) y (o m')⟩, h.2.1, fun l y m => h.2.2 l y (o m)⟩
variable (O ρ) in
def cocycleSubmoduleCy [Module.Finite ℂ_[p] W] : Submodule ℂ_[p] (X.F → W) where
  carrier := {c | IsAdmissibleCocycle O ρ c}
  add_mem' := fun {c d} a b => ⟨isAdmissibleFunction_map (LinearMap.fst _ W W + LinearMap.snd _ W W) (((k3 p g n X O hp W W W c d).2 a.1).2.2.2.2 b.1).1, fun x m y m' => by
    simp only [Pi.add_apply, a.2 x m y m', b.2 x m y m', map_add]; abel⟩
  zero_mem' := ⟨(k3 p g n X O hp W W W 0 0).1 _ (.inl (.const 0)), by simp⟩
  smul_mem' := fun s c a => ⟨isAdmissibleFunction_map (s • LinearMap.id) a.1, fun x m y m' => by simp only [Pi.smul_apply, a.2 x m y m', map_smul, smul_add]⟩
include pz hp k4
theorem Cy_inv_of_Pr_of_Tr (h : IsSemisimpleConjugatingPair ζ O ρ z) (a : IsAdmissibleCocycle O ρ c) (b : Tr ζ O c c') : IsAdmissibleCocycle O ρ fun y => z.inv (c' y) := by
  have := a.1.1
  refine ⟨isAdmissibleFunction_map z.inv ⟨this, a.1.2.imp fun S o => ⟨o.1, (k4 p g n X O hp ζ W pz c a.1).2.2.1 c' S b o.1 o.2⟩⟩, fun x m y m' => ?_⟩
  have e : c' (x * y) = c' x + z.1 (ρ x (z.inv (c' y))) := eq_of_forall_dual_eq₂ (p := p) fun l => by
    rw [map_add, b l _ (mul_mem m m'), b l x m]
    refine .trans ?_ (congrArg _ ((k4 p g n X O hp ζ _ pz ρ h.1.1).2.2.2.2 W W LinearMap.id c _ c' l a.1 h.2.2 b x m y m'))
    refine (point_congr_of_eventuallyEq pz ?_).trans (map_add ζ _ _)
    filter_upwards [eventually_action_mem_of_mem m, eventually_action_mem_of_mem m'] with e u w
    exact (congrArg l ((congrArg c (map_mul _ x y)).trans (a.2 _ u _ w))).trans (map_add l _ _)
  simp only [e, map_add, unit_end_inv_apply_val]
include k3
theorem boundary_iff_boundary_inv_transform (h : IsSemisimpleConjugatingPair ζ O ρ z) (a : IsAdmissibleCocycle O ρ c) (b : Tr ζ O c c') : Bd O ρ c ↔ Bd O ρ fun y => z.inv (c' y) := by
  refine ⟨fun ⟨w, e⟩ => ⟨z.inv w, fun y m => ?_⟩, fun ⟨w, e⟩ => ⟨z.1 w, fun y m => sub_eq_zero.1 (eq_of_forall_dual_eq₂ (p := p) fun l => ?_)⟩⟩
  · simp only [Tr_unique_on pz b (isTransform_coboundary pz h w) e y m, map_sub, unit_end_inv_apply_val]
  obtain ⟨P, -, p2, p3⟩ := (k4 p g n X O hp ζ W pz _ (Cy_sub_coboundary hp k3 h.1 le_rfl a (z.1 w)).1).2.2.2.1
  have := p3 l y m
  rw [← P.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.add_apply, End.mul_apply, Pi.add_apply, aeval_functionalOperator_eq_zero_on pz (fun y m => by
    rw [← isTransform_sub b (isTransform_coboundary pz h _) l y m, unit_end_inv_apply_val]
    beta_reduce at e ⊢
    rw [← map_sub, ← e y m, unit_end_val_apply_inv, sub_self, map_zero]) _ y m, zero_add, Module.algebraMap_end_apply, Polynomial.coeff_zero_eq_eval_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.1 this).resolve_left p2
theorem exists_cocycle_eigen_decomposition (h : IsSemisimpleConjugatingPair ζ O ρ z) (a : IsAdmissibleCocycle O ρ c) : ∃ (s : Finset ℂ_[p]) (d : ℂ_[p] → X.F → W), (∀ y ∈ O, c y = ∑ b ∈ s, d b y) ∧ ∀ b ∈ s, b ≠ 0 ∧ IsAdmissibleCocycle O ρ (d b) ∧ Tr ζ O (d b) fun y => b • z.1 (d b y) := by
  have := a.1.1
  obtain ⟨T, hT⟩ : ∃ T : End ℂ_[p] (X.F → W), ∀ c (l : Dual ℂ_[p] W) y, l (T c y) = FunctionalOperator ζ (l ∘ c) y :=
    ⟨LinearMap.pi fun y => (evalEquiv ℂ_[p] W).symm.toLinearMap ∘ₗ LinearMap.mk₂ ℂ_[p] (fun c (l : Dual ℂ_[p] W) => FunctionalOperator ζ (l.compLeft _ c) y) (fun _ _ _ => by rw [map_add, map_add]; rfl) (fun _ _ _ => by rw [map_smul, map_smul]; rfl)
      (fun c l m => congrFun (map_add (FunctionalOperator ζ) (l ∘ c) (m ∘ c)) y) fun s c l => congrFun (map_smul (FunctionalOperator ζ) s (l ∘ c)) y, fun c l y => apply_evalEquiv_symm_apply ..⟩
  obtain ⟨I, i1, i2⟩ : ∃ I : End ℂ_[p] (X.F → W), (∀ c, ∀ y ∈ O, I c y = c y) ∧ ∀ c, ∀ y ∉ O, I c y = 0 :=
    ⟨LinearMap.pi fun y => if y ∈ O then LinearMap.proj y else 0, fun c y m => by simp [m], fun c y m => by simp [m]⟩
  have ie : ∀ {c d}, (∀ y ∈ O, c y = d y) → I c = I d := fun e => funext fun y => by
    by_cases m : y ∈ O
    · rw [i1 _ y m, i1 _ y m, e y m]
    · rw [i2 _ y m, i2 _ y m]
  have tr : ∀ c, Tr ζ O c ((I * T) c) := fun c l y m => (congrArg l (i1 _ y m)).trans (hT c l y)
  obtain ⟨P, p1, p2, p3⟩ := (k4 p g n X O hp ζ W pz c a.1).2.2.2.1
  obtain ⟨s, d, d1, d2⟩ := exists_eigen_decomposition_comp (T := I * T) (Z := LinearMap.compLeft z.inv X.F) (LinearMap.ext fun c => funext fun y => by
      show I (T (z.inv ∘ c)) y = z.inv (I (T c) y)
      by_cases m : y ∈ O
      · rw [i1 _ y m, i1 _ y m]; exact eq_of_forall_dual_eq₂ (p := p) fun l => (hT _ l y).trans (hT c (l ∘ₗ z.inv) y).symm
      · rw [i2 _ y m, i2 _ y m, map_zero]) p1 p2 (PerfectField.separable_iff_squarefree.2 (isSemisimple_unit_inv h.2.1).minpoly_squarefree) (minpoly_eval_zero_ne_zero_of_unit z⁻¹)
    (LinearMap.ext fun c => funext fun y => (map_aeval_of_intertwining₃ (LinearMap.proj y) (θ := z.inv) (fun _ => rfl) _ c).trans (by rw [minpoly.aeval]; rfl))
    (cocycleSubmoduleCy O ρ hp k3) (fun c m => Cy_inv_of_Pr_of_Tr pz hp k4 h m (tr c)) (v := I c) (isAdmissibleCocycle_congr a (i1 c)) (by
      rw [← map_aeval_of_intertwining₃ I (N := T) (θ := I * T) fun c => ie (Tr_unique_on pz (fun l y _ => hT c l y) (fun l y _ => hT _ l y) fun y m => (i1 c y m).symm), ← map_zero I]
      exact ie fun y m => eq_of_forall_dual_eq₂ (p := p) fun l => (congrFun (map_aeval_of_intertwining₃ (l.compLeft _) (θ := FunctionalOperator ζ) (fun c => funext (hT c l)) P c) y).trans ((p3 l y m).trans l.map_zero.symm))
  refine ⟨s, d, fun y m => by rw [← i1 c y m, d1, Finset.sum_apply], fun b o => ⟨(d2 b o).1, (d2 b o).2.1, fun l y m => .trans (congrArg l ?_) (tr _ l y m)⟩⟩
  exact (map_smul z.1 b _).symm.trans ((congrArg z.1 (congrFun (d2 b o).2.2 y).symm).trans (unit_end_val_apply_inv z _))
omit pz hp k3 k4 in
theorem conjugatingPairFirstFacts_of_lifting (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts := by
  intro p _ g n X O hp ζ W _ _ pz W' _ _ ρ ρ' r r'
  have := finite_of_module_finite_end r.1.1
  have := finite_of_module_finite_end r'.1.1
  have rh : IsAdmissibleRepresentation₂ O (hm ρ ρ') := ⟨(((k3 p g n X O hp _ _ _ ρ' (ρ ·⁻¹)).2 r'.1).2.2.2.2 ((k3 p g n X O hp _ W W ρ 0).2 r.1).2.1).2 (leftRightComp _ W W'), by rw [hm, inv_one, r.2.1, r'.2.1]; rfl, fun x m y m' => by
    rw [hm, mul_inv_rev, r.2.2 _ (inv_mem m') _ (inv_mem m), r'.2.2 x m y m']; rfl⟩
  refine ⟨rh, fun z z' h => ⟨fun h' => ⟨rh, hz_isSemisimple h.2.1 h'.2.1, fun l y m => ?_⟩, fun c a => ⟨fun c' b => ⟨Cy_inv_of_Pr_of_Tr pz hp k4 h a b, boundary_iff_boundary_inv_transform pz hp k3 k4 h a b⟩, exists_cocycle_eigen_decomposition pz hp k3 k4 h a⟩,
    fun O' o => ⟨Pr_mono_subgroup hp k3 h o, fun i => ⟨h, fun V u c c' a b => ?_⟩, fun i => ⟨Pr_mono_subgroup hp k3 h o, fun V u => i.2 V (u.trans o)⟩⟩, fun ψ e i => ⟨fun i' => ?_, fun j q => ?_⟩⟩⟩
  · refine ((k4 p g n X O hp ζ _ pz ρ' r'.1).2.2.2.2 _ _ (leftRightComp _ W W') ρ _ _ l r.1 h'.2.2 h.2.2 y m _ (inv_mem m)).symm.trans (congrArg ζ (funext fun e => ?_))
    rw [map_inv]; rfl
  · have w := Pr_mono_subgroup hp k3 h u
    exact (fa p g n X V hp ζ W pz W ρ ρ w.1 w.1).2.1 (V ⊓ O') inf_le_left _ ((cocycleSubmoduleCy V ρ hp k3).sub_mem (Cy_inv_of_Pr_of_Tr pz hp k4 w a b) a)
      (i.2 _ inf_le_right c c' ⟨isAdmissibleFunction_restrict hp k3 a.1 inf_le_left, fun x m y m' => a.2 x m.1 y m'.1⟩ fun l y m => b l y m.1)
  · have e1 : ∀ y ∈ O, ∀ w, ψ (ρ y w) = ρ' y (ψ w) := fun y m => LinearMap.congr_fun (e y m)
    have e2 : ∀ w, ∀ y ∈ O, ψ (z.1 (ρ y (z.inv w))) = z'.1 (ρ' y (z'.inv (ψ w))) := fun w =>
      Tr_unique_on pz (isTransform_map (ψ ∘ₗ LinearMap.applyₗ w) h.2.2) (isTransform_map (LinearMap.applyₗ (ψ w)) i'.1.2.2) fun y m => e1 y m w
    have := (fa p g n X O hp ζ W pz W' ρ ρ' r r').1 (z'.inv ∘ₗ ψ ∘ₗ z.1 - ψ) fun V => ⟨_, le_rfl, fun c a => by
      obtain ⟨c', b⟩ := (k4 p g n X _ hp ζ W pz c a.1).2.1
      obtain ⟨w, f⟩ := i.2 _ inf_le_left c c' a b
      obtain ⟨w', f'⟩ := i'.2 _ inf_le_left _ _ ⟨isAdmissibleFunction_map ψ a.1, fun x m y m' => by rw [a.2 x m y m', map_add, e1 x m.1]⟩ (isTransform_map ψ b)
      refine ⟨w' - z'.inv (ψ (z.1 w)), fun y m => ?_⟩
      have k := congrArg (fun x => z'.inv (ψ (z.1 x))) (f y m)
      have k2 := e2 (z.1 w) y m.1
      rw [unit_end_inv_apply_val] at k2
      simp only [map_sub, unit_end_val_apply_inv, k2, unit_end_inv_apply_val] at k
      rw [map_sub, sub_sub_sub_comm, ← k, ← f' y m]
      exact (sub_sub_sub_cancel_left _ _ _).symm⟩
    exact LinearMap.ext fun w => (unit_end_val_apply_inv z' _).symm.trans (congrArg z'.1 (LinearMap.congr_fun (sub_eq_zero.1 this) w))
  · let E := LinearEquiv.ofBijective ψ j
    have x : isMapOfPairs O ρ ρ' z z' ψ := ⟨LinearMap.congr_fun q, fun y m => LinearMap.congr_fun (e y m)⟩
    refine ⟨⟨r', (E.isSemisimple_iff _ _ q).1 h.2.1, fun l y m => ?_⟩, fun V u c c' a b => (transform_sub_eq_coboundary_of_mem_range pz i x j.1 u a b fun y _ => j.2 _).elim fun k f => ⟨_, f⟩⟩
    refine (congrArg l (LinearMap.ext (j.2.forall.2 fun w => ?_))).trans ((isTransform_map E.conj.toLinearMap h.2.2 l y m).trans
      (functionalOperator_congr_on pz (fun y m => congrArg l (LinearMap.ext (j.2.forall.2 fun w => ?_))) y m))
    · show z'.1 (ρ' y (z'.inv (ψ w))) = ψ (z.1 (ρ y (z.inv (E.symm (E w)))))
      rw [E.symm_apply_apply, x.1, x.2 y m, x.inv]
    · show ψ (ρ y (E.symm (E w))) = _
      rw [E.symm_apply_apply, x.2 y m]
end ProPGrothendieck.IR.J2
