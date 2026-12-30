import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Traces.RationalParts

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module Polynomial
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) {O : OpenSubgroup X.F} {W W' W'' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W']
  [AddCommGroup W''] [Module ℂ_[p] W''] {S : Submodule ℚ_[p] (X.F → ℚ_[p])} {c : X.F → W}
variable (O W) in
def cfN : Submodule ℂ_[p] (X.F → W) where
  carrier := {c | ∀ y ∈ O, c y = 0}
  zero_mem' _ _ := rfl
  add_mem' u v y m := by simp [u y m, v y m]
  smul_mem' r a u y m := by simp [u y m]
variable [Module.Finite ℂ_[p] W] [Module.Finite ℂ_[p] W'] [Module.Finite ℂ_[p] W'']
variable (W) in
def cfZ : (X.E → W) →ₗ[ℂ_[p]] W := (evalEquiv ℂ_[p] W).symm.toLinearMap ∘ₗ LinearMap.mk₂ ℂ_[p] (fun h (l : Dual ℂ_[p] W) => ζ (l.compLeft _ h)) (fun _ _ _ => by simp only [map_add]) (fun _ _ _ => by simp only [map_smul])
  (fun _ _ _ => map_add ζ ..) fun _ _ _ => map_smul ζ ..
variable (W) in
def cfT : End ℂ_[p] (X.F → W) := .pi fun y => cfZ ζ W ∘ₗ LinearMap.funLeft _ _ (KernelConj X.M · y)
theorem dual_apply_vectorFunctional (l : Dual ℂ_[p] W) (h : X.E → W) : l (cfZ ζ W h) = ζ (l ∘ h) := apply_evalEquiv_symm_apply ..
attribute [irreducible] cfZ
theorem vectorTransform_apply (c : X.F → W) (y) : cfT ζ W c y = cfZ ζ W fun e => c (KernelConj X.M e y) := rfl
theorem isTransform_vectorTransform (c : X.F → W) : Tr ζ O c (cfT ζ W c) := fun l _ _ => dual_apply_vectorFunctional ζ l _
theorem cfT_linearMap_comp (φ : W →ₗ[ℂ_[p]] W') (c : X.F → W) : cfT ζ W' (φ ∘ c) = φ ∘ cfT ζ W c := funext fun _ => eq_of_forall_dual_eq fun l => (dual_apply_vectorFunctional ζ l _).trans (dual_apply_vectorFunctional ζ (l ∘ₗ φ) _).symm
variable {ζ}
omit [Module.Finite ℂ_[p] W] in
theorem Am_linearMap_comp (h : IsAdmissibleFunction O c) (φ : W →ₗ[ℂ_[p]] W') : IsAdmissibleFunction O (φ ∘ c) := ⟨inferInstance, h.2.imp fun _ s => ⟨s.1, In_linearMap_comp s.2 φ⟩⟩
section
variable (z : IsSemisimplePoint ζ)
include z
theorem cfZ_congr_eventuallyEq {h h' : X.E → W} (e : h =ᶠ[𝓝 1] h') : cfZ ζ W h = cfZ ζ W h' := eq_of_forall_dual_eq fun l => by rw [dual_apply_vectorFunctional, dual_apply_vectorFunctional]; exact point_apply_eq_of_eventuallyEq z (e.fun_comp l)
theorem vectorFunctional_const (w : W) : cfZ ζ W (fun _ => w) = w := eq_of_forall_dual_eq fun l => by rw [dual_apply_vectorFunctional, show l ∘ (fun _ => w) = l w • (1 : X.E → ℂ_[p]) from funext fun _ => by simp, map_smul, z.1, smul_eq_mul, mul_one]
theorem cfN_le_comap_cfT : cfN O W ≤ (cfN O W).comap (cfT ζ W) := fun _ h y m => (cfZ_congr_eventuallyEq z ((eventually_action_mem_iff O).mono fun _ u => h _ ((u y).2 m))).trans (vectorFunctional_const z 0)
theorem vectorTransform_congr {d : X.F → W} (h : ∀ y ∈ O, c y = d y) {y} (m : y ∈ O) : cfT ζ W c y = cfT ζ W d y := cfZ_congr_eventuallyEq z ((eventually_action_mem_iff O).mono fun _ u => h _ ((u y).2 m))
theorem cfT_coboundary (ρ : X.F → End ℂ_[p] W) (w : W) : cfT ζ W (fun y => ρ y w - w) = fun y => cfT ζ _ ρ y w - w := by
  rw [show (fun y => ρ y w - w) = LinearMap.applyₗ w ∘ ρ - fun _ => w from rfl, map_sub, cfT_linearMap_comp]
  exact funext fun y => congrArg (_ - ·) (vectorFunctional_const z w)
end
variable (k3 : K3) (k4 : K4) (o : p ≠ 2) (z : IsSemisimplePoint ζ)
section
include k3 o
theorem isAdmissibleFunction_of_isLocallyConstant (h : IsLocallyConstant fun y : O => c y) : IsAdmissibleFunction O c := (k3 p g n X O o W W W c c).1 c (.inl h)
omit [Module.Finite ℂ_[p] W] [Module.Finite ℂ_[p] W'] in
theorem isAdmissibleFunction_bilinear {d : X.F → W'} (h : IsAdmissibleFunction O c) (h' : IsAdmissibleFunction O d) (b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'') : IsAdmissibleFunction O fun y => b (c y) (d y) := (((k3 p g n X O o W W' W'' c d).2 h).2.2.2.2 h').2 b
variable (O W) in
def cfA : Submodule ℂ_[p] (X.F → W) where
  carrier := {c | IsAdmissibleFunction O c}
  zero_mem' := isAdmissibleFunction_of_isLocallyConstant k3 o (.const 0)
  add_mem' {a b} u v := Am_linearMap_comp (((k3 p g n X O o W W W a b).2 u).2.2.2.2 v).1 (.coprod .id .id)
  smul_mem' r _ u := Am_linearMap_comp u (LinearMap.lsmul ℂ_[p] W r)
end
include k4 o z
theorem cfI_le_comap_cfT (s : IsStableFunctionSpace₂ O S) : cfI O W S ≤ (cfI O W S).comap (cfT ζ W) := fun c h => (k4 p g n X O o ζ W z c ⟨inferInstance, S, s, h⟩).2.2.1 _ S (isTransform_vectorTransform ζ c) s h
theorem Am_cfT (h : IsAdmissibleFunction O c) : IsAdmissibleFunction O (cfT ζ W c) := ⟨h.1, h.2.imp fun _ s => ⟨s.1, cfI_le_comap_cfT k4 o z s.1 s.2⟩⟩
theorem vectorFunctional_bilinear_eq_vectorTransform {d : X.F → W'} (h : IsAdmissibleFunction O c) (h' : IsAdmissibleFunction O d) (b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'') {x y} (u : x ∈ O) (v : y ∈ O) :
    cfZ ζ W'' (fun e => b (c (KernelConj X.M e x)) (d (KernelConj X.M e y))) = b (cfT ζ W c x) (cfT ζ W' d y) :=
  eq_of_forall_dual_eq fun l => (dual_apply_vectorFunctional ..).trans ((k4 p g n X O o ζ W z c h).2.2.2.2 W' W'' b d _ _ l h' (isTransform_vectorTransform ζ c) (isTransform_vectorTransform ζ d) x u y v)
theorem exists_separable_aeval_cfT_mem_cfN (h : IsAdmissibleFunction O c) : ∃ P : ℂ_[p][X], P.Separable ∧ P.coeff 0 ≠ 0 ∧ aeval (cfT ζ W) P c ∈ cfN O W := by
  obtain ⟨P, a, b, e⟩ := (k4 p g n X O o ζ W z c h).2.2.2.1
  refine ⟨P, a, coeff_zero_eq_eval_zero P ▸ b, fun y m => eq_of_forall_dual_eq (p := p) fun l => ?_⟩
  rw [map_zero, ← e l y m]
  have k := fun j => congrFun (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := l.compLeft X.F) (g := cfT ζ W) (g₂ := FunctionalOperator ζ) (LinearMap.ext fun c => funext fun y => (dual_apply_vectorFunctional ζ l _).symm) j) c) y
  simp only [aeval_endomorphism, Polynomial.sum, Finset.sum_apply, map_sum, Pi.smul_apply, map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (k j).symm
theorem mem_of_vectorTransform_mem (h : IsAdmissibleFunction O c) (e : cfT ζ W c ∈ cfN O W) : c ∈ cfN O W := by
  obtain ⟨P, -, a, b⟩ := exists_separable_aeval_cfT_mem_cfN k4 o z h
  rw [← divX_mul_X_add P, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, End.mul_apply, add_mem_cancel_left (aeval_apply_smul_mem_of_le_comap e _ _ (cfN_le_comap_cfT z))] at b
  exact (Submodule.smul_mem_iff _ a).1 b
theorem exists_In_cfT_eq (s : IsStableFunctionSpace₂ O S) (h : HasCoordinatesInSpan O S c) : ∃ d, HasCoordinatesInSpan O S d ∧ ∀ y ∈ O, cfT ζ W d y = c y := by
  obtain ⟨P, -, a, b⟩ := exists_separable_aeval_cfT_mem_cfN k4 o z ⟨inferInstance, S, s, h⟩
  refine ⟨_, (cfI O W S).smul_mem (-(P.coeff 0)⁻¹) (aeval_apply_smul_mem_of_le_comap h P.divX _ (cfI_le_comap_cfT k4 o z s)), fun y m => ?_⟩
  rw [← X_mul_divX_add P, map_add, map_mul, aeval_X, aeval_C] at b
  rw [map_smul, Pi.smul_apply, show cfT ζ W (aeval (cfT ζ W) P.divX c) y = -(P.coeff 0 • c y) from eq_neg_of_add_eq_zero_left (b y m), neg_smul_neg, inv_smul_smul₀ a]
theorem Rh_cfT {A : Type} [Ring A] [Algebra ℂ_[p] A] [Module.Finite ℂ_[p] A] {ρ : X.F → A} (r : IsAdmissibleRepresentation₂ O ρ) : IsAdmissibleRepresentation₂ O (cfT ζ A ρ) := ⟨Am_cfT k4 o z r.1, by simpa only [vectorTransform_apply, map_one, r.2.1] using vectorFunctional_const z (1 : A),
  fun x u y v => (cfZ_congr_eventuallyEq z ((eventually_action_mem_iff O).mono fun e k => by simpa using r.2.2 _ ((k x).2 u) _ ((k y).2 v))).trans (vectorFunctional_bilinear_eq_vectorTransform k4 o z r.1 r.1 (LinearMap.mul _ A) u v)⟩
variable {ρ : X.F → End ℂ_[p] W} (r : IsAdmissibleFunction O ρ)
include r
theorem Cy_cfT (h : IsAdmissibleCocycle O ρ c) : IsAdmissibleCocycle O (cfT ζ _ ρ) (cfT ζ W c) := ⟨Am_cfT k4 o z h.1, fun x u y v => by
  rw [← show _ = cfT ζ _ ρ x (cfT ζ W c y) from vectorFunctional_bilinear_eq_vectorTransform k4 o z r h.1 .id u v, vectorTransform_apply, vectorTransform_apply, ← map_add]
  exact cfZ_congr_eventuallyEq z ((eventually_action_mem_iff O).mono fun e k => by simpa using h.2 _ ((k x).2 u) _ ((k y).2 v))⟩
include k3
theorem boundary_vectorTransform_iff (h : IsAdmissibleFunction O c) : Bd O (cfT ζ _ ρ) (cfT ζ W c) ↔ Bd O ρ c := exists_congr fun w => ⟨fun e y m => sub_eq_zero.1 (mem_of_vectorTransform_mem k4 o z (c := c - fun y => ρ y w - w)
  ((cfA O W k3 o).sub_mem h ((cfA O W k3 o).sub_mem (Am_linearMap_comp r (LinearMap.applyₗ w)) (isAdmissibleFunction_of_isLocallyConstant k3 o (c := fun _ => w) (.const w)))) (fun y m => by rw [map_sub, cfT_coboundary z]; exact sub_eq_zero.2 (e y m)) y m),
  fun e y m => (vectorTransform_congr z e m).trans (congrFun (cfT_coboundary z ρ w) y)⟩
theorem exists_Cy_cfT_eq (h : IsAdmissibleCocycle O (cfT ζ _ ρ) c) : ∃ d, IsAdmissibleCocycle O ρ d ∧ ∀ y ∈ O, cfT ζ W d y = c y := by
  obtain ⟨-, S, s, i⟩ := h.1
  obtain ⟨d, i, e⟩ := exists_In_cfT_eq k4 o z s i
  obtain ⟨m, t, q, t1, t2⟩ := exists_interpolation_In (W := W) s
  have a : IsAdmissibleFunction O d := ⟨inferInstance, S, s, i⟩
  have a1 : ∀ j, IsAdmissibleFunction O (t · j) := fun j => ⟨inferInstance, S, s, (t1 j).1⟩
  have a2 : ∀ j, IsAdmissibleFunction O (d <| · * q j) := fun j => ⟨inferInstance, S, s, (In_translate_right_left s i (t1 j).2).1⟩
  have b : ∀ x ∈ O, ∀ y ∈ O, d (x * y) = ∑ j, t y j • d (x * q j) := fun x u => t2 _ (In_translate_right_left s i u).2
  have f : ∀ y ∈ O, ∑ j, cfT ζ _ (t · j) y • (d <| · * q j) - (d + LinearMap.applyₗ (c y) ∘ ρ) ∈ cfN O W := fun y v => mem_of_vectorTransform_mem k4 o z
    ((cfA O W k3 o).sub_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (a2 j)) (add_mem a (Am_linearMap_comp r _))) fun x u => by
      simp only [map_sub, map_add, map_sum, map_smul, cfT_linearMap_comp, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, e x u, Function.comp_apply, LinearMap.applyₗ_apply_apply]
      rw [← h.2 x u y v, ← e _ (O.toSubgroup.mul_mem u v), sub_eq_zero]
      exact (Finset.sum_congr rfl fun j _ => (vectorFunctional_bilinear_eq_vectorTransform k4 o z (a1 j) (a2 j) (.lsmul _ W) v u).symm).trans <| (map_sum ..).symm.trans <| cfZ_congr_eventuallyEq z ((eventually_action_mem_iff O).mono fun e k => by simpa using (b _ ((k x).2 u) _ ((k y).2 v)).symm)
  refine ⟨d, ⟨a, fun x u y v => ?_⟩, e⟩
  have := mem_of_vectorTransform_mem k4 o z (c := ∑ j, LinearMap.toSpanSingleton _ W (d (x * q j)) ∘ (t · j) - ((fun _ => d x) + ρ x ∘ d))
    ((cfA O W k3 o).sub_mem (sum_mem fun j _ => Am_linearMap_comp (a1 j) _) (add_mem (isAdmissibleFunction_of_isLocallyConstant k3 o (c := fun _ => d x) (.const _)) (Am_linearMap_comp a _))) (fun y v => by
      simp only [map_sub, map_add, map_sum, cfT_linearMap_comp, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, e y v, Function.comp_apply]
      simpa [vectorTransform_apply ζ (fun _ => d x), vectorFunctional_const z] using f y v x u) y v
  rw [b x u y v]
  simpa [sub_eq_zero] using this
omit r
variable {B : Type} [CommRing B] [Algebra ℂ_[p] B] {m : ℕ}
omit k3 k4 o z in
variable (p B m) in
def cfM : Matrix (Fin m) (Fin m) B →ₗ[ℂ_[p]] End ℂ_[p] (Fin m → B) where
  toFun A := (toLin' A).restrictScalars _
  map_add' _ _ := by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp [smul_mulVec]
theorem traceOnCohomology_eq_of_vectorTransform [Module.Finite ℂ_[p] B] {ρ : X.F → Matrix (Fin m) (Fin m) B} (r : IsAdmissibleFunction O ρ) {u : X.E} (i : ∀ y, KernelConj X.M u y ∈ O ↔ y ∈ O) (j : ∀ y ∈ O, cfT ζ _ ρ (KernelConj X.M u y) = cfT ζ _ ρ y)
    (kc : ∀ c, IsAdmissibleCocycle O (mv ρ) c → Bd O (mv (cfT ζ _ ρ)) (cfT ζ _ (c ∘ KernelConj X.M u) - cfT ζ _ c ∘ KernelConj X.M u)) {t t'} (h : IsTraceOnCohomology O ρ (KernelConj X.M u) t) (h' : IsTraceOnCohomology O (cfT ζ _ ρ) (KernelConj X.M u) t') : t = t' := by
  obtain ⟨a, c, J, c1, rfl, c2⟩ := h
  obtain ⟨a', c', J', d1, rfl, d2⟩ := h'
  have e : cfT ζ _ (mv ρ) = mv (cfT ζ _ ρ) := cfT_linearMap_comp ζ (cfM p B m) ρ
  replace r : IsAdmissibleFunction O (mv ρ) := Am_linearMap_comp r (cfM p B m)
  have bd := fun c => boundary_vectorTransform_iff (c := c) k3 k4 o z r
  have cy := fun c => Cy_cfT (c := c) k4 o z r
  have cz := fun c => exists_Cy_cfT_eq (c := c) k3 k4 o z r
  rw [e] at bd cy cz
  generalize cfT ζ _ ρ = σ at *
  let N : Submodule B (X.F → Fin m → B) :=
    { carrier := {c | Bd O (mv σ) c}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨w, a⟩ ⟨w', b⟩ => ⟨w + w', fun y k => by rw [Pi.add_apply, a y k, b y k, map_add, add_sub_add_comm]⟩
      smul_mem' := fun s _ ⟨w, a⟩ => ⟨s • w, fun y k => by rw [Pi.smul_apply, a y k, smul_sub]; exact congrArg (· - _) ((toLin' (σ y)).map_smul ..).symm⟩ }
  have s1 : ∀ w : _ → B, cfT ζ _ (∑ k, w k • c k) = ∑ k, w k • cfT ζ _ (c k) := fun w => (map_sum ..).trans (Finset.sum_congr rfl fun k _ => cfT_linearMap_comp ζ ((LinearMap.lsmul B _ (w k)).restrictScalars _) _)
  have s2 : ∀ w : _ → B, ∑ k, w k • c k ∈ cfA O (Fin m → B) k3 o := fun w => sum_mem fun k _ => Am_linearMap_comp (c1 k).1.1 ((LinearMap.lsmul B _ (w k)).restrictScalars _)
  have c0 : ∀ ρ : X.F → End ℂ_[p] (Fin m → B), IsAdmissibleCocycle O ρ 0 := fun _ => ⟨(cfA O (Fin m → B) k3 o).zero_mem, by simp⟩
  refine trace_eq_of_bases_mod_submodule N (LinearMap.funLeft B _ (KernelConj X.M u)) (fun f ⟨w, k⟩ => ⟨w, fun y l => (k _ ((i y).2 l)).trans (by rw [mv, j y l])⟩) (c := fun k => cfT ζ _ (c k)) (fun k => ?_) (fun k => (d1 k).2) (fun k => ?_)
    (fun k => (d2 _ (cy _ (c1 k).1)).exists) (fun w k => (c2 0 (c0 _)).unique ?_ ⟨0, by simp⟩) fun w k => (d2 0 (c0 _)).unique (N.sub_mem (zero_mem _) k) ⟨0, by simp⟩
  · have := (bd _ ((cfA O (Fin m → B) k3 o).sub_mem (((k3 p g n X O o _ ℂ_[p] ℂ_[p] _ 0).2 (c1 k).1.1).2.2.1 u i) (s2 _))).2 (c1 k).2
    rw [map_sub, s1] at this
    exact sub_sub_sub_cancel_left _ _ (cfT ζ _ (c k ∘ KernelConj X.M u)) ▸ N.sub_mem this (kc _ (c1 k).1)
  · obtain ⟨d, u, v⟩ := cz _ (d1 k).1
    obtain ⟨w, l⟩ := (c2 d u).exists
    obtain ⟨x, l⟩ := (bd _ ((cfA O (Fin m → B) k3 o).sub_mem u.1 (s2 _))).2 l
    exact ⟨w, x, fun y f => by rw [← l y f, map_sub, s1, Pi.sub_apply, Pi.sub_apply, v y f]⟩
  · refine (bd _ ((cfA O (Fin m → B) k3 o).sub_mem (zero_mem _) (s2 _))).1 ?_
    rw [map_sub, s1, map_zero]
    exact N.sub_mem (zero_mem _) k
end ProPGrothendieck.IR.J2
