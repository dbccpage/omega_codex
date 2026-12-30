import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.TracelessNormalisers

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf mkL mk_cl)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
abbrev powerSeriesFunctionSubmodule (Y : Fr p) : Submodule ℂ_[p]⟦X⟧ (Y.Q → ℂ_[p]⟦X⟧) := evR Y Unit (evS Y)
def nsZ (ch : Y.Q →* ℂ_[p]⟦X⟧) (c : Y.Q → ℂ_[p]⟦X⟧) : Prop := (∀ I, Continuous fun y => c y I) ∧ ∀ x y, c (x * y) = c x + ch x * c y
theorem mem_powerSeriesFunctionSubmodule_iff {c : Y.Q → ℂ_[p]⟦X⟧} : c ∈ powerSeriesFunctionSubmodule Y ↔ ∀ k, HasGeometricDecay fun q => coeff k (c q) := ⟨fun h _ => h _, fun h I => Finsupp.unique_single I ▸ h _⟩
theorem continuous_of_Ac {f : Y.F} (h : HasGeometricDecay f) : Continuous f := let ⟨_, _, _, a⟩ := h; a.1
theorem coeff_cf_apply (T : Y.F → Y.F) (c : Y.Q → ℂ_[p]⟦X⟧) (q k) : coeff k (cf T c q : ℂ_[p]⟦X⟧) = T (fun y => coeff k (c y)) q := rfl
theorem hasGeometricDecay_of_isBoundedBiderivation {T : Y.F → Y.F} (g : IsBoundedBiderivation T) {f} : HasGeometricDecay f → HasGeometricDecay (T f) := fun ⟨_, δ, a, b⟩ => let ⟨ε, c, _, d⟩ := g.1 δ a; ⟨_, ε, c, d _ _ b⟩
theorem mem_closed_submonoid_of_generators_mem (M : OnePunctureFrame Y) (D : Submonoid Y.Q) (c : IsClosed (D : Set Y.Q)) (a : ∀ i, M.z i ∈ D) (y) : y ∈ D :=
  mem_closed_submonoid_of_generators₂ Y.pro Y.fr D c (fun i => by simpa using a (M.e.symm i)) y
theorem series_cocycle_eq_zero_of_generators (M : OnePunctureFrame Y) {ch} {c : Y.Q → ℂ_[p]⟦X⟧} (z : nsZ ch c) (e : ∀ i, c (M.z i) = 0) (y) : c y = 0 :=
  mem_closed_submonoid_of_generators_mem M ⟨⟨{v | c v = 0}, fun {x y} u v => (z.2 x y).trans (by rw [u, v]; simp)⟩, by simpa using z.2 1 1⟩ (mk_cl z.1 fun _ => continuous_const) e y
theorem continuous_coeff_C_comp {f : Y.F} (h : Continuous f) (I) : Continuous fun y => (C (f y) : ℂ_[p]⟦X⟧) I := by
  show Continuous fun y => MvPowerSeries.coeff I (MvPowerSeries.C (f y))
  simp only [MvPowerSeries.coeff_C]
  split_ifs
  exacts [h, continuous_const]
variable (an : LogarithmConvergenceBounds₂) {ch : Y.Q →* ℂ_[p]⟦X⟧} (lc : IsLocallyConstant fun y => constantCoeff (ch y))
include an
theorem hasGeometricDecay_const (s : ℂ_[p]) : HasGeometricDecay fun _ : Y.Q => s := mem_evS_of_unipotent an (O := ⊤) (c := 1) isOpen_univ ⟨continuous_const, fun l e _ => by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
  exact funext fun _ => sub_self _⟩
include lc
theorem cocycle_mem_powerSeriesFunctionSubmodule {c} (z : nsZ ch c) : c ∈ powerSeriesFunctionSubmodule Y := mem_powerSeriesFunctionSubmodule_iff.2 fun k => mem_evS_of_unipotent an (O := (constantCoeff.toMonoidHom.comp ch).ker) (c := k + 2) (lc.isOpen_fiber 1) ⟨z.1 _, fun l e m => by
  have h : ∀ l : List Y.Q, (∀ x ∈ l, constantCoeff (ch x) = 1) → ∃ A B, ∀ y, IteratedDifference₂ l (fun q => coeff k (c q)) y = coeff k (A + X ^ l.length * B * c y) := fun l m => by
    induction l with
    | nil => exact ⟨0, 1, by simp [IteratedDifference₂]⟩
    | cons a l i =>
      obtain ⟨A, B, i⟩ := i fun x u => m x (by simp [u])
      obtain ⟨D, d⟩ : X ∣ ch a - 1 := X_dvd_iff.2 (by simp [m a])
      refine ⟨X ^ l.length * B * c a, B * D, fun y => ?_⟩
      simp only [IteratedDifference₂]
      rw [i, i, ← map_sub, z.2, eq_add_of_sub_eq d, List.length_cons]
      congr 1; ring
  obtain _ | ⟨a, l⟩ := l
  · simp at e
  obtain ⟨A, B, i⟩ := h l fun x u => m x (by simp [u])
  funext y
  simp only [IteratedDifference₂]
  rw [i, i, ← map_sub, add_sub_add_left_eq_sub, mul_assoc, mul_assoc, ← mul_sub, coeff_X_pow_mul', if_neg (by simp at e; omega)]
  rfl⟩
variable (cn : ∀ I, Continuous fun y => ch y I)
omit an lc in
include cn in
theorem character_sub_one_cocycle : nsZ ch fun y => ch y - 1 := ⟨fun I => (cn I).sub continuous_const, fun x y => by simp only [map_mul]; ring⟩
include cn
theorem character_mem_powerSeriesFunctionSubmodule : ⇑ch ∈ powerSeriesFunctionSubmodule Y := by
  have := add_mem (cocycle_mem_powerSeriesFunctionSubmodule an lc (character_sub_one_cocycle cn)) (mem_powerSeriesFunctionSubmodule_iff.2 fun k => hasGeometricDecay_const an (coeff k 1) : (fun _ => 1) ∈ powerSeriesFunctionSubmodule Y)
  convert this using 1
  funext y; simp
theorem coeffwise_operator_preserves_cocycle {T : Y.F → Y.F} (g : IsBoundedBiderivation T) (t : cf T ch = 0) {c} (z : nsZ ch c) : nsZ ch (cf T c) := ⟨fun I => continuous_of_Ac (hasGeometricDecay_of_isBoundedBiderivation g (cocycle_mem_powerSeriesFunctionSubmodule an lc z I)), fun x y => ext fun k => by
  have a := mem_powerSeriesFunctionSubmodule_iff.1 (cocycle_mem_powerSeriesFunctionSubmodule an lc z)
  have := g.2.2.2.2 _ (Finset.HasAntidiagonal.antidiagonal k).insertNone (·.elim (fun q => coeff k (c q)) fun j q => coeff j.1 (ch q)) (·.elim (fun _ => 1) fun j q => coeff j.2 (c q)) _ (a k)
    (by rintro (_ | j) -; exacts [⟨a k, hasGeometricDecay_const an 1⟩, ⟨mem_powerSeriesFunctionSubmodule_iff.1 (character_mem_powerSeriesFunctionSubmodule an lc cn) _, a _⟩]) (fun x y => by simp [z.2, coeff_mul]) x y
  have t1 := (g.2.2.1 _ (hasGeometricDecay_const an 1)).2.2.1 (.const 1)
  have t2 : ∀ j, T (fun q => coeff j (ch q)) x = 0 := fun j => (coeff_cf_apply T ch x j).symm.trans (by rw [t]; simp)
  simpa [t1, t2, coeff_mul, coeff_cf_apply] using this⟩
abbrev nsV (M : OnePunctureFrame Y) (o : Fin M.C.g) := {i : Fin M.C.g ⊕ Fin M.C.g // i.elim id id ≠ o}
def nsι {M : OnePunctureFrame Y} {o : Fin M.C.g} (v : nsV M o) : M.J o := ⟨v.1, fun e => v.2 (e ▸ rfl)⟩
omit an lc cn in
theorem matrixBrackets_index_injective (M : OnePunctureFrame Y) (o : Fin M.C.g) : Function.Injective (nsι (M := M) (o := o)) ∧ ∀ j : M.J o, j ≠ ⟨.inr o, by simp⟩ ↔ ∃ v, nsι v = j :=
  ⟨fun _ _ e => Subtype.ext (congrArg (fun j : M.J o => j.1) e), fun j => ⟨fun u => ⟨⟨j.1, by obtain ⟨j | j, h⟩ := j; exacts [fun e => h (congrArg Sum.inl e), fun e => u (Subtype.ext (congrArg Sum.inr e))]⟩, rfl⟩, fun ⟨v, e⟩ u => v.2 (by
    rw [show v.1 = .inr o from congrArg Subtype.val (e.trans u)]; rfl)⟩⟩
variable {M : OnePunctureFrame Y} {o : Fin M.C.g} (h : ∀ i ≠ .inl o, ch (M.z i) = 1) (t0 : ch (M.z (.inl o)) ≠ 1)
include h t0
omit an lc cn in
theorem cocycle_inr_eq_zero_of_loop_eq_zero {c} (z : nsZ ch c) (e : c M.x = 0) : c (M.z (.inr o)) = 0 := by
  have c1 : c 1 = 0 := by simpa using z.2 1 1
  have s : ∀ l : List Y.Q, (∀ x ∈ l, ch x = 1) → c l.prod = (l.map c).sum := fun l => by
    induction l with
    | nil => simpa using c1
    | cons a l i => exact fun u => by rw [List.prod_cons, z.2, u a (by simp), i fun x m => u x (by simp [m]), one_mul]; rfl
  have k : ∀ x y, ch (x * y * x⁻¹ * y⁻¹) = 1 := fun x y => by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ch x), ← map_mul ch x, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have f : ∀ x y, ch y = 1 → c (x * y * x⁻¹ * y⁻¹) = (ch x - 1) * c y := fun x y u => by
    have := z.2 (x * y * x⁻¹ * y⁻¹) (y * x)
    rw [k, show _ * (_ * _) = x * y by group, z.2, z.2 y, u] at this
    linear_combination -this
  have r := s (List.ofFn fun i => M.z (.inl i) * M.z (.inr i) * (M.z (.inl i))⁻¹ * (M.z (.inr i))⁻¹) fun x m => let ⟨_, e⟩ := List.mem_ofFn.1 m; e ▸ k _ _
  rw [List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_eq_single o (fun i _ n => (f _ _ (h _ (by simp))).trans (by rw [h _ (by simpa using n)]; simp)) (by simp), f _ _ (h _ (by simp))] at r
  exact (mul_eq_zero.1 (r.symm.trans ((congrArg c M.lop.1.symm).trans e))).resolve_left (sub_ne_zero.2 t0)
variable {c : M.J o → Y.Q → ℂ_[p]⟦X⟧} (z : ∀ k, nsZ ch (c k) ∧ ∀ i, c k (M.z i) = if i = k.1 then 1 else 0)
include z
theorem cf_ev_eq_sum_generator_values (w : WordCombination Y) (g : IsBoundedBiderivation (ev w)) (t : cf (ev w) ch = 0) {d} (m : nsZ ch d) (e : d M.x = 0) (q) :
    (cf (ev w) d q : ℂ_[p]⟦X⟧) = ∑ v : nsV M o, (cf (ev w) (c (nsι v)) q : ℂ_[p]⟦X⟧) * d (M.z v.1) := by
  obtain ⟨L, l⟩ := (ev_ev an w).lin
  replace l : ∀ f ∈ powerSeriesFunctionSubmodule Y, cf (ev w) f = mkL L f := fun f m => funext fun q => funext fun I => congrFun (l _ (m I)) q
  have o1 : (fun _ => 1) ∈ powerSeriesFunctionSubmodule Y := mem_powerSeriesFunctionSubmodule_iff.2 fun k => hasGeometricDecay_const an (coeff k 1)
  have l1 : cf (ev w) (fun _ => (1 : ℂ_[p]⟦X⟧)) = 0 := funext fun q => funext fun I => congrFun ((g.2.2.1 _ (o1 I)).2.2.1 (.const _)) q
  have a := cocycle_mem_powerSeriesFunctionSubmodule an lc m
  have b := fun k => cocycle_mem_powerSeriesFunctionSubmodule an lc (z k).1
  have u := character_mem_powerSeriesFunctionSubmodule an lc cn
  have k : (ch (M.z (.inl o)) - 1) • (d - ∑ k : M.J o, d (M.z k.1) • c k) - d (M.z (.inl o)) • (⇑ch - fun _ => 1) = 0 := funext (series_cocycle_eq_zero_of_generators M (ch := ch)
    ⟨fun I => continuous_of_Ac (sub_mem ((powerSeriesFunctionSubmodule Y).smul_mem _ (sub_mem a (sum_mem fun k _ => (powerSeriesFunctionSubmodule Y).smul_mem _ (b k)))) ((powerSeriesFunctionSubmodule Y).smul_mem _ (sub_mem u o1)) I), fun x y => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m.2, fun k => (z k).1.2, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ (ch x), ← Finset.mul_sum]
      ring⟩ fun i => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fun k => (z k).2]
      obtain rfl | n := eq_or_ne i (.inl o)
      · rw [Finset.sum_eq_zero fun k _ => by rw [if_neg k.2.symm, mul_zero]]; ring
      · rw [Finset.sum_eq_single ⟨i, n⟩ (fun v _ y => by rw [if_neg fun e => y (Subtype.ext e.symm), mul_zero]) (by simp), h i n]; simp)
  have r := congrArg (mkL L · q) k
  simp only [map_sub, map_smul, map_sum, map_zero, ← l _ a, ← l _ (b _), ← l _ u, ← l _ o1, l1, t, sub_self, smul_zero, sub_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Finset.sum_apply] at r
  rw [sub_eq_zero.1 ((mul_eq_zero.1 r).resolve_left (sub_ne_zero.2 t0)), sum_eq_sum_comp_of_apply_eq_zero (matrixBrackets_index_injective M o).1 (matrixBrackets_index_injective M o).2 _ (by rw [cocycle_inr_eq_zero_of_loop_eq_zero h t0 m e, zero_mul])]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
omit an lc cn h t0 z in
def wordCocycleMatrix (c : M.J o → Y.Q → ℂ_[p]⟦X⟧) (w : WordCombination Y) : Matrix (nsV M o) (nsV M o) ℂ_[p]⟦X⟧ := of fun l k => cf (ev w) (c (nsι k)) (M.z l.1)
theorem wordCocycleMatrix_bracket (g : ∀ w : WordCombination Y, IsBoundedBiderivation (ev w)) (sk : ∀ (w : WordCombination Y) f, HasGeometricDecay f → ev w f M.x = 0) {w u v : WordCombination Y} (t : cf (ev w) ch = 0) (t' : cf (ev u) ch = 0)
    (e : ∀ f, HasGeometricDecay f → ev v f = ev w (ev u f) - ev u (ev w f)) : wordCocycleMatrix c v = wordCocycleMatrix c w * wordCocycleMatrix c u - wordCocycleMatrix c u * wordCocycleMatrix c w := Matrix.ext fun l k => by
  have a := cocycle_mem_powerSeriesFunctionSubmodule an lc (z (nsι k)).1
  have b := fun w u t t' => cf_ev_eq_sum_generator_values an lc cn h t0 z w (g w) t (coeffwise_operator_preserves_cocycle an lc cn (g u) t' (z (nsι k)).1) (funext fun I => sk _ _ (a I)) (M.z l.1)
  simp only [Matrix.sub_apply, mul_apply, wordCocycleMatrix, of_apply]
  rw [← b w u t t', ← b u w t' t]
  exact funext fun I => congrFun (e _ (a I)) _
end ProPGrothendieck.SurfaceGroupOuterActions.K
