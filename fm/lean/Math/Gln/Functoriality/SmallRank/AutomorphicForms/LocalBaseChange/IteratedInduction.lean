import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
section
open Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open BadulescuRenardClassification Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {p : GL (Fin n) 𝕜}
theorem det_P (h : ∀ a b, β.blk b < β.blk a → p.val a b = 0) :
    p.val.det = ∏ i, (Matrix.of fun a b => p.val (o i a).1 (o i b).1).det := by
  rw [BlockTriangular.det_fintype (b := β.blk) fun a b e => h a b e]
  exact Finset.prod_congr rfl fun i _ => (det_submatrix_equiv_self (o i).toEquiv _).symm
theorem ex_P' (h : ∀ a b, β.blk b < β.blk a → p.val a b = 0) : ∃ l : LeviProductGL 𝕜 m, InP β o l p :=
  ⟨fun i => GeneralLinearGroup.mkOfDetNeZero _
    (Finset.prod_ne_zero_iff.1 (det_P o h ▸ p.det_ne_zero) i (Finset.mem_univ i)), h, fun _ _ _ => rfl⟩
variable {o}
theorem nu_P {l : LeviProductGL 𝕜 m} (h : InP β o l p) (s : ℂ) : nuCpow s p = ∏ i, nuCpow s (l i) := by
  have e : nu p = ∏ i, nu (l i) := by
    rw [nu, det_P o h.1, norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by simp only [h.2]; rfl
  simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos _), e]
  rw [Real.log_prod fun i _ => (nu_pos (l i)).ne', ← Complex.exp_sum, ← Finset.sum_mul]; push_cast; rfl
theorem nuCpow_add (s t : ℂ) (p : GL (Fin n) 𝕜) : nuCpow (s + t) p = nuCpow s p * nuCpow t p :=
  Complex.cpow_add _ _ (by exact_mod_cast (nu_pos p).ne')
theorem ne_o (o : ∀ i, Fin (m i) ≃o β.B i) (i) : Nonempty (Fin (m i)) := let ⟨a, h⟩ := β.surj i; ⟨(o i).symm ⟨a, h⟩⟩
end
theorem span_ex {X Y : Type} {A : Set (X → ℂ)} {S : Submodule ℂ (Y → ℂ)} (R : X → Y → Prop) (c : Y → ℂ)
    (h : ∀ f ∈ A, ∃ F ∈ S, ∀ x y, R x y → f x = c y * F y) :
    ∀ f ∈ Submodule.span ℂ A, ∃ F ∈ S, ∀ x y, R x y → f x = c y * F y := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem _ a => exact h _ a
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨F, a, e⟩ := a
    obtain ⟨G, b, e'⟩ := b
    exact ⟨_, add_mem a b, fun x y r => by simp [e x y r, e' x y r, mul_add]⟩
  | smul t _ _ a =>
    obtain ⟨F, a, e⟩ := a
    exact ⟨_, S.smul_mem t a, fun x y r => by simp [e x y r, mul_left_comm]⟩
theorem ind_ev {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o} : ∀ f ∈ ind β d o, ∃ F ∈ leviTensor d,
    ∀ p l, InP β o l p → f p = dl β l * F l :=
  span_ex _ _ fun f h => let ⟨F, a, e⟩ := h.2.2 1 (one_mem _); ⟨F, a, fun p l q => (congrArg f (mul_one p)).symm.trans (e l p q)⟩
def d2 (x y : Md 𝕜) : Fin 2 → Md 𝕜
  | 0 => x
  | 1 => y
section
variable {r n' : ℕ} {b : Fin n → Fin (r + 2)} {mo su} {b₂ : Fin n → Fin 2} {mo₂ su₂} {b' : Fin n' → Fin (r + 1)}
  {mo' su'} (d : Fin (r + 2) → Md 𝕜) (o : ∀ i, Fin (d i).1 ≃o (⟨r + 2, b, mo, su⟩ : SymplecticTransfer.Blocks n).B i)
  (o' : ∀ j : Fin (r + 1), Fin (d j.succ).1 ≃o (⟨r + 1, b', mo', su'⟩ : SymplecticTransfer.Blocks n').B j)
  (o₂ : ∀ i, Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩ (fun j => d j.succ) o'⟩ i).1 ≃o
    (⟨2, b₂, mo₂, su₂⟩ : SymplecticTransfer.Blocks n).B i)
theorem dl2 (h0 : ∀ a, (o₂ 0 a).1 = (o 0 a).1) (h1 : ∀ j a, (o₂ 1 (o' j a).1).1 = (o j.succ a).1)
    {l : ∀ i, GL (Fin (d i).1) 𝕜} {l₂ : ∀ i, GL (Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩ (fun j => d j.succ) o'⟩ i).1) 𝕜}
    (q0 : l₂ 0 = l 0) (q1 : InP ⟨r + 1, b', mo', su'⟩ o' (fun j => l j.succ) (l₂ 1)) :
    dl ⟨2, b₂, mo₂, su₂⟩ l₂ * (dl ⟨r + 1, b', mo', su'⟩ fun j => l j.succ) = dl ⟨r + 2, b, mo, su⟩ l := by
  let β : SymplecticTransfer.Blocks n := ⟨r + 2, b, mo, su⟩
  let β₂ : SymplecticTransfer.Blocks n := ⟨2, b₂, mo₂, su₂⟩
  let β' : SymplecticTransfer.Blocks n' := ⟨r + 1, b', mo', su'⟩
  have r0 : β.rho (0 : Fin (r + 2)) = β₂.rho (0 : Fin 2) := by
    obtain ⟨a⟩ := ne_o (β := β) o (0 : Fin (r + 2))
    have := rho_o (β := β₂) (o := o₂) (0 : Fin 2) a
    rw [h0, rho_o (β := β) (o := o)] at this
    exact add_right_cancel this
  have r1 (j : Fin (r + 1)) : β.rho j.succ =
      β₂.rho (1 : Fin 2) + β'.rho j := by
    obtain ⟨a⟩ := ne_o (β := β') o' j
    have := rho_o (β := β₂) (o := o₂) (1 : Fin 2) (o' j a).1
    rw [h1, rho_o (β := β) (o := o)] at this
    have t := rho_o (β := β') (o := o') j a
    exact add_right_cancel (this.trans ((congrArg _ t).trans (add_assoc _ _ _).symm))
  simp only [dl]
  rw [Fin.prod_univ_two, Fin.prod_univ_succ (n := r + 1), q0]
  change nuCpow (n := (d 0).1) (β₂.rho (0 : Fin 2)) (l (0 : Fin (r + 2))) * nuCpow (n := n') (β₂.rho (1 : Fin 2)) (l₂ (1 : Fin 2)) *
    ∏ x : Fin (r + 1), nuCpow (β'.rho x) (l x.succ) = nuCpow (β.rho (0 : Fin (r + 2))) _ * ∏ x : Fin (r + 1), nuCpow (β.rho x.succ) _
  rw [nu_P q1, r0, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [r1, nuCpow_add]
theorem sub2 (h0 : ∀ a, (o₂ 0 a).1 = (o 0 a).1) (h1 : ∀ j a, (o₂ 1 (o' j a).1).1 = (o j.succ a).1) :
    ind ⟨2, b₂, mo₂, su₂⟩ _ o₂ ≤ ind ⟨r + 2, b, mo, su⟩ d o := by
  let β : SymplecticTransfer.Blocks n := ⟨r + 2, b, mo, su⟩
  let β₂ : SymplecticTransfer.Blocks n := ⟨2, b₂, mo₂, su₂⟩
  let β' : SymplecticTransfer.Blocks n' := ⟨r + 1, b', mo', su'⟩
  refine Submodule.span_mono fun f hf => ⟨hf.1, hf.2.1, fun k hk => ?_⟩
  obtain ⟨F₂, a₂, e₂⟩ := hf.2.2 k hk
  obtain ⟨F, a, e⟩ := span_ex (S := leviTensor d) (fun (l₂ : ∀ i, GL (Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩
      (fun j => d j.succ) o'⟩ i).1) 𝕜) (l : ∀ i, GL (Fin (d i).1) 𝕜) => l₂ 0 = l 0 ∧
      InP ⟨r + 1, b', mo', su'⟩ o' (fun j => l j.succ) (l₂ 1))
      (fun l => dl ⟨r + 1, b', mo', su'⟩ fun j => l j.succ) (by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨G, g, e⟩ := ind_ev _ (hφ 1)
    refine ⟨_, span_map (mulFn (fun l : ∀ i, GL (Fin (d i).1) 𝕜 => φ 0 (l 0)) ∘ₗ
      LinearMap.funLeft ℂ ℂ fun l (j : Fin (r + 1)) => l j.succ) ?_ G g, fun l₂ l h => ?_⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact ⟨Fin.cons (φ 0) ψ, Fin.cases (hφ 0) hψ, funext fun l => by
        simp only [Fin.prod_univ_succ (n := r + 1), Fin.cons_zero, Fin.cons_succ]; rfl⟩
    · beta_reduce
      rw [Fin.prod_univ_two, e _ _ h.2, h.1, mul_left_comm]; rfl) F₂ a₂
  refine ⟨F, a, fun l p hp => ?_⟩
  have B0 (a) : b (o₂ 0 a).1 = 0 := by rw [h0]; exact (o 0 a).2
  have B1 (j a) : b (o₂ 1 (o' j a).1).1 = j.succ := by rw [h1]; exact (o _ a).2
  obtain ⟨l₂, q⟩ := ex_P' (β := β₂) o₂ (p := p) fun x y h => hp.1 x y (by
    obtain ⟨i, x, rfl⟩ := ex_o (β := β₂) o₂ x
    obtain ⟨j, y, rfl⟩ := ex_o (β := β₂) o₂ y
    rw [blk_o (β := _), blk_o (β := _)] at h
    obtain ⟨rfl, rfl⟩ : j = (0 : Fin 2) ∧ i = (1 : Fin 2) :=
      (by decide : ∀ i j : Fin 2, j < i → j = 0 ∧ i = 1) i j h
    obtain ⟨j, x, rfl⟩ := ex_o (β := β') o' x
    change b _ < b _
    rw [B0, B1]; exact j.succ_pos)
  have q0 : l₂ 0 = l 0 := Units.ext (Matrix.ext fun x y => by rw [← q.2, h0, h0, hp.2])
  have q1 : InP ⟨r + 1, b', mo', su'⟩ o' (fun j => l j.succ) (l₂ 1) := ⟨fun x y h => by
    obtain ⟨i, x, rfl⟩ := ex_o (β := β') o' x
    obtain ⟨j, y, rfl⟩ := ex_o (β := β') o' y
    rw [blk_o (β := _), blk_o (β := _)] at h
    rw [← q.2]
    exact hp.1 _ _ (by change b _ < b _; rw [B1, B1]; exact Fin.succ_lt_succ_iff.2 h),
    fun i x y => by rw [← q.2, h1, h1, hp.2]⟩
  rw [e₂ l₂ p q, e l₂ l ⟨q0, q1⟩, ← mul_assoc]
  exact congrArg (· * _) (dl2 d o o' o₂ h0 h1 q0 q1)
theorem ex_split : ∃ (n' : ℕ) (b₂ : Fin n → Fin 2) (mo₂ : _) (su₂ : _) (b' : Fin n' → Fin (r + 1)) (mo' : _) (su' : _)
    (o' : ∀ j : Fin (r + 1), Fin (d j.succ).1 ≃o (⟨r + 1, b', mo', su'⟩ : SymplecticTransfer.Blocks n').B j)
    (o₂ : ∀ i, Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩ (fun j => d j.succ) o'⟩ i).1 ≃o
      (⟨2, b₂, mo₂, su₂⟩ : SymplecticTransfer.Blocks n).B i),
    (∀ a, (o₂ 0 a).1 = (o 0 a).1) ∧ ∀ j a, (o₂ 1 (o' j a).1).1 = (o j.succ a).1 := by
  let b₂ : Fin n → Fin 2 := fun a => if b a = 0 then 0 else 1
  have mo₂ : Monotone b₂ := fun x y e => by
    have := mo e
    simp only [b₂]; split_ifs with p q <;> simp_all
  have su₂ : Function.Surjective b₂ := fun i => by
    fin_cases i
    · exact (su 0).imp fun a e => if_pos e
    · exact (su 1).imp fun a e => if_neg (by simp [e])
  let q := monoEquivOfFin {a // b₂ a = 1} rfl
  have n1 {a} : b₂ a = 1 ↔ b a ≠ 0 := by simp [b₂]
  let b' := fun a => (b (q a).1).pred (n1.1 (q a).2)
  have mo' : Monotone b' := fun x y e => Fin.pred_le_pred_iff.2 (mo (q.monotone e))
  have su' : Function.Surjective b' := fun i => let ⟨a, e⟩ := su i.succ
    ⟨q.symm ⟨a, n1.2 (by simp [e])⟩, by simp [b', e]⟩
  let t (j : Fin (r + 1)) : {a // b a = j.succ} ≃o {a // b' a = j} :=
    { toFun := fun a => ⟨q.symm ⟨a.1, n1.2 (by simp [a.2])⟩, by simp [b', a.2]⟩
      invFun := fun a => ⟨(q a.1).1, (Fin.succ_pred _ _).symm.trans (congrArg _ a.2)⟩
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_rel_iff' := by simp [← Subtype.coe_le_coe] }
  let o' (j : Fin (r + 1)) := (o j.succ).trans (t j)
  let t0 : {a // b a = 0} ≃o {a // b₂ a = 0} := OrderIso.setCongr _ _ (Set.ext fun a => by simp [b₂])
  exact ⟨_, b₂, mo₂, su₂, b', mo', su', o', fun | 0 => (o 0).trans t0 | 1 => q, fun _ => rfl,
    fun j a => congrArg Subtype.val (q.apply_symm_apply _)⟩
end
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open BadulescuRenardClassification Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section
variable {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o : ∀ i, Fin (d i).1 ≃o β.B i} {f : GL (Fin n) 𝕜 → ℂ}
theorem InducedSpace.rt (h : IsInducedSection₂ d o f) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : rt k f ∈ ind β d o := Submodule.subset_span ⟨smoothG_rightTranslate h.1 k, by
  have := h.2.1
  unfold IsRightTranslationFinite at this
  exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k' hk' => Loc.rightTranslate_mul_eq k' k f ▸ rightTranslate_mem_span_translates f (mul_mem hk' hk), fun k' hk' =>
    let ⟨F, a, e⟩ := h.2.2 _ (mul_mem hk' hk); ⟨F, a, fun l p q => (congrArg f (mul_assoc _ _ _)).trans (e l p q)⟩⟩
theorem InducedSpace.unip (h : IsInducedSection₂ d o f) {u} (hu : InP β o 1 u) (g) : f (u * g) = f g := by
  obtain ⟨p, k, hk, hp, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨l, pl, -⟩ := ex_P o hp
  obtain ⟨F, -, e⟩ := h.2.2 k hk
  rw [← mul_assoc, e l _ (by simpa using hu.mul pl), e l _ pl]
theorem slices (i) (U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ U] (hU : U ≤ ind β d o) :
    ∃ W ≤ (d i).2, FiniteDimensional ℂ W ∧ ∀ u ∈ U, ∀ l : LeviProductGL 𝕜 fun i => (d i).1,
      (fun y => (dl β (Function.update l i y))⁻¹ * u (lev o (Function.update l i y))) ∈ W := by
  classical
  have A : ∀ F ∈ leviTensor d, ∃ W ≤ (d i).2, FiniteDimensional ℂ W ∧ ∀ l, (fun y => F (Function.update l i y)) ∈ W := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨φ, h, rfl⟩ := h
      refine ⟨ℂ ∙ φ i, (Submodule.span_singleton_le_iff_mem _ _).2 (h i), inferInstance, fun l =>
        Submodule.mem_span_singleton.2 ⟨∏ j ∈ Finset.univ.erase i, φ j (l j), funext fun y => ?_⟩⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm (φ i y)]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)])
    | zero => exact ⟨⊥, bot_le, inferInstance, fun _ => rfl⟩
    | add _ _ _ _ a b =>
      obtain ⟨W, a, _, e⟩ := a
      obtain ⟨W', a', _, e'⟩ := b
      exact ⟨W ⊔ W', sup_le a a', inferInstance, fun l => Submodule.add_mem_sup (e l) (e' l)⟩
    | smul c _ _ a =>
      obtain ⟨W, a, _, e⟩ := a
      exact ⟨W, a, inferInstance, fun l => W.smul_mem c (e l)⟩
  choose F hF e using @ind_ev _ _ _ β d o
  choose W w1 w2 w3 using fun u : U => A _ (hF u.1 (hU u.2))
  let b := Module.finBasis ℂ U
  refine ⟨⨆ t, W (b t), iSup_le fun _ => w1 _, inferInstance, fun u hu l => ?_⟩
  convert Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) => Submodule.smul_mem _ (b.repr ⟨u, hu⟩ t)
    (Submodule.mem_iSup_of_mem (p := fun t => W (b t)) t (w3 (b t) l)) using 1
  funext y
  have : ∑ t, b.repr ⟨u, hu⟩ t • (b t).1 = u := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
  rw [← congrFun this]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e _ (hU (b t).2) _ _ (lev_P o _), mul_left_comm, inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
end
def pr2 {x y : Md 𝕜} (g : GL (Fin x.1) 𝕜) (h : GL (Fin y.1) 𝕜) : ∀ i, GL (Fin (d2 x y i).1) 𝕜
  | 0 => g
  | 1 => h
theorem leviPair_mul {x y : Md 𝕜} (g g' : GL (Fin x.1) 𝕜) (h h' : GL (Fin y.1) 𝕜) :
    pr2 (g * g') (h * h') = pr2 g h * pr2 g' h' := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
section
variable {r n' : ℕ} {b : Fin n → Fin (r + 2)} {mo su} {b₂ : Fin n → Fin 2} {mo₂ su₂} {b' : Fin n' → Fin (r + 1)}
  {mo' su'} (d : Fin (r + 2) → Md 𝕜) (o : ∀ i, Fin (d i).1 ≃o (⟨r + 2, b, mo, su⟩ : SymplecticTransfer.Blocks n).B i)
  (o' : ∀ j : Fin (r + 1), Fin (d j.succ).1 ≃o (⟨r + 1, b', mo', su'⟩ : SymplecticTransfer.Blocks n').B j)
  (o₂ : ∀ i, Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩ (fun j => d j.succ) o'⟩ i).1 ≃o
    (⟨2, b₂, mo₂, su₂⟩ : SymplecticTransfer.Blocks n).B i)
  (h0 : ∀ a, (o₂ 0 a).1 = (o 0 a).1) (h1 : ∀ j a, (o₂ 1 (o' j a).1).1 = (o j.succ a).1)
include h0 h1
theorem up2 {l : ∀ i, GL (Fin (d i).1) 𝕜}
    {l₂ : ∀ i, GL (Fin (d2 (d 0) ⟨n', ind ⟨r + 1, b', mo', su'⟩ (fun j => d j.succ) o'⟩ i).1) 𝕜}
    (q0 : l₂ 0 = l 0) (q1 : InP ⟨r + 1, b', mo', su'⟩ o' (fun j => l j.succ) (l₂ 1)) {p}
    (q : InP ⟨2, b₂, mo₂, su₂⟩ o₂ l₂ p) : InP ⟨r + 2, b, mo, su⟩ o l p := by
  have B (j a) : b' (o' j a).1 = j := (o' j a).2
  refine ⟨fun x y h => ?_, Fin.cases (fun x y => by rw [← h0, ← h0, q.2, q0]) fun j x y => by rw [← h1, ← h1, q.2, q1.2]⟩
  obtain ⟨i, x, rfl⟩ := ex_o (β := ⟨r + 2, b, mo, su⟩) o x
  obtain ⟨j, y, rfl⟩ := ex_o (β := ⟨r + 2, b, mo, su⟩) o y
  rw [blk_o (β := _), blk_o (β := _)] at h
  cases i using Fin.cases with
  | zero => exact absurd h (Fin.not_lt_zero _)
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [← h0, ← h1]; exact q.1 _ _ (by rw [blk_o (β := _), blk_o (β := _)]; exact Fin.zero_lt_one)
    | succ j =>
      rw [← h1, ← h1, q.2]
      exact q1.1 _ _ (by change b' _ < b' _; rw [B, B]; exact Fin.succ_lt_succ_iff.1 h)
theorem ind_le_ind_two_blocks : ind ⟨r + 2, b, mo, su⟩ d o ≤ ind ⟨2, b₂, mo₂, su₂⟩ _ o₂ := by
  let β : SymplecticTransfer.Blocks n := ⟨r + 2, b, mo, su⟩
  let β₂ : SymplecticTransfer.Blocks n := ⟨2, b₂, mo₂, su₂⟩
  let β' : SymplecticTransfer.Blocks n' := ⟨r + 1, b', mo', su'⟩
  let Y : Md 𝕜 := ⟨n', ind β' (fun j => d j.succ) o'⟩
  refine Submodule.span_mono fun f (hf : IsInducedSection₂ (β := β) d o f) => ⟨hf.1, hf.2.1, fun k hk => ?_⟩
  let L (u : GL (Fin n) 𝕜 → ℂ) (x : GL (Fin (d 0).1) 𝕜) (h : GL (Fin Y.1) 𝕜) :=
    (dl β₂ (pr2 x h))⁻¹ * u (lev (β := β₂) o₂ (pr2 x h))
  have kk {k'} (h : k' ∈ UnitaryMaximalCompact 𝕜 (Fin n')) : lev (β := β₂) o₂ (pr2 (y := Y) 1 k') * k ∈ UnitaryMaximalCompact 𝕜 (Fin n) :=
    mul_mem (lev_K (Fin.forall_fin_two.2 ⟨one_mem _, h⟩)) hk
  have Lk (x h) {k'} (h' : k' ∈ UnitaryMaximalCompact 𝕜 (Fin n')) :
      L (rt k f) x (h * k') = L (rt (lev (β := β₂) o₂ (pr2 (y := Y) 1 k') * k) f) x h := by
    have : dl β₂ (pr2 (x := d 0) (y := Y) 1 k') = 1 := by
      rw [dl, Fin.prod_univ_two]
      exact (congrArg₂ (· * ·) (map_one _) (detNormPow_eq_one_of_mem_maximalCompact _ h')).trans (one_mul _)
    simp only [L, rt]
    rw [← mul_one x, leviPair_mul, leviModulus_mul, this, map_mul, mul_one, mul_one, mul_assoc]
  have LP (u) {F : (∀ i, GL (Fin (d i).1) 𝕜) → ℂ} (e : ∀ p l, InP β o l p → u p = dl β l * F l) (l : ∀ i, GL (Fin (d i).1) 𝕜) (h)
      (q : InP β' o' (fun j => l j.succ) h) : L u (l 0) h = dl β' (fun j => l j.succ) * F l := by
    simp only [L]
    rw [e _ l (up2 d o o' o₂ h0 h1 rfl q (lev_P (β := β₂) o₂ _)), ← dl2 d o o' o₂ h0 h1 (l₂ := pr2 (l 0) h) rfl q,
      mul_assoc, inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
  have := hf.2.1
  unfold IsRightTranslationFinite at this
  obtain ⟨W, w1, _, w3⟩ := slices (β := β) (d := d) (o := o) (0 : Fin (r + 2)) _ (Submodule.span_le.2 (by
    rintro _ ⟨k, a, rfl⟩; exact InducedSpace.rt hf a) : Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n)) ≤ _)
  have sW (h) : (fun x => L (rt k f) x h) ∈ W := by
    obtain ⟨p, k', hk', hp, rfl⟩ := iwasawa_decomposition₂ h
    obtain ⟨l', pl, -⟩ := ex_P (β := β') o' hp
    obtain ⟨F, -, e⟩ := ind_ev _ (InducedSpace.rt hf (kk hk'))
    convert W.smul_mem (dl β' l') (w3 _ (rightTranslate_mem_span_translates f (kk hk')) (Fin.cons 1 l')) using 1
    funext x
    rw [Lk _ _ hk', Pi.smul_apply, Fin.update_cons_zero, e _ _ (lev_P (β := β) o _), inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
    exact LP _ e (Fin.cons x l') p pl
  have sY (x) : L (rt k f) x ∈ Y.2 := by
    refine Submodule.subset_span ⟨?_, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem ((Submodule.span ℂ ((fun k => rt k f) '' UnitaryMaximalCompact 𝕜 (Fin n))).map
      (mulFn (fun h => (dl β₂ (pr2 (y := Y) x h))⁻¹) ∘ₗ LinearMap.funLeft ℂ ℂ fun h => lev (β := β₂) o₂ (pr2 x h)))
      fun k' hk' => ⟨_, rightTranslate_mem_span_translates f (kk hk'), funext fun h => (Lk x h hk').symm⟩, fun k' hk' => ?_⟩
    · refine (congrArg SmoothG (funext fun h => ?_)).mpr (smoothG_smul (nuCpow (β₂.rho (0 : Fin 2)) x)⁻¹ (smoothG_mul (smoothG_nuCpow (-β₂.rho (1 : Fin 2)))
        (smoothG_blockSlice (β := β₂) o₂ hf.1 (1 : Fin 2) (lev (β := β₂) o₂ (pr2 (y := Y) x 1) * k))))
      simp only [L, rt, sl, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dl]
      rw [Fin.prod_univ_two, mul_inv, mul_assoc, ← mul_assoc (lev _ _), ← map_mul, eq_inv_of_mul_eq_one_left (nuCpow_neg_mul _ h)]
      congr 5
      exact funext (Fin.forall_fin_two.2 ⟨by simp [pr2], by simp [pr2]⟩)
    obtain ⟨F, a, e⟩ := ind_ev _ (InducedSpace.rt hf (kk hk'))
    refine ⟨fun l' => F (Fin.cons x l'), (leviTensor _).span_eq.le (span_map (LinearMap.funLeft ℂ ℂ (Fin.cons x)) ?_ F a),
      fun l' p q => (Lk x p hk').trans (LP _ e (Fin.cons x l') p q)⟩
    rintro _ ⟨φ, hφ, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun l' => ?_) ((leviTensor fun j : Fin (r + 1) => d j.succ).smul_mem (φ (0 : Fin (r + 2)) x)
      (Submodule.subset_span ⟨fun j => φ j.succ, fun j => hφ _, rfl⟩))
    exact Fin.prod_univ_succ (n := r + 1) _
  obtain ⟨s, s1, s2⟩ := interp W
  refine ⟨fun l₂ => L (rt k f) (l₂ (0 : Fin 2)) (l₂ (1 : Fin 2)), ?_, fun l₂ p q => ?_⟩
  · convert Submodule.sum_mem (leviTensor (d2 (d 0) Y)) fun t (ht : t ∈ s) => Submodule.subset_span
      ⟨fun | 0 => t.2 | 1 => L (rt k f) t.1, Fin.forall_fin_two.2 ⟨w1 (s1 t ht), sY t.1⟩, rfl⟩ using 1
    funext l₂
    rw [congrFun (s2 _ (sW (l₂ (1 : Fin 2)))) (l₂ (0 : Fin 2)), Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [Fin.prod_univ_two, mul_comm]; rfl
  · have e : pr2 (x := d 0) (y := Y) (l₂ (0 : Fin 2)) (l₂ (1 : Fin 2)) = l₂ := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have u : InP β₂ o₂ 1 (p * lev (β := β₂) o₂ l₂⁻¹) := by simpa using q.mul (lev_P (β := β₂) o₂ l₂⁻¹)
    have := InducedSpace.unip hf (up2 d o o' o₂ h0 h1 (l := 1) rfl (by simpa using lev_P (𝕜 := 𝕜) (β := β') o' 1 : InP β' o' 1 1) u)
      (lev (β := β₂) o₂ l₂ * k)
    simp only [L, e, rt]
    change _ = dl β₂ l₂ * _
    rw [mul_inv_cancel_left₀ (leviModulus_ne_zero _), ← this]; simp [mul_assoc]
end
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
section
open Matrix PowerSeries Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc ShintaniLocalBaseChange
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exp_s (a b : Fin n) (z : 𝕜) (t : ℝ) : (matrixExpGL (single a b z) t).val =
    1 + single a b (if a = b then NormedSpace.exp (t * z) - 1 else t * z) := by
  split_ifs with h
  · subst h
    rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal]
    ext x y
    by_cases e : x = y
    · subst e
      by_cases e : x = a
      · subst e; simp [Pi.coe_exp]
      · simp [Pi.coe_exp, e, Ne.symm e]
    · rw [diagonal_apply_ne _ e, Matrix.add_apply, one_apply_ne e, single_apply_of_ne _ _ _ _ _ (fun h => e (h.1.symm.trans h.2)),
        add_zero]
  · rw [expG_val, NormedSpace.exp_eq_tsum 𝕜]
    simp only
    rw [tsum_eq_sum (s := range 2) fun m hm => ?_]
    · simp [sum_range_succ, RCLike.real_smul_eq_coe_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt mem_range.2 hm))
      rw [pow_add, sq, smul_single, single_mul_single_of_ne _ _ _ _ (Ne.symm h)]; simp
theorem nuCpow_expG_single_of_ne (s : ℂ) {a b : Fin n} (h : a ≠ b) (z : 𝕜) (t : ℝ) : nuCpow s (matrixExpGL (single a b z) t) = 1 := by
  have : (matrixExpGL (single a b z) t).val.det = 1 := by rw [exp_s, if_neg h]; exact det_transvection_of_ne a b h _
  simp [nuCpow, nu, this]
theorem detNormPow_exp_single_I (s : ℂ) (a : Fin n) (t : ℝ) : nuCpow s (matrixExpGL (single a a (RCLike.I : 𝕜)) t) = 1 := detNormPow_eq_one_of_mem_maximalCompact s (mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • single a a (RCLike.I : 𝕜))ᴴ = ((-t : ℝ) : 𝕜) • single a a (RCLike.I : 𝕜) := by
    simp [conjTranspose_single, ← single_neg]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero]))
theorem detNormPow_exp_single_one (s : ℂ) (a : Fin n) (t : ℝ) : nuCpow s (matrixExpGL (single a a (1 : 𝕜)) t) =
    Complex.exp (t * (Module.finrank ℝ 𝕜 * s)) := by
  have : (matrixExpGL (single a a (1 : 𝕜)) t).val.det = (Real.exp t : ℝ) := by
    rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal, det_diagonal, prod_eq_single a
      (fun b _ e => by simp [Pi.coe_exp, e]) (by simp), Pi.coe_exp, Pi.single_eq_same, smul_eq_mul, ← unitExp_val]; rfl
  change ((nu _ : ℝ) : ℂ) ^ s = _
  rw [ofReal_cpow_eq_exp_log (nu_pos _), nu, this, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos t), Real.log_pow, Real.log_exp]
  congr 1; push_cast; ring
def mulN (s : ℂ) : SmS 𝕜 (Fin n) →ₗ[ℂ] SmS 𝕜 (Fin n) :=
  (LinearMap.mulLeft ℂ ⇑(nuCpow s)).restrict fun _ h => smoothG_mul (smoothG_nuCpow s) h
theorem op_mulN (s w : ℂ) (X) (h : ∀ t, nuCpow s (matrixExpGL X t) = Complex.exp (t * w)) (v : SmS 𝕜 (Fin n)) :
    op isLieStable_smooth X (mulN s v) = mulN s (op isLieStable_smooth X v) + w • mulN s v := Subtype.ext (funext fun g => lD_eq_of_hasDerivAt (by
  change HasDerivAt (fun t => nuCpow s (g * matrixExpGL X t) * v.1 (g * matrixExpGL X t)) (nuCpow s g * lD X v.1 g + w * (nuCpow s g * v.1 g)) 0
  have e (t) : nuCpow s (g * matrixExpGL X t) = nuCpow s g * Complex.exp (t * w) := by rw [map_mul, h]
  simp only [e]
  refine (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).cexp).const_mul (nuCpow s g)).fun_mul (hasDerivAt_lD_of_smoothG v.2 X g)).congr_deriv ?_
  simp [expG_zero]; ring))
variable (τ : ComplexifiedSimpleFactor 𝕜)
theorem Em_mulN (s c : ℂ) (a b) (v : SmS 𝕜 (Fin n)) :
    mulN s (ShiftedGeneratorMatrix τ isLieStable_smooth (c + s) a b v) = ShiftedGeneratorMatrix τ isLieStable_smooth c a b (mulN s v) := by
  by_cases e : a = b
  · subst e
    simp only [Em_ap, D_ap, if_true, smul_single, smul_eq_mul, mul_one, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, op_mulN s _ _ (detNormPow_exp_single_one s a), op_mulN s 0 (single a a (RCLike.I : 𝕜)) (fun t => by simpa using detNormPow_exp_single_I s a t), Module.End.one_apply,
      smul_add, smul_smul, ← mul_assoc, τ.h4, add_smul]
    simp; abel
  · simp [Em_ap, D_ap, e, fun z : 𝕜 => op_mulN s 0 (single a b z) (fun t => by simpa using nuCpow_expG_single_of_ne s e z t)]
theorem SS_finset_sum_eq_prod {ι : Type} (s : Finset ι) (U : ι → Multiset ℂ) : EigenvalueProductSeries (∑ i ∈ s, U i) = ∏ i ∈ s, EigenvalueProductSeries (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EigenvalueProductSeries]
  | insert _ _ h ih => rw [sum_insert h, prod_insert h, ← ih]; simp [EigenvalueProductSeries]
theorem constantCoeff_series_eq_one (U) : constantCoeff (EigenvalueProductSeries U) = 1 := by simp [EigenvalueProductSeries, map_multiset_prod]
section
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
theorem oj (i) : Function.Injective fun a => (o i a).1 := fun _ _ e => (o i).injective (Subtype.ext e)
theorem lev_exp (i) (a b : Fin (m i)) (z : 𝕜) (t) :
    lev o (Pi.mulSingle i (matrixExpGL (single a b z) t)) = matrixExpGL (single (o i a).1 (o i b).1 z) t := Units.ext (by
  ext x y
  rw [exp_s, Matrix.add_apply]
  by_cases e : β.blk x = β.blk y
  · obtain ⟨j, x, rfl⟩ := ex_o o x
    obtain ⟨j', y, rfl⟩ := ex_o o y
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    rw [lev_same]
    by_cases e : j = i
    · subst e
      simp [exp_s, one_apply, single_apply, Subtype.val_inj]
    · rw [Pi.mulSingle_eq_of_ne e, single_apply_of_ne _ _ _ _ _ fun h => e (by rw [← blk_o o j x, ← h.1, blk_o])]
      simp [one_apply, Subtype.val_inj]
  · rw [lev_ne o _ e, one_apply_ne (by rintro rfl; exact e rfl), single_apply_of_ne _ _ _ _ _ fun h => e (by
      rw [← h.1, ← h.2, blk_o, blk_o]), add_zero])
theorem exp_N {a b} (h : β.blk a < β.blk b) (z : 𝕜) (t) : InP β o 1 (matrixExpGL (single a b z) t) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false), single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; rw [blk_o, blk_o] at h; exact h.false)]
    simp [one_apply, Subtype.val_inj]
def UnipotentInvariantSmooth : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | SmoothG f ∧ ∀ l p, InP β o l p → ∀ g, f (p * g) = f (lev o l * g)}
  add_mem' a b := ⟨smoothG_add₂ a.1 b.1, fun l p h g => by simp [a.2 l p h, b.2 l p h]⟩
  zero_mem' := ⟨smoothG_const 0, fun _ _ _ _ => rfl⟩
  smul_mem' c _ a := ⟨smoothG_smul c a.1, fun l p h g => by simp [a.2 l p h]⟩
theorem isLieStable_unipotentInvariantSmooth : Cl (UnipotentInvariantSmooth (𝕜 := 𝕜) o) := fun f h => ⟨h.1, fun X => ⟨smoothG_lieDerivative h.1 X, fun l p q g => by
  simp only [lieDerivativeAlong, mul_assoc, h.2 l p q]⟩⟩
def LeviVanishingKernel : Submodule ℂ (UnipotentInvariantSmooth (𝕜 := 𝕜) o) := ⨅ l, LinearMap.ker (LinearMap.proj (lev o l) ∘ₗ (UnipotentInvariantSmooth o).subtype)
theorem mem_leviVanishingKernel {v : UnipotentInvariantSmooth (𝕜 := 𝕜) o} : v ∈ LeviVanishingKernel o ↔ ∀ l, v.1 (lev o l) = 0 := by simp [LeviVanishingKernel]
theorem upd (l : LeviProductGL 𝕜 m) (i y) : Function.update l i y = Function.update l i 1 * Pi.mulSingle i y := by
  funext j; by_cases e : j = i
  · subst e; simp
  · simp [e]
def slc (l : LeviProductGL 𝕜 m) (i) : UnipotentInvariantSmooth (𝕜 := 𝕜) o →ₗ[ℂ] SmS 𝕜 (Fin (m i)) :=
  (LinearMap.funLeft ℂ ℂ (fun y => lev o (Function.update l i 1) * lev o (Pi.mulSingle i y)) ∘ₗ (UnipotentInvariantSmooth o).subtype).codRestrict _
    fun v => by
      have := smoothG_blockSlice o (smoothG_comp v.2.1 (θ := (lev o (Function.update l i 1) * ·)) fun a b =>
        ⟨fun x => ∑ c, (lev o (Function.update l i 1)).val a c * x c b, by fun_prop, fun _ => rfl⟩) i 1
      unfold sl at this
      simp only [mul_one] at this
      exact this
theorem slice_apply₂ (l : LeviProductGL 𝕜 m) (i) (v : UnipotentInvariantSmooth (𝕜 := 𝕜) o) : (slc o l i v).1 (l i) = v.1 (lev o l) := by
  change v.1 (_ * _) = _
  rw [← map_mul, ← upd, Function.update_eq_self]
theorem N_of_mem_VN {v} (h : v ∈ UnipotentInvariantSmooth (𝕜 := 𝕜) o) {a b} (e : β.blk a < β.blk b) (z : 𝕜) (l) : lD (single a b z) v (lev o l) = 0 := lD_eq_of_hasDerivAt (by
  have e (t) : v (lev o l * matrixExpGL (single a b z) t) = v (lev o l) := by
    simpa using h.2 _ _ ((lev_P o l).mul (exp_N o e z t)) 1
  simp only [e]; exact hasDerivAt_const _ _)
include o in
theorem cnt (i) : ((univ.filter (β.blk · < i)).card : ℂ) + β.rho i + ((m i : ℂ) - 1) / 2 = ((n : ℂ) - 1) / 2 := by
  have a := card_filter_add_card_filter_not (s := univ) (β.blk · < i)
  have b := card_filter_add_card_filter_not (s := univ.filter (¬ β.blk · < i)) (i < β.blk ·)
  rw [filter_filter, filter_filter, filter_congr (q := (i < β.blk ·)) fun c _ => by omega,
    filter_congr (p := fun a => ¬ β.blk a < i ∧ ¬ i < β.blk a) (q := (β.blk · = i)) fun c _ => by omega,
    ← Fintype.card_subtype (β.blk · = i), ← (Fintype.card_congr (o i).toEquiv :), Fintype.card_fin] at b
  rw [← b, card_univ, Fintype.card_fin] at a
  rw [SymplecticTransfer.Blocks.rho, ← congrArg (Nat.cast (R := ℂ)) a]; push_cast; ring
end
variable {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o : ∀ i, Fin (d i).1 ≃o β.B i}
theorem ind_le_unipotentInvariantSmooth : ind β d o ≤ UnipotentInvariantSmooth o := Submodule.span_le.2 fun f h => ⟨h.1, fun l p q g => by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨l', pl, -⟩ := ex_P o hb
  obtain ⟨F, -, e⟩ := h.2.2 k hk
  rw [← mul_assoc, ← mul_assoc, e _ _ (q.mul pl), e _ _ ((lev_P o l).mul pl)]⟩
theorem rightTranslate_mem_ind {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : ∀ f ∈ ind β d o, rt k f ∈ ind β d o := fun _ hf =>
  (Submodule.span_le (p := (ind β d o).comap (rtL k))).2 (fun _ h => InducedSpace.rt h hk) hf
variable {τ}
theorem inf_ind (g : ∀ i, IsGK (d i).2) {U : Fin β.r → Multiset ℂ} (h : ∀ i, Inf τ (d i).2 (U i)) :
    Inf τ (ind β d o) (∑ i, U i) := fun v hv c k => by
  have key (f) (hf : f ∈ ind β d o) := ind_tr o (K := LeviVanishingKernel o) (Em_rel τ (isLieStable_unipotentInvariantSmooth o) c) (fun a b e v => (mem_leviVanishingKernel o).2 fun l => by
      simp [Em_ap, D_ap, show a ≠ b by rintro rfl; exact e.false, op_val, N_of_mem_VN o v.2 e])
    (fun a b e v hv => (mem_leviVanishingKernel o).2 fun l => by
      obtain ⟨j, a, rfl⟩ := ex_o o a
      obtain ⟨j', b, rfl⟩ := ex_o o b
      obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
      have this (z) : lD (single (o j a).1 (o j b).1 z) v.1 (lev o l) = 0 := lD_eq_of_hasDerivAt (by
        simp only [← lev_exp, ← map_mul, (mem_leviVanishingKernel o).1 hv]
        exact hasDerivAt_const _ _)
      rw [Em_ap]; split_ifs <;> simp [D_ap, op_val, this, (mem_leviVanishingKernel o).1 hv])
    (v := ⟨f, ind_le_unipotentInvariantSmooth hf⟩) (fun i => EigenvalueProductSeries ((U i).map (· + (c + ((n : ℂ) - 1) / 2)))) (fun _ => constantCoeff_series_eq_one _) (fun i j => by
      rw [← map_smul]
      refine (Submodule.Quotient.eq _).2 ((mem_leviVanishingKernel o).2 fun l => ?_)
      have e := map_trace_pow_of_intertwining (A := shiftedDiagonalBlock o (ShiftedGeneratorMatrix τ (isLieStable_unipotentInvariantSmooth o) c) i) (B := ShiftedGeneratorMatrix τ isLieStable_smooth (c + (univ.filter (β.blk · < i)).card)) (slc o l i) (fun a b v => by
        rw [← Em_map τ (isLieStable_unipotentInvariantSmooth o) isLieStable_smooth (slc o l i) (fun a => (o i a).1) (oj o i) (fun a b z v => Subtype.ext (funext fun y => by
          change lD _ v.1 _ = deriv (fun t => v.1 (_ * lev o (Pi.mulSingle i (y * matrixExpGL _ t)))) 0
          simp only [Pi.mulSingle_mul, map_mul, lev_exp, ← mul_assoc]; rfl)) (c + (univ.filter (β.blk · < i)).card) a b v]
        by_cases e : a = b <;> simp [shiftedDiagonalBlock, Em_ap, e, one_apply, Subtype.val_inj, add_smul, add_assoc]) j ⟨f, ind_le_unipotentInvariantSmooth hf⟩
      obtain ⟨W, w, -, w'⟩ := slices i (ℂ ∙ f) ((Submodule.span_singleton_le_iff_mem _ _).2 hf)
      have m := (d i).2.smul_mem (dl β (Function.update l i 1)) (w (w' f (Submodule.mem_span_singleton_self f) l))
      have e2 : slc o l i ⟨f, ind_le_unipotentInvariantSmooth hf⟩ = mulN (β.rho i) ⟨_, (g i _ m).1⟩ := Subtype.ext (funext fun y => by
        change f _ = nuCpow _ y * (_ * (_ * _))
        rw [upd l i y, leviModulus_mul, leviModulus_mulSingle, map_mul]
        field_simp [leviModulus_ne_zero, nuCpow_ne_zero])
      rw [e2, ← map_trace_pow_of_intertwining _ (Em_mulN τ _ _), h i _ m, map_smul, ← e2, add_assoc c, add_assoc c, cnt o, ← map_smul, ← sub_eq_zero,
        ← map_sub] at e
      have := congrFun (congrArg Subtype.val e) (l i)
      rwa [slice_apply₂] at this) k
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨b, u, hu, hb, rfl⟩ := iwasawa_decomposition₂ x
  obtain ⟨l, pl, -⟩ := ex_P o hb
  have a := key _ (rightTranslate_mem_ind hu _ hv)
  rw [← map_smul, ← SS_finset_sum_eq_prod] at a
  have a := (mem_leviVanishingKernel o).1 ((Submodule.Quotient.eq _).1 a) l
  rw [← mul_one (lev o l), ← (Subtype.prop (_ : UnipotentInvariantSmooth o)).2 l b pl, mul_one, Submodule.coe_sub, tr_id, Pi.sub_apply, sub_eq_zero] at a
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  exact (congrFun (congrArg Subtype.val (rightTranslate_trace_shiftedGenerator_pow τ u c k v)) b).trans a
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
section
open Matrix PowerSeries Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc ShintaniLocalBaseChange
theorem per {W : Type} [AddCommGroup W] (c : ℤ → W) (h : ∀ j, c (j + 1) = c j) (N : ℤ) (h0 : c N = 0) (j : ℤ) : c j = 0 := by
  have (i : ℤ) : c (N + i) = 0 := by
    induction i using Int.induction_on with
    | zero => simpa
    | succ i ih => rw [← add_assoc, h, ih]
    | pred i ih => rw [← h, ← ih]; congr 1; ring
  simpa using this (j - N)
theorem far {α : Type} (s : Multiset α) (f : ℤ → α) (h : Function.Injective f) : ∃ N, f N ∉ s := by
  classical
  obtain ⟨N, hN⟩ := (s.toFinset.finite_toSet.preimage h.injOn).infinite_compl.nonempty
  exact ⟨N, by simpa using hN⟩
theorem shiftQuotientSeries_mul_prod (U : Multiset ℂ) : EigenvalueProductSeries U * (U.map fun μ => 1 - C μ * X).prod = (U.map fun μ => 1 - C (μ + 1) * X).prod := by
  rw [EigenvalueProductSeries, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun μ _ => ?_)
  have : PowerSeries.mk (μ ^ ·) * (1 - C μ * X) = 1 := by
    ext k; cases k <;> simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_one, pow_succ]
  rw [map_add, map_one]; linear_combination (-X) * this
theorem roots_eq {A B : Multiset ℂ} (c : A.card = B.card)
    (h : (A.map fun μ => 1 - C μ * X).prod = (B.map fun μ => (1 - C μ * X : ℂ⟦X⟧)).prod) : A = B := by
  have e (A : Multiset ℂ) : (A.map fun μ => (1 - C μ * X : ℂ⟦X⟧)).prod =
      ((A.map fun μ => Polynomial.X - Polynomial.C μ).prod.reverse : Polynomial ℂ) := by
    induction A using Multiset.induction_on with
    | empty => simp [Polynomial.reverse]
    | cons a A ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, Polynomial.reverse_mul_of_domain,
        Polynomial.coe_mul]
      congr 1
      rw [sub_eq_add_neg Polynomial.X, ← map_neg, Polynomial.reverse_add_C]
      simp [Polynomial.reverse, sub_eq_add_neg]
  rw [e, e, Polynomial.coe_inj, Polynomial.reverse, Polynomial.reverse, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, c] at h
  have := congrArg (fun p => (Polynomial.reflect B.card p).roots) h
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using this
theorem eq_of_shiftQuotientSeries_eq {U U' : Multiset ℂ} (h : EigenvalueProductSeries U = EigenvalueProductSeries U') : U = U' := by
  classical
  have e : U.map (· + 1) + U' = U'.map (· + 1) + U := roots_eq (by simp [add_comm]) (by
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def, ← shiftQuotientSeries_mul_prod, h]; ring)
  refine Multiset.ext.2 fun z => ?_
  obtain ⟨N, hN⟩ := far (U + U') (fun j => z + j) fun a b e => by simpa using e
  have := per (fun j : ℤ => (U.count (z + j) : ℤ) - U'.count (z + j)) (fun j => by
    have := congrArg (Multiset.count (z + j + 1)) e
    simp only [Multiset.count_add, Multiset.count_map_eq_count' _ _ (add_left_injective (1 : ℂ))] at this
    push_cast; rw [← add_assoc]; omega) N (by
      rw [Multiset.mem_add, not_or] at hN
      simp [Multiset.count_eq_zero.2 hN.1, Multiset.count_eq_zero.2 hN.2]) 0
  simp only [Int.cast_zero, add_zero] at this; omega
theorem characters_eq_of_exponents_eq_of_abs_re_lt_half {φ ψ : Multiset (ℤ × ℂ)} (s : ∀ a ∈ φ, |a.2.re| < 1 / 2) (s' : ∀ a ∈ ψ, |a.2.re| < 1 / 2)
    (hp : pz φ = pz ψ) (hq : antiholomorphicExponents φ = antiholomorphicExponents ψ) : φ = ψ := by
  classical
  have two (θ : Multiset (ℤ × ℂ)) (s : ∀ a ∈ θ, |a.2.re| < 1 / 2) (ε : ℤ) (hε : ε * ε = 1) (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) :
      (θ.map fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2).count (u + ε * k / 2) = θ.count (k, u) + θ.count (k - ε, u + 1 / 2) := by
    induction θ using Multiset.induction_on with
    | empty => simp
    | cons a θ ih =>
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons,
        ih fun b hb => s b (Multiset.mem_cons_of_mem hb)]
      have b := abs_lt.1 (s a (Multiset.mem_cons_self _ _))
      have hε' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
      by_cases e : u + ε * k / 2 = a.2 + (ε : ℂ) * (a.1 : ℂ) / 2
      · have e' : a.2 = u + ((ε * (k - a.1) : ℤ) : ℂ) / 2 := by push_cast; linear_combination -e
        have r := congrArg Complex.re e'
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re] at r
        have l1 : (-1 : ℝ) < (ε * (k - a.1) : ℤ) := by linarith
        have l2 : ((ε * (k - a.1) : ℤ) : ℝ) < 2 := by linarith
        have l1 : -1 < ε * (k - a.1) := by exact_mod_cast l1
        have l2 : ε * (k - a.1) < 2 := by exact_mod_cast l2
        rcases (by omega : ε * (k - a.1) = 0 ∨ ε * (k - a.1) = 1) with z | z
        · have : a = (k, u) := Prod.ext (by linear_combination -ε * z + (k - a.1) * hε) (by simpa [z] using e')
          subst this; simp; omega
        · have : a = (k - ε, u + 1 / 2) := Prod.ext (by linear_combination -ε * z + (k - a.1) * hε) (by simpa [z] using e')
          subst this; simp [e]; omega
      · rw [if_neg e, if_neg (by rintro rfl; exact e rfl), if_neg (by
          rintro rfl; exact e (by push_cast; linear_combination hε' / 2))]; omega
  let c : ℤ × ℂ → ℤ := fun a => (φ.count a : ℤ) - ψ.count a
  have rel (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) :
      c (k, u) = -c (k - ε, u + 1 / 2) := by
    have e : φ.map (fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2) = ψ.map fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2 := by
      rcases hε with rfl | rfl
      · simpa [pz] using hp
      · simpa [antiholomorphicExponents, sub_eq_add_neg, neg_div] using hq
    have a := two φ s ε (by rcases hε with rfl | rfl <;> rfl) k u h1 h2
    rw [e, two ψ s' ε (by rcases hε with rfl | rfl <;> rfl) k u h1 h2] at a
    simp only [c]; omega
  have pos (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) : c (k, u + 1 / 2) = 0 := by
    obtain ⟨N, hN⟩ := far (φ + ψ) (fun j => (k + 2 * j, u + 1 / 2)) fun a b e => by simpa using e
    simpa using per (fun j : ℤ => c (k + 2 * j, u + 1 / 2)) (fun j => by
      have a := rel 1 (.inl rfl) (k + 2 * j + 1) u h1 h2
      rw [rel (-1) (.inr rfl) _ u h1 h2, neg_inj, add_sub_cancel_right] at a
      rw [← a]; congr 2; ring) N (by
      rw [Multiset.mem_add, not_or] at hN
      simp only [c, Multiset.count_eq_zero.2 hN.1, Multiset.count_eq_zero.2 hN.2, sub_self]) 0
  refine Multiset.ext.2 fun ⟨k, u⟩ => ?_
  by_cases b : |u.re| < 1 / 2
  · suffices c (k, u) = 0 by simp only [c] at this; omega
    have b := abs_lt.1 b
    rcases lt_or_ge u.re 0 with l | l
    · rw [rel 1 (.inl rfl) k u (by linarith) l, pos _ u (by linarith) l, neg_zero]
    · simpa using pos k (u - 1 / 2) (by simp; linarith) (by simp; linarith)
  · rw [Multiset.count_eq_zero.2 fun h => b (s _ h), Multiset.count_eq_zero.2 fun h => b (s' _ h)]
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {τ : ComplexifiedSimpleFactor 𝕜} {M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)}
theorem Inf.uniq {U U'} (h : Inf τ M U) (h' : Inf τ M U') (s : ∀ f ∈ M, SmoothG f) (i : M ≠ ⊥) : U = U' := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 i
  refine Multiset.map_injective (add_left_injective (0 + ((n : ℂ) - 1) / 2)) (eq_of_shiftQuotientSeries_eq (PowerSeries.ext fun k => ?_))
  cases k with
  | zero => simp [constantCoeff_series_eq_one]
  | succ k =>
    exact neg_inj.1 (smul_left_injective ℂ (show (⟨f, s f hf⟩ : SmS 𝕜 (Fin n)) ≠ 0 from fun e => f0 (congrArg Subtype.val e))
      ((h _ hf 0 k).symm.trans (h' _ hf 0 k)))
theorem inf_one {M : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)} {s s' : ℂ} (h : ∀ f ∈ M, lD (diagonal fun _ => 1) f = s • f)
    (h' : τ.γ = 0 ∨ ∀ f ∈ M, lD (diagonal fun _ => RCLike.I) f = s' • f) : Inf τ M {τ.α * s + τ.γ * s'} := fun v hv c k => by
  have e (z : 𝕜) : single (0 : Fin 1) 0 z = diagonal fun _ => z := by ext a b; simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have a : ShiftedGeneratorMatrix τ isLieStable_smooth c 0 0 v = (τ.α * s + τ.γ * s' + c) • v := Subtype.ext (by
    rw [← e] at h h'
    rcases h' with h' | h' <;> simp [Em_ap, D_ap, op_val, h _ hv, h', hv, add_smul, mul_smul])
  have b : (ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k) 0 0 v = (τ.α * s + τ.γ * s' + c) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', mul_apply, ih, a, smul_smul, mul_comm]
  simp [trace, b, EigenvalueProductSeries, coeff_succ_X_mul, coeff_one]
theorem inf_PR' {β : SymplecticTransfer.Blocks n} (o : ∀ i, Fin 1 ≃o β.B i) {χ : Fin β.r → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {u : Fin β.r → ℂ}
    (h : ∀ a, Inf τ (Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => χ a)) {u a}) :
    Inf τ (PrincipalSeriesSubmodule₂ fun x => χ (β.blk x)) (univ.val.map u) := by
  have e : ind β (fun i => chM (χ i)) o = PrincipalSeriesSubmodule₂ fun x => χ (β.blk x) :=
    (stage' (m := fun _ => 1) o (χ := fun x => χ (β.blk x)) (C := fun _ => ⊤)
    (fun _ => h1 _) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) fun i => by
      simp only [span_principalSeriesKFinite, inf_top_eq, (o i _).2]).trans (by simp [span_principalSeriesKFinite])
  have e2 : ∑ i, ({u i} : Multiset ℂ) = univ.val.map u := (Multiset.bind_singleton _ _ :)
  rw [← e, ← e2]
  exact inf_ind (d := fun i => chM (χ i)) (fun _ => isGK_span_prin) h
theorem infinitesimalCharacter_principalSeries {χ : Fin n → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {u : Fin n → ℂ}
    (h : ∀ a, Inf τ (Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => χ a)) {u a}) : Inf τ (PrincipalSeriesSubmodule₂ χ) (univ.val.map u) :=
  inf_PR' (β := ⟨n, id, monotone_id, Function.surjective_id⟩) (fun i =>
    monoEquivOfFin _ (Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun x => Subtype.ext x.2⟩)) h1 h
def tR : ComplexifiedSimpleFactor ℝ := ⟨1, 0, Complex.ofRealHom, by simp, by simp, by simp, by simp⟩
def tP : ComplexifiedSimpleFactor ℂ := ⟨1 / 2, -Complex.I / 2, RingHom.id _, fun c => by simp [Complex.ext_iff]; constructor <;> ring,
  fun c => by simp [Complex.ext_iff]; constructor <;> ring, by simp [Complex.ext_iff]; ring, by simp⟩
def tQ : ComplexifiedSimpleFactor ℂ := ⟨1 / 2, Complex.I / 2, starRingEnd _, fun c => by simp [Complex.ext_iff]; constructor <;> ring,
  fun c => by simp [Complex.ext_iff]; constructor <;> ring, by simp [Complex.ext_iff]; ring, by simp⟩
theorem inf_R (e : Fin n → ℕ) (u : Fin n → ℂ) : Inf tR (PrincipalSeriesSubmodule₂ fun a => chR (e a) (u a)) (univ.val.map u) :=
  infinitesimalCharacter_principalSeries (fun _ => by simp [chR]) fun a => by simpa [tR] using inf_one (τ := tR) (s' := 0) (lieDerivative_one_realChar (e a) (u a)) (.inl rfl)
theorem inf_C (a : Fin n → ℤ × ℂ) : Inf tP (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (pz (univ.val.map a)) ∧
    Inf tQ (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (antiholomorphicExponents (univ.val.map a)) := by
  simp only [pz, antiholomorphicExponents, Multiset.map_map]
  refine ⟨infinitesimalCharacter_principalSeries (fun _ => by simp [chC]) fun i => ?_, infinitesimalCharacter_principalSeries (fun _ => by simp [chC]) fun i => ?_⟩
  · convert inf_one (τ := tP) (chC_one (a i).1 (a i).2) (.inr (lieDerivative_I_complexChar _ _)) using 2
    simp only [tP, Function.comp]; linear_combination ((a i).1 / 2 : ℂ) * Complex.I_mul_I
  · convert inf_one (τ := tQ) (chC_one (a i).1 (a i).2) (.inr (lieDerivative_I_complexChar _ _)) using 2
    simp only [tQ, Function.comp]; linear_combination -((a i).1 / 2 : ℂ) * Complex.I_mul_I
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open BadulescuRenardClassification Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {Λ : Type} {E : Λ → ℕ → Md 𝕜} {ex ε₀}
theorem dim_o {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) : ∑ i, m i = n := by
  simpa using Fintype.card_congr (SigmaBlockEquiv o)
theorem Par.maps {M M' : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} {φ} (h : Par E ex M φ) (i : IsIrreducibleAdmissibleLieKModule M)
    (m : Maps (MonoidHom.id _) M M') : Par E ex M' φ :=
  let ⟨β, a, ε, o, an, e, q⟩ := h; ⟨β, a, ε, o, an, e, maps_comp i q m⟩
theorem par_two (L : IndexedModuleFamily E ex ε₀) (H : ArchimedeanLanglandsClassification₃ 𝕜) (U : U4 𝕜) {β : SymplecticTransfer.Blocks n} (h2 : β.r = 2) {d : Fin β.r → Md 𝕜} {o}
    {X} (le : ind β d o ≤ X) (iX : IsIrreducibleAdmissibleLieKModule X) {φ : Fin β.r → Multiset Λ}
    (h : ∀ i, IsIrreducibleAdmissibleLieKModule (d i).2 ∧ Par E ex (d i).2 (φ i)) : Par E ex X (∑ i, φ i) := by
  choose γ a ε oo an e q using fun i => (h i).2
  have sg (I : Type) [Fintype I] (f : I → Λ) : Finset.univ.val.map f = ∑ i, {f i} := by
    rw [Finset.sum, ← Multiset.bind_singleton]; rfl
  have es : ∑ i, φ i = Finset.univ.val.map fun x : Σ i, Fin (γ i).r => a x.1 x.2 := by
    simp only [e, sg, Fintype.sum_sigma]
  obtain ⟨β', a', e', c, an'⟩ := AutomorphicComparison.exists_blocks (n := n) (∑ i, φ i) (fun c => (E c 0).1) ex
    (fun c _ => (L.mem' c 0).1) (by
      rw [es, Multiset.map_map]
      refine Eq.trans ?_ (dim_o o)
      change ∑ x : Σ i, Fin (γ i).r, (E (a x.1 x.2) 0).1 = _
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => (L.eqv _ _ _).dim).trans (dim_o (oo i)))
  have e'' : ∑ i, φ i = Finset.univ.val.map a' := by rw [e', sg]
  obtain ⟨σ, hσ⟩ := ex_equiv _ _ (e''.symm.trans es)
  let D : SD 𝕜 n := ⟨β', fun i => E (a' i) 0, fun i => monoEquivOfFin _ (c i), _, fun i => L.mem' _ _, an'⟩
  obtain ⟨M, iM, m⟩ := (H n).1 D
  obtain ⟨Q, q1, q2, q3⟩ := U n β d o (fun i => ⟨γ i, _, oo i, _, fun j => L.mem' _ _, an i⟩) D M h2
    (fun i => ⟨(h i).1, q i⟩) ⟨σ, fun j => by
      change Eqv (E (a' j) 0) (E (a _ _) _); rw [hσ j]; exact L.eqv _ _ _⟩ iM m
  obtain rfl : Q = X := (iX.2.2.1 Q (q1.trans le) q2).resolve_left (by
    rintro rfl
    obtain ⟨T, -, f, a, b⟩ := q3
    exact b (by rw [show f = 0 from a, map_zero]))
  exact ⟨β', a', _, D.o, an', e'', maps_comp iM m (maps_symm iX iM q3)⟩
theorem one_le {b : Fin n → Fin 1} {mo su} (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (o) :
    ind ⟨1, b, mo, su⟩ (fun _ => ⟨n, P⟩) o ≤ P := fun f hf => by
  obtain ⟨F, a, e⟩ := ind_ev f hf
  have oo (a : Fin n) : (o 0 a).1 = a := by
    have : StrictMono fun a => (o 0 a).1 := fun a b h => (o 0).strictMono h
    exact congrFun (this.range_inj strictMono_id |>.1 (by
      rw [Set.range_id, Set.range_eq_univ]; exact Finite.injective_iff_surjective.1 this.injective)) a
  convert span_map (LinearMap.funLeft ℂ ℂ fun (g : GL (Fin n) 𝕜) (_ : Fin 1) => g) (B := P) ?_ F a
  · simp
  · funext g
    rw [e g (fun _ => g) ⟨fun x y h => absurd (Subsingleton.elim (α := Fin 1) (b y) (b x)) h.ne, fun i x y => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [oo, oo]⟩]
    have : (⟨1, b, mo, su⟩ : SymplecticTransfer.Blocks n).rho 0 = 0 := by
      obtain ⟨a⟩ := ne_o o 0
      have := rho_o (o := o) 0 a
      rw [oo] at this; simpa using this
    simp only [dl]
    rw [Fin.prod_univ_one, this]; simp [nuCpow]
  · rintro _ ⟨φ, a, rfl⟩
    have : (fun g => ∏ i : Fin 1, φ i g) = φ 0 := by simp
    exact (this ▸ a 0 : (fun g => ∏ i : Fin 1, φ i g) ∈ P)
theorem par_sum (L : IndexedModuleFamily E ex ε₀) (H : ArchimedeanLanglandsClassification₃ 𝕜) (U : U4 𝕜) (S : Md 𝕜 → Prop) (hS : ∀ x, S x → IsIrreducibleAdmissibleLieKModule x.2)
    (hI : ∀ n (β : SymplecticTransfer.Blocks n) d o, 0 < n → (∀ i, S (d i)) → IsIrreducibleAdmissibleLieKModule (ind β d o)) (r : ℕ) :
    ∀ n (b : Fin n → Fin (r + 1)) mo su d o (φ : Fin (r + 1) → Multiset Λ),
      (∀ i, S (d i) ∧ Par E ex (d i).2 (φ i)) → Par E ex (ind ⟨r + 1, b, mo, su⟩ d o) (∑ i, φ i) := by
  induction r with
  | zero =>
    intro n b mo su d o φ h
    have iX := hI n _ d o (su 0).choose.pos fun i => (h i).1
    obtain ⟨x, rfl⟩ : ∃ x, d = fun _ => x := ⟨d 0, funext fun i => congrArg d (Subsingleton.elim (α := Fin 1) _ _)⟩
    obtain ⟨m, P⟩ := x
    obtain rfl : m = n := by simpa using dim_o o
    rw [Fin.sum_univ_one]
    exact Par.maps (h 0).2 (hS _ (h 0).1) (maps_symm iX (hS _ (h 0).1) (maps_le iX.1 iX.2.1 (one_le P o)))
  | succ r ih =>
    intro n b mo su d o φ h
    obtain ⟨n', b₂, mo₂, su₂, b', mo', su', o', o₂, h0, h1⟩ := ex_split d o
    have := par_two L H U (β := ⟨2, b₂, mo₂, su₂⟩) rfl (sub2 d o o' o₂ h0 h1)
      (hI n _ d o (su 0).choose.pos fun i => (h i).1) (φ := ![φ 0, ∑ j : Fin (r + 1), φ j.succ]) (Fin.forall_fin_two.2
        ⟨⟨hS _ (h 0).1, (h 0).2⟩, hI _ _ _ _ (su' 0).choose.pos fun i => (h _).1, ih _ _ _ _ _ _ _ fun i => h _⟩)
    rw [Fin.sum_univ_two] at this
    rw [Fin.sum_univ_succ]; exact this
theorem par_ind (L : IndexedModuleFamily E ex ε₀) (H : ArchimedeanLanglandsClassification₃ 𝕜) (U : U4 𝕜) (S : Md 𝕜 → Prop) (hS : ∀ x, S x → IsIrreducibleAdmissibleLieKModule x.2)
    (hI : ∀ n (β : SymplecticTransfer.Blocks n) d o, 0 < n → (∀ i, S (d i)) → IsIrreducibleAdmissibleLieKModule (ind β d o)) (hn : 0 < n) (β : SymplecticTransfer.Blocks n)
    {m : Fin β.r → ℕ} (M : ∀ i, Submodule ℂ (GL (Fin (m i)) 𝕜 → ℂ)) (o : ∀ i, Fin (m i) ≃o β.B i)
    (φ : Fin β.r → Multiset Λ) (h : ∀ i, S ⟨m i, M i⟩ ∧ Par E ex (M i) (φ i)) :
    Par E ex (ind β (fun i => ⟨m i, M i⟩) o) (∑ i, φ i) := by
  obtain ⟨r, b, mo, su⟩ := β
  cases r with
  | zero => exact (b ⟨0, hn⟩).elim0
  | succ r => exact par_sum L H U S hS hI r n b mo su (fun i => ⟨m i, M i⟩) o φ h
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
