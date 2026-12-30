import Mathlib.Analysis.Calculus.DifferentialForm.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma append_update_left {α : Type} {m q : ℕ} [DecidableEq (Fin m)] (w : Fin m → α) (V : Fin q → α) (i : Fin m) (z : α) :
    Fin.append (Function.update w i z) V = Function.update (Fin.append w V) (Fin.castAdd q i) z := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases hj : j = i
    · subst hj; simp
    · rw [Fin.append_left, Function.update_of_ne hj, Function.update_of_ne, Fin.append_left]
      intro h; exact hj (Fin.castAdd_injective _ _ h)
  · rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h; exact absurd (congrArg Fin.val h) (by simp; omega)

lemma cast_update {α : Type} {a b : ℕ} (h : a = b) (g : Fin b → α) (c : Fin b) (z : α) :
    (fun k : Fin a => Function.update g c z (Fin.cast h k)) = Function.update (fun k => g (Fin.cast h k)) (Fin.cast h.symm c) z := by
  funext k
  by_cases hk : k = Fin.cast h.symm c
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne]
    intro h'; apply hk; ext; simp [← h']

def fillLastSlotsForm {d q n : ℕ} (h : d + q = n + (q + 1)) (f : E [⋀^Fin (d + q)]→L[ℝ] F) (V : Fin (q + 1) → E) :
    E [⋀^Fin n]→ₗ[ℝ] F where
  toFun w := f fun k => Fin.append w V (Fin.cast h k)
  map_update_add' w i x y := by
    have key : ∀ z, (fun k => Fin.append (Function.update w i z) V (Fin.cast h k)) =
        Function.update (fun k => Fin.append w V (Fin.cast h k)) (Fin.cast h.symm (Fin.castAdd (q + 1) i)) z :=
      fun z => by rw [append_update_left, cast_update]
    show f _ = f _ + f _
    rw [key, key, key]; exact f.map_update_add _ _ _ _
  map_update_smul' w i c x := by
    have key : ∀ z, (fun k => Fin.append (Function.update w i z) V (Fin.cast h k)) =
        Function.update (fun k => Fin.append w V (Fin.cast h k)) (Fin.cast h.symm (Fin.castAdd (q + 1) i)) z :=
      fun z => by rw [append_update_left, cast_update]
    show f _ = c • f _
    rw [key, key]; exact f.map_update_smul _ _ _ _
  map_eq_zero_of_eq' w i j hij hne := by
    refine f.map_eq_zero_of_eq _ (i := Fin.cast h.symm (Fin.castAdd (q + 1) i))
      (j := Fin.cast h.symm (Fin.castAdd (q + 1) j)) (by simp [hij]) ?_
    intro h'; apply hne; ext; simpa using congrArg Fin.val h'

omit [NormedSpace ℝ E] in
lemma prod_fill {d q n : ℕ} (h : d + q = n + (q + 1)) (w : Fin n → E) (V : Fin (q + 1) → E) :
    ∏ k : Fin (d + q), ‖Fin.append w V (Fin.cast h k)‖ = (∏ i, ‖w i‖) * (∏ i, ‖V i‖) := by
  rw [Fintype.prod_equiv (finCongr h) (fun k => ‖Fin.append w V (Fin.cast h k)‖) (fun k => ‖Fin.append w V k‖)
    (fun _ => rfl), Fin.prod_univ_add]
  simp

def fill {d q n : ℕ} (h : d + q = n + (q + 1)) (f : E [⋀^Fin (d + q)]→L[ℝ] F) (V : Fin (q + 1) → E) :
    E [⋀^Fin n]→L[ℝ] F :=
  (fillLastSlotsForm h f V).mkContinuous (‖f‖ * ∏ i, ‖V i‖) fun w => by
    calc ‖f fun k => Fin.append w V (Fin.cast h k)‖ ≤ ‖f‖ * ∏ k, ‖Fin.append w V (Fin.cast h k)‖ := f.le_opNorm _
      _ = (‖f‖ * ∏ i, ‖V i‖) * ∏ i, ‖w i‖ := by rw [prod_fill]; ring

lemma fill_apply {d q n : ℕ} (h : d + q = n + (q + 1)) (f : E [⋀^Fin (d + q)]→L[ℝ] F) (V : Fin (q + 1) → E)
    (w : Fin n → E) : fill h f V w = f fun k => Fin.append w V (Fin.cast h k) := rfl

def fillLastSlotsCLM {d q n : ℕ} (h : d + q = n + (q + 1)) (V : Fin (q + 1) → E) :
    (E [⋀^Fin (d + q)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun f => fill h f V
      map_add' := fun f g => by ext w; simp [fill_apply]
      map_smul' := fun c f => by ext w; simp [fill_apply] } (∏ i, ‖V i‖) fun f => by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, fill_apply]
    calc ‖f fun k => Fin.append w V (Fin.cast h k)‖ ≤ ‖f‖ * ∏ k, ‖Fin.append w V (Fin.cast h k)‖ := f.le_opNorm _
      _ = ((∏ i, ‖V i‖) * ‖f‖) * ∏ i, ‖w i‖ := by rw [prod_fill]; ring

lemma fillLastSlotsCLM_apply {d q n : ℕ} (h : d + q = n + (q + 1)) (V : Fin (q + 1) → E) (f : E [⋀^Fin (d + q)]→L[ℝ] F)
    (w : Fin n → E) : fillLastSlotsCLM h V f w = f fun k => Fin.append w V (Fin.cast h k) := rfl

lemma append_val {α : Type} {m q : ℕ} (u : Fin m → α) (v : Fin q → α) (k : Fin (m + q)) :
    Fin.append u v k = if h : (k : ℕ) < m then u ⟨k, h⟩ else v ⟨k - m, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp
  · simp

lemma succAbove_val {N : ℕ} (p : Fin (N + 1)) (k : Fin N) :
    ((p.succAbove k : Fin (N + 1)) : ℕ) = if (k : ℕ) < (p : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  rw [Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def]

lemma removeNth_natAdd {α : Type} {m q : ℕ} (V1 : Fin m → α) (V2 : Fin (q + 1) → α) (i : Fin (q + 1)) :
    Fin.removeNth (n := m + q) (Fin.natAdd m i) (Fin.append V1 V2 : Fin (m + (q + 1)) → α) = Fin.append V1 (i.removeNth V2) := by
  funext k
  simp only [Fin.removeNth]
  rw [append_val, append_val]
  have h1 := succAbove_val (N := m + q) (Fin.natAdd m i : Fin (m + (q + 1))) k
  simp only [Fin.val_natAdd] at h1
  split_ifs with c1 c2 c2
  · exact congrArg V1 (Fin.ext (by simp only [Fin.val_mk]; split_ifs at h1 <;> omega))
  · exfalso; split_ifs at h1 <;> omega
  · exfalso; split_ifs at h1 <;> omega
  · have h2 := succAbove_val i ⟨k - m, by omega⟩
    simp only [Fin.val_mk] at h2
    exact congrArg V2 (Fin.ext (by simp only [Fin.val_mk]; split_ifs at h1 h2 <;> omega))

lemma removeNth_castAdd {α : Type} {n q : ℕ} (h : n + 1 + q = n + (q + 1)) (V1 : Fin (n + 1) → α) (V2 : Fin (q + 1) → α)
    (j : Fin (n + 1)) :
    Fin.removeNth (n := n + 1 + q) (Fin.castAdd (q + 1) j) (Fin.append V1 V2 : Fin (n + 1 + (q + 1)) → α) =
      fun k => Fin.append (j.removeNth V1) V2 (Fin.cast h k) := by
  funext k
  simp only [Fin.removeNth]
  rw [append_val, append_val]
  have h1 := succAbove_val (Fin.castAdd (q + 1) j) k
  simp only [Fin.val_castAdd] at h1
  simp only [Fin.val_cast]
  split_ifs with c1 c2 c2
  · have h2 := succAbove_val j ⟨k, c2⟩
    simp only [Fin.val_mk] at h2
    exact congrArg V1 (Fin.ext (by simp only [Fin.val_mk]; split_ifs at h1 h2 <;> omega))
  · exfalso; split_ifs at h1 <;> omega
  · exfalso; split_ifs at h1 <;> omega
  · exact congrArg V2 (Fin.ext (by simp only [Fin.val_mk]; split_ifs at h1 <;> omega))

theorem core {n q : ℕ} (h : n + 1 + q = n + (q + 1)) (Ω : E → E [⋀^Fin (n + 1 + q)]→L[ℝ] F) (p : E)
    (hΩ : DifferentiableAt ℝ Ω p) (hcl : extDeriv Ω p = 0) (V1 : Fin (n + 1) → E) (V2 : Fin (q + 1) → E) :
    ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ Ω p (V2 i) (Fin.append V1 (i.removeNth V2)) =
      -((-1 : ℤ) ^ (n + 1) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • fill h (fderiv ℝ Ω p (V1 j)) V2 (j.removeNth V1)) := by
  have e0 : extDeriv Ω p (Fin.append V1 V2 : Fin (n + 1 + (q + 1)) → E) = 0 := by rw [hcl]; rfl
  have hp : ∀ x : ℕ, (-1 : ℤ) ^ (n + 1 + x) = (-1) ^ (n + 1) * (-1) ^ x := fun x => pow_add _ _ _
  rw [extDeriv_apply hΩ] at e0
  simp only [fderiv_continuousAlternatingMap_apply_const_apply hΩ] at e0
  have split : ∀ g : Fin (n + 1 + q + 1) → F, ∑ k, g k =
      ∑ j : Fin (n + 1), g (Fin.castAdd (q + 1) j) + ∑ i : Fin (q + 1), g (Fin.natAdd (n + 1) i) :=
    fun g => Fin.sum_univ_add (a := n + 1) (b := q + 1) g
  rw [split] at e0
  simp only [Fin.append_left, Fin.append_right, removeNth_castAdd h, removeNth_natAdd, Fin.val_castAdd,
    Fin.val_natAdd, hp, mul_smul, ← Finset.smul_sum] at e0
  simp only [fill_apply]
  set A := ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • fderiv ℝ Ω p (V1 j) (fun k => Fin.append (j.removeNth V1) V2 (Fin.cast h k))
  set B := ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ Ω p (V2 i) (Fin.append V1 (i.removeNth V2))
  have hs : ((-1 : ℤ) ^ (n + 1)) • ((-1 : ℤ) ^ (n + 1) • B) = B := by
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
  rw [← hs, eq_neg_of_add_eq_zero_right e0, smul_neg]

def alternatingPullbackCLM {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (m : ℕ) (g : E →L[ℝ] E') :
    (E' [⋀^Fin m]→L[ℝ] F) →L[ℝ] (E [⋀^Fin m]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuousLinearMap g
      map_add' := fun f f' => by ext; simp
      map_smul' := fun c f => by ext; simp } (‖g‖ ^ m) fun f => by
    refine (f.norm_compContinuousLinearMap_le g).trans (le_of_eq ?_)
    simp [mul_comm]

lemma alternatingPullbackCLM_apply {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (m : ℕ) (g : E →L[ℝ] E')
    (f : E' [⋀^Fin m]→L[ℝ] F) (w : Fin m → E) : alternatingPullbackCLM m g f w = f fun i => g (w i) := rfl

def alternatingPostcompCLM {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (m : ℕ) (L : F →L[ℝ] F') :
    (E [⋀^Fin m]→L[ℝ] F) →L[ℝ] (E [⋀^Fin m]→L[ℝ] F') :=
  LinearMap.mkContinuous
    { toFun := fun f => L.compContinuousAlternatingMap f
      map_add' := fun f f' => by ext; simp
      map_smul' := fun c f => by ext; simp } ‖L‖ fun f => by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => ?_
    calc ‖L (f w)‖ ≤ ‖L‖ * ‖f w‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖f‖ * ∏ i, ‖w i‖) := by gcongr; exact f.le_opNorm w
      _ = ‖L‖ * ‖f‖ * ∏ i, ‖w i‖ := by ring

lemma alternatingPostcompCLM_apply {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (m : ℕ) (L : F →L[ℝ] F')
    (f : E [⋀^Fin m]→L[ℝ] F) (w : Fin m → E) : alternatingPostcompCLM m L f w = L (f w) := rfl

theorem core' {d n q : ℕ} (hd : d = n + 1) (h : d + q = n + (q + 1)) (Ω : E → E [⋀^Fin (d + q)]→L[ℝ] F) (p : E)
    (hΩ : DifferentiableAt ℝ Ω p) (hcl : extDeriv Ω p = 0) (V1 : Fin d → E) (V2 : Fin (q + 1) → E) :
    ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ Ω p (V2 i) (Fin.append V1 (i.removeNth V2)) =
      -((-1 : ℤ) ^ d • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        fill h (fderiv ℝ Ω p (V1 (Fin.cast hd.symm j))) V2 (j.removeNth fun k => V1 (Fin.cast hd.symm k))) := by
  subst hd
  exact core h Ω p hΩ hcl V1 V2

variable {ι : Type} [Fintype ι]

lemma fderiv_left (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x'))
    (U : ι → E × E) (w : E) : fderiv ℝ (fun y => Ω (y, x') U) x w = fderiv ℝ Ω (x, x') (w, 0) U := by
  have h1 : HasFDerivAt (fun y => Ω (y, x')) ((fderiv ℝ Ω (x, x')).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x x')
  rw [fderiv_continuousAlternatingMap_apply_const_apply h1.differentiableAt, h1.fderiv]; rfl

lemma fderiv_right (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x'))
    (U : ι → E × E) (w : E) : fderiv ℝ (fun y => Ω (x, y) U) x' w = fderiv ℝ Ω (x, x') (0, w) U := by
  have h1 : HasFDerivAt (fun y => Ω (x, y)) ((fderiv ℝ Ω (x, x')).comp (ContinuousLinearMap.inr ℝ E E)) x' :=
    hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_right x x')
  rw [fderiv_continuousAlternatingMap_apply_const_apply h1.differentiableAt, h1.fderiv]; rfl

lemma diff_right (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x'))
    (U : ι → E × E) : DifferentiableAt ℝ (fun y => Ω (x, y) U) x' :=
  (hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_right x x')).differentiableAt.continuousAlternatingMap_apply_const U

lemma diff_left (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x'))
    (U : ι → E × E) : DifferentiableAt ℝ (fun y => Ω (y, x') U) x :=
  (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x x')).differentiableAt.continuousAlternatingMap_apply_const U

lemma diff_right_form {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F)
    (L : ((E × E) [⋀^ι]→L[ℝ] F) →L[ℝ] G) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x')) :
    DifferentiableAt ℝ (fun y => L (Ω (x, y))) x' :=
  (L.hasFDerivAt.comp x' (hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_right x x'))).differentiableAt

lemma fderiv_right_form {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (Ω : E × E → (E × E) [⋀^ι]→L[ℝ] F)
    (L : ((E × E) [⋀^ι]→L[ℝ] F) →L[ℝ] G) (x x' : E) (hd : DifferentiableAt ℝ Ω (x, x')) :
    HasFDerivAt (fun y => L (Ω (x, y))) (L.comp ((fderiv ℝ Ω (x, x')).comp (ContinuousLinearMap.inr ℝ E E))) x' :=
  L.hasFDerivAt.comp x' (hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_right x x'))

lemma min_pow_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    min r r⁻¹ ^ (n + 2) * r ^ n ≤ min r r⁻¹ ∧ min r r⁻¹ ^ (n + 2) * r ^ (n + 1) ≤ min r r⁻¹ := by
  rcases le_total r 1 with h1 | h1
  · have hm : min r r⁻¹ = r := min_eq_left (h1.trans ((one_le_inv₀ hr).2 h1))
    rw [hm, ← pow_add, ← pow_add]
    exact ⟨pow_le_of_le_one hr.le h1 (by omega), pow_le_of_le_one hr.le h1 (by omega)⟩
  · have hm : min r r⁻¹ = r⁻¹ := min_eq_right ((inv_le_one₀ hr).2 h1 |>.trans h1)
    have hi : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    have e1 : r⁻¹ ^ (n + 2) * r ^ n = r⁻¹ ^ 2 := by
      rw [pow_add, mul_comm (r⁻¹ ^ n), mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    have e2 : r⁻¹ ^ (n + 2) * r ^ (n + 1) = r⁻¹ := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_comm _ r⁻¹, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
    rw [hm, e1, e2]
    refine ⟨?_, le_rfl⟩
    rw [pow_two]
    exact mul_le_of_le_one_left (inv_nonneg.2 hr.le) ((inv_le_one₀ hr).2 h1)

end ArtinGaloisProofs.OmegaLeibnizReindex
