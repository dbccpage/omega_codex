import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Defs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset
section
variable {R S ι ι' ι'' n : Type} [CommRing R] [CommRing S] [Fintype ι] [Fintype ι'] [Fintype n] [DecidableEq n] {m : ℕ}
def pu (τ : Fin m → ι → R) (s : Fin m → ι) : R := ∏ j, τ j (s j)
def tn (M : Fin m → Matrix ι' ι R) : Matrix (Fin m → ι') (Fin m → ι) R := of fun s s' => ∏ j, M j (s j) (s' j)
omit [Fintype ι'] in
theorem tn_mulVec_pu (M : Fin m → Matrix ι' ι R) (τ) : tn M *ᵥ pu τ = pu fun j => M j *ᵥ τ j := funext fun s => by
  simp only [mulVec, dotProduct, tn, pu, of_apply, ← prod_mul_distrib, prod_univ_sum, Fintype.piFinset_univ]
omit [Fintype ι] in
theorem kroneckerFamily_mul₂ (M : Fin m → Matrix ι'' ι' R) (N : Fin m → Matrix ι' ι R) : tn M * tn N = tn fun j => M j * N j := Matrix.ext fun s s' => congrFun (tn_mulVec_pu M fun j i => N j i (s' j)) s
def WedgePureTensorSpan (a b : Fin m → n → R) : Submodule R ((Fin m → n × n) → R) := .span R {t | ∃ w : Fin m → n → R, (∀ j, b j ⬝ᵥ w j = 0) ∧ t = pu fun j => wg (a j) (w j)}
variable {a b : Fin m → n → R} {t : (Fin m → n × n) → R}
omit [Fintype ι] in
theorem tn_mulVec_eq_prod_smul_tn_mulVec (h : t ∈ WedgePureTensorSpan a b) {M N : Fin m → Matrix ι (n × n) R} (c : Fin m → R) (e : ∀ j w, b j ⬝ᵥ w = 0 → M j *ᵥ wg (a j) w = c j • N j *ᵥ wg (a j) w) : tn M *ᵥ t = (∏ j, c j) • tn N *ᵥ t :=
  LinearMap.eqOn_span (f := (tn M).mulVecLin) (g := (∏ j, c j) • (tn N).mulVecLin) (by
    rintro _ ⟨w, o, rfl⟩
    exact funext fun s => by simp [tn_mulVec_pu, e _ _ (o _), pu, prod_mul_distrib]) h
theorem kroneckerFamily_one₂ [DecidableEq ι] : tn (fun _ : Fin m => (1 : Matrix ι ι R)) = 1 := Matrix.ext fun s s' => by simp [tn, one_apply, prod_ite_zero, funext_iff]
def ContractionMatrix (u : n → R) : Matrix n (n × n) R := of fun l i => if i.2 = l then u i.1 else 0
def WedgeMatrix₂ (u : n → R) : Matrix (n × n) n R := of fun i l => wg u (Pi.single l 1) i
theorem contractionMatrix_mulVec_wedge (u x w : n → R) : ContractionMatrix u *ᵥ wg x w = (u ⬝ᵥ x) • w - (u ⬝ᵥ w) • x := funext fun l => by
  simp [ContractionMatrix, wg, mulVec, dotProduct, Fintype.sum_prod_type, mul_sub, sum_mul, mul_assoc]
theorem wm_mulVec_eq_wg (u w : n → R) : WedgeMatrix₂ u *ᵥ w = wg u w := funext fun l => by simp [WedgeMatrix₂, wg, mulVec, dotProduct, Pi.single_apply, mul_sub, mul_comm]
theorem map_mem_Pu_of_smul_mem [IsDomain R] {k : Type} [Field k] (ε : R →+* k) {q : R} (q0 : q ≠ 0) (h : q • t ∈ WedgePureTensorSpan a b) (z : ∀ j, b j ⬝ᵥ a j = 0) (o : ∀ j, ε ∘ a j ≠ 0 ∧ ε ∘ b j ≠ 0) : ε ∘ t ∈ WedgePureTensorSpan (ε ∘ a ·) (ε ∘ b ·) := by
  choose i hi using fun j => Function.ne_iff.1 (o j).1
  choose l hl using fun j => Function.ne_iff.1 (o j).2
  let w := fun j (s : n × n) => (b j (l j) • 1 - vecMulVec (Pi.single (l j) 1) (b j)) *ᵥ fun r => ContractionMatrix (Pi.single (i j) 1) r s
  have e := tn_mulVec_eq_prod_smul_tn_mulVec h (M := fun j => WedgeMatrix₂ (a j) * ((b j (l j) • 1 - vecMulVec (Pi.single (l j) 1) (b j)) * ContractionMatrix (Pi.single (i j) (1 : R)))) (N := fun _ => 1) (fun j => a j (i j) * b j (l j)) fun j w o => by
    simp only [← mulVec_mulVec, contractionMatrix_mulVec_wedge, wm_mulVec_eq_wg, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, o, z]
    exact funext fun s => by simp [wg]; ring
  rw [kroneckerFamily_one₂, one_mulVec, mulVec_smul, smul_comm, (smul_right_injective _ q0).eq_iff] at e
  refine (Submodule.smul_mem_iff _ (prod_ne_zero_iff.2 fun j (_ : j ∈ univ) => mul_ne_zero (hi j) (hl j))).1 (Set.mem_of_eq_of_mem (funext fun s => ?_)
    (sum_mem fun s' (_ : s' ∈ univ) => Submodule.smul_mem _ (ε (t s')) (Submodule.subset_span ⟨fun j => ε ∘ w j (s' j), fun j => ?_, rfl⟩)))
  · refine .trans (by simp) ((congrArg ε (congrFun e s)).symm.trans ?_)
    simp only [mulVec, dotProduct, map_sum, map_mul, tn, of_apply, map_prod, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pu, mul_comm (ε (t _))]
    exact sum_congr rfl fun s' _ => congrArg (· * ε (t s')) (prod_congr rfl fun j _ => (congrArg ε (congrFun (wm_mulVec_eq_wg (a j) (w j (s' j))) (s j))).trans (by simp only [wg, map_sub, map_mul]; rfl))
  rw [← RingHom.map_dotProduct, dotProduct_mulVec, vecMul_sub, vecMul_smul, vecMul_one, vecMul_vecMulVec, dotProduct_single_one, sub_self, zero_dotProduct, map_zero]
end
variable {k I n : Type} [Field k] [Infinite k] [Fintype n] [DecidableEq n] {m D : ℕ}
theorem hp_two {F G : MvPolynomial I k} (f : F.IsHomogeneous D) (l : D ≤ m) {ξ η : I → k} (h : ∀ t : k, F.eval (ξ + t • η) = (-t) ^ m * G.eval (ξ + t • η)) : F.eval η = (-1) ^ m * 0 ^ (m - D) * G.eval ξ := by
  have ev (F : MvPolynomial I k) (ξ η : I → k) : ∃ p : Polynomial k, ∀ t, p.eval t = F.eval (ξ + t • η) := ⟨MvPolynomial.aeval (fun i => .C (ξ i) + .X * .C (η i)) F, fun t => by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.coe_aeval_eq_eval]; exact congrArg (MvPolynomial.aeval · F) (funext fun i => by simp [mul_comm t])⟩
  obtain ⟨p, hp⟩ := ev F η ξ
  obtain ⟨g, hg⟩ := ev G ξ η
  have : p.reflect p.natDegree = ((-1) ^ m * .X ^ (m - D) * g) * .X ^ p.natDegree := Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t (o : t ≠ 0) => by
    let := invertibleOfNonzero (inv_ne_zero o)
    have r := Polynomial.eval₂_reflect_mul_pow (.id k) t⁻¹ _ p le_rfl
    have e := h t
    rw [show ξ + t • η = t • (η + t⁻¹ • ξ) by simp [o, add_comm], show F.eval (t • (η + t⁻¹ • ξ)) = t ^ D * F.eval (η + t⁻¹ • ξ) by
      simp only [MvPolynomial.eval_eq, mul_sum, Pi.smul_apply (t), smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
      exact sum_congr rfl fun d i => by rw [← f.degree_eq_sum_deg_support i]; ring, ← hp, show t • (η + t⁻¹ • ξ) = ξ + t • η by simp [o, add_comm], ← hg] at e
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
    simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ o)] at r
    simp only [Set.mem_setOf, r, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, add_tsub_cancel_left]
    exact congrArg (· * _) (mul_left_cancel₀ (pow_ne_zero D o) (e.trans (by ring))))
  have := congrArg (·.coeff (0 + p.natDegree)) this
  simp only [Polynomial.coeff_mul_X_pow] at this
  simpa [Polynomial.coeff_reflect, Polynomial.coeff_zero_eq_eval_zero, hp, hg] using this
variable {α β : Fin m → (I → k) →ₗ[k] n → k} {T : (Fin m → n × n) → MvPolynomial I k} (al : ∀ j x, β j x ⬝ᵥ α j x = 0) (hT : ∀ s, (T s).IsHomogeneous D) (l : D ≤ m)
  (sl : ∀ x, (∀ j, α j x ≠ 0) → (fun s => (T s).eval x) ∈ WedgePureTensorSpan (α · x) (β · x))
include al
omit [Infinite k] [DecidableEq n] in
theorem dotProduct_antisymm (j x y) : β j x ⬝ᵥ α j y = -(β j y ⬝ᵥ α j x) := by simpa [al, add_eq_zero_iff_eq_neg'] using al j (x + y)
include hT l sl
theorem tn_cm_mulVec_eval_eq_smul_swap {x y} (o : ∀ j, β j y ⬝ᵥ α j x ≠ 0) : tn (fun j => ContractionMatrix (β j x)) *ᵥ (fun s => (T s).eval y) = ((-1 : k) ^ m * 0 ^ (m - D)) • tn (fun j => ContractionMatrix (β j y)) *ᵥ fun s => (T s).eval x := funext fun r => by
  have := hp_two (F := ∑ s, .C (tn (fun j => ContractionMatrix (β j x)) r s) * T s) (G := ∑ s, .C (tn (fun j => ContractionMatrix (β j y)) r s) * T s) (ξ := x) (η := y) (.sum _ _ _ fun s _ => (hT s).C_mul _) l fun t => by
    simpa [mulVec, dotProduct] using congrFun (tn_mulVec_eq_prod_smul_tn_mulVec (sl (x + t • y) fun j z => o j (by simpa [al] using congrArg (β j y ⬝ᵥ ·) z)) (M := fun j => ContractionMatrix (β j x)) (N := fun j => ContractionMatrix (β j y)) (fun _ => -t) fun j w e => by
      simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, add_eq_zero_iff_eq_neg] at e
      simp only [contractionMatrix_mulVec_wedge, map_add, map_smul, dotProduct_add, dotProduct_smul, al, e, dotProduct_antisymm al j x y]
      module) r
  simp only [map_sum, map_mul, MvPolynomial.eval_C] at this
  exact this
theorem tensor_eval_transport {x y} (o : ∀ j, β j y ⬝ᵥ α j x ≠ 0) : ((∏ j, β j y ⬝ᵥ α j x) • fun s => (T s).eval y) = (0 : k) ^ (m - D) • tn (fun j => WedgeMatrix₂ (α j y) * ContractionMatrix (β j y)) *ᵥ fun s => (T s).eval x := by
  have := tn_mulVec_eq_prod_smul_tn_mulVec (sl y fun j z => o j (by simp [dotProduct_antisymm al j y x, z])) (M := fun j => WedgeMatrix₂ (α j y) * ContractionMatrix (β j x)) (N := fun _ => 1) (fun j => -1 * β j y ⬝ᵥ α j x) fun j w _ => by
    rw [← mulVec_mulVec, contractionMatrix_mulVec_wedge, wm_mulVec_eq_wg, dotProduct_antisymm al j x y]; exact funext fun s => by simp [wg]; ring
  rwa [kroneckerFamily_one₂, one_mulVec, ← kroneckerFamily_mul₂, ← mulVec_mulVec, tn_cm_mulVec_eval_eq_smul_swap al hT l sl o, mulVec_smul, mulVec_mulVec, kroneckerFamily_mul₂, prod_mul_distrib, Fin.prod_const, mul_smul, mul_smul, (smul_right_injective _ (by simp)).eq_iff, eq_comm] at this
omit l in
theorem triangle_identity (l : D = m) {x y v} (o : ∀ j, β j y ⬝ᵥ α j x ≠ 0 ∧ β j v ⬝ᵥ α j x = 0 ∧ β j v ⬝ᵥ α j y ≠ 0) {ι : Type} {N S : Fin m → Matrix ι (n × n) k}
    (e : ∀ j w, β j x ⬝ᵥ w = 0 → N j *ᵥ wg (α j x) w = S j *ᵥ wg (α j x) (w + (β j v ⬝ᵥ w / β j v ⬝ᵥ α j y) • α j v)) : tn N *ᵥ (fun s => (T s).eval x) = tn S *ᵥ fun s => (T s).eval x := by
  have z1 j : β j (y + v) ⬝ᵥ α j y = β j v ⬝ᵥ α j y := by simp [al]
  have z2 j : β j x ⬝ᵥ α j (y + v) = -(β j y ⬝ᵥ α j x) := by simp [dotProduct_antisymm al j x, (o j).2.1]
  have := tn_mulVec_eq_prod_smul_tn_mulVec (sl x fun j z => (o j).1 (by simp [z])) (M := fun j => S j * (WedgeMatrix₂ (α j x) * ContractionMatrix (β j x) * (WedgeMatrix₂ (α j (y + v)) * ContractionMatrix (β j (y + v)) * (WedgeMatrix₂ (α j y) * ContractionMatrix (β j y))))) (N := N) (fun j => β j y ⬝ᵥ α j x * (β j (y + v) ⬝ᵥ α j y * β j x ⬝ᵥ α j (y + v))) fun j w q => by
    simp only [← mulVec_mulVec, contractionMatrix_mulVec_wedge, wm_mulVec_eq_wg, e j w q, z1, z2, dotProduct_sub, dotProduct_smul, al, q]
    simp only [map_add, add_dotProduct, (o j).2.1, dotProduct_antisymm al j x y, ← mulVec_smul]
    exact congrArg _ (funext fun s => by have := (o j).2.2; simp [wg]; field_simp; ring)
  have h {x y} o := (tensor_eval_transport al hT l.le sl (x := x) (y := y) o).symm
  simp only [l, Nat.sub_self, pow_zero, one_smul] at h
  rwa [← kroneckerFamily_mul₂, ← mulVec_mulVec, ← kroneckerFamily_mul₂ (fun j => WedgeMatrix₂ (α j x) * ContractionMatrix (β j x)), ← kroneckerFamily_mul₂ _ (fun j => WedgeMatrix₂ (α j y) * ContractionMatrix (β j y)), ← mulVec_mulVec, ← mulVec_mulVec, h fun j => (o j).1, mulVec_smul, h fun j => z1 j ▸ (o j).2.2, mulVec_smul, mulVec_smul, mulVec_smul, h fun j => z2 j ▸ neg_ne_zero.2 (o j).1, mulVec_smul, mulVec_smul, smul_smul, smul_smul, mul_assoc,
    ← prod_mul_distrib, ← prod_mul_distrib, (smul_right_injective _ (prod_ne_zero_iff.2 fun j _ => mul_ne_zero (o j).1 (mul_ne_zero (z1 j ▸ (o j).2.2) (z2 j ▸ neg_ne_zero.2 (o j).1)))).eq_iff, eq_comm] at this
end ProPGrothendieck.MonodromyTensorLemmas.K
