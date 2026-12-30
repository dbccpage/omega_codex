import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.BigCell
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup.HighestWeightExistence₂
noncomputable section
namespace UnitaryBaseChange.UClH
variable {n d : ℕ}

theorem const_mem (c : ℂ) : (fun _ : GL (Fin n) ℂ => c) ∈ RegularFunctionsGL₂ n := (RegularFunctionsGL₂ n).algebraMap_mem c

theorem det_mem {ι : Type} [Fintype ι] [DecidableEq ι] {M : GL (Fin n) ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, (fun g => M g i j) ∈ RegularFunctionsGL₂ n) : (fun g => (M g).det) ∈ RegularFunctionsGL₂ n := by
  have e : (fun g => (M g).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, (fun g => M g (σ i) i) := by
    ext g
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [e]
  exact sum_mem fun σ _ => mul_mem (const_mem _) (prod_mem fun i _ => h _ _)

theorem inv_mem (a b : Fin n) : (fun g : GL (Fin n) ℂ => (g⁻¹).val a b) ∈ RegularFunctionsGL₂ n := by
  have e : (fun g : GL (Fin n) ℂ => (g⁻¹).val a b) =
      (fun g => (g.val.det)⁻¹) * fun g => (g.val.updateRow b (Pi.single a 1)).det := by
    ext g
    simp only [Pi.mul_apply, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply, Ring.inverse_eq_inv']
  rw [e]
  refine mul_mem det_inv_mem_regularFunctions (det_mem fun i j => ?_)
  by_cases hi : i = b
  · subst hi
    simpa using const_mem _
  · simpa [Matrix.updateRow_ne hi] using co_mem i j

theorem ev_mem {σ : Type} (c : GL (Fin n) ℂ → σ → ℂ) (hc : ∀ p, (fun g => c g p) ∈ RegularFunctionsGL₂ n)
    (P : MvPolynomial σ ℂ) : (fun g => MvPolynomial.eval (c g) P) ∈ RegularFunctionsGL₂ n := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const_mem a
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hp (hc i)

theorem power_mem_aux {c : GL (Fin n) ℂ → ℂ} (h : c ∈ RegularFunctionsGL₂ n) (N : ℕ) : (fun g => c g ^ N) ∈ RegularFunctionsGL₂ n := by
  induction N with
  | zero => simpa using const_mem 1
  | succ m hm =>
    simp only [pow_succ]
    exact mul_mem hm h

theorem reg_comp {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : UnitaryTraceComparison.Wt.Alg ξ) (k : GL (Fin n) ℂ → GL (Fin n) ℂ)
    (h1 : ∀ a b, (fun g => (k g).val a b) ∈ RegularFunctionsGL₂ n) (h2 : (fun g => ((k g).val.det)⁻¹) ∈ RegularFunctionsGL₂ n) (i j : Fin d) :
    (fun g => ξ (k g) i j) ∈ RegularFunctionsGL₂ n := by
  obtain ⟨N, P, hP⟩ := h
  have m1 := ev_mem (fun g (p : Fin n × Fin n) => (k g).val p.1 p.2) (fun p => h1 p.1 p.2) (P i j)
  have m2 := power_mem_aux h2 N
  have m3 := mul_mem m1 m2
  have e : ∀ g, ξ (k g) i j = MvPolynomial.eval (fun p : Fin n × Fin n => (k g).val p.1 p.2) (P i j) *
      ((k g).val.det)⁻¹ ^ N := fun g => by
    have hd : (k g).val.det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (k g).isUnit)
    rw [← hP (k g) i j, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd), mul_one]
  have e' : (fun g => ξ (k g) i j) = _ := funext e
  rw [e']
  exact m3

theorem alg_of_mem {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : ∀ i j, (fun g => ξ g i j) ∈ RegularFunctionsGL₂ n) : UnitaryTraceComparison.Wt.Alg ξ := by
  have hm : ∀ i j, ∃ N, IsRegularWithDetPower N fun g => ξ g i j := fun i j => exists_isRegularWithDetPower_of_mem (h i j)
  choose N hN using hm
  have hN' : ∀ i j, IsRegularWithDetPower (∑ p : Fin d × Fin d, N p.1 p.2) fun g => ξ g i j := fun i j =>
    (hN i j).mono (Finset.single_le_sum (f := fun p : Fin d × Fin d => N p.1 p.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j)))
  choose P hP using hN'
  exact ⟨_, P, fun g i j => hP i j g⟩

def W (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix Fin.rev id

theorem W_mul (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : (W n * M) i j = M i.rev j := by
  simp [Matrix.mul_apply, W, Matrix.one_apply]

theorem mul_W (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : (M * W n) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · have : W n j.rev j = 1 := by
      show (1 : Matrix (Fin n) (Fin n) ℂ) j.rev.rev j = 1
      rw [Fin.rev_rev]
      exact Matrix.one_apply_eq j
    rw [this, mul_one]
  · intro b _ hb
    have : b.rev ≠ j := fun e => hb (by rw [← e, Fin.rev_rev])
    simp [W, this]
  · simp

theorem W_W : W n * W n = 1 := by
  ext i j
  rw [W_mul]
  simp [W, Matrix.one_apply]

def wG (n : ℕ) : GL (Fin n) ℂ := ⟨W n, W n, W_W, W_W⟩

theorem wG_inv_eq_self : (wG n)⁻¹ = wG n := rfl

def nu (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ where
  toFun g := wG n * (gT g)⁻¹ * (wG n)⁻¹
  map_one' := by
    have : gT (1 : GL (Fin n) ℂ) = 1 := by ext1; simp
    simp [this]
  map_mul' g h := by rw [glTranspose_mul₂]; group

theorem nu_def (g : GL (Fin n) ℂ) : nu n g = wG n * (gT g)⁻¹ * (wG n)⁻¹ := rfl

theorem nu_apply (g : GL (Fin n) ℂ) (i j : Fin n) : (nu n g).val i j = (g⁻¹).val j.rev i.rev := by
  have : (nu n g).val = W n * ((g⁻¹).val)ᵀ * W n := rfl
  rw [this, mul_W, W_mul]
  rfl

theorem nu_nu (g : GL (Fin n) ℂ) : nu n (nu n g) = g := by
  ext i j
  rw [nu_apply, ← map_inv, nu_apply]
  simp

theorem nu_det (g : GL (Fin n) ℂ) : ((nu n g).val.det)⁻¹ = g.val.det := by
  have h1 : (nu n g).val.det = ((gT g)⁻¹).val.det := Matrix.det_units_conj _ _
  have h2 : ((gT g)⁻¹).val.det * g.val.det = 1 := by
    have : ((gT g)⁻¹).val = ((g⁻¹).val)ᵀ := rfl
    rw [this, Matrix.det_transpose, ← Matrix.det_mul]
    simp
  rw [h1]
  exact inv_eq_of_mul_eq_one_right h2

theorem tri_inv (b : GL (Fin n) ℂ) (hb : b.val.BlockTriangular id) :
    (b⁻¹).val.BlockTriangular id ∧ ∀ i, (b⁻¹).val i i = (b.val i i)⁻¹ := by
  have := b.invertible
  have h1 : (b⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hb
  refine ⟨h1, fun i => eq_inv_of_mul_eq_one_right ?_⟩
  have : (b.val * (b⁻¹).val) i i = 1 := by simp
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
  · exact this
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hb h, zero_mul]
    · rw [h1 h, mul_zero]
  · simp

theorem isHighestWeight_comp_nu {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    DefiniteUnitaryGroup.IsHighestWeightRep (fun i => - a i.rev) (ξ.comp (nu n)) := by
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  refine ⟨alg_of_mem fun i j => reg_comp hA (nu n) (fun a b => ?_) ?_ i j,
    ⟨hi.1, fun U hU => hi.2 U fun g y hy => ?_⟩, v, hv0, fun b hb => ?_⟩
  · simp only [nu_apply]
    exact inv_mem _ _
  · simp only [nu_det]
    exact det_mem co_mem
  · have := hU (nu n g) y hy
    simpa [nu_nu] using this
  · obtain ⟨t1, t2⟩ := tri_inv b hb
    have h1 : (nu n b).val.BlockTriangular id := fun i j hij => by
      rw [nu_apply]
      exact t1 (Fin.rev_lt_rev.2 hij)
    have h2 := hv (nu n b) h1
    rw [MonoidHom.comp_apply, h2]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [nu_apply, t2, Fin.revPerm_apply, Fin.rev_rev, zpow_neg, inv_zpow]
end UnitaryBaseChange.UClH
end
end
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryBaseChange.UClH
variable {n d d' : ℕ}

def sG (s : ℂ ≃+* ℂ) (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map s.toRingHom

theorem conjGL_val_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) (i j : Fin n) : (sG s n g).val i j = s (g.val i j) := rfl

theorem conjGL_symm_apply_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) : sG s.symm n (sG s n g) = g := by
  ext i j
  simp [conjGL_val_apply]

theorem conjGL_apply_symm_apply (s : ℂ ≃+* ℂ) (g : GL (Fin n) ℂ) : sG s n (sG s.symm n g) = g := by
  ext i j
  simp [conjGL_val_apply]

def sRep (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) : GL (Fin n) ℂ →* Mat d ℂ :=
  ((s.toRingHom.mapMatrix : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d) (Fin d) ℂ) : _ →* _).comp (ξ.comp (sG s.symm n))

theorem sRep_apply (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (g) : sRep s ξ g = (ξ (sG s.symm n g)).map s := rfl

theorem conjRep_conjGL (s : ℂ ≃+* ℂ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (g) : sRep s ξ (sG s n g) = (ξ g).map s := by
  rw [sRep_apply, conjGL_symm_apply_apply]

theorem map_mv (s : ℂ ≃+* ℂ) (M : Mat d ℂ) (x : Fin d → ℂ) : M.map s *ᵥ (s ∘ x) = s ∘ (M *ᵥ x) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem s_alg (s : ℂ ≃+* ℂ) {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : UnitaryTraceComparison.Wt.Alg ξ) : UnitaryTraceComparison.Wt.Alg (sRep s ξ) := by
  obtain ⟨N, P, hP⟩ := h
  refine ⟨N, fun i j => MvPolynomial.map s.toRingHom (P i j), fun g i j => ?_⟩
  have h1 := congrArg s (hP (sG s.symm n g) i j)
  have h2 : s (sG s.symm n g).val.det = g.val.det := by
    have := RingHom.map_det s.toRingHom (sG s.symm n g).val
    refine this.trans (congrArg Matrix.det ?_)
    ext a b
    simp [conjGL_val_apply]
  have h3 : s (MvPolynomial.eval (fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2) (P i j)) =
      MvPolynomial.eval (fun p : Fin n × Fin n => g.val p.1 p.2) (MvPolynomial.map s.toRingHom (P i j)) := by
    rw [MvPolynomial.eval_map]
    have e : (fun p : Fin n × Fin n => g.val p.1 p.2) = s.toRingHom ∘ fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2 := by
      ext p
      simp [conjGL_val_apply]
    have e2 := MvPolynomial.eval₂_comp_left s.toRingHom (RingHom.id ℂ)
      (fun p : Fin n × Fin n => (sG s.symm n g).val p.1 p.2) (P i j)
    rw [MvPolynomial.eval₂_id, RingHom.comp_id] at e2
    rw [e]
    exact e2
  rw [map_mul, map_pow, h2, h3] at h1
  exact h1

theorem s_irr (s : ℂ ≃+* ℂ) {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : WeilDeligneTheory.Irred ξ) : WeilDeligneTheory.Irred (sRep s ξ) := by
  refine ⟨h.1, fun U hU => ?_⟩
  let U' : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {x | (s ∘ x) ∈ U}
      add_mem' := fun {a b} ha hb => by
        have e : (s ∘ (a + b)) = (s ∘ a) + (s ∘ b) := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.add_mem ha hb
      zero_mem' := by
        have e : (s ∘ (0 : Fin d → ℂ)) = 0 := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.zero_mem
      smul_mem' := fun c x hx => by
        have e : (s ∘ (c • x)) = s c • (s ∘ x) := by ext i; simp
        rw [Set.mem_ofPred_eq, e]
        exact U.smul_mem _ hx }
  have hinv : ∀ g, ∀ x ∈ U', ξ g *ᵥ x ∈ U' := fun g x hx => by
    have := hU (sG s n g) _ hx
    rw [conjRep_conjGL, map_mv] at this
    exact this
  have hb : ∀ u : Fin d → ℂ, s ∘ (s.symm ∘ u) = u := fun u => by ext i; simp
  rcases h.2 U' hinv with h0 | h1
  · left
    refine eq_bot_iff.2 fun u hu => ?_
    have h2 : (s.symm ∘ u) ∈ U' := by
      show s ∘ (s.symm ∘ u) ∈ U
      rwa [hb]
    rw [h0, Submodule.mem_bot] at h2
    have := hb u
    rw [h2] at this
    rw [Submodule.mem_bot, ← this]
    ext i
    simp
  · right
    refine eq_top_iff.2 fun u _ => ?_
    have h2 : (s.symm ∘ u) ∈ U' := by rw [h1]; exact Submodule.mem_top
    have h3 : s ∘ (s.symm ∘ u) ∈ U := h2
    rwa [hb] at h3

theorem isHighestWeight_conjRep (s : ℂ ≃+* ℂ) {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : DefiniteUnitaryGroup.IsHighestWeightRep a (sRep s ξ) := by
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  refine ⟨s_alg s hA, s_irr s hi, s ∘ v, fun e => hv0 ?_, fun b hb => ?_⟩
  · ext i
    have := congrFun e i
    simpa using this
  · have h1 : (sG s.symm n b).val.BlockTriangular id := fun i j hij => by
      rw [conjGL_val_apply, hb hij, map_zero]
    rw [sRep_apply, map_mv, hv _ h1]
    ext i
    simp [conjGL_val_apply, map_prod, map_zpow₀]

theorem per_i {Γ : Type} {ρ : GL (Fin n) ℂ →* Mat d ℂ} (R : GL (Fin n) ℂ →* GL (Fin n) ℂ)
    {ξ' : GL (Fin n) ℂ →* Mat d' ℂ} {a' : Fin n → ℤ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a' (ρ.comp R)) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a' ξ')
    (f f' : Γ → GL (Fin n) ℂ) (C : GL (Fin n) ℂ) (hf : ∀ x, f x = C * R (f' x) * C⁻¹) :
    ∃ (K : Matrix (Fin d') (Fin d) ℂ) (K' : Matrix (Fin d) (Fin d') ℂ), K * K' = 1 ∧ K' * K = 1 ∧
      ∀ x, K * ρ (f x) = ξ' (f' x) * K := by
  obtain ⟨T, T', e1, e2, e3⟩ := iso_of_same_highestWeight h h'
  have c1 : ρ C⁻¹ * ρ C = 1 := by rw [← map_mul]; simp
  have c2 : ρ C * ρ C⁻¹ = 1 := by rw [← map_mul]; simp
  refine ⟨T * ρ C⁻¹, ρ C * T', ?_, ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ρ C⁻¹), c1, Matrix.one_mul, e1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T', e2, Matrix.one_mul, c2]
  · have e4 := e3 (f' x)
    rw [MonoidHom.comp_apply] at e4
    rw [hf, map_mul, map_mul, Matrix.mul_assoc T, ← Matrix.mul_assoc (ρ C⁻¹), ← Matrix.mul_assoc (ρ C⁻¹), c1,
      Matrix.one_mul, ← Matrix.mul_assoc T, e4, Matrix.mul_assoc]
end UnitaryBaseChange.UClH
end
end
