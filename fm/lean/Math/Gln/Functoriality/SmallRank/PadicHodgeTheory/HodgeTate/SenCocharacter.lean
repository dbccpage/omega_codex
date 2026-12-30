import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open scoped TensorProduct Matrix Classical
open Finset PadicHodge MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]
def ec (g : Γ p) : ℂ_[p]ˣ := Units.map (io (p := p)).toMonoidHom (epsL g)
theorem embedding_cyclotomic_zpow (g : Γ p) (i : ℤ) : io ((epsL g ^ i : (Qp p)ˣ) : Qp p) = (ec g ^ i : ℂ_[p]ˣ) := by
  rw [ec, ← map_zpow]; rfl
theorem prod_wt {σ : Type} [Fintype σ] (t : ℂ_[p]ˣ) (w : σ → ℤ) (z : σ → ℂ_[p]) (m : σ →₀ ℕ) :
    ∏ s, ((t ^ w s : ℂ_[p]ˣ) * z s) ^ m s = (t ^ ∑ s, m s * w s : ℂ_[p]ˣ) * ∏ s, z s ^ m s := by
  have : ∀ (s : Finset σ) (f : σ → ℤ), t ^ (∑ i ∈ s, f i) = ∏ i ∈ s, t ^ f i := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
  rw [this, Units.coe_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  rw [mul_pow, mul_comm (m s : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
theorem poly_graded (hT : T.Tate p) {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    (y : σ → H → ℂ_[p]) (w : σ → ℤ)
    (hy : ∀ (g : H) s u, σC g (y s (g⁻¹ * u)) = (ec g.1 ^ w s : ℂ_[p]ˣ) * y s u) (q : MvPolynomial σ ℂ_[p])
    (hq : ∀ u, eval (y · u) q = 0) (t : ℂ_[p]ˣ) : eval (fun s => (t ^ w s : ℂ_[p]ˣ) * y s 1) q = 0 := by
  let W : q.support → ℤ := fun m => ∑ s, m.1 s * w s
  let Y : q.support → H → ℂ_[p] := fun m u => ∏ s, y s u ^ m.1 s
  have := mr Y H (fun g => if h : g ∈ H then AddMonoidHom.mk' (fun F u => σC g (F ((⟨g, h⟩ : H)⁻¹ * u)))
      (fun _ _ => by ext; simp) else 0)
    (fun g hg c v => by ext; simp [hg]) (fun g m => (ec g ^ W m : ℂ_[p]ˣ)) (fun _ _ => Units.ne_zero _)
    (fun g hg m => by
      ext u
      simp only [dif_pos hg, AddMonoidHom.mk'_apply, Y, map_prod, map_pow, hy ⟨g, hg⟩, prod_wt]; rfl)
    (LinearMap.ker (Fintype.linearCombination ℂ_[p] fun m => (t ^ W m : ℂ_[p]ˣ) * Y m 1))
    (fun c m₀ h1 h2 h3 => by
      have z : ∀ m, W m ≠ W m₀ → c m = 0 := fun m hm => (hT H ho _).2 (W m₀ - W m) (sub_ne_zero.2 hm.symm)
        fun g hg => by
          change _ = io _ * _
          rw [embedding_cyclotomic_zpow, zpow_sub, Units.val_mul, mul_right_comm, Units.eq_mul_inv_iff_mul_eq, h3 g hg, mul_comm]
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply, sum_congr rfl (g := fun m =>
        (t ^ W m₀ : ℂ_[p]ˣ) * (c m • Y m) 1) fun m _ => by
          by_cases h : W m = W m₀
          · rw [h]; simp [mul_left_comm]
          · simp [z m h], ← mul_sum, ← Finset.sum_apply, h2]; simp) (fun m => q.coeff m) (by
    funext u
    have := hq u
    rw [eval_eq', ← sum_coe_sort] at this
    simpa [Finset.sum_apply, Y] using this)
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
  rw [eval_eq', ← sum_coe_sort]
  simpa only [prod_wt, smul_eq_mul] using this
theorem fix_fld (hX : T.Trans p) {n} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ u ∈ H, (ρ u).val.map g = (ρ u).val := by
  obtain ⟨X, hX1⟩ := hX.lat n H ρ h
  obtain ⟨E, ρ', -, e1, e2⟩ := hX.fld n H _ ⟨h.1, fun a ha b hb => by simp [h.2.1 a ha b hb, mul_assoc],
    (continuousOn_const.mul h.2.2).mul continuousOn_const⟩ hX1 ⊥ inferInstance
  refine ⟨E.fixingSubgroup ⊓ ⨅ z : Fin n × Fin n, MulAction.stabilizer _ (X.val z.1 z.2), ?_, fun g hg u hu => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact E.fixingSubgroup_isOpen.inter (isOpen_iInter_of_finite fun _ => open_stab _)
  · have a : X.val.map g = X.val := by ext i j; exact Subgroup.mem_iInf.1 hg.2 (i, j)
    have b : (X * ρ u * X⁻¹).val.map g = (X * ρ u * X⁻¹).val := by
      rw [← e2 u hu]; ext i j
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 _ ((ρ' u).val i j).2.1
    have c := congrArg (fun Z : Matrix _ _ _ => Z.map g) (show (X * ρ u * X⁻¹).val * X.val = X.val * (ρ u).val by simp)
    simp only [Matrix.map_mul, a, b] at c
    exact X.isUnit.mul_left_cancel (c.symm.trans (by simp))
theorem eigen (hT : T.Tate p) (hX : T.Trans p) {n} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) {M}
    (h1 : HasHT H ρ 1 M) (h2 : M.card = n) : ∃ (a : Fin n → ℤ) (A : GL (Fin n) ℂ_[p]) (U : Subgroup (Γ p)),
    IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ univ.val.map a = M ∧ ∀ g ∈ U, ∀ u ∈ U, ∀ i j,
      σC g ((A⁻¹.val * (ρ (g⁻¹ * u)).val.map io) i j) =
        (ec g ^ a i : ℂ_[p]ˣ) * (A⁻¹.val * (ρ u).val.map io) i j := by
  obtain ⟨a, A, U, u1, u2, u3, u4⟩ := ht_basis hT h.1 h1 h2
  obtain ⟨U', v1, v2⟩ := fix_fld hX h
  refine ⟨a, A, U ⊓ U', u1.inter v1, inf_le_left.trans u2, u3, fun g hg u hu i j => ?_⟩
  have m := H.mul_mem (H.inv_mem (u2 hg.1)) (u2 hu.1)
  have e1 : ((ρ (g⁻¹ * u)).val.map io).map (σC g) = (ρ (g⁻¹ * u)).val.map io := by
    conv_rhs => rw [← v2 g hg.2 _ m]
    ext; exact galois_action_embedding_comm _ _
  have e2 : (ρ u).val = (ρ g).val * (ρ (g⁻¹ * u)).val := by
    rw [← Units.val_mul, ← h.2.1 _ (u2 hg.1) _ m, mul_inv_cancel_left]
  have e3 : A⁻¹.val.map (σC g) = Matrix.diagonal (fun i => io ((epsL g ^ a i : (Qp p)ˣ) : Qp p)) * A⁻¹.val *
      (ρ g).val.map io := by
    have k : A⁻¹.val.map (σC g) * A.val.map (σC g) = 1 := by rw [← Matrix.map_mul]; simp
    have k2 := mul_eq_one_comm.1 (show A⁻¹.val * (ρ g).val.map io * A.val.map (σC g) * Matrix.diagonal _ = 1 by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Matrix.map _ _), u4 g hg.1]; simp)
    rw [← one_mul (Matrix.map _ _), ← k2]
    simp only [mul_assoc, mul_eq_one_comm.1 k, mul_one]
  rw [← Matrix.map_apply (f := σC g), Matrix.map_mul, e1, e3, e2, Matrix.map_mul, mul_assoc, mul_assoc,
    Matrix.diagonal_mul, embedding_cyclotomic_zpow]
theorem descend {τ : Type} [Finite τ] (z : τ → ℂ_[p]) :
    ∃ x : τ → Qp p, ∀ P : MvPolynomial τ (Qp p), aeval z P = 0 → eval x P = 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (RingHom.ker (aeval z : MvPolynomial τ (Qp p) →ₐ[Qp p] ℂ_[p]))
    (RingHom.ker_ne_top _)
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
  exact ⟨x, fun P hP => by simpa using (mem_vanishingIdeal_singleton_iff _ _).1 (hle hP)⟩
theorem senL (hT : T.Tate p) (hX : T.Trans p) {n n'} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p n'}
    (h : IsRepL H ρ) (h' : IsRepL H ρ') {M M'} (h1 : HasHT H ρ 1 M) (h2 : M.card = n) (h1' : HasHT H ρ' 1 M')
    (h2' : M'.card = n') : ∃ (A B : Matrix (Fin n) (Fin n) (Qp p)) (a : Fin n → ℤ)
      (A' B' : Matrix (Fin n') (Fin n') (Qp p)) (a' : Fin n' → ℤ), A * B = 1 ∧ univ.val.map a = M ∧ A' * B' = 1 ∧
      univ.val.map a' = M' ∧ ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) →
        ∀ q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n' × Fin n')) (Qp p), (∀ u ∈ U, u ∈ H →
          eval (Sum.elim (fun x => (ρ u).val x.1 x.2) fun x => (ρ' u).val x.1 x.2) q = 0) →
        eval (Sum.elim (fun x => (A * Matrix.diagonal (fun i => (p : Qp p) ^ a i) * B) x.1 x.2)
          fun x => (A' * Matrix.diagonal (fun i => (p : Qp p) ^ a' i) * B') x.1 x.2) q = 0 := by
  obtain ⟨a, A, V, v1, v2, v3, v4⟩ := eigen hT hX h h1 h2
  obtain ⟨a', A', V', v1', -, v3', v4'⟩ := eigen hT hX h' h1' h2'
  let σ := (Fin n × Fin n) ⊕ (Fin n' × Fin n')
  let z : σ ⊕ σ → ℂ_[p] := Sum.elim (Sum.elim (fun x => A.val x.1 x.2) fun x => A'.val x.1 x.2)
    (Sum.elim (fun x => A⁻¹.val x.1 x.2) fun x => A'⁻¹.val x.1 x.2)
  obtain ⟨x, hx⟩ := descend z
  let R := MvPolynomial (σ ⊕ σ) (Qp p)
  let gA : Matrix (Fin n) (Fin n) R := .of fun i j => X (.inl (.inl (i, j)))
  let gB : Matrix (Fin n) (Fin n) R := .of fun i j => X (.inr (.inl (i, j)))
  let gA' : Matrix (Fin n') (Fin n') R := .of fun i j => X (.inl (.inr (i, j)))
  let gB' : Matrix (Fin n') (Fin n') R := .of fun i j => X (.inr (.inr (i, j)))
  have zA : gA.map (aeval z) = A.val := by ext; simp [gA, z]
  have zB : gB.map (aeval z) = A⁻¹.val := by ext; simp [gB, z]
  have zA' : gA'.map (aeval z) = A'.val := by ext; simp [gA', z]
  have zB' : gB'.map (aeval z) = A'⁻¹.val := by ext; simp [gB', z]
  have one : ∀ {m} (X Y : Matrix (Fin m) (Fin m) R), X.map (aeval z) * Y.map (aeval z) = 1 →
      X.map (eval x) * Y.map (eval x) = 1 := fun X Y e => by
    ext i j
    have := hx ((X * Y - 1) i j) (by
      rw [← Matrix.map_apply (f := aeval z), Matrix.map_sub _ (map_sub _), Matrix.map_mul, e]; simp)
    rw [← Matrix.map_apply (f := eval x), Matrix.map_sub _ (map_sub _), Matrix.map_mul] at this
    simpa [sub_eq_zero] using this
  refine ⟨gA.map (eval x), gB.map (eval x), a, gA'.map (eval x), gB'.map (eval x), a', one _ _ (by simp [zA, zB]),
    v3, one _ _ (by simp [zA', zB']), v3', fun U hU q hq => ?_⟩
  let f : σ → R := Sum.elim (fun y => (gA * Matrix.diagonal (fun i => (C ((p : Qp p) ^ a i) : R)) * gB) y.1 y.2)
    fun y => (gA' * Matrix.diagonal (fun i => (C ((p : Qp p) ^ a' i) : R)) * gB') y.1 y.2
  have key : aeval z (aeval f q) = 0 := by
    let K := U ⊓ V ⊓ V'
    let g : σ → MvPolynomial σ ℂ_[p] := Sum.elim (fun y => ∑ k, C (A.val y.1 k) * X (.inl (k, y.2)))
      fun y => ∑ k, C (A'.val y.1 k) * X (.inr (k, y.2))
    have ev : ∀ (Y : Matrix (Fin n) (Fin n) ℂ_[p]) (Y' : Matrix (Fin n') (Fin n') ℂ_[p]),
        eval (Sum.elim (fun y => Y y.1 y.2) fun y => Y' y.1 y.2) (eval₂ (C.comp io) g q) =
          eval₂ io (Sum.elim (fun y => (A.val * Y) y.1 y.2) fun y => (A'.val * Y') y.1 y.2) q := fun Y Y' => by
      rw [eval₂_comp_left]
      congr 1
      · ext; simp
      · ext (y | y) <;> simp [g, Matrix.mul_apply]
    have p0 : (p : ℂ_[p]) ≠ 0 := p_ne_zero
    have := poly_graded hT (H := K) ((hU.inter v1).inter v1')
      (fun s u => Sum.elim (fun y => (A⁻¹.val * (ρ u).val.map io) y.1 y.2)
        (fun y => (A'⁻¹.val * (ρ' u).val.map io) y.1 y.2) s) (Sum.elim (fun y => a y.1) fun y => a' y.1)
      (fun g s u => by
        rcases s with s | s
        exacts [v4 g g.2.1.2 u u.2.1.2 _ _, v4' g g.2.2 u u.2.2 _ _]) (eval₂ (C.comp io) g q)
      (fun u => by
        refine (ev _ _).trans ?_
        simp only [Units.mul_inv_cancel_left]
        rw [← map_zero io, ← hq u u.2.1.1 (v2 u.2.1.2), eval₂_comp]
        congr 1
        ext (y | y) <;> rfl) (Units.mk0 p p0)
    have r1 : ρ 1 = 1 := by simpa using h.2.1 1 H.one_mem 1 H.one_mem
    have r2 : ρ' 1 = 1 := by simpa using h'.2.1 1 H.one_mem 1 H.one_mem
    have t2 : eval (Sum.elim (fun y => (Matrix.diagonal (fun i => (p : ℂ_[p]) ^ a i) * A⁻¹.val) y.1 y.2)
        fun y => (Matrix.diagonal (fun i => (p : ℂ_[p]) ^ a' i) * A'⁻¹.val) y.1 y.2) (eval₂ (C.comp io) g q) = 0 := by
      refine Eq.trans (congrArg (fun F => eval F _) (funext fun y => ?_)) this
      rcases y with y | y <;> simp [r1, r2]
    rw [← t2, comp_aeval_apply, ev, aeval_def]
    congr 1
    ext (y | y) <;> simp only [f, Sum.elim_inl, Sum.elim_inr] <;>
      rw [← Matrix.map_apply (f := aeval z), Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)] <;>
      simp [zA, zB, zA', zB', mul_assoc]
  rw [← hx _ key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [comp_aeval_apply]
  congr 2
  ext (y | y) <;> simp only [f, Sum.elim_inl, Sum.elim_inr] <;>
    rw [← Matrix.map_apply (f := aeval x), Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)] <;>
    simp <;> rfl
end WeilDeligneTheory.S
