import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.WachModules
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open PadicHodge PadicHodge.Z Ideal
open scoped Matrix

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
section abs
variable {S : Type} [CommRing S] {a b : Type} (I : Ideal S) [IsAdicComplete I S]
theorem contr (T : Matrix a b S →+ Matrix a b S)
    (hT : ∀ k x, (∀ i j, x i j ∈ I ^ k) → ∀ i j, T x i j ∈ I ^ (k + 1)) :
    (∀ E, ∃ W, W = E + T W) ∧ ∀ W, W = T W → W = 0 := by
  refine ⟨fun E => ?_, fun W h => ?_⟩
  · let x : ℕ → Matrix a b S := fun k => Nat.rec 0 (fun _ y => E + T y) k
    have hx : ∀ k i j, (x (k + 1) - x k) i j ∈ I ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have : x (k + 2) - x (k + 1) = T (x (k + 1) - x k) := by
          rw [map_sub]; exact add_sub_add_left_eq_sub _ _ E
        rw [this]; exact hT _ _ ih
    choose L hL using fun i j => prec_seq I (fun k => x k i j) fun k => hx k i j
    refine ⟨Matrix.of L, sub_eq_zero.1 (Matrix.ext fun i j => haus_eq I fun k => ?_)⟩
    have e : Matrix.of L - (E + T (Matrix.of L)) = (Matrix.of L - x (k + 1)) - T (Matrix.of L - x k) := by
      rw [map_sub, show x (k + 1) = E + T (x k) from rfl]; abel
    rw [e]
    exact pow_le_pow_right k.le_succ (sub_mem (hL i j (k + 1)) (hT k _ (fun i j => hL i j k) i j))
  · refine Matrix.ext fun i j => haus_eq I fun k => ?_
    induction k generalizing i j with
    | zero => simp
    | succ k ih => rw [h]; exact hT k _ ih i j
theorem sol_abs [Fintype a] [Fintype b] (φ : S →+* S) (hφ : ∀ x ∈ I, φ x ∈ I) {τ : S} (hτ : τ ∈ I)
    (L : Matrix a a S) (Q : Matrix b b S) :
    (∀ E : Matrix a b S, ∃ W : Matrix a b S, W = E + τ • (L * W.map φ * Q)) ∧
    ∀ W : Matrix a b S, W = τ • (L * W.map φ * Q) → W = 0 :=
  contr I (AddMonoidHom.mk' (fun W : Matrix a b S => τ • (L * W.map φ * Q)) fun x y => by
    rw [Matrix.map_add _ (map_add φ), Matrix.mul_add, Matrix.add_mul, smul_add]) fun k x hx i j => by
    change τ * (L * x.map φ * Q) i j ∈ _
    rw [pow_succ']
    refine mul_mem_mul hτ ?_
    simp only [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem_right _ _ (sum_mem fun m _ =>
      mul_mem_left _ _ (map_mem_pow φ hφ (hx m l)))
end abs

variable {p : ℕ} [Fact p.Prime]
theorem c0_mu : c0 (mu p) ≠ 0 := by rw [mu, coeffZero_teichmuller_sub_one]; exact eps_ne
theorem mu_ne : mu p ≠ 0 := fun h => c0_mu (p := p) (by rw [h, map_zero])
theorem θ_mu : θ p (mu p) = 0 := by rw [mu, map_sub, theta_teichmuller_eq_untilt₂, fl1.ep.1, map_one, sub_self]
theorem mu_J : mu p ∈ J0 p := mem_sup_right θ_mu
theorem mu_mul_q_eq : mu p * qq p = (mu p + 1) ^ p - 1 := by
  have := mul_geom_sum (mu p + 1) p
  rwa [add_sub_cancel_right] at this
theorem φ_mu : φA (mu p) = mu p * qq p := by
  rw [mu_mul_q_eq, mu, map_sub, map_one, frobenius_teichmuller_ainf₂, sub_add_cancel, tiltTeichmuller_pow (ep p ^ p)]
theorem qElement_eq_mul_add_mu_pow : qq p = p * ww p + mu p ^ (p - 1) := by
  refine mul_left_cancel₀ mu_ne ?_
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h1 : p - 1 = r := by omega
  rw [mu_mul_q_eq, add_pow, Finset.sum_range_succ', ww, h1]
  have : Finset.range p = Finset.range (r + 1) := by rw [← hr]
  rw [this, Finset.sum_range_succ, ← hr, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right]
  rw [← pow_succ', ← hr, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have := Nat.mul_div_cancel' (hp.dvd_choose_self (k := i + 1) (by omega) (by omega))
  conv_lhs => rw [← this]
  push_cast; ring
theorem isUnit_ww : IsUnit (ww p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ : ∃ r, p - 1 = r + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
  have := A_complete (p := p)
  rw [ww, hr, Finset.sum_range_succ', add_comm]
  simp only [zero_add, Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one, pow_zero, mul_one]
  exact unit_one_add (J0 p) (sum_mem fun i _ => mul_mem_left _ _ (pow_mem_of_mem _ mu_J _ i.succ_pos))
theorem qq_eq_ww_mul_qt : qq p = ww p * qt p := by
  rw [qt, mul_left_comm, Ring.mul_inverse_cancel _ isUnit_ww, mul_one]
theorem qTilde_eq : qt p = p + mu p ^ (p - 1) * Ring.inverse (ww p) := by
  rw [qt, qElement_eq_mul_add_mu_pow, add_mul, mul_assoc, Ring.mul_inverse_cancel _ isUnit_ww, mul_one]
theorem p1_pos : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
theorem qq_mem_J0 : qq p ∈ J0 p := by
  rw [qElement_eq_mul_add_mu_pow]; exact add_mem (mul_mem_right _ _ p_mem_J) (pow_mem_of_mem _ mu_J _ p1_pos)
theorem reduction_q_eq_pow : c0 (qq p) = c0 (mu p) ^ (p - 1) := by
  rw [qElement_eq_mul_add_mu_pow, map_add, map_mul, c0_p, zero_mul, zero_add, map_pow]
theorem reduction_q_ne_zero : c0 (qq p) ≠ 0 := by rw [reduction_q_eq_pow]; exact pow_ne_zero _ c0_mu
theorem reduction_qTilde_ne_zero : c0 (qt p) ≠ 0 := fun h => reduction_q_ne_zero (p := p) (by rw [qq_eq_ww_mul_qt, map_mul, h, mul_zero])
theorem frobenius_muRoot : φA (mu1 p) = mu p := by rw [mu1, map_sub, map_one, frobenius_teichmuller_ainf₂, mu]
theorem σ_mu (g : Γ p) : Associated (mu p) (σA g (mu p)) := by
  have h := associated_teichmuller_sub_one_mu (σF g (ep p)) (by rw [← map_pow, untilt_σF, fl1.ep.1, map_one]) (fun h =>
    fl1.ep.2 (by
      rw [untilt_σF] at h
      have := congrArg (fun x : PadicComplexIntegers₃ p => σC g⁻¹ x) h
      refine Subtype.ext ?_
      simpa [σO, ← σC_mul, σC_one] using this))
  have := h.map φA
  rw [frobenius_muRoot, map_sub, map_one, frobenius_teichmuller_ainf₂, ← map_pow (σF g), ← galois_teichmuller_ainf] at this
  rw [show σA g (mu p) = σA g (tm (ep p ^ p)) - 1 by rw [mu, map_sub, map_one]]
  exact this.symm
theorem A_reg_pow (a b : Ainf p) (h0 : c0 a ≠ 0) (k : ℕ) (h : a ∣ p ^ k * b) : a ∣ b := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (A_reg a _ h0 (by rwa [pow_succ', mul_assoc] at h))
theorem qTilde_eq_unit_mul_galois (g : Γ p) : ∃ y, IsUnit (1 + mu p ^ (p - 1) * y) ∧
    qt p = (1 + mu p ^ (p - 1) * y) * σA g (qt p) := by
  obtain ⟨u, hu⟩ := σ_mu g
  have e1 : qq p * φA u.val = u.val * σA g (qq p) := by
    refine mul_left_cancel₀ mu_ne ?_
    rw [← mul_assoc, ← φ_mu, ← map_mul, hu, ← σA_φA, φ_mu, map_mul, ← hu, mul_assoc]
  have a1 : Associated (σA g (qq p)) (qq p) := by
    have : Associated (qq p * φA u.val) (u.val * σA g (qq p)) := by rw [e1]
    exact ((associated_isUnit_mul_right_iff u.isUnit).1
      ((associated_mul_isUnit_left_iff (u.isUnit.map φA)).1 this)).symm
  rw [qq_eq_ww_mul_qt, map_mul, associated_isUnit_mul_left_iff (isUnit_ww.map _),
    associated_isUnit_mul_right_iff isUnit_ww] at a1
  obtain ⟨v, hv⟩ := a1
  have e2 : σA g (qt p) = p + mu p ^ (p - 1) * (u.val ^ (p - 1) * σA g (Ring.inverse (ww p))) := by
    rw [qTilde_eq, map_add, map_natCast, map_mul, map_pow, ← hu]; ring
  obtain ⟨y, hy⟩ : mu p ^ (p - 1) ∣ v.val - 1 := A_reg _ _ (by rw [map_pow]; exact pow_ne_zero _ c0_mu)
    ⟨Ring.inverse (ww p) - u.val ^ (p - 1) * σA g (Ring.inverse (ww p)) * v.val, by
      have := qTilde_eq (p := p)
      rw [← hv, e2] at this
      linear_combination this⟩
  have : 1 + mu p ^ (p - 1) * y = v.val := by rw [← hy]; ring
  exact ⟨y, this ▸ v.isUnit, by rw [this, mul_comm, hv]⟩
theorem J_pow_mu (k m : ℕ) : ∃ K, J0 p ^ K ≤ span {(p : Ainf p) ^ k} ⊔ span {mu p ^ m} := by
  refine exists_pow_le_of_le_radical_of_fg ?_ J0_fg
  have h1 : (p : Ainf p) ∈ (span {(p : Ainf p) ^ k} ⊔ span {mu p ^ m}).radical :=
    ⟨k, mem_sup_left (mem_span_singleton_self _)⟩
  have h2 : mu p ∈ (span {(p : Ainf p) ^ k} ⊔ span {mu p ^ m}).radical :=
    ⟨m, mem_sup_right (mem_span_singleton_self _)⟩
  rw [ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
  refine ⟨h1, ?_⟩
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ (c0_mu (p := p))
  obtain ⟨b, a', e⟩ := step_div (x := mu p) (a := tm (pb p) ^ N) (by rwa [map_pow, coeffZero_teichmuller])
  refine (radical_isRadical _) ⟨N, ?_⟩
  rw [e]
  exact add_mem (mul_mem_right _ _ h2) (mul_mem_right _ _ h1)
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z Ideal
open scoped Matrix TensorProduct Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι]
structure IsCyclicDecomposition (e : ι → A) (d : ι → ℤ_[p]) : Prop where
  surj : ∀ a, ∃ z : ι → ℤ_[p], a = ∑ i, z i • e i
  ker : ∀ z : ι → ℤ_[p], ∑ i, z i • e i = 0 ↔ ∀ i, d i ∣ z i
theorem ex_co [Module.Finite ℤ_[p] A] : ∃ (n : ℕ) (e : Fin n → A) (d : Fin n → ℤ_[p]), IsCyclicDecomposition e d := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] A
  obtain ⟨m, bM, bN, j, a, snf⟩ := (LinearMap.ker f).smithNormalForm (Pi.basisFun ℤ_[p] (Fin n))
  have e1 : ∀ z : Fin n → ℤ_[p], ∑ i, z i • f (bM i) = f (∑ i, z i • bM i) := fun z => by simp
  refine ⟨n, fun i => f (bM i), Function.extend j a 0, fun x => ?_, fun z => ⟨fun h i => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hf x
    exact ⟨bM.repr y, by rw [e1, bM.sum_repr]⟩
  · rw [e1] at h
    have h2 := congrArg (fun x : LinearMap.ker f => bM.repr x i) (bN.sum_repr ⟨_, h⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, snf, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    rw [← h2]
    refine Finset.dvd_sum fun l _ => ?_
    split_ifs with h3
    · rw [← h3, j.injective.extend_apply]; exact dvd_mul_left _ _
    · exact dvd_zero _
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨w, hw⟩ := h i
    by_cases h3 : ∃ l, j l = i
    · obtain ⟨l, rfl⟩ := h3
      rw [hw, j.injective.extend_apply, mul_comm, mul_smul, ← map_smul, ← snf, (bN l).2, smul_zero]
    · rw [hw, Function.extend_apply' _ _ _ h3]; simp

abbrev zA : ℤ_[p] →+* Ainf p := algebraMap _ _
theorem padicInt_eq_zero_or_associated_pow (d : ℤ_[p]) : d = 0 ∨ ∃ e : ℕ, Associated (zA d) ((p : Ainf p) ^ e) ∧ Associated d (p ^ e) := by
  by_cases h : d = 0
  · exact .inl h
  have : Associated d (p ^ d.valuation) := by
    conv_lhs => rw [PadicInt.unitCoeff_spec h]
    exact associated_unit_mul_left _ _ (Units.isUnit _)
  exact .inr ⟨_, by simpa using this.map zA, this⟩
theorem d_closed (d : ℤ_[p]) (b : Ainf p) (h : ∀ k, ∃ y, b - zA d * y ∈ J0 p ^ k) : zA d ∣ b := by
  have := A_complete (p := p)
  rcases padicInt_eq_zero_or_associated_pow d with rfl | ⟨e, ⟨u, hu⟩, -⟩
  · rw [haus_eq (J0 p) (x := b) fun k => by simpa using h k]; exact dvd_zero _
  · refine (Dvd.intro _ hu).trans (closed_of (J0 p) _ e (fun k x hx => ?_) b fun k => ?_)
    · rw [ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat] at hx ⊢
      exact (A_Reg (b := tm (pb p)) (by rw [coeffZero_teichmuller]; exact pFlat_ne_zero₇)).mem_pow _ _ _ hx
    · obtain ⟨y, hy⟩ := h k
      exact ⟨u⁻¹.val * y, by rwa [← hu, mul_assoc, Units.mul_inv_cancel_left]⟩
theorem d_reg (d : ℤ_[p]) {β b : Ainf p} (hβ : c0 β ≠ 0) (h : zA d ∣ β * b) : zA d ∣ b := by
  rcases padicInt_eq_zero_or_associated_pow d with rfl | ⟨e, hu, -⟩
  · rw [map_zero, zero_dvd_iff] at h ⊢
    exact (mul_eq_zero.1 h).resolve_left fun e => hβ (by rw [e, map_zero])
  · rw [hu.dvd_iff_dvd_left] at h ⊢
    exact (A_Reg hβ).pow_reg e 1 b (by rwa [pow_one])

variable (e : ι → A)
def tt (b : ι → Ainf p) : A ⊗[ℤ_[p]] Ainf p := ∑ i, e i ⊗ₜ b i
def ss : (ι → Ainf p) →+ AinfWithCoefficients p A where
  toFun b := ∑ i, aR p A (e i) * iR p A (b i)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
theorem ss_apply (b) : ss (p := p) e b = ∑ i, aR p A (e i) * iR p A (b i) := rfl
theorem alg_tt (b) : algebraMap _ (AinfWithCoefficients p A) (tt e b) = ss e b := by simp [tt, ss_apply, alg_tmul]
theorem mul_tensorSum (c b) : iR p A c * ss e b = ss e fun i => c * b i := by
  simp [ss_apply, Finset.mul_sum, mul_left_comm]
theorem mor_R_ss_of_x_eq_self (m : Mor p A A) (hm : ∀ a, m.x a = a) (b) : m.R (ss e b) = ss e fun i => m.f (b i) := by
  simp [ss_apply, Mor.morphism_map_coeff, Mor.morphism_map_ainf, hm]
theorem frobenius_R_ss (b) : (mφ p A).R (ss e b) = ss e fun i => φA (b i) := mor_R_ss_of_x_eq_self e _ (fun _ => rfl) b
theorem ss_zA_eq_aR_sum (z : ι → ℤ_[p]) : ss e (fun i => zA (z i)) = aR p A (∑ i, z i • e i) := by
  simp [ss_apply, ← aR_alg, Algebra.smul_def, mul_comm]
theorem ss_mem_JR_pow {k : ℕ} {b} (h : ∀ i, b i ∈ J0 p ^ k) : ss e b ∈ CompletedAinfIdeal p A ^ k :=
  sum_mem fun i _ => mul_mem_left _ _ (iR_mem_JR_pow (h i))
def IdealCoordinateSubgroup (K : Ideal (Ainf p)) : AddSubgroup (A ⊗[ℤ_[p]] Ainf p) where
  carrier := {x | ∃ b, (∀ i, b i ∈ K) ∧ x = tt e b}
  zero_mem' := ⟨0, by simp, by simp [tt]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun i => add_mem (ha i) (hb i), by simp [tt, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, fun i => neg_mem (ha i), by simp [tt, TensorProduct.tmul_neg]⟩
variable {e} {d : ι → ℤ_[p]} (h : IsCyclicDecomposition e d)
include h
theorem IsCyclicDecomposition.tmul {K : Ideal (Ainf p)} (a : A) {b} (hb : b ∈ K) : a ⊗ₜ b ∈ IdealCoordinateSubgroup e K := by
  obtain ⟨z, rfl⟩ := h.surj a
  exact ⟨fun i => z i • b, fun i => by simp only [Algebra.smul_def]; exact mul_mem_left _ _ hb,
    by simp [tt, TensorProduct.sum_tmul, TensorProduct.smul_tmul]⟩
theorem IsCyclicDecomposition.top (x : A ⊗[ℤ_[p]] Ainf p) : x ∈ IdealCoordinateSubgroup e ⊤ := by
  induction x with
  | zero => exact zero_mem _
  | add x y a b => exact add_mem a b
  | tmul a b => exact h.tmul a trivial
theorem IsCyclicDecomposition.mem_map_includeRight {K : Ideal (Ainf p)} {x : A ⊗[ℤ_[p]] Ainf p}
    (hx : x ∈ K.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A))) : x ∈ IdealCoordinateSubgroup e K := by
  suffices ∀ y, y * x ∈ IdealCoordinateSubgroup e K by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    intro y
    obtain ⟨b, -, rfl⟩ := h.top y
    rw [tt, Finset.sum_mul]
    exact sum_mem fun i _ => by simpa using h.tmul (e i) (mul_mem_left _ (b i) hc)
  | zero => simp
  | add x y _ _ a b => exact fun z => by rw [mul_add]; exact add_mem (a z) (b z)
  | smul c x _ a => exact fun z => by rw [smul_eq_mul, ← mul_assoc]; exact a _
theorem IsCyclicDecomposition.step {k : ℕ} {r : AinfWithCoefficients p A} (hr : r ∈ CompletedAinfIdeal p A ^ k) :
    ∃ b, (∀ i, b i ∈ J0 p ^ k) ∧ r - ss e b ∈ CompletedAinfIdeal p A ^ (k + 1) := by
  obtain ⟨x, hx, e1⟩ := isCpl_algebraMap_JA_JR.dense' hr (k + 1)
  rw [TensorAinfIdeal, ← Ideal.map_pow] at hx
  obtain ⟨b, hb, rfl⟩ := h.mem_map_includeRight hx
  exact ⟨b, hb, by rwa [← alg_tt]⟩
theorem IsCyclicDecomposition.tensorSum_surjective (r : AinfWithCoefficients p A) : ∃ b, r = ss e b := by
  have := A_complete (p := p)
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  choose! F hF using fun k r hr => h.step (k := k) (r := r) hr
  let x : ℕ → ι → Ainf p := fun k => Nat.rec 0 (fun k y => y + F k (r - ss e y)) k
  have hx : ∀ k, r - ss e (x k) ∈ CompletedAinfIdeal p A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (hF k _ ih).2
      rwa [sub_sub, ← map_add] at this
  choose L hL using fun i => prec_seq (J0 p) (fun k => x k i) fun k => by
    simpa [x] using (hF k _ (hx k)).1 i
  refine ⟨L, sub_eq_zero.1 (haus_eq (CompletedAinfIdeal p A) fun k => ?_)⟩
  have := sub_mem (hx k) (ss_mem_JR_pow e (b := L - x k) fun i => hL i k)
  rwa [map_sub, sub_sub_sub_cancel_right] at this
theorem IsCyclicDecomposition.ss_eq_zero_iff_zA_dvd (b : ι → Ainf p) : ss e b = 0 ↔ ∀ i, zA (d i) ∣ b i := by
  refine ⟨fun hb i => d_closed _ _ fun k => ?_, fun hb => Finset.sum_eq_zero fun i _ => ?_⟩
  · have h1 : tt e b ∈ TensorAinfIdeal p A ^ k := isCpl_algebraMap_JA_JR.mem _ _ (by rw [alg_tt, hb]; exact zero_mem _)
    rw [TensorAinfIdeal, ← Ideal.map_pow] at h1
    obtain ⟨b', hb', e1⟩ := h.mem_map_includeRight h1
    let f := Fintype.linearCombination ℤ_[p] e
    have hf : Function.Surjective f := fun a => (h.surj a).imp fun z hz => hz.symm
    let q := Ideal.Quotient.mkₐ ℤ_[p] (span {zA (d i)})
    let g : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Ainf p ⧸ span {zA (d i)} := (Algebra.linearMap _ _).comp (LinearMap.proj i)
    have hg : LinearMap.ker f ≤ LinearMap.ker g := fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 (map_dvd zA ((h.ker z).1 hz i)))
    let l := ((LinearMap.ker f).liftQ g hg).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
    have hl : ∀ z, l (f z) = g z := fun z => by
      simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show (f.quotKerEquivOfSurjective hf).symm (f z) = Submodule.Quotient.mk z from
        (LinearEquiv.symm_apply_eq _).2 (by simp), Submodule.liftQ_apply]
    have hl' : ∀ j, l (e j) = if j = i then 1 else 0 := fun j => by
      have := hl (Pi.single j 1)
      simp only [f, Fintype.linearCombination_apply_single, one_smul] at this
      rw [this]; simp [g, Pi.single_apply, eq_comm]
    have hc : ∀ b, cT (fun _ : Unit => l) q () (tt e b) = q (b i) := fun b => by
      simp [tt, cT_tmul_eq_mul, hl']
    have := (hc b).symm.trans (e1 ▸ hc b')
    obtain ⟨y, hy⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
    exact ⟨y, by rw [← hy, sub_sub_cancel]; exact hb' i⟩
  · obtain ⟨y, hy⟩ := hb i
    have := (h.ker (Pi.single i (d i))).2 fun j => by
      by_cases e : j = i
      · simp [e]
      · simp [e]
    simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [hy, map_mul, ← aR_alg, ← mul_assoc, ← map_mul, mul_comm (e i), ← Algebra.smul_def, this]
    simp
theorem IsCyclicDecomposition.tensorSum_eq_iff (b b' : ι → Ainf p) : ss e b = ss e b' ↔ ∀ i, zA (d i) ∣ b i - b' i := by
  rw [← sub_eq_zero, ← map_sub, h.ss_eq_zero_iff_zA_dvd]; rfl
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z Ideal
open scoped Matrix TensorProduct Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem c0_φ (b : Ainf p) : c0 (φA b) = c0 b ^ p := rfl
theorem φΨ (a : Ainf p) : φA (Ψ 1 a) = a := (Φ_eq 1 _).trans (ΦΨ 1 a)
theorem Ψφ (a : Ainf p) : Ψ 1 (φA a) = a := (congrArg _ (Φ_eq 1 _)).trans (ΨΦ 1 a)
theorem exists_eq_mul_int_of_pow_eq_pow_mul {m x : Fl p} (hm : m ≠ 0) (h : x ^ p = m ^ (p - 1) * x) : ∃ z : ℤ, x = m * z := by
  have : m ∣ x := by
    rcases le_total (nF x) (nF m) with h1 | h1
    · exact (tilt_dvd_iff_nF_le _ _).2 h1
    obtain ⟨y, rfl⟩ := (tilt_dvd_iff_nF_le _ _).2 h1
    have hx : x ≠ 0 := left_ne_zero_of_mul hm
    have : y ^ (p - 1) = 1 := mul_left_cancel₀ (pow_ne_zero p hx) (by
      rw [mul_one]; conv_rhs => rw [h, mul_pow]
      rw [integerTilt_pow_p_eq_pow_pred_mul x]; ring)
    have hy : IsUnit y := (isUnit_pow_iff (p1_pos (p := p)).ne').1 (this ▸ isUnit_one)
    exact hy.mul_right_dvd.2 dvd_rfl
  obtain ⟨y, rfl⟩ := this
  obtain ⟨z, hz⟩ := fix_dom (p := p) (x := y) (mul_left_cancel₀ (pow_ne_zero p hm) (by
    rw [← mul_pow, h, integerTilt_pow_p_eq_pow_pred_mul m]; ring))
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨z, by rw [← hz, map_intCast]⟩
theorem φ_mu_pow (k : ℕ) : φA (mu p ^ k) = qq p ^ k * mu p ^ k := by rw [map_pow, φ_mu]; ring
theorem exists_dvd_sub_mu_pow_of_frobenius_eq (k e : ℕ) (b : Ainf p) (h : (p : Ainf p) ^ e ∣ φA b - qq p ^ k * b) :
    ∃ z, (p : Ainf p) ^ e ∣ b - mu p ^ k * zA z := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    have h1 := (p_dvd_iff _).1 ((dvd_pow_self _ e.succ_ne_zero).trans h)
    rw [map_sub, sub_eq_zero, c0_φ, map_mul, map_pow, reduction_q_eq_pow, ← pow_mul, mul_comm (p - 1), pow_mul] at h1
    obtain ⟨z, hz⟩ := exists_eq_mul_int_of_pow_eq_pow_mul (pow_ne_zero _ c0_mu) h1
    obtain ⟨b', hb⟩ := (p_dvd_iff (b - mu p ^ k * (z : Ainf p))).2 (by
      rw [map_sub, map_mul, map_pow, map_intCast, hz, sub_self])
    have e1 : φA b - qq p ^ k * b = p * (φA b' - qq p ^ k * b') := by
      rw [sub_eq_iff_eq_add.1 hb]
      simp only [map_add, map_mul, map_natCast, map_intCast, φ_mu_pow]; ring
    rw [e1, pow_succ', mul_dvd_mul_iff_left p_ne_A] at h
    obtain ⟨z', y, hy⟩ := ih b' h
    exact ⟨z + p * z', y, by
      rw [map_add, map_mul, map_intCast, map_natCast]; linear_combination hb + p * hy⟩
theorem inv_d (k : ℕ) (d : ℤ_[p]) (b : Ainf p) (h : zA d ∣ φA b - qq p ^ k * b) :
    ∃ z, zA d ∣ b - mu p ^ k * zA z := by
  rcases padicInt_eq_zero_or_associated_pow d with rfl | ⟨e, hu, -⟩
  · rw [map_zero, zero_dvd_iff] at h
    obtain ⟨y, rfl⟩ := A_closed (mu p ^ k) b (by rw [map_pow]; exact pow_ne_zero _ c0_mu) fun e => by
      obtain ⟨z, y, hy⟩ := exists_dvd_sub_mu_pow_of_frobenius_eq k e b (h ▸ dvd_zero _)
      rw [sub_eq_iff_eq_add'.1 hy]
      exact add_mem (mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _)))
        (mem_sup_right (mul_mem_right _ _ (pow_mem_pow p_mem_J e)))
    have hq : qq p ≠ 0 := fun e => reduction_q_ne_zero (p := p) (by rw [e, map_zero])
    obtain ⟨z, rfl⟩ := ai.fix y (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hq) (pow_ne_zero k mu_ne)) (by
      rw [map_mul, φ_mu_pow] at h; linear_combination h))
    exact ⟨z, by simp⟩
  · simp only [hu.dvd_iff_dvd_left] at h ⊢
    exact exists_dvd_sub_mu_pow_of_frobenius_eq k e b h
theorem mu_nonunit : ¬ IsUnit (c0 (mu p)) := fun h =>
  one_notMem_J ((J0 p).eq_top_iff_one.1 (eq_top_of_isUnit_mem _ mu_J ((A_unit _).2 h)))
theorem pow_dvd_of_mu_dvd_sub (e : ℕ) (z : ℤ_[p]) (x : Ainf p) (h : mu p ∣ zA z - p ^ e * x) : (p : ℤ_[p]) ^ e ∣ z := by
  induction e generalizing z with
  | zero => simp
  | succ e ih =>
    have : (p : ℤ_[p]) ∣ z := by
      by_contra hz
      have hu : IsUnit z := by
        by_contra h2
        exact hz (mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ h2))
      have := map_dvd c0 h
      rw [map_sub, map_mul, map_pow, c0_p, zero_pow e.succ_ne_zero, zero_mul, sub_zero] at this
      exact mu_nonunit (isUnit_of_dvd_unit this ((hu.map zA).map c0))
    obtain ⟨z', rfl⟩ := this
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih z' (A_reg _ _ c0_mu ?_))
    convert h using 1
    rw [map_mul, map_natCast]; ring
theorem mu_d (d z : ℤ_[p]) (y : Ainf p) (h : zA d ∣ zA z - mu p * y) : d ∣ z := by
  rcases padicInt_eq_zero_or_associated_pow d with rfl | ⟨e, hu, hu'⟩
  · rw [map_zero, zero_dvd_iff, sub_eq_zero] at h
    have := padicInt_isAdicComplete_span_p (p := p)
    rw [haus_dvd (p : ℤ_[p]) (x := z) fun e => pow_dvd_of_mu_dvd_sub e z 0 ⟨y, by simpa using h⟩]
  · rw [hu.dvd_iff_dvd_left] at h
    obtain ⟨x, hx⟩ := h
    exact hu'.dvd.trans (pow_dvd_of_mu_dvd_sub e z x ⟨y, by linear_combination hx⟩)

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
abbrev μR (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : AinfWithCoefficients p A := iR p A (mu p)
abbrev qR (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : AinfWithCoefficients p A := iR p A (qq p)
abbrev fR (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : AinfWithCoefficients p A →+* AinfWithCoefficients p A := (mφ p A).R
abbrev gR (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : AinfWithCoefficients p A →+* AinfWithCoefficients p A := (mσ A g).R
theorem fR_i (b) : fR p A (iR p A b) = iR p A (φA b) := Mor.morphism_map_ainf _ _
theorem fR_a (a) : fR p A (aR p A a) = aR p A a := Mor.morphism_map_coeff _ _
theorem galois_ainfInclusion (g : Γ p) (b) : gR A g (iR p A b) = iR p A (σA g b) := Mor.morphism_map_ainf _ _
theorem galois_coeffInclusion (g : Γ p) (a) : gR A g (aR p A a) = aR p A a := Mor.morphism_map_coeff _ _
theorem fR_mu : fR p A (μR p A) = μR p A * qR p A := by rw [fR_i, φ_mu, map_mul]
theorem JR_pow_le_p_pow_add_mu_pow (k m : ℕ) : ∃ K, ∀ r ∈ CompletedAinfIdeal p A ^ K, ∃ x y, r = (p : AinfWithCoefficients p A) ^ k * x + μR p A ^ m * y := by
  obtain ⟨K, hK⟩ := J_pow_mu (p := p) k m
  refine ⟨K, fun r hr => ?_⟩
  rw [← Ideal.map_pow] at hr
  have := Ideal.map_mono (f := iR p A) hK hr
  rw [Ideal.map_sup, map_span, map_span, Set.image_singleton, Set.image_singleton, Submodule.mem_sup] at this
  obtain ⟨_, h1, _, h2, rfl⟩ := this
  obtain ⟨x, rfl⟩ := mem_span_singleton.1 h1
  obtain ⟨y, rfl⟩ := mem_span_singleton.1 h2
  exact ⟨x, y, by simp⟩
theorem mu_mem_definingIdeal : μR p A ∈ CompletedAinfIdeal p A := mem_map_of_mem _ mu_J
theorem isAdicComplete_coeffAinf : IsAdicComplete (CompletedAinfIdeal p A) (AinfWithCoefficients p A) := isCpl_algebraMap_JA_JR.complete

variable [Module.Finite ℤ_[p] A]
theorem mem_nonZeroDivisors_of_coeff_ne_zero {β : Ainf p} (hβ : c0 β ≠ 0) : iR p A β ∈ nonZeroDivisors (AinfWithCoefficients p A) := by
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A)
  refine mem_nonZeroDivisors_iff_left.2 fun r hr => ?_
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
  rw [mul_tensorSum, h.ss_eq_zero_iff_zA_dvd] at hr
  exact (h.ss_eq_zero_iff_zA_dvd b).2 fun i => d_reg _ hβ (hr i)
theorem mu_pow_mem_nonZeroDivisors (k : ℕ) : μR p A ^ k ∈ nonZeroDivisors (AinfWithCoefficients p A) := pow_mem (mem_nonZeroDivisors_of_coeff_ne_zero c0_mu) k
theorem qR_pow_mem_nonZeroDivisors (k : ℕ) : qR p A ^ k ∈ nonZeroDivisors (AinfWithCoefficients p A) := pow_mem (mem_nonZeroDivisors_of_coeff_ne_zero reduction_q_ne_zero) k
theorem R_inv (k : ℕ) (r : AinfWithCoefficients p A) (hr : fR p A r = qR p A ^ k * r) : ∃ a, r = μR p A ^ k * aR p A a := by
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A)
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
  rw [frobenius_R_ss, ← map_pow, mul_tensorSum, h.tensorSum_eq_iff] at hr
  choose z hz using fun i => inv_d k _ _ (hr i)
  exact ⟨_, by rw [← ss_zA_eq_aR_sum e z, ← map_pow, mul_tensorSum, h.tensorSum_eq_iff]; exact hz⟩
theorem eq_zero_of_aR_eq_mu_mul (a : A) (y : AinfWithCoefficients p A) (hr : aR p A a = μR p A * y) : a = 0 := by
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A)
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective y
  obtain ⟨z, rfl⟩ := h.surj a
  rw [← ss_zA_eq_aR_sum, mul_tensorSum, h.tensorSum_eq_iff] at hr
  exact (h.ker z).2 fun i => mu_d _ _ _ (hr i)
theorem coeffInclusion_injective : Function.Injective (aR p A) :=
  (injective_iff_map_eq_zero _).2 fun a h => eq_zero_of_aR_eq_mu_mul a 0 (by rw [h, mul_zero])
theorem fR_bij : Function.Bijective (fR p A) := by
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A)
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
    rw [frobenius_R_ss, h.ss_eq_zero_iff_zA_dvd] at hr
    refine (h.ss_eq_zero_iff_zA_dvd b).2 fun i => ?_
    have := map_dvd (Ψ 1) (hr i)
    rwa [Ψφ, ← φA.commutes, Ψφ] at this
  · obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
    exact ⟨ss e fun i => Ψ 1 (b i), by simp only [frobenius_R_ss, φΨ]⟩
theorem R_cont (r : AinfWithCoefficients p A) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, gR A g r - r ∈ CompletedAinfIdeal p A ^ k := by
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A)
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
  obtain ⟨U, h1, h2⟩ := open_fin fun i => A_cont (b i) k
  exact ⟨U, h1, fun g hg => by
    rw [mor_R_ss_of_x_eq_self e _ (fun _ => rfl), ← map_sub]; exact ss_mem_JR_pow e fun i => h2 g hg i⟩
section
variable {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (f : A →ₐ[ℤ_[p]] A') (hf : Function.Surjective f)
omit [Module.Finite ℤ_[p] A] in
theorem mx_R_ss {ι : Type} [Fintype ι] (e : ι → A) (b) : (mx f).R (ss e b) = ss (fun i => f (e i)) b := by
  simp only [ss_apply, map_sum, map_mul, Mor.morphism_map_coeff, Mor.morphism_map_ainf]; rfl
include hf
theorem fin_of : Module.Finite ℤ_[p] A' := .of_surjective f.toLinearMap hf
theorem mx_R_surjective : Function.Surjective (mx f).R := fun r => by
  have := fin_of f hf
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A')
  obtain ⟨b, rfl⟩ := h.tensorSum_surjective r
  choose e' he using fun i => hf (e i)
  exact ⟨ss e' b, by simp only [mx_R_ss, he]⟩
theorem mem_map_ker_of_mx_R_eq_zero (r : AinfWithCoefficients p A) (hr : (mx f).R r = 0) : r ∈ (RingHom.ker f).map (aR p A) := by
  have := fin_of f hf
  obtain ⟨n, e, d, h⟩ := ex_co (p := p) (A := A')
  choose e' he using fun i => hf (e i)
  obtain ⟨m, e0, d0, h0⟩ := ex_co (p := p) (A := A)
  obtain ⟨c, rfl⟩ := h0.tensorSum_surjective r
  choose z hz using fun j => h.surj (f (e0 j))
  have h1 : ss e0 c - ss e' (∑ j, fun i => c j * zA (z j i)) ∈ (RingHom.ker f).map (aR p A) := by
    rw [map_sum, ss_apply, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [← mul_tensorSum, ss_zA_eq_aR_sum, mul_comm (iR p A _), ← sub_mul, ← map_sub]
    exact mul_mem_right _ _ (mem_map_of_mem _ (by simp [RingHom.mem_ker, hz, he]))
  generalize (∑ j, fun i => c j * zA (z j i)) = b at h1
  have h2 : (RingHom.ker f).map (aR p A) ≤ RingHom.ker (mx f).R := map_le_iff_le_comap.2 fun a ha => by
    rw [mem_comap, RingHom.mem_ker, Mor.morphism_map_coeff]
    exact (congrArg _ ha).trans (map_zero _)
  have h3 := h2 h1
  rw [RingHom.mem_ker, map_sub, hr, zero_sub, neg_eq_zero, mx_R_ss] at h3
  simp only [he, h.ss_eq_zero_iff_zA_dvd] at h3
  rw [← sub_add_cancel (ss e0 c) (ss e' b)]
  refine add_mem h1 (ss_apply e' b ▸ sum_mem fun i _ => ?_)
  obtain ⟨y, hy⟩ := h3 i
  have := (h.ker (Pi.single i (d i))).2 fun j => by
    by_cases e : j = i
    · simp [e]
    · simp [e]
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [hy, map_mul, ← aR_alg, ← mul_assoc, ← map_mul, mul_comm (e' i), ← Algebra.smul_def]
  exact mul_mem_right _ _ (mem_map_of_mem _ (by rw [RingHom.mem_ker, map_smul, he, this]))
end
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z Ideal BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
section abs
variable {S : Type} [CommRing S] {n n' : ℕ} (φ : S →+* S) (q : S) (r : ℕ)
  (P : Matrix (Fin n) (Fin n) S) (P' : Matrix (Fin n') (Fin n') S)
theorem smul_matrix_map {T a b : Type} [CommRing T] (f : S →+* T) (c : S) (M : Matrix a b S) :
    (c • M).map f = f c • M.map f := Matrix.ext fun _ _ => map_mul f _ _
theorem matrix_one_map_ringHom {T : Type} [CommRing T] (f : S →+* T) : (1 : Matrix (Fin n) (Fin n) S).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)
def Sv : Prop := (∀ E : Matrix (Fin n) (Fin n') S, ∃ W : Matrix (Fin n) (Fin n') S,
    W * P' = E * P' + q ^ r • (P * W.map φ)) ∧
  ∀ W : Matrix (Fin n) (Fin n') S, W * P' = q ^ r • (P * W.map φ) → W = 0
variable {φ q r P P'}
theorem frobeniusEquationUniquelySolvable_of (I : Ideal S) [IsAdicComplete I S] (hφ : ∀ x ∈ I, φ x ∈ I) {τ t : S} (hτ : τ ∈ I)
    (ht : t ∈ nonZeroDivisors S) (e : q ^ r = τ * t) {Q} (h : P' * Q = t • 1) : Sv φ q r P P' := by
  obtain ⟨h1, h2⟩ := sol_abs I φ hφ hτ P Q
  refine ⟨fun E => (h1 E).imp fun W hW => ?_, fun W hW => h2 W (smul_cancel ht ?_)⟩
  · conv_lhs => rw [hW]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc _ Q, swap ht h, e, mul_smul]; simp
  · rw [smul_smul, mul_comm t, ← e, ← Matrix.smul_mul, ← hW, Matrix.mul_assoc, h]; simp
theorem Sv.ex (H : Sv φ q r P P') {μ : S} (hμ : φ μ = μ * q) (U E : Matrix (Fin n) (Fin n') S)
    (h : P * U.map φ - U * P' = μ ^ r • (E * P')) :
    ∃ W : Matrix (Fin n) (Fin n') S, (U + μ ^ r • W) * P' = P * (U + μ ^ r • W).map φ := by
  obtain ⟨W, hW⟩ := H.1 E
  refine ⟨W, ?_⟩
  rw [Matrix.map_add _ (map_add φ), smul_matrix_map, Matrix.add_mul, Matrix.smul_mul, hW, smul_add, ← h, Matrix.mul_add,
    map_pow, hμ, mul_pow, mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  abel
theorem Sv.uq (H : Sv φ q r P P') {μ : S} (hμ : φ μ = μ * q) (hn : μ ^ r ∈ nonZeroDivisors S)
    {U U' W : Matrix (Fin n) (Fin n') S} (h : U * P' = P * U.map φ) (h' : U' * P' = P * U'.map φ)
    (e : U - U' = μ ^ r • W) : U = U' := by
  have : W = 0 := H.2 W (smul_cancel hn (by
    rw [← Matrix.smul_mul, ← e, Matrix.sub_mul, h, h', ← Matrix.mul_sub, ← Matrix.map_sub _ (map_sub φ), e, smul_matrix_map,
      map_pow, hμ, mul_pow, mul_smul, Matrix.mul_smul, Matrix.mul_smul]))
  rwa [this, smul_zero, sub_eq_zero] at e
theorem right_cancel {t : S} (ht : t ∈ nonZeroDivisors S) {Q} (h : P' * Q = t • 1)
    {X Y : Matrix (Fin n) (Fin n') S} (e : X * P' = Y * P') : X = Y := smul_cancel ht (by
  have := congrArg (· * Q) e
  simpa only [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one] using this)
def HasScaledRightInverse (t : S) (P : Matrix (Fin n) (Fin n) S) : Prop := ∃ Q, P * Q = t • (1 : Matrix (Fin n) (Fin n) S)
theorem HasScaledRightInverse.of_dvd {t t' : S} (h : HasScaledRightInverse t P) (e : t ∣ t') : HasScaledRightInverse t' P := by
  obtain ⟨Q, h⟩ := h
  obtain ⟨c, rfl⟩ := e
  exact ⟨c • Q, by rw [Matrix.mul_smul, h, smul_smul, mul_comm]⟩
theorem HasScaledRightInverse.map {T : Type} [CommRing T] (f : S →+* T) {t : S} (h : HasScaledRightInverse t P) : HasScaledRightInverse (f t) (P.map f) :=
  h.elim fun Q h => ⟨Q.map f, by rw [← Matrix.map_mul, h, smul_matrix_map, matrix_one_map_ringHom]⟩
theorem HasScaledRightInverse.mul_unit {t : S} (h : HasScaledRightInverse t P) {G} (hG : IsUnit G) : HasScaledRightInverse t (P * G) := by
  obtain ⟨Q, h⟩ := h
  obtain ⟨G, rfl⟩ := hG
  exact ⟨G⁻¹.val * Q, by rw [Matrix.mul_assoc, Units.mul_inv_cancel_left, h]⟩
theorem HasScaledRightInverse.unit_mul {t : S} (h : HasScaledRightInverse t P) {G} (hG : IsUnit G) : HasScaledRightInverse t (G * P) := by
  obtain ⟨Q, h⟩ := h
  obtain ⟨G, rfl⟩ := hG
  exact ⟨Q * G⁻¹.val, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h]; simp⟩
theorem unit_one_add_smul (I : Ideal S) [IsAdicComplete I S] {t : S} (ht : t ∈ I)
    (W : Matrix (Fin n) (Fin n) S) : IsUnit (1 + t • W) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_smul]
  exact add_assoc (1 : S) _ _ ▸ unit_one_add I (add_mem (mul_mem_left _ _ ht)
    (mul_mem_left _ _ (pow_mem_of_mem _ ht 2 two_pos)))
theorem pow_sub_dvd {a b c : S} (h : c ∣ a - b) (k : ℕ) : c ∣ a ^ k - b ^ k := h.trans (sub_dvd_pow_sub_pow a b k)
end abs

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n n' h : ℕ}
theorem f_aM {a b : Type} (c : Matrix a b A) : (c.map (aR p A)).map (fR p A) = c.map (aR p A) :=
  Matrix.ext fun _ _ => fR_a _
theorem g_aM {a b : Type} (g : Γ p) (c : Matrix a b A) : (c.map (aR p A)).map (gR A g) = c.map (aR p A) :=
  Matrix.ext fun _ _ => galois_coeffInclusion g _
theorem g_f {a b : Type} (g : Γ p) (c : Matrix a b (AinfWithCoefficients p A)) :
    (c.map (fR p A)).map (gR A g) = (c.map (gR A g)).map (fR p A) := Matrix.ext fun _ _ => σR_φR g _
theorem a_unit (X : GL (Fin n) A) : IsUnit (X.val.map (aR p A)) := X.isUnit.map (aR p A).mapMatrix
theorem hasScaledRightInverse_diagonal_pow {S : Type} [CommRing S] (t : S) {μ : Fin n → ℕ} (hμ : ∀ j, μ j ≤ h) :
    HasScaledRightInverse (t ^ h) (Matrix.diagonal fun j => t ^ μ j) :=
  ⟨Matrix.diagonal fun j => t ^ (h - μ j), by
    rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1; funext j; rw [← pow_add, Nat.add_sub_cancel' (hμ j)]⟩
theorem dv_qR_pow_Pm (X : GL (Fin n) A) {μ : Fin n → ℕ} (hμ : ∀ j, μ j ≤ h) : HasScaledRightInverse (qR p A ^ h) (WachFrobeniusMatrix (p := p) X μ) :=
  ((hasScaledRightInverse_diagonal_pow _ hμ).unit_mul (a_unit X)).of_dvd (pow_dvd_pow_of_dvd (map_dvd _ (Dvd.intro_left _ qq_eq_ww_mul_qt.symm)) h)
theorem galois_q_dvd_q (g : Γ p) : gR A g (qR p A) ∣ qR p A := by
  rw [galois_ainfInclusion]
  refine map_dvd _ ?_
  obtain ⟨y, -, e⟩ := qTilde_eq_unit_mul_galois g
  rw [qq_eq_ww_mul_qt, map_mul, (isUnit_ww.map _).mul_left_dvd]
  exact (Dvd.intro_left _ e.symm).mul_left _
theorem g_mu (g : Γ p) : Associated (μR p A) (gR A g (μR p A)) := by rw [galois_ainfInclusion]; exact (σ_mu g).map _
theorem HasScaledRightInverse.gq {P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (qR p A ^ h) P) (g : Γ p) :
    HasScaledRightInverse (qR p A ^ h) (P.map (gR A g)) :=
  (H.map _).of_dvd (by rw [map_pow]; exact pow_dvd_pow_of_dvd (galois_q_dvd_q g) h)
theorem HasScaledRightInverse.gm {P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) P) (g : Γ p) :
    HasScaledRightInverse (μR p A ^ h) (P.map (gR A g)) :=
  (H.map _).of_dvd (by rw [map_pow]; exact pow_dvd_pow_of_dvd (g_mu g).symm.dvd h)
theorem g_smul {a b : Type} (g : Γ p) (k : ℕ) (W : Matrix a b (AinfWithCoefficients p A)) :
    ∃ W', (μR p A ^ k • W).map (gR A g) = μR p A ^ k • W' := by
  obtain ⟨u, hu⟩ := g_mu (A := A) g
  exact ⟨u.val ^ k • W.map (gR A g), by rw [smul_matrix_map, map_pow, ← hu, mul_pow, mul_smul]⟩
theorem G_unit (W : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) : IsUnit (1 + μR p A ^ (p - 1) • W) :=
  have := isAdicComplete_coeffAinf (p := p) (A := A)
  unit_one_add_smul (CompletedAinfIdeal p A) (pow_mem_of_mem _ mu_mem_definingIdeal _ p1_pos) W

variable [Module.Finite ℤ_[p] A]
theorem sol (hh : h + 2 ≤ p) (P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) {P' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)}
    (H : HasScaledRightInverse (qR p A ^ h) P') : Sv (fR p A) (qR p A) (p - 1) P P' := by
  obtain ⟨Q, hQ⟩ := H
  have := isAdicComplete_coeffAinf (p := p) (A := A)
  exact frobeniusEquationUniquelySolvable_of (CompletedAinfIdeal p A) (fun x hx => by simpa using (mφ p A).R_mem (k := 1) (by simpa using hx))
    (τ := qR p A ^ (p - 1 - h)) (pow_mem_of_mem _ (mem_map_of_mem _ qq_mem_J0) _ (by omega)) (qR_pow_mem_nonZeroDivisors h)
    (by rw [← pow_add]; congr 1; omega) hQ
theorem M_inv {a b : Type} (k : ℕ) (N : Matrix a b (AinfWithCoefficients p A)) (e : N.map (fR p A) = qR p A ^ k • N) :
    ∃ c : Matrix a b A, N = μR p A ^ k • c.map (aR p A) := by
  choose c hc using fun i j => R_inv k (N i j) (congrFun (congrFun e i) j)
  exact ⟨Matrix.of c, Matrix.ext hc⟩
theorem quot {Y P : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) Y) (e : Y.map (fR p A) = Y * P)
    {N : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)} (e' : N.map (fR p A) = N * P) :
    ∃ c : Matrix (Fin n) (Fin n') A, c.map (aR p A) * Y = N := by
  obtain ⟨V, hV⟩ := H
  have h1 : P * V.map (fR p A) = qR p A ^ h • V := left_cancel (mu_pow_mem_nonZeroDivisors h) hV (by
    rw [← Matrix.mul_assoc, ← e, ← Matrix.map_mul, hV, smul_matrix_map, matrix_one_map_ringHom, Matrix.mul_smul, hV, smul_smul, map_pow,
      fR_mu, mul_pow, mul_comm])
  obtain ⟨c, hc⟩ := M_inv h (N * V) (by rw [Matrix.map_mul, e', Matrix.mul_assoc, h1, Matrix.mul_smul])
  exact ⟨c, smul_cancel (mu_pow_mem_nonZeroDivisors h) (by
    rw [← Matrix.smul_mul, ← hc, Matrix.mul_assoc, swap (mu_pow_mem_nonZeroDivisors h) hV]; simp)⟩
theorem a_cancel {Y : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) Y)
    {c c' : Matrix (Fin n) (Fin n') A} (e : c.map (aR p A) * Y = c'.map (aR p A) * Y) : c = c' :=
  H.elim fun _ hV => Matrix.map_injective coeffInclusion_injective (right_cancel (mu_pow_mem_nonZeroDivisors h) hV e)
variable {X : GL (Fin n) A} {X' : GL (Fin n') A} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ}
  {ρ : Γ p → GL (Fin n) A} {ρ' : Γ p → GL (Fin n') A} {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
  {Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)}
omit [Module.Finite ℤ_[p] A] in
theorem g_phi {P} (e : Y.map (fR p A) = Y * P) (g : Γ p) :
    (Y.map (gR A g)).map (fR p A) = Y.map (gR A g) * P.map (gR A g) := by rw [← g_f, e, Matrix.map_mul]
theorem G_eq (H : IsFontaineLaffaille h X μ ρ Y) {g : Γ p} {c : Matrix (Fin n) (Fin n) A} {G}
    (e : c.map (aR p A) * Y.map (gR A g) = Y * G) : G * (WachFrobeniusMatrix X μ).map (gR A g) = WachFrobeniusMatrix X μ * G.map (fR p A) := by
  obtain ⟨V, hV⟩ := H.inv
  refine left_cancel (mu_pow_mem_nonZeroDivisors h) hV ?_
  rw [← Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, ← H.phi, ← Matrix.map_mul, ← e, Matrix.map_mul, f_aM,
    g_phi H.phi, Matrix.mul_assoc]
theorem mor (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) (H' : IsFontaineLaffaille h X' μ' ρ' Y') (U : Matrix (Fin n) (Fin n') A)
    (W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)) {Z : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)} (hZ : Z = U.map (aR p A) + μR p A ^ (p - 1) • W)
    (e : Z * WachFrobeniusMatrix (p := p) X' μ' = WachFrobeniusMatrix (p := p) X μ * Z.map (fR p A)) :
    ∃ c : Matrix (Fin n) (Fin n') A, c.map (aR p A) * Y' = Y * Z ∧ ∀ g, (ρ g).val * c = c * (ρ' g).val := by
  obtain ⟨c, hc⟩ := quot H'.inv H'.phi (N := Y * Z) (by
    rw [Matrix.map_mul, H.phi, Matrix.mul_assoc, ← e, Matrix.mul_assoc])
  refine ⟨c, hc, fun g => a_cancel (HasScaledRightInverse.gm H'.inv g) ?_⟩
  obtain ⟨V, hV⟩ := H.gal g
  obtain ⟨V', hV'⟩ := H'.gal g
  have e1 := G_eq H hV
  have e2 := G_eq H' hV'
  have e3 := congrArg (·.map (gR A g)) e
  have e4 := congrArg (·.map (gR A g)) hc
  simp only [Matrix.map_mul, g_f, g_aM] at e3 e4
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, e4, hV', ← Matrix.mul_assoc, hV,
    ← Matrix.mul_assoc _ Y', hc, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  obtain ⟨W', hW'⟩ := g_smul g (p - 1) W
  refine (sol hh (WachFrobeniusMatrix X μ) ((dv_qR_pow_Pm X' H'.le).gq g)).uq fR_mu (mu_pow_mem_nonZeroDivisors _)
    (W := V * Z.map (gR A g) + W' - W - Z * V') ?_ ?_ ?_
  · rw [Matrix.mul_assoc, e3, ← Matrix.mul_assoc, e1, Matrix.map_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, e2, ← Matrix.mul_assoc, e, Matrix.map_mul, Matrix.mul_assoc]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    nth_rewrite 1 [hZ]
    nth_rewrite 2 [hZ]
    rw [Matrix.map_add _ (map_add _), g_aM, hW']
    simp only [smul_sub, smul_add]; abel
omit [Module.Finite ℤ_[p] A] in
theorem mu_pow_dvd_iR_qt_sub_p : μR p A ^ (p - 1) ∣ iR p A (qt p) - p := by
  rw [qTilde_eq, map_add, map_natCast, add_sub_cancel_left, map_mul, map_pow]; exact dvd_mul_right _ _
end
end TameTaylorWilesSystems.AinfFrobeniusEquations

open TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem TameTaylorWilesSystems.fLmor (p : ℕ) [Fact p.Prime] : TameTaylorWilesSystems.T.FontaineLaffailleFunctorial p := by
  intro n n' h A _ _ X X' μ μ' ρ ρ' Y Y' U hA hh H H' hF e
  have := hA.1
  have h1 : ∀ i j, ∃ s, iR p A (qt p) ^ μ i * aR p A (U i j) -
      aR p A (TameTaylorWilesSystems.weightScaledMatrix p μ μ' U i j) * iR p A (qt p) ^ μ' j = μR p A ^ (p - 1) * (s * iR p A (qt p) ^ μ' j) := by
    intro i j
    rcases lt_or_ge (μ i) (μ' j) with h1 | h1
    · exact ⟨0, by simp [TameTaylorWilesSystems.weightScaledMatrix, hF i j h1]⟩
    · obtain ⟨s, hs⟩ := pow_sub_dvd (mu_pow_dvd_iR_qt_sub_p (p := p) (A := A)) (μ i - μ' j)
      refine ⟨s * aR p A (U i j), ?_⟩
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_add]
      simp only [TameTaylorWilesSystems.weightScaledMatrix, Matrix.of_apply, map_mul, map_pow, map_natCast]
      linear_combination aR p A (U i j) * iR p A (qt p) ^ μ' j * hs
  choose s hs using h1
  obtain ⟨W, hW⟩ := (sol hh (TameTaylorWilesSystems.WachFrobeniusMatrix X μ) (dv_qR_pow_Pm X' H'.le)).ex fR_mu (U.map (aR p A))
    (X.val.map (aR p A) * Matrix.of s * X'⁻¹.val.map (aR p A)) (by
      rw [f_aM, TameTaylorWilesSystems.WachFrobeniusMatrix, TameTaylorWilesSystems.WachFrobeniusMatrix, ← Matrix.mul_assoc (U.map _), ← Matrix.map_mul, e, Matrix.map_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (X'⁻¹.val.map _), ← Matrix.map_mul, Units.inv_mul, matrix_one_map_ringHom, Matrix.one_mul,
        ← Matrix.mul_smul]
      congr 1
      ext i j
      simpa using hs i j)
  obtain ⟨c, h1, h2⟩ := mor hh H H' U W rfl hW
  exact ⟨c, W, h1, h2⟩
end
section

open PadicHodge Ideal
open scoped TensorProduct
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_natCast_prime_padicComplex₂ : ‖(p : ℂ_[p])‖ = 1 / (p : ℝ) := by
  rw [norm_eq_val, PadicComplex.valuation_p]; simp

theorem axConstant_mul_sq_le_one {ν : ℝ} (h0 : 0 < ν) (h : ν ^ (p - 1) = ‖(p : ℂ_[p])‖) :
    (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * ν ^ 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h1 := AinfFrobeniusEquations.p1_pos (p := p)
  refine le_of_pow_le_pow_left₀ h1.ne' zero_le_one ?_
  rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, h, norm_natCast_prime_padicComplex₂, one_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Nat.cast_pred (by omega), one_div, inv_pow,
    mul_inv_le_iff₀ (by positivity), one_mul, ← Real.rpow_natCast (p : ℝ) 2]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have : (0 : ℝ) < p - 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast; nlinarith

theorem ax_exists_nat_approx_tilt {m z : Fl p} (hm : nF m ^ (p - 1) = ‖(p : ℂ_[p])‖) {h : ℕ} (hh : h + 3 ≤ p)
    (H : ∀ g, ∃ u, σF g (m ^ h) = u * m ^ h ∧ nF (σF g z - u * z) ≤ ‖(p : ℂ_[p])‖) :
    ∃ a : ℕ, nF (z - (a : Fl p) * m ^ h) ≤ nF m ^ (p - 3) := by
  have hp := norm_p_padicComplex_pos (p := p)
  have h0 : 0 < nF m := (tiltNorm_nonneg₄ m).lt_of_ne fun e => by
    rw [← e, zero_pow AinfFrobeniusEquations.p1_pos.ne'] at hm; exact hp.ne hm
  have h1 := tiltNorm_le_one₃ m
  set ν := nF m with hν
  set y : ℂ_[p] := (((m ^ h).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) with hy
  have ny : ‖y‖ = ν ^ h := tiltNorm_pow₃ m h
  have y0 : y ≠ 0 := norm_pos_iff.1 (by rw [ny]; positivity)
  obtain ⟨k, hk⟩ : ∃ k, p = k + h + 3 := ⟨p - h - 3, by omega⟩
  have e1 : p - 1 = k + 2 + h := by omega
  have e3 : p - 3 = k + h := by omega
  have hC := axConstant_mul_sq_le_one h0 hm
  rw [e1] at hm
  rw [e3]
  obtain ⟨b, hb, hb2⟩ := ax p ⊤ ((z.untilt : ℂ_[p]) / y) (ν ^ (k + 2)) (by positivity) fun g _ => by
    obtain ⟨u, a1, a2⟩ := H g
    have a3 : σC g y = (u.untilt : ℂ_[p]) * y := by
      have := congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) a1
      rw [untilt_σF, map_mul] at this
      exact this
    have u1 : ‖(u.untilt : ℂ_[p])‖ = 1 := by
      have := congrArg norm a3
      rw [norm_σC, norm_mul] at this
      exact mul_right_cancel₀ (norm_ne_zero_iff.2 y0) (by rw [← this, one_mul])
    have u0 : (u.untilt : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by rw [u1]; exact one_pos)
    rw [coeff0_iff', untilt_σF, map_mul] at a2
    have : σC g (z.untilt / y) - z.untilt / y =
        ((σO g z.untilt : ℂ_[p]) - (u.untilt * z.untilt : PadicComplexIntegers₃ p)) / (u.untilt * y) := by
      rw [map_div₀, a3]; push_cast; field_simp; rfl
    rw [this, norm_div, norm_mul, u1, one_mul, ny, div_le_iff₀ (by positivity), ← pow_add, hm]
    exact a2
  have hb3 : ‖(z.untilt : ℂ_[p]) / y - b‖ ≤ ν ^ k := hb2.trans (by
    rw [pow_add, mul_left_comm]; exact mul_le_of_le_one_right (by positivity) hC)
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[p]) b).2 fun g => hb g trivial
  have nc : ∀ x : ℚ_[p], ‖((algebraMap _ (Qp p) x : Qp p) : ℂ_[p])‖ = ‖x‖ := fun x => by
    rw [PadicComplex.norm_extends, PadicAlgCl.norm_extends]
  have hlt : ν ^ (k + 2 + h) < ν ^ h := by
    refine pow_lt_pow_right_of_lt_one₀ h0 (h1.lt_of_ne fun e => ?_) (by omega)
    rw [e, one_pow] at hm; exact norm_p_lt.ne hm.symm
  have c1 : ‖c‖ ≤ 1 := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one c 0).2 (by
      rw [← nc, zero_add, zpow_one]
      have t := IsUltrametricDist.norm_add_le_max ((z.untilt : ℂ_[p]) / y)
        (-((z.untilt : ℂ_[p]) / y - (algebraMap _ (Qp p) c : Qp p)))
      rw [norm_neg, neg_sub, add_sub_cancel] at t
      refine t.trans_lt (max_lt ?_ (hb3.trans_lt ((pow_le_one₀ h0.le h1).trans_lt ?_)))
      · rw [hm, norm_natCast_prime_padicComplex₂, div_lt_iff₀ (by exact_mod_cast (by omega : 0 < p))] at hlt
        rw [norm_div, ny, div_lt_iff₀ (by positivity), mul_comm]
        exact (nOC _).trans_lt hlt
      · exact_mod_cast (by omega : 1 < p))
    simpa using this
  obtain ⟨w, hw⟩ := padicInt_exists_eq_toZMod_val_add_p_mul (⟨c, c1⟩ : ℤ_[p])
  generalize (PadicInt.toZMod (⟨c, c1⟩ : ℤ_[p])).val = a at hw
  have hw' : c = a + p * (w : ℚ_[p]) := by simpa using congrArg Subtype.val hw
  have hpk : ‖(p : ℂ_[p])‖ ≤ ν ^ (k + h) := by
    rw [← hm]; exact pow_le_pow_of_le_one h0.le h1 (by omega)
  have c2 : ‖(z.untilt : ℂ_[p]) / y - a‖ ≤ ν ^ k := by
    rw [← sub_add_sub_cancel _ ((algebraMap _ (Qp p) c : Qp p) : ℂ_[p])]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb3 ?_)
    have := nc (c - a)
    rw [map_sub, map_natCast, UniformSpace.Completion.coe_sub] at this
    rw [show (((a : ℕ) : Qp p) : ℂ_[p]) = a from map_natCast (algebraMap (Qp p) ℂ_[p]) a] at this
    rw [this, hw', add_sub_cancel_left, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) w.2).trans ?_
    rw [Padic.norm_p, ← one_div, ← norm_natCast_prime_padicComplex₂]
    exact hpk.trans (pow_le_pow_of_le_one h0.le h1 (by omega))
  refine ⟨a, ?_⟩
  have t := (mk_eq_iff (z - a * m ^ h).untilt (z.untilt - a * (m ^ h).untilt)).1 (by
    simp only [PreTilt.mk_untilt_eq_coeff_zero, map_sub, map_mul, map_natCast])
  have t2 := IsUltrametricDist.norm_add_le_max
    (((z - a * m ^ h).untilt : ℂ_[p]) - (z.untilt - a * (m ^ h).untilt : PadicComplexIntegers₃ p))
    ((z.untilt - a * (m ^ h).untilt : PadicComplexIntegers₃ p) : ℂ_[p])
  rw [sub_add_cancel] at t2
  refine t2.trans (max_le (t.trans hpk) ?_)
  have : ((z.untilt - a * (m ^ h).untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((z.untilt : ℂ_[p]) / y - a) * y := by
    push_cast; rw [← hy]; field_simp
  rw [this, norm_mul, ny, pow_add]
  exact mul_le_mul_of_nonneg_right c2 (by positivity)

theorem axF {z : Fl p} {h : ℕ} (hh : h + 3 ≤ p)
    (H : ∀ g, ∃ u, σF g (c0 (mu p) ^ h) = u * c0 (mu p) ^ h ∧ c0 (mu p) ^ (p - 1) ∣ σF g z - u * z) :
    ∃ a : ℕ, c0 (mu p) ^ (p - 3) ∣ z - (a : Fl p) * c0 (mu p) ^ h := by
  have hp := (Fact.out : p.Prime).ne_zero
  have sj : ∀ x : Fl p, ∃ y, x = y ^ p := fun x => ⟨rt 1 x, by simpa using (tiltRoot_pow₂ 1 x).symm⟩
  have e : c0 (mu p) = (ep p - 1) ^ p := by rw [mu, coeffZero_teichmuller_sub_one, sub_pow_char, one_pow]
  have hv := tiltNorm_sub_one_pow_eq_norm_p _ (fl1 (p := p)).ep.1 fl1.ep.2
  rw [e] at H ⊢
  obtain ⟨z, rfl⟩ := sj z
  obtain ⟨a, ha⟩ := ax_exists_nat_approx_tilt (z := z) hv hh fun g => by
    obtain ⟨u, a1, a2⟩ := H g
    obtain ⟨u, rfl⟩ := sj u
    refine ⟨u, frobenius_inj _ p ?_, ?_⟩
    · rw [frobenius_def, frobenius_def, ← map_pow, mul_pow, pow_right_comm, a1]
    · rw [map_pow, ← mul_pow, ← sub_pow_char, pow_right_comm, tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pow₃, tiltNorm_pow₃, hv] at a2
      exact le_of_pow_le_pow_left₀ hp (norm_nonneg _) a2
  refine ⟨a, ?_⟩
  rw [← tiltNorm_pow₃, ← tilt_dvd_iff_nF_le] at ha
  have := pow_dvd_pow_of_dvd ha p
  rw [sub_pow_char z, mul_pow, pow_right_comm, pow_right_comm _ h] at this
  rwa [show (a : Fl p) ^ p = a from map_natCast (frobenius (Fl p) p) a] at this

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
structure IsCharPCoordinates {I : Type} (c : AinfWithCoefficients p A →+ I → Fl p) : Prop where
  bij : Function.Bijective c
  lin : ∀ b r i, c (iR p A b * r) i = c0 b * c r i
  σ : ∀ g r i, c ((mσ A g).R r) i = σF g (c r i)
  coef : ∀ r, (∀ i, ∃ n : ℕ, c r i = n) ↔ ∃ a, r = aR p A a
  inj : Function.Injective (aR p A)

theorem ex_co (hA : Module.Finite ℤ_[p] A) (h0 : (p : A) = 0) :
    ∃ (I : Type) (_ : Fintype I) (c : AinfWithCoefficients p A →+ I → Fl p), IsCharPCoordinates c := by
  classical
  obtain ⟨I, e, lam, -, h1, h2, h3⟩ := ex_basis (p := p) (0 : A) (by rw [h0])
  have lL : ∀ i f, lam i (Finsupp.linearCombination ℤ_[p] e f) = PadicInt.toZMod (f i) := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z => simp [h1, h2, Finsupp.single_apply, apply_ite PadicInt.toZMod]
  simp only [zero_dvd_iff, sub_eq_zero] at h3
  choose f hf using h3
  have fin : Finite I := by
    obtain ⟨s, hs⟩ := hA.fg_top
    refine Set.finite_univ_iff.1 ((s.biUnion fun a => (f a).support).finite_toSet.subset fun i _ => ?_)
    by_contra hi
    have : ∀ a ∈ Submodule.span ℤ_[p] (s : Set A), lam i a = 0 := fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rw [hf x, lL, Finsupp.notMem_support_iff.1 fun h => hi (by simpa using ⟨x, hx, by simpa using h⟩), map_zero]
      | zero => simp
      | add x y _ _ a b => simp [a, b]
      | smul z x _ a => simp [h1, a]
    simpa [h2] using this (e i) (by rw [hs]; trivial)
  let := Fintype.ofFinite I
  have := tilt_isAdicComplete_span_pb (p := p)
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  let l : I → A →ₗ[ℤ_[p]] Fl p := fun i => ⟨⟨fun a => ZMod.castHom (dvd_refl p) _ (lam i a), by simp⟩,
    fun z a => by simp only [h1, map_mul, Algebra.smul_def z (_ : Fl p), algebraMap_integerTilt_eq_castHom_toZMod, RingHom.id_apply]⟩
  have hl : ∀ i j, l i (e j) = if j = i then 1 else 0 := fun i j => by
    change ZMod.castHom (dvd_refl p) (Fl p) (lam i (e j)) = _
    rw [h2]; split_ifs <;> simp
  let q : Ainf p →ₐ[ℤ_[p]] Fl p := ⟨c0, fun _ => rfl⟩
  have hq : ∀ b ∈ J0 p, q b ∈ span {pb p} := fun b hb => mem_span_singleton.2 ((mem_J b).1 hb)
  obtain ⟨G, hG⟩ := ex_G l q (span {pb p}) hq
  have tmJ : ∀ {k x}, pb p ^ k ∣ x → tm x ∈ J0 p ^ k := by
    rintro k _ ⟨y, rfl⟩
    rw [tiltTeichmuller_mul, tiltTeichmuller_pow]; exact mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 _)
  have pR : (p : AinfWithCoefficients p A) = 0 := by rw [← map_natCast (aR p A), h0, map_zero]
  have Ga : ∀ a i, G (aR p A a) i = ZMod.castHom (dvd_refl p) _ (lam i a) := fun a i => by
    rw [coeffToCompletedAinf_eq_tmul_one, hG.alg, cT_tmul_eq_mul, map_one, mul_one]; rfl
  have inj : Function.Injective G := (injective_iff_map_eq_zero G).2 fun r h =>
    haus_eq (CompletedAinfIdeal p A) fun k => by
      obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r k
      obtain ⟨s, y, rfl⟩ := exists_eq_cE_add_tmul_mul e 0 (fun a => ⟨f a, by rw [← hf, sub_self]⟩) x
      rw [TensorProduct.zero_tmul, zero_mul, add_zero] at hx
      have b := fun i => hG i k r _ hx
      simp only [h, Pi.zero_apply, zero_sub, neg_mem_iff, cT_cE_of_dual_family e l q hl, mem_span_singleton_pow_iff_pow_dvd] at b
      choose w hw using fun i => split_p (s i)
      have := add_mem hx (algebraMap_cE_mem_JR_pow e (s := s - p • Finsupp.equivFunOnFinite.symm w) (k := k) fun i => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, hw i,
          Finsupp.equivFunOnFinite_symm_apply_apply, add_sub_cancel_right]
        exact tmJ (b i))
      rw [map_sub, map_nsmul, map_sub, map_nsmul, nsmul_eq_mul, pR] at this
      simpa using this
  refine ⟨I, inferInstance, G, ⟨inj, fun b => ?_⟩, hG.lin, fun g => hG.mor (mσ A g) rfl (σF g)
    (fun r h => ?_) (fun i a => ?_) fun _ => rfl, fun r => ⟨fun h => ?_, ?_⟩,
    (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  · obtain ⟨r, hr⟩ := hG.surj e hl hq (fun i => tm (b i)) fun k => Set.toFinite _
    exact ⟨r, funext fun i => (hr i).trans (coeffZero_teichmuller _)⟩
  · rw [mem_span_singleton, tilt_dvd_iff_nF_le] at h ⊢; rwa [tiltNorm_galois₃]
  · exact RingHom.congr_fun (RingHom.ext_zmod ((σF g).comp (ZMod.castHom (dvd_refl p) (Fl p)))
      (ZMod.castHom (dvd_refl p) (Fl p))) _
  · choose z hz using h
    refine ⟨Finsupp.linearCombination ℤ_[p] e (Finsupp.equivFunOnFinite.symm fun i => z i),
      inj (funext fun i => ?_)⟩
    rw [Ga, lL, hz]; simp
  · rintro ⟨a, rfl⟩ i
    exact ⟨(lam i a).val, by rw [Ga]; simp⟩
  · have z : ∀ i, (p : ℤ_[p]) ∣ f a i := fun i => by
      have := Ga a i
      rw [ha, map_zero, Pi.zero_apply, eq_comm, map_eq_zero, hf a, lL] at this
      rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, mem_span_singleton] at this
    rw [hf a, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨w, hw⟩ := z i
    simp [hw, Algebra.smul_def, h0]
end
end TameTaylorWilesSystems.FB
end
section

open PadicHodge Ideal
namespace TameTaylorWilesSystems.FB
noncomputable section

theorem exists_echelon_basis₃ {K ι : Type} [CommRing K] [Fintype ι] [DecidableEq ι] (N : Submodule K (ι → K)) (μ : ι → ℕ)
    (h : ∀ v ∈ N, v ≠ 0 → ∃ i, ∃ w ∈ N, w i = 1 ∧ (∀ a, v a = 0 → w a = 0) ∧ v i ≠ 0 ∧
      ∀ a, μ a < μ i → w a = 0) :
    ∃ (S : Finset ι) (u : ι → ι → K), (∀ j ∈ S, u j ∈ N ∧ (∀ i ∈ S, u j i = if i = j then 1 else 0) ∧
      ∀ a, μ a < μ j → u j a = 0) ∧ ∀ v ∈ N, v = ∑ j ∈ S, v j • u j := by
  classical
  let P : Finset ι → Prop := fun S => ∃ u : ι → ι → K, ∀ j ∈ S, u j ∈ N ∧
    (∀ i ∈ S, u j i = if i = j then 1 else 0) ∧ ∀ a, μ a < μ j → u j a = 0
  obtain ⟨S, hS, hm⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, by simp [P]⟩
  obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hS).2
  refine ⟨S, u, hu, fun v hv => ?_⟩
  by_contra hne
  have z : ∀ i ∈ S, (v - ∑ j ∈ S, v j • u j) i = 0 := fun i hi => by
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_congr rfl fun j hj => by
      rw [Pi.smul_apply, (hu j hj).2.1 i hi]]
    simp [hi]
  obtain ⟨i, w, w1, w2, w3, w4, w5⟩ := h _ (sub_mem hv (Submodule.sum_mem _ fun j hj =>
    N.smul_mem _ (hu j hj).1)) (sub_ne_zero.2 hne)
  have hi : i ∉ S := fun hi => w4 (z i hi)
  have := hm (insert i S) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    fun j => if j = i then w else u j - u j i • w, fun j hj => ?_⟩)
  · rw [Finset.card_insert_of_notMem hi] at this; omega
  by_cases e : j = i
  · subst e
    simp only [if_true]
    refine ⟨w1, fun k hk => ?_, w5⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp [w2]
    · rw [if_neg fun e : k = j => hi (e ▸ hk), w3 _ (z k hk)]
  · have hj := (Finset.mem_insert.1 hj).resolve_left e
    simp only [e, if_false]
    refine ⟨sub_mem (hu j hj).1 (N.smul_mem _ w1), fun k hk => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · simp [w2, Ne.symm e]
      · simp [w3 _ (z k hk), (hu j hj).2.1 k hk]
    · by_cases c : μ i < μ j
      · simp [(hu j hj).2.2 a ha, (hu j hj).2.2 i c]
      · simp [(hu j hj).2.2 a ha, w5 a (by omega)]

theorem exists_echelon_basis {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (N : Submodule K (ι → K)) (μ : ι → ℕ) :
    ∃ (S : Finset ι) (u : ι → ι → K), (∀ j ∈ S, u j ∈ N ∧ (∀ i ∈ S, u j i = if i = j then 1 else 0) ∧
      ∀ a, μ a < μ j → u j a = 0) ∧ ∀ v ∈ N, v = ∑ j ∈ S, v j • u j := by
  classical
  refine exists_echelon_basis₃ N μ fun v hv h0 => ?_
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => v i ≠ 0) μ
    (by simpa [Finset.filter_nonempty_iff] using Function.ne_iff.1 h0)
  have hi := (Finset.mem_filter.1 hi).2
  refine ⟨i, _, N.smul_mem (v i)⁻¹ hv, by simp [hi], fun a h => by simp [h], hi, fun a h => ?_⟩
  have : v a = 0 := by_contra fun e => by have := hm a (by simpa using e); omega
  simp [this]

structure TiltTensorProperties (p : ℕ) {A R G : Type} [CommRing A] [CommRing R] (a : A →+* R) (φ : R →+* R)
    (σ : G → R →+* R) (m τ : R) : Prop where
  nzd : m ∈ nonZeroDivisors R
  am : ∀ x, m ∣ a x → x = 0
  φm : φ m = m ^ p
  φa : ∀ x, φ (a x) = a x
  σa : ∀ g x, σ g (a x) = a x
  σm : ∀ g, ∃ u, σ g m = u * m
  τ : ∃ v, IsUnit v ∧ τ = m ^ (p - 1) * v
  p0 : (p : A) = 0
  ax : ∀ h, h + 3 ≤ p → ∀ z, (∀ g, ∃ u, σ g (m ^ h) = u * m ^ h ∧ m ^ (p - 1) ∣ σ g z - u * z) →
    ∃ x, m ^ (p - 3) ∣ z - a x * m ^ h
  desc : 3 ≤ p → ∀ (n : ℕ) (N : Submodule R (Fin n → R)), (∀ v, m • v ∈ N → v ∈ N) →
    (∀ g, ∀ v ∈ N, ∃ w ∈ N, ∀ i, m ^ (p - 1) ∣ σ g (v i) - w i) →
    N ≤ Submodule.span R {s | s ∈ N ∧ ∃ x : Fin n → A, ∀ i, m ^ (p - 3) ∣ s i - a (x i)}

variable {p : ℕ} [Fact p.Prime]
theorem le_span_of_galois_stable_mod_pow (h3 : 3 ≤ p) {ι : Type} [Fintype ι] (N : Submodule (Fl p) (ι → Fl p))
    (hs : ∀ v, c0 (mu p) • v ∈ N → v ∈ N)
    (hg : ∀ g, ∀ v ∈ N, ∃ w ∈ N, ∀ i, c0 (mu p) ^ (p - 1) ∣ σF g (v i) - w i) :
    N ≤ Submodule.span _ {s | s ∈ N ∧ ∀ i, ∃ x : ℕ, c0 (mu p) ^ (p - 3) ∣ s i - x} := by
  classical
  have hs' : ∀ k v, c0 (mu p) ^ k • v ∈ N → v ∈ N := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun v h => hs _ (ih _ (by rwa [pow_succ, mul_smul] at h))
  have lt : nF (c0 (mu p)) < 1 := by
    have := (tilt_dvd_iff_nF_le _ _).1 ((mem_J _).1 (AinfFrobeniusEquations.mu_J (p := p)))
    rw [tiltNorm_pFlat₄] at this; exact this.trans_lt norm_p_lt
  obtain ⟨S, u, hu, hv⟩ := exists_echelon_basis₃ N (fun _ => 0) fun v hv h0 => by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 h0
    obtain ⟨i, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => nF (v i)) ⟨i0, by simp⟩
    have hi : v i ≠ 0 := fun e => hi0 ((tiltNorm_eq_zero_iff _).1 (le_antisymm
      ((hm i0 (by simp)).trans_eq (by rw [e, tiltNorm_zero])) (tiltNorm_nonneg₄ _)))
    choose w hw using fun a => (tilt_dvd_iff_nF_le (v i) (v a)).2 (hm a (by simp))
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos hi) lt
    obtain ⟨d, hd⟩ := (tilt_dvd_iff_nF_le (v i) (c0 (mu p) ^ k)).2 (by rw [tiltNorm_pow₃]; exact hk.le)
    refine ⟨i, w, hs' k _ ?_, mul_left_cancel₀ hi (by rw [← hw, mul_one]),
      fun a e => mul_left_cancel₀ hi (by rw [← hw, e, mul_zero]), hi, by simp⟩
    convert N.smul_mem d hv using 1
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, hd]
    rw [hw a]; ring
  intro v h
  rw [hv v h]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨(hu j hj).1, fun i => ?_⟩)
  simpa using axF (z := u j i) (h := 0) h3 fun g => ⟨1, by simp, by
    obtain ⟨w, w1, w2⟩ := hg g _ (hu j hj).1
    have e : u j = ∑ k ∈ S, u j k • u k := hv _ (hu j hj).1
    have : c0 (mu p) ^ (p - 1) ∣ u j i - w i := by
      rw [congrFun e i, congrFun (hv w w1) i, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Pi.smul_apply, Pi.smul_apply, ← sub_smul]
      have := w2 k
      rw [show σF g (u j k) = u j k by rw [(hu j hj).2.1 k hk]; split_ifs <;> simp] at this
      exact this.mul_right _
    simpa using dvd_sub (w2 i) this⟩

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem IsCharPCoordinates.dvd {I : Type} {c : AinfWithCoefficients p A →+ I → Fl p} (h : IsCharPCoordinates c) (b r) :
    iR p A b ∣ r ↔ ∀ i, c0 b ∣ c r i := by
  refine ⟨by rintro ⟨s, rfl⟩ i; rw [h.lin]; exact dvd_mul_right _ _, fun H => ?_⟩
  choose y hy using H
  obtain ⟨s, rfl⟩ := h.bij.2 y
  exact ⟨s, h.bij.1 (funext fun i => by rw [h.lin, hy])⟩
theorem IsCharPCoordinates.con {I : Type} {c : AinfWithCoefficients p A →+ I → Fl p} (h : IsCharPCoordinates c) (b b' r)
    (H : ∀ i, ∃ x : ℕ, c0 b ∣ c r i - (x : Fl p) * c0 b') : ∃ x, iR p A b ∣ r - aR p A x * iR p A b' := by
  choose x hx using H
  obtain ⟨s, hs⟩ := h.bij.2 fun i => x i
  obtain ⟨a, rfl⟩ := (h.coef s).1 fun i => ⟨x i, by rw [hs]⟩
  exact ⟨a, (h.dvd _ _).2 fun i => by
    rw [map_sub, Pi.sub_apply, mul_comm, h.lin, hs, mul_comm]; exact hx i⟩

theorem pk (hA : Module.Finite ℤ_[p] A) (h0 : (p : A) = 0) :
    TiltTensorProperties p (aR p A) (mφ p A).R (fun g => (mσ A g).R) (iR p A (mu p)) (iR p A (qt p)) := by
  obtain ⟨I, _, c, h⟩ := ex_co hA h0
  have pR : (p : AinfWithCoefficients p A) = 0 := by rw [← map_natCast (aR p A), h0, map_zero]
  have nz : iR p A (mu p) ∈ nonZeroDivisors _ := mem_nonZeroDivisors_iff_left.2 fun x hx =>
    h.bij.1 (funext fun i => by
      have := h.lin (mu p) x i
      rw [hx, map_zero, eq_comm] at this
      rw [map_zero]; exact (mul_eq_zero.1 this).resolve_left AinfFrobeniusEquations.c0_mu)
  have lt : nF (c0 (mu p)) < 1 := by
    have := (tilt_dvd_iff_nF_le _ _).1 ((mem_J _).1 (AinfFrobeniusEquations.mu_J (p := p)))
    rw [tiltNorm_pFlat₄] at this; exact this.trans_lt norm_p_lt
  refine ⟨nz, fun x hx => h.inj (h.bij.1 (funext fun i => ?_)), ?_, fun x => Mor.morphism_map_coeff _ x,
    fun g x => Mor.morphism_map_coeff _ x, fun g => ?_, ⟨iR p A (Ring.inverse (ww p)),
      (isUnit_ringInverse.2 AinfFrobeniusEquations.isUnit_ww).map _, ?_⟩, h0, fun k hk z H => ?_, fun h3 n N hs hg => ?_⟩
  · obtain ⟨n, hn⟩ := (h.coef _).2 ⟨x, rfl⟩ i
    have := (h.dvd _ _).1 hx i
    rw [map_zero, map_zero, Pi.zero_apply]
    rw [hn] at this ⊢
    by_contra e
    have u : IsUnit (n : Fl p) := by
      rw [← map_natCast (ZMod.castHom (dvd_refl p) (Fl p))] at e ⊢
      exact (IsUnit.mk0 _ fun h => e (by rw [h, map_zero])).map _
    exact lt.ne ((integerTilt_isUnit_iff_tiltNorm_eq_one _).1 (isUnit_of_dvd_unit this u))
  · rw [Mor.morphism_map_ainf, show (mφ p A).f (mu p) = _ from AinfFrobeniusEquations.φ_mu, AinfFrobeniusEquations.qElement_eq_mul_add_mu_pow]
    simp only [map_mul, map_add, map_natCast, pR, zero_mul, zero_add, map_pow]
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  · obtain ⟨u, hu⟩ := AinfFrobeniusEquations.σ_mu (p := p) g
    exact ⟨iR p A u, by rw [Mor.morphism_map_ainf, ← map_mul, mul_comm, hu]; rfl⟩
  · rw [AinfFrobeniusEquations.qTilde_eq, map_add, map_natCast, pR, zero_add, map_mul, map_pow]
  · rw [← map_pow, ← map_pow]
    refine h.con _ _ _ fun i => ?_
    rw [map_pow, map_pow]
    refine axF hk fun g => ?_
    obtain ⟨u, hu⟩ := AinfFrobeniusEquations.σ_mu (p := p) g
    obtain ⟨v, h1, h2⟩ := H g
    obtain rfl : v = iR p A (u ^ k) := by
      rw [map_pow, Mor.morphism_map_ainf, show (mσ A g).f (mu p) = _ from hu.symm, map_mul, mul_pow, mul_comm] at h1
      rw [map_pow]
      exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem nz k)).1 h1.symm
    refine ⟨c0 (u ^ k), ?_, ?_⟩
    · rw [map_pow, show σF g (c0 (mu p)) = c0 (σA g (mu p)) from rfl, ← hu, map_mul, mul_pow, map_pow,
        mul_comm]
    · rw [← map_pow, h.dvd] at h2
      simpa only [map_sub, Pi.sub_apply, h.lin, h.σ, map_pow c0 (mu p)] using h2 i
  · let C : (Fin n → AinfWithCoefficients p A) → (Fin n × I → Fl p) := fun v a => c (v a.1) a.2
    have Cs : ∀ w, ∃ v, C v = w := fun w => by
      choose v hv using fun j => h.bij.2 fun i => w (j, i)
      exact ⟨v, funext fun a => congrFun (hv a.1) a.2⟩
    have Ci : ∀ {v w}, C v = C w → v = w := fun e => funext fun j => h.bij.1 (funext fun i => congrFun e (j, i))
    have Cl : ∀ b v, C (iR p A b • v) = c0 b • C v := fun b v => funext fun a => h.lin _ _ _
    have Ca : ∀ v w, C (v + w) = C v + C w := fun v w => funext fun a => by simp [C]
    have C0 : C 0 = 0 := funext fun a => by simp [C]
    let T : Submodule (AinfWithCoefficients p A) (Fin n → AinfWithCoefficients p A) → Submodule (Fl p) (Fin n × I → Fl p) := fun N =>
      { carrier := C '' N
        zero_mem' := ⟨0, N.zero_mem, C0⟩
        add_mem' := by 
          rintro x y ⟨v, a, e⟩ ⟨w, b, f⟩; exact ⟨_, N.add_mem a b, by rw [Ca, e, f]⟩
        smul_mem' := fun x w ⟨v, a, b⟩ => ⟨_, N.smul_mem (iR p A (tm x)) a,
          (Cl _ _).trans (congrArg₂ (· • ·) (coeffZero_teichmuller x) b)⟩ }
    intro v hv
    have := le_span_of_galois_stable_mod_pow h3 (T N) (by
      rintro w ⟨v, a, b⟩
      obtain ⟨w, rfl⟩ := Cs w
      rw [← Cl] at b
      exact ⟨w, hs _ (Ci b ▸ a), rfl⟩) (by
      rintro g _ ⟨v, a, rfl⟩
      obtain ⟨w, w1, w2⟩ := hg g v a
      refine ⟨_, ⟨w, w1, rfl⟩, fun i => ?_⟩
      have := w2 i.1
      rw [← map_pow, h.dvd] at this
      simpa only [map_sub, Pi.sub_apply, h.σ, map_pow] using this i.2) ⟨v, hv, rfl⟩
    obtain ⟨w, w1, w2⟩ := (Submodule.span_le (p := T (Submodule.span _ {s | s ∈ N ∧ ∃ x : Fin n → A,
      ∀ i, iR p A (mu p) ^ (p - 3) ∣ s i - aR p A (x i)}))).2 (by
        rintro _ ⟨⟨s, a, rfl⟩, b⟩
        refine ⟨s, Submodule.subset_span ⟨a, ?_⟩, rfl⟩
        choose x hx using fun j => h.con (mu p ^ (p - 3)) 1 (s j) fun i => by
          rw [map_pow, map_one]; simp only [mul_one]; exact b (j, i)
        exact ⟨x, by simpa using hx⟩) this
    exact Ci w2 ▸ w1
end
end TameTaylorWilesSystems.FB
end
section

open Matrix
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {A R G : Type} [CommRing R] {n n' : ℕ}

section
variable [CommRing A] {p h : ℕ} {a : A →+* R} {φ : R →+* R} {σ : G → R →+* R} {m τ : R}
structure IsAbstractFontaineLaffaille (p h : ℕ) (a : A →+* R) (φ : R →+* R) (σ : G → R →+* R) (m τ : R) (X : GL (Fin n) A)
    (μ : Fin n → ℕ) (ρ : G → GL (Fin n) A) (Y : Matrix (Fin n) (Fin n) R) : Prop where
  le : ∀ j, μ j ≤ h
  phi : Y.map φ = Y * (X.val.map a * diagonal fun j => τ ^ μ j)
  inv : ∃ Y', Y * Y' = m ^ h • (1 : Matrix (Fin n) (Fin n) R)
  gal : ∀ g, ∃ W : Matrix (Fin n) (Fin n) R,
    (ρ g).val.map a * Y.map (σ g) = Y * (1 + m ^ (p - 1) • W)

theorem trick (nz : m ∈ nonZeroDivisors R) (am : ∀ x, m ∣ a x → x = 0) {Y Y' : Matrix (Fin n) (Fin n) R}
    (hY : Y * Y' = m ^ h • 1) {x : Fin n → A} (H : ∀ j, m ^ (h + 1) ∣ ((a ∘ x) ᵥ* Y) j) : x = 0 := by
  choose d hd using H
  have := congrArg (· ᵥ* Y') (show (a ∘ x) ᵥ* Y = m ^ (h + 1) • d from funext hd)
  simp only [vecMul_vecMul, hY, vecMul_smul, vecMul_one, smul_vecMul] at this
  refine funext fun j => am _ ⟨(d ᵥ* Y') j, (mul_cancel_left_mem_nonZeroDivisors (pow_mem nz h)).1 ?_⟩
  simpa [pow_succ, mul_assoc] using congrFun this j

theorem smul_matrix_map_endo {k l : Type} (f : R →+* R) (r : R) (M : Matrix k l R) : (r • M).map f = f r • M.map f :=
  Matrix.ext fun _ _ => map_mul f _ _
variable (K : TiltTensorProperties p a φ σ m τ)
include K
theorem TiltTensorProperties.τn (i : ℕ) : τ ^ i ∈ nonZeroDivisors R := by
  obtain ⟨v, h1, rfl⟩ := K.τ
  exact pow_mem (mul_mem (pow_mem K.nzd _) h1.mem_nonZeroDivisors) _
theorem TiltTensorProperties.sc2 {i j k : ℕ} (hj : j ≤ h) (hk : h < k) {u : A} (hu : i < j → u = 0) (v : R) :
    ∃ s, τ ^ i * φ (a u + m ^ k * v) = τ ^ j * (a (p ^ (i - j) * u) + m ^ (p - 1) * s) := by
  obtain ⟨w, h1, e⟩ := K.τ
  obtain ⟨w, rfl⟩ := h1
  obtain ⟨s, hs⟩ : τ ^ j * m ^ (p - 1) ∣ (m ^ p) ^ k := by
    rw [e, mul_pow, mul_right_comm, ← Units.val_pow_eq_pow_val, Units.mul_right_dvd, ← pow_mul, ← pow_mul,
      ← pow_add, ← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
  rw [map_add, map_mul, map_pow, K.φa, K.φm, hs]
  rcases lt_trichotomy i j with c | rfl | c
  · exact ⟨τ ^ i * s * φ v, by rw [hu c]; simp; ring⟩
  · exact ⟨τ ^ i * s * φ v, by simp; ring⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt c
    refine ⟨τ ^ d * w * a u + τ ^ (j + d + 1) * s * φ v, ?_⟩
    rw [K.p0, zero_pow (by omega), zero_mul, map_zero]
    linear_combination (τ ^ j * τ ^ d * a u) * e
theorem TiltTensorProperties.sc (hp : 2 ≤ p) {i j k : ℕ} (hj : j ≤ h) (hk : h < k) {u : A} {v t : R}
    (H : t * τ ^ j = τ ^ i * φ (a u + m ^ k * v)) :
    (i < j → u = 0) ∧ m ^ (p - 1) ∣ t - a (p ^ (i - j) * u) := by
  have h1 : i < j → u = 0 := fun c => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt c
    obtain ⟨w, -, e⟩ := K.τ
    have : φ (a u + m ^ k * v) = τ * (t * τ ^ d) :=
      (mul_cancel_left_mem_nonZeroDivisors (K.τn i)).1 (by rw [← H]; ring)
    rw [map_add, map_mul, map_pow, K.φa, K.φm, ← eq_sub_iff_add_eq] at this
    refine K.am _ (this ▸ dvd_sub (Dvd.dvd.mul_right ?_ _) (Dvd.dvd.mul_right ?_ _))
    · rw [e]; exact (dvd_pow_self _ (by omega)).mul_right _
    · exact (dvd_pow_self _ (by omega)).pow (by omega)
  obtain ⟨s, hs⟩ := K.sc2 hj hk h1 v
  rw [hs, mul_comm, mul_cancel_left_mem_nonZeroDivisors (K.τn j)] at H
  exact ⟨h1, s, by rw [H]; ring⟩

theorem TiltTensorProperties.ff {X : GL (Fin n) A} {X' : GL (Fin n') A} {μ μ' ρ ρ' Y Y'} {c : Matrix (Fin n) (Fin n') A}
    (hp : 2 * h + 4 ≤ p) (F : IsAbstractFontaineLaffaille p h a φ σ m τ X μ ρ Y) (F' : IsAbstractFontaineLaffaille p h a φ σ m τ X' μ' ρ' Y')
    (hc : ∀ g, (ρ g).val * c = c * (ρ' g).val) :
    ∃ (U : Matrix (Fin n) (Fin n') A) (W : Matrix (Fin n) (Fin n') R), Fil μ μ' U ∧
      U * X'.val = X.val * weightScaledMatrix p μ μ' U ∧ c.map a * Y' = Y * (U.map a + m ^ (p - 1) • W) := by
  obtain ⟨Q, hQ⟩ := F.inv
  have nz := pow_mem K.nzd h
  obtain ⟨Z, hZ⟩ : ∃ Z, Y * Z = m ^ h • (c.map a * Y') :=
    ⟨Q * (c.map a * Y'), by rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, Matrix.one_mul]⟩
  have ca : ∀ {k l} (f : R →+* R) (_ : ∀ x, f (a x) = a x) (M : Matrix (Fin k) (Fin l) A),
      (M.map a).map f = M.map a := fun f hf M => Matrix.ext fun _ _ => hf _
  choose U hU using fun i j => K.ax h (by omega) (Z i j) fun g => by
    obtain ⟨u, hu⟩ := K.σm g
    obtain ⟨W, hW⟩ := F.gal g
    obtain ⟨W', hW'⟩ := F'.gal g
    refine ⟨u ^ h, by rw [map_pow, hu, mul_pow], ?_⟩
    have e := congrArg (fun M => (ρ g).val.map a * M.map (σ g)) hZ
    beta_reduce at e
    rw [smul_matrix_map_endo] at e
    simp only [Matrix.map_mul, map_pow, hu, ca _ (K.σa g),
      Matrix.mul_smul] at e
    rw [← Matrix.mul_assoc, hW, ← Matrix.mul_assoc, ← Matrix.map_mul, hc, Matrix.map_mul,
      Matrix.mul_assoc (c.map a), hW', mul_pow, mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← hZ,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul] at e
    have e := congrFun (congrFun (BreuilKisin.GaloisInvariantsOfPeriods.left_cancel nz hQ e) i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at e
    exact ⟨u ^ h * (Z * W') i j - (W * Z.map (σ g)) i j, by linear_combination e⟩
  choose V hV using hU
  obtain ⟨k, hk⟩ : ∃ k, p - 3 = h + k := ⟨p - 3 - h, by omega⟩
  let U0 : Matrix (Fin n) (Fin n') A := U
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n') R, T = U0.map a + m ^ k • Matrix.of V := ⟨_, rfl⟩
  have e1 : c.map a * Y' = Y * T := by
    refine BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel nz ?_
    rw [← hZ, ← Matrix.mul_smul, hT]
    congr 1
    ext i j
    have := hV i j
    rw [hk] at this
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply]
    change _ = _ * (a (U i j) + _)
    linear_combination this
  have e2 := congrArg (·.map φ) e1
  simp only [Matrix.map_mul, ca _ K.φa, F.phi, F'.phi] at e2
  rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, Matrix.mul_assoc] at e2
  have e3 := congrArg (X⁻¹.val.map a * ·) (BreuilKisin.GaloisInvariantsOfPeriods.left_cancel nz hQ e2)
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ a.map_zero a.map_one,
    Matrix.one_mul] at e3
  have e4 := fun i j => K.sc (by omega) (F'.le j) (show h < k by omega) (u := U i j) (v := V i j) (i := μ i)
    (t := (X⁻¹.val.map a * T * X'.val.map a) i j) (by
      have := congrFun (congrFun e3 i) j
      rw [mul_diagonal, diagonal_mul] at this
      rw [this, hT]; rfl)
  have e5 : X⁻¹.val.map a * T * X'.val.map a = (X⁻¹.val * U0 * X'.val).map a +
      m ^ k • (X⁻¹.val.map a * Matrix.of V * X'.val.map a) := by
    simp only [hT, Matrix.mul_add, Matrix.add_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
  have e6 : X⁻¹.val * U0 * X'.val = weightScaledMatrix p μ μ' U0 := Matrix.ext fun i j => sub_eq_zero.1 (K.am _ (by
    have := (dvd_pow_self m (by omega : p - 1 ≠ 0)).trans (e4 i j).2
    rw [e5, Matrix.add_apply, add_sub_right_comm, Matrix.smul_apply, smul_eq_mul,
      dvd_add_left ((dvd_pow_self m (by omega : k ≠ 0)).mul_right _)] at this
    rw [map_sub]; exact this))
  choose W hW using fun i j => (e4 i j).2
  refine ⟨U0, X.val.map a * Matrix.of W * X'⁻¹.val.map a, fun i j => (e4 i j).1, by
    rw [← e6]; simp [← Matrix.mul_assoc], ?_⟩
  have e7 : X⁻¹.val.map a * T * X'.val.map a = (X⁻¹.val * U0 * X'.val).map a + m ^ (p - 1) • Matrix.of W :=
    Matrix.ext fun i j => by rw [e6]; exact sub_eq_iff_eq_add'.1 (hW i j)
  have := congrArg (fun M => X.val.map a * M * X'⁻¹.val.map a) e7
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul] at this
  simp only [Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ a.map_zero a.map_one,
    Matrix.mul_one] at this
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ a.map_zero a.map_one,
    Matrix.one_mul] at this
  rw [e1, this]
end

theorem dual [Field A] (V : Submodule A (Fin n → A)) {v : Fin n → A}
    (H : ∀ l : Fin n → A, (∀ w ∈ V, l ⬝ᵥ w = 0) → l ⬝ᵥ v = 0) : v ∈ V := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  have e : ∀ w, (fun i => f (Pi.single i 1)) ⬝ᵥ w = f w := fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
  rw [← e]
  exact H _ fun w hw => by rw [e]; exact (Submodule.mem_dualAnnihilator f).1 hf w hw

theorem TiltTensorProperties.sub0 [Field A] {p h : ℕ} {a : A →+* R} {φ : R →+* R} {σ : G → R →+* R} {m τ : R}
    (K : TiltTensorProperties p a φ σ m τ) {X : GL (Fin n) A} {μ ρ Y} (hp : h + 4 ≤ p) (F : IsAbstractFontaineLaffaille p h a φ σ m τ X μ ρ Y)
    (V : Submodule A (Fin n → A)) (hV : ∀ g, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V) :
    ∃ N : Submodule A (Fin n → A), (∀ x ∈ N, ∀ i ≤ h, (∀ b, μ b < i → x b = 0) →
      X.val *ᵥ (fun b => (p : A) ^ (μ b - i) * x b) ∈ N) ∧
      ∀ (n' : ℕ) (c U : Matrix (Fin n) (Fin n') A) (Y' Q' : Matrix (Fin n') (Fin n') R)
        (W : Matrix (Fin n) (Fin n') R),
        Y' * Q' = m ^ h • (1 : Matrix _ _ R) → c.map a * Y' = Y * (U.map a + m ^ (p - 1) • W) →
        LinearMap.range U.mulVecLin = N → LinearMap.range c.mulVecLin = V := by
  let M : Submodule R (Fin n → R) :=
    { carrier := {s | ∀ l : Fin n → A, (∀ w ∈ V, l ⬝ᵥ w = 0) → ((a ∘ l) ᵥ* Y) ⬝ᵥ s = 0}
      zero_mem' := fun l _ => by simp
      add_mem' := fun x y l hl => by rw [dotProduct_add, x l hl, y l hl, add_zero]
      smul_mem' := fun c x hx l hl => by rw [dotProduct_smul, hx l hl, smul_zero] }
  have sat : ∀ t ∈ nonZeroDivisors R, ∀ v, t • v ∈ M → v ∈ M := fun t ht v hv l hl =>
    mem_nonZeroDivisors_iff_left.1 ht _ (by simpa using hv l hl)
  have md : ∀ (f : R →+* R), (∀ x, f (a x) = a x) → ∀ (l : Fin n → A) s,
      f (((a ∘ l) ᵥ* Y) ⬝ᵥ s) = ((a ∘ l) ᵥ* Y.map f) ⬝ᵥ (f ∘ s) := fun f hf l s => by
    simp [dotProduct, vecMul, hf]
  have av : ∀ {k} (l : Fin n → A) (M : Matrix (Fin n) (Fin k) A), a ∘ (l ᵥ* M) = (a ∘ l) ᵥ* M.map a :=
    fun l M => funext fun i => RingHom.map_vecMul a M l i
  have av' : ∀ {k} (l : Fin k → A) (M : Matrix (Fin n) (Fin k) A), a ∘ (M *ᵥ l) = M.map a *ᵥ (a ∘ l) :=
    fun l M => funext fun i => RingHom.map_mulVec a M l i
  have D := K.desc (by omega) n M (sat _ K.nzd) fun g v hv => by
    obtain ⟨W, hW⟩ := F.gal g
    refine ⟨(1 + m ^ (p - 1) • W) *ᵥ (σ g ∘ v), fun l hl => ?_, fun i =>
      ⟨-(W *ᵥ (σ g ∘ v)) i, by simp [add_mulVec, smul_mulVec]⟩⟩
    rw [dotProduct_mulVec, vecMul_vecMul, ← hW, ← vecMul_vecMul, ← av, ← md _ (K.σa g),
      hv _ fun w hw => by rw [← dotProduct_mulVec, hl _ (hV g w hw)], map_zero]
  let N : Submodule A (Fin n → A) :=
    { carrier := {x | ∃ w, a ∘ x + m ^ (p - 3) • w ∈ M}
      zero_mem' := ⟨0, by convert M.zero_mem; ext; simp⟩
      add_mem' := fun ⟨v, x⟩ ⟨w, y⟩ => ⟨v + w, by convert M.add_mem x y using 1; ext; simp; ring⟩
      smul_mem' := fun c x ⟨v, y⟩ => ⟨a c • v, by convert M.smul_mem (a c) y using 1; ext; simp; ring⟩ }
  have p1 : m ^ (p - 1) = m ^ (p - 3) * m ^ 2 := by rw [← pow_add]; congr 1; omega
  have p2 : m ^ (p - 3) = m ^ (h + 1) * m ^ (p - 4 - h) := by rw [← pow_add]; congr 1; omega
  refine ⟨N, fun x ⟨w, hw⟩ i hi hx => ?_, fun n' c U Y' Q' W hY hc hU => ?_⟩
  · choose s hs using fun b => K.sc2 hi (show h < p - 3 by omega) (hx b) (w b)
    refine ⟨m ^ 2 • X.val.map a *ᵥ s, sat _ (K.τn i) _ fun l hl => ?_⟩
    have := congrArg φ (hw l hl)
    rw [md _ K.φa, F.phi, ← vecMul_vecMul, ← dotProduct_mulVec, map_zero, ← mulVec_mulVec] at this
    rw [← this, av', smul_smul, ← p1, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    congr 2
    funext b
    rw [mulVec_diagonal]; exact (hs b).symm
  have e1 : ∀ l : Fin n → A, ∀ y, ((a ∘ l) ᵥ* Y) ⬝ᵥ (a ∘ (U *ᵥ y) + m ^ (p - 1) • W *ᵥ (a ∘ y)) =
      ((a ∘ (l ᵥ* c)) ᵥ* Y') ⬝ᵥ (a ∘ y) := fun l y => by
    rw [av, vecMul_vecMul, hc, ← vecMul_vecMul, ← dotProduct_mulVec _ (_ + _), av', add_mulVec, smul_mulVec]
  have e2 : ∀ l : Fin n → A, (∀ w ∈ V, l ⬝ᵥ w = 0) → l ᵥ* c = 0 := fun l hl =>
    trick K.nzd K.am hY fun j => by
      obtain ⟨w, hw⟩ : U *ᵥ Pi.single j 1 ∈ N := hU ▸ ⟨_, rfl⟩
      have e := e1 l (Pi.single j 1)
      have f := hw l hl
      rw [show a ∘ Pi.single j 1 = Pi.single j 1 by ext k; simp [Pi.single_apply], dotProduct_single_one,
        p1] at e
      rw [dotProduct_add, dotProduct_smul, p2, smul_eq_mul] at e f
      exact ⟨m ^ (p - 4 - h) * (m ^ 2 * ((a ∘ l) ᵥ* Y) ⬝ᵥ W *ᵥ Pi.single j 1 - ((a ∘ l) ᵥ* Y) ⬝ᵥ w),
        by linear_combination f - e⟩
  refine le_antisymm (by
    rintro _ ⟨y, rfl⟩
    exact dual V fun l hl => by rw [mulVecLin_apply, dotProduct_mulVec, e2 l hl, zero_dotProduct])
    fun v hv => dual _ fun l hl => ?_
  have l0 : l ᵥ* c = 0 := funext fun j => by
    have := hl _ ⟨Pi.single j 1, rfl⟩
    rwa [mulVecLin_apply, dotProduct_mulVec, dotProduct_single_one] at this
  have e3 : ∀ j, ∀ s ∈ M, m ^ j ∣ ((a ∘ l) ᵥ* Y) ⬝ᵥ s := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro s hs
      refine Submodule.span_induction (p := fun s _ => m ^ (j + 1) ∣ ((a ∘ l) ᵥ* Y) ⬝ᵥ s) ?_ (by simp)
        (fun x y _ _ a b => by rw [dotProduct_add]; exact dvd_add a b)
        (fun c x _ a => by rw [dotProduct_smul]; exact a.mul_left _) (D hs)
      rintro s ⟨hs, x, hx⟩
      choose w hw using hx
      have es : s = a ∘ x + m ^ (p - 3) • w := funext fun i => sub_eq_iff_eq_add'.1 (hw i)
      obtain ⟨y, rfl⟩ : x ∈ LinearMap.range U.mulVecLin := hU ▸ ⟨w, es ▸ hs⟩
      have p3 : m ^ (p - 3) = m * m ^ (p - 4) := by rw [← pow_succ']; congr 1; omega
      have e : s = (a ∘ (U *ᵥ y) + m ^ (p - 1) • W *ᵥ (a ∘ y)) +
          m • (m ^ (p - 4) • (w - m ^ 2 • W *ᵥ (a ∘ y))) := by
        rw [es, p1, smul_smul, ← p3, smul_sub, smul_smul, mulVecLin_apply]; abel
      have hm : a ∘ (U *ᵥ y) + m ^ (p - 1) • W *ᵥ (a ∘ y) ∈ M := fun l hl => by
        rw [e1, e2 l hl]; simp
      have := ih _ (sat _ K.nzd _ (by
        have := M.sub_mem hs hm
        rwa [sub_eq_iff_eq_add'.2 e] at this))
      rw [e, dotProduct_add, e1, l0, dotProduct_smul, pow_succ']
      simpa using mul_dvd_mul_left m this
  obtain ⟨Q, hQ⟩ := F.inv
  have e4 : ∀ l : Fin n → A, ((a ∘ l) ᵥ* Y) ⬝ᵥ (Q *ᵥ (a ∘ v)) = m ^ h * a (l ⬝ᵥ v) := fun l => by
    rw [dotProduct_mulVec, vecMul_vecMul, hQ, vecMul_smul, vecMul_one, smul_dotProduct,
      RingHom.map_dotProduct, smul_eq_mul]
  obtain ⟨d, hd⟩ := e3 (h + 1) (Q *ᵥ (a ∘ v)) fun l hl => by rw [e4, hl v hv, map_zero, mul_zero]
  rw [e4, pow_succ, mul_assoc, mul_cancel_left_mem_nonZeroDivisors (pow_mem K.nzd h)] at hd
  exact K.am _ ⟨d, hd⟩
end
end TameTaylorWilesSystems.FB
end
section

open Matrix PadicHodge
namespace TameTaylorWilesSystems.FB
noncomputable section
theorem c_inj {A R : Type} [CommRing R] [CommRing A] {n n' h k : ℕ} {a : A →+* R} {m : R}
    (nz : m ∈ nonZeroDivisors R) (am : ∀ x, m ∣ a x → x = 0) {Y Q : Matrix (Fin n) (Fin n) R}
    {Y' Q' : Matrix (Fin n') (Fin n') R} (hY : Y * Q = m ^ h • 1) (hY' : Y' * Q' = m ^ h • 1)
    {c U : Matrix (Fin n) (Fin n') A} {W : Matrix (Fin n) (Fin n') R} (e : Fin n' → Fin n)
    (hU : ∀ i j, U (e i) j = if i = j then 1 else 0) (hk : k ≠ 0)
    (hc : c.map a * Y' = Y * (U.map a + m ^ k • W)) {y} (hy : c *ᵥ y = 0) : y = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = Q' *ᵥ (a ∘ y) := ⟨_, rfl⟩
  have e0 : Y' *ᵥ x = m ^ h • (a ∘ y) := by rw [hx, mulVec_mulVec, hY', smul_mulVec, one_mulVec]
  have e1 : Y *ᵥ ((U.map a + m ^ k • W) *ᵥ x) = 0 := by
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, e0, mulVec_smul,
      show c.map a *ᵥ (a ∘ y) = a ∘ (c *ᵥ y) from funext fun i => (RingHom.map_mulVec a c y i).symm, hy]
    simp
  have e2 := congrArg (Q *ᵥ ·) e1
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, BreuilKisin.GaloisInvariantsOfPeriods.swap (pow_mem nz h) hY, mulVec_zero, Matrix.smul_mul,
    Matrix.one_mul, smul_mulVec] at e2
  have e3 : ∀ i, x i = -(m ^ k * (W *ᵥ x) (e i)) := fun i => by
    have := mem_nonZeroDivisors_iff_left.1 (pow_mem nz h) _ (congrFun e2 (e i))
    rw [add_mulVec, smul_mulVec, Pi.add_apply] at this
    rw [eq_neg_iff_add_eq_zero, ← this]
    simp [mulVec, dotProduct, hU, apply_ite a]
  have e4 : ∀ j i, m ^ j ∣ x i := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro i
      rw [e3, pow_succ', dvd_neg]
      exact mul_dvd_mul (dvd_pow_self _ hk) (Finset.dvd_sum (s := Finset.univ) (f := fun l => W (e i) l * x l) fun l _ => (ih l).mul_left _)
  refine funext fun i => am _ ?_
  obtain ⟨d, hd⟩ : m ^ (h + 1) ∣ (Y' *ᵥ x) i :=
    Finset.dvd_sum (s := Finset.univ) (f := fun l => Y' i l * x l) fun l _ => (e4 _ l).mul_left _
  rw [e0, pow_succ, mul_assoc] at hd
  exact ⟨d, (mul_cancel_left_mem_nonZeroDivisors (pow_mem nz h)).1 hd⟩

variable {p : ℕ} [Fact p.Prime]
theorem toAbstractFontaineLaffaille {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n h : ℕ} {X : GL (Fin n) A} {μ ρ Y}
    (F : IsFontaineLaffaille (p := p) h X μ ρ Y) :
    IsAbstractFontaineLaffaille p h (aR p A) (mφ p A).R (fun g => (mσ A g).R) (iR p A (mu p)) (iR p A (qt p)) X μ ρ Y :=
  ⟨F.le, F.phi, F.inv, F.gal⟩
theorem p_zero {A : Type} [Field A] [Algebra ℤ_[p] A] [Finite A] : (p : A) = 0 := by
  obtain ⟨l, hl⟩ := CharP.exists A
  have h1 := CharP.char_is_prime A l
  by_contra h
  have : p.Coprime l := (Nat.coprime_primes Fact.out h1).2 fun e => h (e ▸ CharP.cast_eq_zero A l)
  have u : IsUnit (l : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 this)
  simpa using u.map (algebraMap ℤ_[p] A)
end
end TameTaylorWilesSystems.FB

namespace TameTaylorWilesSystems
open FB
variable (p : ℕ) [Fact p.Prime]
theorem fontaineLaffailleFullyFaithful_holds : T.FontaineLaffailleFullyFaithful p := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA h0 hp F F' hc =>
  (pk hA.1 h0).ff (by omega) (toAbstractFontaineLaffaille F) (toAbstractFontaineLaffaille F') hc

theorem fLsub (hex : T.FontaineLaffailleExistence p) (hmor : T.FontaineLaffailleFunctorial p) : T.FontaineLaffailleSubobjects p := by
  intro n h A _ _ X μ ρ Y V _ hp F hV
  have hA : IsFiniteLocalPadicAlgebra p A := ⟨Module.Finite.of_finite, inferInstance⟩
  have K := pk (p := p) hA.1 p_zero
  obtain ⟨N, h1, h2⟩ := K.sub0 (by omega) (toAbstractFontaineLaffaille F) V hV
  obtain ⟨S, u, hu, hN⟩ := exists_echelon_basis N μ
  let e : Fin S.card → Fin n := fun b => S.equivFin.symm b
  have eS : ∀ b, e b ∈ S := fun b => (S.equivFin.symm b).2
  have ei : ∀ {b c}, e b = e c ↔ b = c := Subtype.val_inj.trans S.equivFin.symm.injective.eq_iff
  let U : Matrix (Fin n) (Fin S.card) A := Matrix.of fun i b => u (e b) i
  have hU : ∀ i j, U (e i) j = if i = j then 1 else 0 := fun i j => by
    simp only [U, of_apply, (hu _ (eS j)).2.1 _ (eS i), ei]
  have hr : LinearMap.range U.mulVecLin = N := by
    refine le_antisymm ?_ fun v hv => ⟨v ∘ e, ?_⟩
    · rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, mulVec_eq_sum]
      exact Submodule.sum_mem _ fun b _ => by
        rw [op_smul_eq_smul]; exact N.smul_mem _ (hu _ (eS b)).1
    · conv_rhs => rw [hN v hv, ← Finset.sum_coe_sort, ← S.equivFin.symm.sum_comp]
      rw [mulVecLin_apply, mulVec_eq_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [op_smul_eq_smul]; rfl
  choose x hx using fun b => (hr ▸ h1 _ (hu _ (eS b)).1 _ (F.le (e b)) (hu _ (eS b)).2.2 :
    _ ∈ LinearMap.range U.mulVecLin)
  have hX : U * (Matrix.of x)ᵀ = X.val * weightScaledMatrix p μ (μ ∘ e) U :=
    Matrix.ext fun i b => congrFun (hx b) i
  obtain ⟨X', hX'⟩ : IsUnit (Matrix.of x)ᵀ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (mulVecLin _)).2 fun v hv => funext fun b => ?_
    have := congrArg (fun M => ((X⁻¹.val * M) *ᵥ v) (e b)) hX
    simp only [← mulVec_mulVec, show _ *ᵥ v = 0 from hv, mulVec_zero] at this
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
    simpa [mulVec, dotProduct, weightScaledMatrix, hU] using this.symm
  rw [← hX'] at hX
  obtain ⟨ρ', Y', F'⟩ := (hex _ h A X' (μ ∘ e) hA (by omega) fun j => F.le _).1
  have fil : Fil μ (μ ∘ e) U := fun i j => (hu _ (eS j)).2.2 i
  obtain ⟨c, W, hc, -⟩ := hmor _ _ h A X X' _ _ _ _ _ _ U hA (by omega) F F' fil hX
  obtain ⟨Q, hQ⟩ := F.inv
  obtain ⟨Q', hQ'⟩ := F'.inv
  refine ⟨_, X', _, U, c, ρ', Y', W, F', fil, hX, hc, h2 _ c U Y' Q' W hQ' hc hr,
    (injective_iff_map_eq_zero _).2 fun y hy => c_inj K.nzd K.am hQ hQ' e hU (by omega) hc hy,
    fun i v H b hb => ?_⟩
  simpa [mulVec, dotProduct, hU] using H (e b) hb
end TameTaylorWilesSystems
end
section

open Matrix PadicHodge IsLocalRing
namespace TameTaylorWilesSystems.FB
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {O : Type} [CommRing O]

omit [Fact p.Prime] in
theorem phi_D {μ : Fin n → ℕ} {U : Matrix (Fin n) (Fin n) O} (h : Fil μ μ U) :
    diagonal (fun i => (p : O) ^ μ i) * U = weightScaledMatrix p μ μ U * diagonal fun i => (p : O) ^ μ i := by
  ext i j
  rw [diagonal_mul, mul_diagonal, weightScaledMatrix, of_apply]
  by_cases c : μ i < μ j
  · simp [h i j c]
  · rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem lift_range {k : Type} [CommRing k] (f : O →+* k) (hf : Function.Surjective f) {ϖ : O}
    (hk : ∀ x, f x = 0 → ϖ ∣ x) {M M' : Matrix (Fin n) (Fin n) O} (h : M * M' = ϖ • 1)
    {T : Matrix (Fin n) (Fin n) O} (H : ∀ j, (fun i => f (T i j)) ∈ LinearMap.range (M.map f).mulVecLin) :
    ∃ c, M * c = T := by
  choose y hy using H
  choose z hz using fun i j => hf (y j i)
  choose b hb using fun i j => hk (T i j - (M * Matrix.of z) i j) (by
    rw [map_sub, ← congrFun (hy j) i]; simp [mul_apply, mulVec, dotProduct, hz])
  refine ⟨Matrix.of z + M' * Matrix.of b, ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc, h]
  ext i j
  simp [← hb]

theorem ex_U {k : Type} [Field k] (f : O →+* k) (hf : Function.Surjective f) {ϖ : O} (h0 : f ϖ = 0)
    (N : Submodule k (Fin n → k)) (μ : Fin n → ℕ) : ∃ U U' : Matrix (Fin n) (Fin n) O,
      U * U' = ϖ • 1 ∧ Fil μ μ U ∧ Fil μ μ U' ∧ LinearMap.range (U.map f).mulVecLin = N := by
  classical
  obtain ⟨S, u, hu, hN⟩ := exists_echelon_basis N μ
  obtain ⟨s, s0, hs⟩ : ∃ s : k → O, s 0 = 0 ∧ ∀ x, f (s x) = x :=
    ⟨fun x => if x = 0 then 0 else (hf x).choose, by simp, fun x => by
      dsimp only
      split_ifs with c
      · simp [c]
      · exact (hf x).choose_spec⟩
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun a j => if j ∈ S ∧ a ∉ S then s (u j a) else 0
  have M2 : M * M = 0 := Matrix.ext fun i j => by
    rw [mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun l _ => by by_cases c : l ∈ S <;> simp [M, c]
  have MF : ∀ i j, μ i < μ j → M i j = 0 := fun i j c => by
    simp only [M, of_apply]; split_ifs with d
    · rw [(hu j d.1).2.2 i c, s0]
    · rfl
  have ne : ∀ {i j}, μ i < μ j → i ≠ j := by rintro i _ c rfl; omega
  have e : ((1 + M) * diagonal fun j => if j ∈ S then 1 else ϖ).map f =
      Matrix.of fun i j => if j ∈ S then u j i else 0 := by
    ext i j
    by_cases c : j ∈ S
    · by_cases d : i ∈ S
      · simp [M, c, d, (hu j c).2.1 i d, one_apply, apply_ite f]
      · simp [M, c, d, hs, one_apply_ne (show i ≠ j from fun e => d (e ▸ c))]
    · simp [c, h0]
  refine ⟨(1 + M) * diagonal fun j => if j ∈ S then 1 else ϖ,
    (diagonal fun j => if j ∈ S then ϖ else 1) * (1 - M), ?_, fun i j c => ?_, fun i j c => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun i => (if i ∈ S then 1 else ϖ) * if i ∈ S then ϖ else 1) = fun _ => ϖ from
        funext fun i => by split_ifs <;> simp, ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul]
    simp [mul_sub, add_mul, M2]
  · simp [MF i j c, one_apply_ne (ne c)]
  · simp [MF i j c, one_apply_ne (ne c)]
  · rw [e]
    refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
    · rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, mulVec_eq_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [op_smul_eq_smul]
      refine N.smul_mem _ ?_
      by_cases c : b ∈ S
      · convert (hu b c).1; ext; simp [c]
      · convert N.zero_mem; ext; simp [c]
    · conv_rhs => rw [hN v hv]
      ext i
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem map_smul_ringHom {R S k l : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (M : Matrix k l R) :
    (r • M).map f = f r • M.map f := Matrix.ext fun _ _ => map_mul f _ _
variable [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
theorem lat (hex : T.FontaineLaffailleExistence p) (hmor : T.FontaineLaffailleFunctorial p) (p0 : (p : O) ≠ 0) (p1 : ¬ IsUnit (p : O)) {h : ℕ}
    (hp : h + 4 ≤ p) (ρ : Γ p → GL (Fin n) O) (d : O) : d ≠ 0 → ∀ X μ ρ₁ Y (c : Matrix (Fin n) (Fin n) O),
      c.det = d → IsFontaineLaffaille (p := p) h X μ ρ₁ Y → (∀ g, (ρ₁ g).val * c = c * (ρ g).val) →
      ∃ X μ Y, IsFontaineLaffaille (p := p) h X μ ρ Y := by
  induction d using (wellFounded_dvdNotUnit (α := O)).induction with
  | _ d ih =>
  rintro d0 X μ ρ₁ Y c rfl F hc
  have ca : ∀ (m : Mor p O O) (_ : ∀ x, m.x x = x) (M : Matrix (Fin n) (Fin n) O),
      (M.map (aR p O)).map m.R = M.map (aR p O) := fun m hm M => Matrix.ext fun _ _ =>
    (m.morphism_map_coeff _).trans (congrArg _ (hm _))
  by_cases hu : IsUnit c.det
  · obtain ⟨C, rfl⟩ := (isUnit_iff_isUnit_det c).2 hu
    obtain ⟨Q, hQ⟩ := F.inv
    refine ⟨X, μ, C⁻¹.val.map (aR p O) * Y, F.le, ?_, ⟨Q * C.val.map (aR p O), ?_⟩, fun g => ?_⟩
    · rw [Matrix.map_mul, ca _ fun _ => rfl, F.phi, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    · obtain ⟨W, hW⟩ := F.gal g
      refine ⟨W, ?_⟩
      rw [Matrix.map_mul, ca _ fun _ => rfl, Matrix.mul_assoc, ← hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.map_mul, ← Matrix.map_mul, show (ρ g).val * C⁻¹.val = C⁻¹.val * (ρ₁ g).val by
          rw [Units.mul_inv_eq_iff_eq_mul, Matrix.mul_assoc, hc, Units.inv_mul_cancel_left]]
  have hA : IsFiniteLocalPadicAlgebra p O := ⟨inferInstance, inferInstance⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let f : O →ₐ[ℤ_[p]] ResidueField O := IsScalarTower.toAlgHom _ _ _
  have fz : ∀ x, f x = 0 ↔ ¬ IsUnit x := fun x => residue_eq_zero_iff x
  have hf : Function.Surjective f := residue_surjective
  have hk : ∀ x, f.toRingHom x = 0 → ϖ ∣ x := fun x hx => by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]; exact (fz x).1 hx
  have K := pk (p := p) (A := ResidueField O) (Module.Finite.of_surjective f.toLinearMap hf)
    (by rw [← map_natCast f, fz]; exact p1)
  have red := fun X μ hμ => ((hex n h O X μ hA (by omega) hμ).2.2 _ f).1
  obtain ⟨N, h1, h2⟩ := K.sub0 hp (toAbstractFontaineLaffaille (red X μ F.le _ _ F)) (LinearMap.range (c.map f).mulVecLin) (by
    rintro g _ ⟨v, rfl⟩
    refine ⟨(ρ g).val.map f *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← hc,
      Matrix.map_mul]; rfl)
  obtain ⟨U, U', hU, fU, fU', rU⟩ := ex_U f.toRingHom hf ((fz ϖ).2 hϖ.not_isUnit) N μ
  have nz := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  obtain ⟨x, hx⟩ := lift_range f.toRingHom hf hk hU (T := X.val * weightScaledMatrix p μ μ U) fun j => by
    rw [rU]
    convert h1 ((U.map f.toRingHom) *ᵥ Pi.single j 1) (rU ▸ ⟨_, rfl⟩) (μ j) (F.le j) fun b hb => by
      simp [fU b j hb] using 1
    ext i
    simp [mul_apply, mulVec, dotProduct, weightScaledMatrix, Pi.single_apply]
  have dU : U.det ≠ 0 := fun e => by
    have := congrArg det hU
    rw [det_mul, e, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hϖ.ne_zero this.symm
  have dD : (diagonal fun i => (p : O) ^ μ i).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ p0
  obtain ⟨X', rfl⟩ : IsUnit x := by
    have e1 := congrArg det (phi_D (p := p) fU)
    have e2 := congrArg det hx
    rw [det_mul, det_mul, mul_comm] at e1 e2
    rw [← mul_right_cancel₀ dD e1] at e2
    rw [isUnit_iff_isUnit_det, mul_right_cancel₀ dU e2, ← isUnit_iff_isUnit_det]
    exact X.isUnit
  have hx' : U' * X.val = X'.val * weightScaledMatrix p μ μ U' := BreuilKisin.GaloisInvariantsOfPeriods.left_cancel nz hU (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, hx, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
    have : weightScaledMatrix p μ μ U * weightScaledMatrix p μ μ U' * (diagonal fun i => (p : O) ^ μ i) =
        (ϖ • 1) * diagonal fun i => (p : O) ^ μ i := by
      rw [Matrix.mul_assoc, ← phi_D fU', ← Matrix.mul_assoc, ← phi_D fU, Matrix.mul_assoc, hU]; simp
    rw [show weightScaledMatrix p μ μ U * weightScaledMatrix p μ μ U' = ϖ • 1 from Matrix.ext fun i j => mul_right_cancel₀
      (pow_ne_zero (μ j) p0) (by simpa only [mul_diagonal] using congrFun (congrFun this i) j)]
    simp)
  obtain ⟨ρ', Y', F'⟩ := (hex n h O X' μ hA (by omega) F.le).1
  obtain ⟨c2, W, e1, e2⟩ := hmor _ _ h O X X' _ _ _ _ _ _ U hA (by omega) F F' fU hx
  obtain ⟨c3, W', e3, -⟩ := hmor _ _ h O X' X _ _ _ _ _ _ U' hA (by omega) F' F fU' hx'
  obtain ⟨Q, hQ⟩ := F.inv
  have e4 : c2 * c3 = ϖ • 1 := by
    have : (c2 * c3 - ϖ • 1).map (aR p O) * Y = iR p O (mu p) ^ (p - 1) •
        (Y * (W * U'.map (aR p O) + (U.map (aR p O) + iR p O (mu p) ^ (p - 1) • W) * W')) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.map_mul, Matrix.mul_assoc, e3,
        ← Matrix.mul_assoc, e1, Matrix.mul_assoc, Matrix.mul_add _ (U'.map _), Matrix.add_mul,
        ← Matrix.map_mul, hU, map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _)]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_add, smul_smul, ← pow_add]
      abel
    refine sub_eq_zero.1 (Matrix.ext fun i => congrFun (trick (a := aR p O) (AinfFrobeniusEquations.mem_nonZeroDivisors_of_coeff_ne_zero AinfFrobeniusEquations.c0_mu)
      (fun x ⟨y, hy⟩ => AinfFrobeniusEquations.eq_zero_of_aR_eq_mu_mul x y hy) hQ (x := (c2 * c3 - ϖ • 1) i) fun j => ?_))
    exact (pow_dvd_pow _ (by omega)).trans ⟨_, congrFun (congrFun this i) j⟩
  obtain ⟨Q', hQ'⟩ := (red X' μ F.le _ _ F').inv
  have cb : ∀ M : Matrix (Fin n) (Fin n) O, (M.map (aR p O)).map (mx (p := p) f).R = (M.map f).map (aR p _) :=
    fun M => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have e5 := h2 n (c2.map f) (U.map f) _ Q' (W.map (mx f).R) hQ' (by
    have := congrArg (·.map (mx (p := p) f).R) e1
    simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), map_smul_ringHom, cb, map_pow, Mor.morphism_map_ainf] at this
    exact this) rU
  obtain ⟨c1, rfl⟩ := lift_range f.toRingHom hf hk e4 (T := c) fun j =>
    (e5 ▸ ⟨Pi.single j 1, by ext; simp⟩ : _ ∈ LinearMap.range (c2.map f).mulVecLin)
  rw [det_mul] at d0
  refine ih _ ⟨right_ne_zero_of_mul d0, c2.det, fun u => hu ?_, by rw [det_mul, mul_comm]⟩
    (right_ne_zero_of_mul d0) X' μ ρ' Y' c1 rfl F' fun g => BreuilKisin.GaloisInvariantsOfPeriods.left_cancel nz e4 (by
      rw [← Matrix.mul_assoc, ← e2, Matrix.mul_assoc, hc, Matrix.mul_assoc])
  have s1 : Function.Surjective (c2.map f).mulVec := mulVec_surjective_iff_isUnit.2
    (((isUnit_iff_isUnit_det _).2 u).map f.toRingHom.mapMatrix)
  have s2 : Function.Surjective ((c2 * c1).map f).mulVec := fun v => by
    have : v ∈ LinearMap.range (c2.map f).mulVecLin := s1 v
    rwa [e5] at this
  have := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 s2)
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at this
  exact not_not.1 fun e => this.ne_zero ((fz _).2 e)
end
end TameTaylorWilesSystems.FB
end
