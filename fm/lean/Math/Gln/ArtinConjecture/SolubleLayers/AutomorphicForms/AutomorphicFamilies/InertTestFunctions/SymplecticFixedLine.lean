import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.TorusContinuity
namespace ArtinSoluble.X.OutI
open MeasureTheory ArtinGalois.AW
open ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.BaseChangeLemmaOfInputs (tSp)
open ArtinGalois.AutomorphicAnalyticInputs (weylNumeratorGL weylNumeratorSp)

noncomputable section
namespace SymplecticFixedLine
open Finset Matrix
variable {N n : ℕ} {T : Type}

open MvPolynomial in
theorem symm_mem (S : Subalgebra ℂ (T → ℂ)) (y : T → Fin N → ℂ) (h : ∀ m : ℕ, (fun t => ∑ i, y t i ^ m) ∈ S) {P : MvPolynomial (Fin N) ℂ} (s : P.IsSymmetric) :
    (fun t => eval (y t) P) ∈ S := by
  let A := S.comap (Pi.algHom ℂ _ fun t => aeval (y t))
  have es (k) : esymm (Fin N) ℂ k ∈ A := by
    induction k using Nat.strong_induction_on with | _ k ih =>
    obtain rfl | k0 := eq_or_ne k 0
    · simp
    rw [← A.mem_toSubmodule, ← Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℂ)).2 k0), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    have sg := A.pow_mem (A.neg_mem A.one_mem)
    exact A.mul_mem (sg _) (A.sum_mem fun a m => A.mul_mem (A.mul_mem (sg _) (ih _ (mem_filter.1 m).2))
      (show (fun t => eval (y t) (psum _ _ a.2)) ∈ S by simpa [psum] using h a.2))
  obtain ⟨Q, e⟩ := esymmAlgHom_surjective ℂ le_rfl ⟨P, s⟩
  exact (Algebra.adjoin_le (S := A) (Set.range_subset_iff.2 fun i : Fin (Fintype.card (Fin N)) => es (i + 1))
    ((aeval_range _).le ⟨Q, (esymmAlgHom_apply Q).symm.trans (congrArg Subtype.val e)⟩) : P ∈ A)

theorem schur_mem (S : Subalgebra ℂ (T → ℂ)) (y : T → Fin N → ℂ) (u : ∀ t i, ‖y t i‖ = 1) (h : ∀ m : ℕ, (fun t => ∑ i, y t i ^ m) ∈ S)
    (h' : ∀ m : ℕ, (fun t => star (∑ i, y t i ^ m)) ∈ S) (l) : (fun t => SymplecticTransfer.schur l (y t)) ∈ S := by
  have s : (∏ i, .X i : MvPolynomial (Fin N) ℂ).IsSymmetric := fun e => by simpa using Equiv.prod_comp e MvPolynomial.X
  have pw (k : ℤ) : (fun t => (∏ i, y t i) ^ k) ∈ S := by
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa [Pi.pow_def] using S.pow_mem (symm_mem S y h s) k
    · simpa [Pi.pow_def] using S.pow_mem (symm_mem S (fun t i => (y t i)⁻¹) (by simpa only [Complex.inv_eq_conj (u _ _), Complex.star_def, map_sum, map_pow] using h') s) k
  have hc (k) : (fun t => SymplecticTransfer.hc (y t) k) ∈ S := by
    unfold SymplecticTransfer.hc; split_ifs <;> first | exact S.zero_mem | exact symm_mem S y h (MvPolynomial.hsymm_isSymmetric _ _ _)
  have dt (M : T → Matrix (Fin N) (Fin N) ℂ) (h : ∀ i j, (M · i j) ∈ S) : (fun t => (M t).det) ∈ S := by
    convert S.sum_mem (t := univ) fun (σ : Equiv.Perm (Fin N)) _ => S.mul_mem (S.intCast_mem σ.sign) (S.prod_mem (t := univ) fun i _ => h (σ i) i)
    simp [det_apply']
  exact S.mul_mem (pw _) (dt _ fun _ _ => hc _)

theorem schur_congr {x y : Fin N → ℂ} (u : ∀ i, ‖x i‖ = 1) (v : ∀ i, ‖y i‖ = 1) (h : ∀ m : ℕ, ∑ i, x i ^ m = ∑ i, y i ^ m) (l) : SymplecticTransfer.schur l x = SymplecticTransfer.schur l y :=
  schur_mem (AlgHom.equalizer (Pi.evalAlgHom ℂ _ true) (Pi.evalAlgHom ℂ (fun _ => ℂ) false)) (cond · x y) (Bool.forall_bool.2 ⟨v, u⟩) h (fun m => congrArg star (h m)) l

def ex (l : Fin N → ℤ) (i : Fin N) : ℤ := l i + N - 1 - i.1
theorem ex_anti {l : Fin N → ℤ} (h : Antitone l) : StrictAnti (ex l) := fun i j lt => by have := h lt.le; simp only [ex]; omega

def dif (l : Fin (N + 1) → ℤ) (r : Fin N) (z : ℂ) : ℂ := ∑ k ∈ Ico (ex l r.succ) (ex l r.castSucc), z ^ k

theorem sum_Ico_telescope (f : ℤ → ℂ) {a b : ℤ} (h : a ≤ b) : ∑ k ∈ Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, h using Int.le_induction with
  | base => simp
  | succ b h ih => rw [← insert_Ico_right_eq_Ico_add_one h, sum_insert (by simp), ih]; ring

variable {l : Fin (N + 1) → ℤ}
theorem row_mul (h : Antitone l) (r) {z : ℂ} (z0 : z ≠ 0) : (1 - z) * dif l r z = z ^ ex l r.succ - z ^ ex l r.castSucc := by
  rw [← sum_Ico_telescope (z ^ ·) (ex_anti h r.castSucc_lt_succ).le, dif, Finset.mul_sum]; exact sum_congr rfl fun k _ => by rw [zpow_add_one₀ z0]; ring

theorem alt_eq (h : Antitone l) {t : Fin (N + 1) → ℂ} (t0 : ∀ i, t i ≠ 0) (one : t 0 = 1) :
    weylNumeratorGL l t = (∏ c : Fin N, (1 - t c.succ)) * (of fun r c => dif l r (t c.succ)).det := by
  refine (det_eq_of_forall_row_eq_smul_add_pred (A := of fun i k => t k ^ ex l i) (B := of (Fin.cons (t · ^ ex l 0) fun r k => (1 - t k) * dif l r (t k))) 1
    (by simp) (by simp [row_mul h _ (t0 _)])).trans ?_
  rw [det_succ_column_zero, Fin.sum_univ_succ, ← det_mul_row]; simp [one, submatrix]

def unitCirclePoint (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)
def two (l : Fin (N + 1) → ℤ) (a b : Fin N) (z : ℂ) : ℂ := dif l a z * dif l b z⁻¹ * (z - z⁻¹)

theorem int_two (h : Antitone l) (a b) : IntegrableOn (fun θ => two l a b (unitCirclePoint θ)) (.Ioc 0 1) ∧
    ∫ θ in .Ioc 0 1, two l a b (unitCirclePoint θ) = (if a.castSucc = b.succ then 1 else 0) - if a.succ = b.castSucc then 1 else 0 := by
  have e (θ) : two l a b (unitCirclePoint θ) = ∑ x ∈ Ico (ex l a.succ) (ex l a.castSucc) ×ˢ Ico (ex l b.succ) (ex l b.castSucc), (unitCirclePoint θ ^ (x.1 + 1 - x.2) - unitCirclePoint θ ^ (x.1 - 1 - x.2)) := by
    have z0 : unitCirclePoint θ ≠ 0 := Complex.exp_ne_zero _
    rw [two, dif, dif, sum_mul_sum, ← sum_product', Finset.sum_mul]
    exact sum_congr rfl fun x _ => by simp only [zpow_sub₀ z0, zpow_add₀ z0, _root_.inv_zpow, zpow_one]; ring
  have i (k : ℤ) : Integrable (unitCirclePoint · ^ k) (volume.restrict (.Ioc 0 1)) := (cont_circ k).integrableOn_Ioc
  simp only [e]
  refine ⟨integrable_finset_sum _ fun _ _ => (i _).sub (i _), (integral_finset_sum _ fun _ _ => (i _).sub (i _)).trans ?_⟩
  simp only [Pi.sub_apply, integral_sub (i _) (i _)]
  simp only [unitCirclePoint, circ_int, sum_product, sub_eq_zero, ← (ex_anti h).injective.eq_iff (a := a.succ), ← (ex_anti h).injective.eq_iff (a := a.castSucc)]
  have x := ex_anti h a.castSucc_lt_succ
  have y := ex_anti h b.castSucc_lt_succ
  have z : ex l a.succ = ex l b.succ ∧ ex l a.castSucc = ex l b.castSucc ∨ ex l a.castSucc ≤ ex l b.succ ∨ ex l b.castSucc ≤ ex l a.succ := by
    simp [(ex_anti h).injective.eq_iff, (ex_anti h).le_iff_ge]; omega
  clear e i
  generalize ex l a.succ = A, ex l a.castSucc = B, ex l b.succ = C, ex l b.castSucc = D at *
  refine (sum_congr rfl fun k _ => ?_).trans ((sum_Ico_telescope (fun k => -((if k ∈ Ico C D then 1 else 0) + if k - 1 ∈ Ico C D then 1 else 0)) x.le).trans ?_)
  · simp only [sum_sub_distrib, sum_ite_eq, add_sub_cancel_right]; ring
  · simp only [mem_Ico]; split_ifs <;> first | omega | norm_num

def gen (a : Fin n ⊕ Fin n) (z : ℂ) : ℂ := ∑ j ∈ range (n - a.elim Fin.val Fin.val), z ^ (a.elim Fin.val (·.1 + 1) + 2 * j)

theorem density {x : Fin n → ℂ} (u : ∀ i, ‖x i‖ = 1) (ne : ∀ i, x i ^ 2 ≠ 1) :
    (‖weylNumeratorSp 0 x‖ ^ 2 : ℝ) = (of fun a c => gen a (Sum.elim x x⁻¹ c)).det * ∏ i, (x i - (x i)⁻¹) := by
  have x0 (i) : x i ≠ 0 := norm_ne_zero_iff.1 (by simp [u])
  let S := of fun (k i : Fin n) => x i ^ (n - k.1) - (x i)⁻¹ ^ (n - k.1)
  have al : weylNumeratorSp 0 x = S.det := congrArg det (by
    ext k i; simp only [S, of_apply, Pi.zero_apply, zero_add, ← Nat.cast_sub k.2.le, _root_.zpow_neg, zpow_natCast, inv_pow])
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, ∀ z, w z = z ^ n / (z ^ 2 - 1) := ⟨_, fun _ => rfl⟩
  have g1 (k : Fin n) {z : ℂ} (z0 : z ≠ 0) (ne : z ^ 2 ≠ 1) : gen (.inl k) z = (z ^ (n - k.1) - z⁻¹ ^ (n - k.1)) * w z := by
    simp only [gen, Sum.elim_inl, pow_add, pow_mul, ← Finset.mul_sum, geom_sum_eq ne, hw]
    rw [← pow_sub_mul_pow z k.2.le, pow_right_comm, inv_pow]; field_simp
  have g2 (k : Fin n) (z) : gen (.inr k) z = gen (.inl k) z * z := by
    simp only [gen, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have : (of fun a c => gen a (Sum.elim x x⁻¹ c)) = fromBlocks S 0 (S * diagonal x) (S * diagonal (x⁻¹ - x)) * fromBlocks 1 1 0 1 * 
      diagonal (Sum.elim (fun i => w (x i)) fun i => -w (x i)⁻¹) := by
    ext (k | k) (i | i) <;> simp [fromBlocks_multiply, g2, g1 k (x0 i) (ne i), g1 k (inv_ne_zero (x0 i)) (by rw [inv_pow, inv_ne_one]; exact ne i), S] <;> ring
  have cj : starRingEnd ℂ S.det = (∏ i, ((x i)⁻¹ - x i) * w (x i) * -w (x i)⁻¹ * (x i - (x i)⁻¹)) * S.det := by
    rw [prod_eq_pow_card (b := -1) fun i _ => by
      have := x0 i; have := sub_ne_zero.2 (ne i); have := sub_ne_zero.2 (ne i).symm
      simp only [hw, inv_pow]; field_simp]
    rw [card_univ, ← det_neg, RingHom.map_det]; congr 1; ext k i; simp [S, ← Complex.inv_eq_conj (u i)]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', al, cj, this]
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_diagonal, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, Pi.sub_apply, Pi.inv_apply]
  ring

theorem ae_ne (n : ℕ) : ∀ᵐ θ ∂nu n, ∀ i, ep θ i ^ 2 ≠ 1 := ae_all_iff.2 fun i =>
  (ae_all_iff.2 fun k : ℤ => Measure.ae_eval_ne (fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)) i (k / 2)).mono fun θ h e => by
    rw [ep, sq, ← Complex.exp_add, Complex.exp_eq_one_iff] at e
    obtain ⟨k, e⟩ := e
    exact h k (Complex.ofReal_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero (by push_cast; linear_combination e / 2)))

theorem const (n : ℕ) : ∃ C : ℂ, ∀ l, Antitone l → ∫ θ, SymplecticTransfer.schur l (tSp (ep θ)) * (‖weylNumeratorSp 0 (ep θ)‖ ^ 2 : ℝ) ∂nu n = C := by
  obtain ⟨ε, hε⟩ : ∃ ε : Fin n ⊕ Fin n ≃ Fin (2 * n), ∀ x c, tSp x (ε c).succ = Sum.elim x x⁻¹ c := by
    refine ⟨.ofBijective (Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨2 * n - 1 - i, by have := i.2; omega⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨by rintro (i | i) (j | j) <;> simp <;> omega, by simp [two_mul]⟩), fun x => Sum.forall.2 ⟨by simp [tSp], fun i => ?_⟩⟩
    simp [tSp, show ¬ 2 * n - 1 - i < n by omega, show 2 * n - (2 * n - 1 - i + 1) = i by omega]
  have sp (a : Fin n ⊕ Fin n) : gen a ∈ Submodule.span ℂ (Set.range fun b => dif 0 (ε b)) := by
    have mon (k) (h : k < 2 * n) : (· ^ k) ∈ Set.range fun b => dif 0 (ε b) := ⟨ε.symm (Fin.rev ⟨k, h⟩), funext fun z =>
      (sum_congr (s₂ := {(k : ℤ)}) (by ext; simp [ex]; omega) fun _ _ => rfl).trans (by simp)⟩
    unfold gen; rw [← Finset.sum_fn]
    exact sum_mem fun j m => Submodule.subset_span (mon _ (by cases a <;> simp at m ⊢ <;> omega))
  choose P hP using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (sp a)
  refine ⟨(of P).det * ∑ σ : Equiv.Perm (Fin n ⊕ Fin n), ((σ.sign : ℤ) : ℂ) * ∏ i, ∫ θ in .Ioc 0 1, two 0 (ε (σ (.inl i))) (ε (σ (.inr i))) (unitCirclePoint θ), fun l h => ?_⟩
  have h0 : Antitone (0 : Fin (2 * n + 1) → ℤ) := antitone_const
  trans ∫ θ, (of P).det * ∑ σ : Equiv.Perm (Fin n ⊕ Fin n), ((σ.sign : ℤ) : ℂ) * ∏ i, two l (ε (σ (.inl i))) (ε (σ (.inr i))) (ep θ i) ∂nu n
  · refine integral_congr_ae ((ae_ne n).mono fun θ ne => ?_)
    have t0 (i) : tSp (ep θ) i ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_tSp])
    have n1 (i) : ep θ i ≠ 1 := fun e => ne i (by simp [e])
    have := schur_mul_alternantA_zero l h _ t0
    rw [alt_eq h t0 (by simp [tSp]), alt_eq h0 t0 (by simp [tSp]), mul_left_comm,
      mul_right_inj' (prod_ne_zero_iff.2 (ε.surjective.forall.2 fun c _ => sub_ne_zero.2 (Ne.symm (by cases c <;> simp [hε, n1]))))] at this
    simp only [← det_submatrix_equiv_self ε, submatrix, of_apply, hε] at this
    beta_reduce
    rw [density (norm_torusExp θ) ne, show (of fun a c => gen a (Sum.elim (ep θ) (ep θ)⁻¹ c)) = of P * of fun a c => dif 0 (ε a) (Sum.elim (ep θ) (ep θ)⁻¹ c) by
      ext a c; simp [← hP, Matrix.mul_apply], det_mul, ← mul_assoc, mul_left_comm, this, mul_assoc]
    congr 1
    simp only [det_apply', Finset.sum_mul, two, prod_mul_distrib, Fintype.prod_sum_type, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.inv_apply, mul_assoc]
  rw [integral_const_mul, integral_finset_sum]
  · refine congrArg _ (sum_congr rfl fun σ _ => ?_)
    rw [integral_const_mul, int_prod]
    exact congrArg _ (prod_congr rfl fun i _ => (int_two h _ _).2.trans (int_two h0 _ _).2.symm)
  · exact fun σ _ => (Integrable.fintype_prod fun i => (int_two h (ε (σ (.inl i))) (ε (σ (.inr i)))).1).const_mul _

end SymplecticFixedLine
end

theorem integral_schur (hW : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {n : ℕ} (hn : 1 ≤ n) {sp : Prop} (hsp : ¬ sp) (μ : Measure (grp n sp))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (e : grp n sp → Fin (2 * n + 1) → ℂ) (h1 : ∀ o i, ‖e o i‖ = 1)
    (hc : ∀ o : grp n sp, Matrix.charpoly o.val.val = ∏ i, (Polynomial.X - Polynomial.C (e o i)))
    (ht : ∀ (o : grp n sp) (m : ℕ), (o.val.val ^ m).trace = ∑ i, e o i ^ m) {l : Fin (2 * n + 1) → ℤ} (hl : Antitone l) :
    ∫ o, SymplecticTransfer.schur l (e o) ∂μ = 1 := by
  have key (l) : ∫ o, SymplecticTransfer.schur l (e o) ∂μ = ((2 ^ n * n.factorial : ℕ) : ℂ)⁻¹ * ∫ θ, SymplecticTransfer.schur l (tSp (ep θ)) * (‖weylNumeratorSp 0 (ep θ)‖ ^ 2 : ℝ) ∂nu n := by
    rw [hW n sp hsp μ ‹_› ‹_› _ (SymplecticFixedLine.schur_mem (ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) e h1 (fun m => Algebra.subset_adjoin ⟨m, .inl (by simp only [ht])⟩)
      (fun m => Algebra.subset_adjoin ⟨m, .inr (by simp only [ht])⟩) l), torusMean_eq]
    refine congrArg _ (integral_congr_ae (.of_forall fun θ => congrArg (· * _) (SymplecticFixedLine.schur_congr (h1 _) (norm_tSp θ) (fun m => ?_) l)))
    rw [← ht, val_mk_diagonal_symplecticTorus hsp, Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
  obtain ⟨C, h⟩ := SymplecticFixedLine.const n
  rw [key, h l hl, ← h (fun _ => 0) antitone_const, ← key]; simp [WhittakerFunctionals.schur_zero]

end ArtinSoluble.X.OutI
