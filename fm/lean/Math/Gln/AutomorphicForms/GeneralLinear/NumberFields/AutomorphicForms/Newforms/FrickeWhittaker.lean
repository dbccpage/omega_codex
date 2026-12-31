import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.LastColumns

open NumberField Filter Complex RamanujanSelberg Matrix IsUltrametricDist
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.LocalLevelBound (Row)
open GeneralLinearForms.LocalZetaFunction (Chr)
open GeneralLinearForms.SpinorDefinitions (kv)
namespace Chain

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k} {ψ : kv v → ℂ} {δ t : (kv v)ˣ} {W : GL (Fin (m + 1)) (kv v) → ℂ} {w z S : ℂ}

variable (δ t) in
def D (p : ℕ) : GL (Fin (m + 1)) (kv v) := dg fun j => δ ^ (m - j.val) * if j.val ≤ p then 1 else t
variable (δ t) in
def g0 : GL (Fin (m + 1)) (kv v) := dg fun i => if i = Fin.last m then δ / t else δ

theorem near {ρ} (c : Chr ψ ρ) {x y} (h : ‖x - y‖ ≤ ρ) : ψ x = ψ y := by
  rw [← sub_add_cancel x y, c.add, c.one _ h, one_mul]

theorem left (c : Chr ψ ‖δ.val‖) (hU : ∀ u x, Uni u → W (u * x) = ψ (sup 0 u) * W x) (r : Fin m) {A : Fin (m + 1) → Fin (m + 1) → kv v} (hA : ∀ a b, ‖A a b‖ ≤ 1) (x) :
    W (D δ t r * (un A * x)) = ψ (δ * A r.castSucc r.succ / t) * W (D δ t r * x) := by
  rw [show D δ t r * (un A * x) = D δ t r * un A * (D δ t r)⁻¹ * (D δ t r * x) by group, D, hU _ _ (ShintaniRecursionProof.unipotent_diagonal_conj₄ _ (unipotent_unitriangular A))]
  refine congrArg (· * _) (near c ?_)
  rw [show δ * A r.castSucc r.succ / t = ∑ a, ∑ b, if a = r.castSucc ∧ b = r.succ then δ * A a b / t else 0 by simp [ite_and], SymmetricFunctions.sup, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ => ?_
  simp only [ShintaniRecursionProof.diagonal_conj_apply₅, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, unitriangular_val₂, Fin.lt_def]
  by_cases h : a.val + 1 = b.val
  · rw [show m - a.val = m - b.val + 1 by omega, pow_succ]
    have := mul_le_of_le_one_right (norm_nonneg δ.val) (hA a b)
    rw [← norm_mul] at this
    split_ifs <;> first | omega | (convert this using 2; simp; (try field_simp); done) | (refine le_of_eq_of_le (norm_eq_zero.2 ?_) (norm_nonneg _); simp; field_simp; ring)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

theorem cls (t1 : ‖t.val‖ ≤ 1) (hK : ∀ κ ∈ KO v (m + 1), Row v t.val κ.val → ∀ x, W (x * κ) = W x) {κ κ'} (h : κ ∈ KO v (m + 1)) (h' : κ' ∈ KO v (m + 1))
    (c : LastColumnsCongruent t.val κ κ') (x) : W (x * (κ * g0 δ t)) = W (x * (κ' * g0 δ t)) := by
  have c := c.mul (inv_mem h')
  have e := mem_integralGL_iff₆.1 (mul_mem (inv_mem h') h)
  rw [inv_mul_cancel] at c
  rw [show x * (κ * g0 δ t) = x * (κ' * g0 δ t) * ((g0 δ t)⁻¹ * (κ'⁻¹ * κ) * g0 δ t) by group]
  generalize κ'⁻¹ * κ = η at c e
  have l : ∀ b, ‖t.val‖ * ‖η.val (Fin.last m) b‖ ≤ ‖t.val‖ := fun b => mul_le_of_le_one_right (norm_nonneg _) (e.1 _ _)
  refine hK _ (mem_integralGL_iff₆.2 ⟨fun a b => ?_, ?_⟩) (fun b => ?_) _
  · rw [g0, LocalIwasawaDecomposition.diagonal_inv_mul_mul_diagonal_apply]
    split_ifs with i j j
    · simpa using e.1 a b
    · simpa [i] using (l b).trans t1
    · simpa [i, j, one_apply, div_eq_mul_inv, inv_mul_le_iff₀ (norm_pos_iff.2 t.ne_zero)] using c a
    · simpa using e.1 a b
  · rw [Units.val_mul, Units.val_mul, det_units_conj', e.2]
  · rw [g0, LocalIwasawaDecomposition.diagonal_inv_mul_mul_diagonal_apply]
    by_cases j : b = Fin.last m
    · simpa [j] using c (Fin.last m)
    · simpa [j] using l b

theorem D_succ (r : Fin m) {π : Equiv.Perm (Fin (m + 1))} (hπ : π r.succ = Fin.last m) :
    D δ t r * (pm π * g0 δ t) = D δ t (r + 1) * pm π * blockScalarDiagonal (m + 1) δ := Units.ext <| Matrix.ext fun a b => by
  simp only [D, g0, dg, blockScalarDiagonal, Units.val_mul, mul_diagonal, diagonal_mul, permMatrix_val₃, b.2, ite_true]
  by_cases h : π a = b
  · subst h
    simp only [← hπ, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | omega | (simp; try field_simp)
  · simp [h]

theorem step (c : Chr ψ ‖δ.val‖) (t1 : ‖t.val‖ ≤ 1) (hU : ∀ u x, Uni u → W (u * x) = ψ (sup 0 u) * W x)
    (hK : ∀ κ ∈ KO v (m + 1), Row v t.val κ.val → ∀ x, W (x * κ) = W x) (hz : ∀ x, W (x * blockScalarDiagonal (m + 1) δ) = z * W x)
    (hS : ∀ B, IsLastColumnTransversal t.val B → ∀ x, w * ∑ b ∈ B, ψ (-δ.val * b.1.val (Fin.last m) (Fin.last m) / t) * W (x * (b.1 * g0 δ t)) = S * W x)
    {B : Finset (KO v (m + 1))} (hB : IsLastColumnTransversal t.val B) (r : Fin m) {π π' : Equiv.Perm (Fin (m + 1))} (hπ : π r.castSucc = Fin.last m) (hπ' : π' r.succ = Fin.last m) :
    S * W (D δ t r * pm π) = z * w * (B.filter fun b => Good t.val r.succ b.1).card * W (D δ t (r + 1) * pm π') := by
  have nr := fun x => ((adelic_analysis_basis_statement k).nrm v x).1
  have z1 : ψ 0 = 1 := c.one _ (by simp)
  let χ : KO v (m + 1) → Multiplicative (Fin (m + 1) → v.adicCompletionIntegers k) →* ℂ := fun b =>
    { toFun := fun g => ψ (∑ j, if r.succ ≤ j then -δ.val * (b.1.val j (Fin.last m) - if j = r.succ then 1 else 0) / t * g.toAdd j else 0)
      map_one' := by simpa using z1
      map_mul' := fun g g' => by
        rw [← c.add, ← Finset.sum_add_distrib]
        refine congrArg ψ (Finset.sum_congr rfl fun j _ => ?_)
        by_cases l : r.succ ≤ j <;> simp [l, mul_add] }
  have nm : ∀ x : kv v, ‖-δ.val * x / t‖ ≤ ‖δ.val‖ ↔ ‖x‖ ≤ ‖t.val‖ := fun x => by
    rw [norm_div, norm_mul, norm_neg, div_le_iff₀ (norm_pos_iff.2 t.ne_zero), mul_le_mul_iff_right₀ (norm_pos_iff.2 δ.ne_zero)]
  have gd : ∀ b, χ b = 1 ↔ Good t.val r.succ b.1 := fun b => by
    refine ⟨fun h j l => (nm _).1 (not_lt.1 fun n => ?_), fun h => MonoidHom.ext fun g => c.one _ ?_⟩
    · obtain ⟨y, y1, n⟩ := c.non _ n
      refine n (Eq.trans (congrArg ψ ?_) (DFunLike.congr_fun h (.ofAdd (Pi.single j ⟨y, (nr y).1 y1⟩))))
      rw [Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp)]; simp [l]
    · refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
      by_cases l : r.succ ≤ j
      · rw [ite_eq_left l, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ((nr _).2 (g.toAdd j).2)).trans ((nm _).2 (h j l))
      · simp [l]
  rw [← coef B χ (fun b => w * (ψ (-δ.val * b.1.val r.castSucc (Fin.last m) / t) * W (D δ t r * (b.1 * g0 δ t)))) (S * W (D δ t r * pm π)) fun g => ?_]
  · simp only [gd]
    rw [Finset.sum_congr rfl (g := fun _ => w * (z * W (D δ t (r + 1) * pm π'))) fun b hb => ?_, Finset.sum_const, nsmul_eq_mul]
    · ring
    have n1 := fun a (_ : Fin (m + 1)) => (mem_integralGL_iff₆.1 b.2).1 a (Fin.last m)
    rw [cls t1 hK b.2 (mul_mem (unitriangular_mem_integralGL n1) (permMatrix_mem_integralGL₃ π')) fun j => ?_, mul_assoc, left c hU r n1, D_succ r hπ', hz, ← mul_assoc (ψ _), ← c.add,
      neg_mul, neg_div, neg_add_cancel, z1, one_mul]
    rw [col hπ']
    by_cases l : j < r.succ
    · simp [l]
    · rw [ite_eq_right l]; exact (Finset.mem_filter.1 hb).2 j (not_lt.1 l)
  have n1 : ∀ a j, ‖(if a = r.castSucc then (g.toAdd j).val else 0 : kv v)‖ ≤ 1 := fun a j => by
    split_ifs
    exacts [(nr _).2 (g.toAdd j).2, by simp]
  rw [← hS _ (hB.mul ⟨_, mul_mem (inv_mem (permMatrix_mem_integralGL₃ π)) (unitriangular_mem_integralGL n1)⟩), Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_mulLeft, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  rw [left c hU r n1, mul_comm (W _), ← mul_assoc (ψ _), ← mul_assoc (ψ _), ← c.add]
  congr 2
  refine (c.add _ _).symm.trans (congrArg ψ ?_)
  have := permMatrix_inv_mul_val π (un (fun a j => if a = r.castSucc then (g.toAdd j).val else 0) * b.1) r.castSucc (Fin.last m)
  rw [hπ] at this
  rw [this, Units.val_mul, mul_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_ite_eq_of_mem' _ r.castSucc (fun j => -δ.val * b.1.val j (Fin.last m) / t) (Finset.mem_univ _), ite_eq_left rfl,
    ← Finset.sum_ite_eq_of_mem' _ r.succ (fun j => δ.val * (g.toAdd j).val / t) (Finset.mem_univ _), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [unitriangular_val₂, ite_true, Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

end Chain
open Chain

theorem s_chain (hb : St_base) (hl : St_least) (hs : St_sum) : St_chain := fun k _ _ _ m F v L φ w z y hφ rt hy => by
  have B := hb k m F v L
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hl k m F v L).1
  have a' : L.a.toNat = a := by rw [ha, Int.toNat_natCast]
  have q0 := zero_lt_one.trans B.q1
  have p1 : ∀ l, ‖L.ϖ.val ^ l‖ ≤ 1 := fun l => by rw [B.pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ B.q1.le)
  obtain ⟨T1, h1⟩ := HermiteNormalFormExistence.res1 (adelic_analysis_basis_statement k) v L.ϖ L.unif
  obtain ⟨T, hT⟩ := HermiteNormalFormExistence.res_all L.ϖ.ne_zero (pow_one L.ϖ.val ▸ p1 1) h1 a
  obtain ⟨C, hC, ct⟩ := reps (m := m) hT
  obtain ⟨ω, -, hω⟩ := B.au
  obtain ⟨Wl, hW⟩ := B.existsWhittakerLinearMap 1
  let W : GL (Fin (m + 1)) (kv v) → ℂ := fun x => co 1 0 φ (y * finitePlaceEmbedding v x)
  have wr : ∀ x g, Wl (R v g φ) (y * finitePlaceEmbedding v x) = W (x * g) := fun x g => by
    obtain ⟨U, st, hU⟩ := B.sub
    rw [hW _ ((hU _).1 ((st φ ((hU φ).2 hφ.1)).2 g)), B.whittaker_translate, R, mul_assoc, ← map_mul]
  have w1 : ∀ x, Wl φ (y * finitePlaceEmbedding v x) = W x := fun x => by rw [hW _ hφ.1]
  have hK : ∀ κ ∈ KO v (m + 1), Row v (L.ϖ ^ a).val κ.val → ∀ x, W (x * κ) = W x := fun κ h r x => by
    rw [← wr, ← w1, show R v κ φ = φ from funext ((a' ▸ hφ.2 : Fix v a φ) _ L.unif κ h r)]
  set s : ℂ := (√(q v) : ℂ) ^ a with es
  have s2 : ((q v ^ a : ℝ) : ℂ) = s ^ 2 := by rw [es, ← pow_mul, mul_comm, pow_mul]; norm_cast; rw [Real.sq_sqrt q0.le]
  let π : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) := fun p => (Equiv.swap p 0).trans Fin.revPerm
  have hπ : ∀ p, π p p = Fin.last m := fun p => by simp [π]
  have st := fun r : Fin m => step (W := W) (t := L.ϖ ^ a) (w := w) (z := z) (S := s ^ (m + 1)) L.dif.2 (p1 a)
    (fun u x hu => by
      simpa [W, mul_assoc] using LocalLevelBoundColumnInvariance.eqv s_converseTheoremPreliminaries_St_base s_EisensteinSums_St_coC (c := 1) (hω φ hφ.1).1.1 (hω φ hφ.1).2.1 hy hu (finitePlaceEmbedding v x))
    hK (fun x => by rw [← wr, rt.2, map_smul, ← w1]; rfl)
    (fun B' h x => by
      have := congrArg (fun f => Wl f (y * finitePlaceEmbedding v x)) (hs k m F v L φ w z B' hφ rt (a' ▸ h))
      simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, wr, w1, a', pow_mul] at this
      exact this)
    hC r (hπ _) (hπ _)
  have ch : ∀ p : Fin (m + 1), s ^ ((m + 1) * p.val) * W (D L.δ (L.ϖ ^ a) 0 * pm (π 0)) = (z * w) ^ p.val * s ^ ((p.val + 1) * p.val) * W (D L.δ (L.ϖ ^ a) p * pm (π p)) := fun p => by
    induction p using Fin.induction with
    | zero => simp
    | succ r ih =>
      have h := st r
      rw [← ofReal_natCast, Units.val_pow_eq_pow_val, ct, ofReal_pow, s2] at h
      simp only [Fin.val_succ, Fin.val_castSucc] at ih h ⊢
      linear_combination s ^ (m + 1) * ih + (z * w) ^ r.val * s ^ ((r.val + 1) * r.val) * h
  have h := ch (Fin.last m)
  rw [Fin.val_last, mul_right_comm, mul_comm, mul_left_inj' (pow_ne_zero _ (pow_ne_zero _ (by simpa using (Real.sqrt_pos.2 q0).ne'))),
    hK _ (permMatrix_mem_integralGL₃ (π (Fin.last m))) fun b => by simp [permMatrix_val₃, hπ, eq_comm]] at h
  convert h using 4
  · refine Units.ext (Matrix.ext fun i j => ?_)
    simp only [D, dg, blockScalarDiagonal, Units.val_mul, mul_diagonal, diagonal_mul, permMatrix_val₃, ConverseTheoremPreliminaries.wl, ha, zpow_natCast, π]
    simp only [submatrix_apply, one_apply, Equiv.swap_self, Equiv.refl_trans, Equiv.refl_apply, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | omega | simp
  · simp [D, Fin.is_le]

end GeneralLinearForms.Newforms
