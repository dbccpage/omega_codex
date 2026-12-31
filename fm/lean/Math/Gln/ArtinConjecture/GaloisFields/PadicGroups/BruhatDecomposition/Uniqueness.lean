import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.CyclicBaseChange
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.bruhat
open ArtinGalois.CyclicBaseChangeInputs
variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsIntegralMatrix₁₀ (M : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ a b, Valued.v (M a b) ≤ 1

lemma valued_det_le_one_of_isIntegralMatrix {M : Matrix (Fin n) (Fin n) x.K} (h : IsIntegralMatrix₁₀ M) : Valued.v M.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun s _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
  · simp only [hs, one_smul, Units.neg_smul, Valuation.map_neg, map_prod]
    exact Finset.prod_le_one' fun a _ => h _ _

lemma mem_maximalCompact_iff₅ {g : GL (Fin n) x.K} :
    g ∈ RamanujanSelberg.KO x.v n ↔ IsIntegralMatrix₁₀ g.val ∧ Valued.v g.val.det = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    have h1 : ∀ B : GL (Fin n) (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v),
        IsIntegralMatrix₁₀ (x := x) (Matrix.GeneralLinearGroup.map
          (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype B).val := by
      intro B a b
      exact (B.val a b).2
    refine ⟨h1 A, le_antisymm (valued_det_le_one_of_isIntegralMatrix (h1 A)) ?_⟩
    have h2 := valued_det_le_one_of_isIntegralMatrix (h1 A⁻¹)
    rw [map_inv] at h2
    set g := Matrix.GeneralLinearGroup.map (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype A
    have h3 : (1 : WithZero (Multiplicative ℤ)) = Valued.v g.val.det * Valued.v (g⁻¹).val.det := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]
      simp
    rw [h3]
    exact mul_le_of_le_one_right' h2
  · rintro ⟨h, hd⟩
    have hi : IsIntegralMatrix₁₀ (g⁻¹).val := by
      intro a b
      rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
        map_inv₀, hd, inv_one, one_mul, Matrix.adjugate_apply]
      refine valued_det_le_one_of_isIntegralMatrix fun c d => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp
      · exact h c d
    refine ⟨⟨Matrix.of fun a b => ⟨g.val a b, h a b⟩, Matrix.of fun a b => ⟨(g⁻¹).val a b, hi a b⟩, ?_, ?_⟩, ?_⟩
    · apply Matrix.map_injective (f := Subtype.val) Subtype.val_injective
      beta_reduce
      rw [show (Subtype.val : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v → x.K)
        = (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype from rfl]
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact Units.mul_inv g
    · apply Matrix.map_injective (f := Subtype.val) Subtype.val_injective
      beta_reduce
      rw [show (Subtype.val : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v → x.K)
        = (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype from rfl]
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact Units.inv_mul g
    · ext a b
      rfl

section unif
variable {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
include hϖ

lemma valued_uniformiser_zpow₂ (e : ℤ) : Valued.v ((ϖ ^ e : x.Kˣ) : x.K) = WithZero.exp (-e) := by
  have h : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]
  simp

lemma le_pi {a : x.K} (h : Valued.v a < 1) : Valued.v a ≤ Valued.v (ϖ : x.K) := by
  have h' : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [h']
  by_cases h0 : Valued.v a = 0
  · simp [h0]
  · rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega

lemma pi_lt : Valued.v (ϖ : x.K) < 1 := by
  have h' : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hϖ
  rw [h', ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

def dd (ϖ : x.Kˣ) (i : ℕ) : GL (Fin n) x.K := diagonalGL₂ fun a => if a.val < i then 1 else ϖ

omit hϖ in
lemma conj_apply (i : ℕ) (g : GL (Fin n) x.K) (a b : Fin n) :
    ((dd ϖ i)⁻¹ * g * dd ϖ i).val a b =
      (((if a.val < i then 1 else ϖ)⁻¹ : x.Kˣ) : x.K) * g.val a b * ((if b.val < i then 1 else ϖ : x.Kˣ) : x.K) := by
  rw [Units.val_mul, Units.val_mul]
  exact (Matrix.mul_diagonal _ _ a b).trans (congrArg (· * _) (Matrix.diagonal_mul _ _ a b))

omit hϖ in
lemma conj_det (i : ℕ) (g : GL (Fin n) x.K) : ((dd ϖ i)⁻¹ * g * dd ϖ i).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul]
  exact Matrix.det_units_conj' _ _

lemma J1_iff (i : ℕ) (g : GL (Fin n) x.K) :
    g ∈ J1 i ↔ g ∈ RamanujanSelberg.KO x.v n ∧ (dd ϖ i)⁻¹ * g * dd ϖ i ∈ RamanujanSelberg.KO x.v n := by
  constructor
  · rintro ⟨hg, hl⟩
    refine ⟨hg, mem_maximalCompact_iff₅.2 ⟨fun a b => ?_, by rw [conj_det]; exact (mem_maximalCompact_iff₅.1 hg).2⟩⟩
    rw [conj_apply, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    have hp := pi_lt hϖ
    have hle := (mem_maximalCompact_iff₅.1 hg).1 a b
    split_ifs with ha hb hb
    · simpa using hle
    · simpa using mul_le_one' hle hp.le
    · have := le_pi hϖ (hl a b (not_lt.1 ha) hb)
      simp only [Units.val_one, map_one, mul_one]
      exact (inv_mul_le_iff₀ (zero_lt_iff.2 (by simp))).2 (by simpa using this)
    · calc _ = Valued.v (g.val a b) := by field_simp
        _ ≤ 1 := hle
  · rintro ⟨hg, hc⟩
    refine ⟨hg, fun a b ha hb => ?_⟩
    have h := (mem_maximalCompact_iff₅.1 hc).1 a b
    rw [conj_apply, if_neg (not_lt.2 ha), if_pos hb, Units.val_one, mul_one, map_mul,
      Units.val_inv_eq_inv_val, map_inv₀] at h
    have h' : Valued.v (g.val a b) ≤ Valued.v (ϖ : x.K) := by
      simpa using (inv_mul_le_iff₀ (zero_lt_iff.2 (by simp))).1 h
    exact lt_of_le_of_lt h' (pi_lt hϖ)

def CongruenceLevelSubgroup₄ (i : ℕ) : Subgroup (GL (Fin n) x.K) where
  carrier := J1 i
  one_mem' := (J1_iff hϖ i 1).2 ⟨one_mem _, by simp [one_mem]⟩
  mul_mem' := by
    intro a b ha hb
    rw [J1_iff hϖ] at ha hb ⊢
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    have := mul_mem ha.2 hb.2
    convert this using 1
    group
  inv_mem' := by
    intro a ha
    rw [J1_iff hϖ] at ha ⊢
    refine ⟨inv_mem ha.1, ?_⟩
    have := inv_mem ha.2
    convert this using 1
    group

end unif

lemma J1_zero : (J1 0 : Set (GL (Fin n) x.K)) = RamanujanSelberg.KO x.v n := by
  ext g
  exact ⟨fun h => h.1, fun h => ⟨h, fun a b _ hb => absurd hb (Nat.not_lt_zero _)⟩⟩

def mat (ϖ : x.Kˣ) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) : Matrix (Fin n) (Fin n) x.K :=
  fun a b => if s b = a then ((ϖ ^ e b : x.Kˣ) : x.K) else 0

lemma mul_mat (ϖ : x.Kˣ) (X : Matrix (Fin n) (Fin n) x.K) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (a b : Fin n) :
    (X * mat ϖ s e) a b = X a (s b) * ((ϖ ^ e b : x.Kˣ) : x.K) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s b)]
  · simp [mat]
  · intro c _ hc
    simp [mat, Ne.symm hc]
  · simp

lemma mat_mul (ϖ : x.Kˣ) (X : Matrix (Fin n) (Fin n) x.K) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (a b : Fin n) :
    (mat ϖ s e * X) (s a) b = ((ϖ ^ e a : x.Kˣ) : x.K) * X a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [mat]
  · intro c _ hc
    simp [mat, hc]
  · simp

lemma mat_mul_mat (ϖ : x.Kˣ) (s t : Equiv.Perm (Fin n)) (e f : Fin n → ℤ) :
    mat ϖ s e * mat ϖ t f = mat ϖ (s * t) (fun b => e (t b) + f b) := by
  ext a b
  rw [mul_mat, mat, mat, Equiv.Perm.mul_apply, zpow_add, Units.val_mul]
  split_ifs <;> simp

lemma mat_one (ϖ : x.Kˣ) : mat ϖ (1 : Equiv.Perm (Fin n)) (fun _ => 0) = 1 := by
  ext a b
  by_cases h : a = b <;> simp [mat, h, Matrix.one_apply, Ne.symm]

def gm (ϖ : x.Kˣ) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) : GL (Fin n) x.K where
  val := mat ϖ s e
  inv := mat ϖ s⁻¹ fun b => -e (s⁻¹ b)
  val_inv := by
    rw [mat_mul_mat, mul_inv_cancel]
    convert mat_one ϖ using 2
    funext b
    simp
  inv_val := by
    rw [mat_mul_mat, inv_mul_cancel]
    convert mat_one ϖ using 2
    funext b
    simp

lemma mono_gm (ϖ : x.Kˣ) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) : Mono ϖ (gm ϖ s e) := ⟨s, e, fun _ _ => rfl⟩

lemma eq_gm {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (h : Mono ϖ g) : ∃ s e, g = gm ϖ s e := by
  obtain ⟨s, e, h⟩ := h
  exact ⟨s, e, Units.ext (Matrix.ext h)⟩

lemma gm_mul (ϖ : x.Kˣ) (s t : Equiv.Perm (Fin n)) (e f : Fin n → ℤ) :
    gm ϖ s e * gm ϖ t f = gm ϖ (s * t) (fun b => e (t b) + f b) := Units.ext (mat_mul_mat ϖ s t e f)

lemma gm_inv (ϖ : x.Kˣ) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) :
    (gm ϖ s e)⁻¹ = gm ϖ s⁻¹ (fun b => -e (s⁻¹ b)) := Units.ext rfl

lemma exp_prod {α : Type} (t : Finset α) (f : α → ℤ) :
    ∏ b ∈ t, WithZero.exp (f b) = WithZero.exp (∑ b ∈ t, f b) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, WithZero.exp_add]

lemma v_det_mat {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (s : Equiv.Perm (Fin n)) (e : Fin n → ℤ) :
    Valued.v (mat ϖ s e).det = WithZero.exp (-∑ b, e b) := by
  have h : (mat ϖ s e).submatrix s id = Matrix.diagonal fun b => ((ϖ ^ e b : x.Kˣ) : x.K) := by
    ext a b
    by_cases h : a = b <;> simp [mat, h, Matrix.diagonal, Ne.symm]
  have h2 := congrArg (fun M => Valued.v (Matrix.det M)) h
  rw [Matrix.det_permute, Matrix.det_diagonal, map_mul, map_prod] at h2
  simp only [valued_uniformiser_zpow₂ hϖ] at h2
  have h3 : Valued.v (((Equiv.Perm.sign s : ℤˣ) : ℤ) : x.K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> simp [hs]
  rw [h3, one_mul] at h2
  rw [h2, exp_prod, Finset.sum_neg_distrib]

lemma perm_mem {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (i : ℕ) (s : Equiv.Perm (Fin n))
    (h : ∀ b : Fin n, i ≤ (s b).val → ¬ b.val < i) : gm ϖ s (fun _ => 0) ∈ J1 i := by
  refine ⟨mem_maximalCompact_iff₅.2 ⟨fun a b => ?_, ?_⟩, fun a b ha hb => ?_⟩
  · by_cases hh : s b = a <;> simp [gm, mat, hh]
  · show Valued.v (mat ϖ s _).det = 1
    rw [v_det_mat hϖ]
    simp
  · have hh : s b ≠ a := fun e => h b (e ▸ ha) hb
    simp [gm, mat, hh]

lemma exists_perm {M : Matrix (Fin n) (Fin n) x.K} (h : IsIntegralMatrix₁₀ M) (hd : Valued.v M.det = 1) :
    ∃ s : Equiv.Perm (Fin n), ∀ b, Valued.v (M (s b) b) = 1 := by
  by_contra hc
  push Not at hc
  refine (ne_of_lt ?_) hd
  rw [Matrix.det_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun s _ => ?_
  obtain ⟨b, hb⟩ := hc s
  have : Valued.v (∏ c, M (s c) c) < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    calc _ ≤ Valued.v (M (s b) b) * 1 := mul_le_mul' le_rfl (Finset.prod_le_one' fun c _ => h _ _)
      _ < 1 := by rw [mul_one]; exact lt_of_le_of_ne (h _ _) hb
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
    simpa [hs, Units.neg_smul] using this

lemma uniq {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (i j : ℕ) {y y' : GL (Fin n) x.K} (hy : Mono ϖ y) (hy' : Mono ϖ y')
    {u u' : GL (Fin n) x.K} (hu : u ∈ J1 i) (hu' : u' ∈ J1 j) (he : y' = u' * y * u) :
    ∃ w w', w ∈ J1 i ∧ w' ∈ J1 j ∧ Mono ϖ w ∧ Mono ϖ w' ∧ y' = w' * y * w := by
  obtain ⟨s, e, rfl⟩ := eq_gm hy
  obtain ⟨s', e', rfl⟩ := eq_gm hy'
  have hq : gm ϖ s' e' * u⁻¹ = u' * gm ϖ s e := by rw [he]; group
  have hv : u⁻¹ ∈ CongruenceLevelSubgroup₄ hϖ i := inv_mem hu
  obtain ⟨hvK, hvl⟩ := hv
  obtain ⟨hvI, hvd⟩ := mem_maximalCompact_iff₅.1 hvK
  obtain ⟨huI, hud⟩ := mem_maximalCompact_iff₅.1 hu'.1
  obtain ⟨t, ht⟩ := exists_perm huI hud
  set p : Equiv.Perm (Fin n) := s'⁻¹ * t * s with hp
  have hval : ∀ b, Valued.v ((u⁻¹).val (p b) b) = WithZero.exp (e' (p b) - e b) := by
    intro b
    have h1 := congrArg (fun g : GL (Fin n) x.K => Valued.v (g.val (s' (p b)) b)) hq
    simp only [Units.val_mul, gm, mat_mul, mul_mat, map_mul, valued_uniformiser_zpow₂ hϖ] at h1
    rw [show s' (p b) = t (s b) by simp [hp], ht, one_mul] at h1
    have h2 := congrArg (WithZero.exp (e' (p b)) * ·) h1
    simp only [← mul_assoc, ← WithZero.exp_add] at h2
    simpa [sub_eq_add_neg] using h2
  have hle : ∀ b, e' (p b) ≤ e b := by
    intro b
    have := hvI (p b) b
    rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  have hsum : ∑ b, e' b = ∑ b, e b := by
    have h1 := congrArg (fun g : GL (Fin n) x.K => Valued.v g.val.det) hq
    simp only [Units.val_mul, gm, Matrix.det_mul, map_mul, v_det_mat hϖ, hvd, hud, mul_one, one_mul] at h1
    have := WithZero.exp_injective h1
    omega
  have heq : ∀ b, e' (p b) = e b := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun b _ => hle b).1
      (by rw [Equiv.sum_comp p e', hsum])
    exact fun b => this b (Finset.mem_univ b)
  have hpm : gm ϖ p (fun _ => 0) ∈ CongruenceLevelSubgroup₄ hϖ i := perm_mem hϖ i p fun b ha hb => by
    have := hvl _ _ ha hb
    rw [hval, heq, sub_self, WithZero.exp_zero] at this
    exact lt_irrefl _ this
  have htm : gm ϖ t (fun _ => 0) ∈ J1 j := perm_mem hϖ j t fun b ha hb => by
    have := hu'.2 _ _ ha hb
    rw [ht] at this
    exact lt_irrefl _ this
  refine ⟨(gm ϖ p fun _ => 0)⁻¹, gm ϖ t fun _ => 0, inv_mem hpm, htm, ?_, mono_gm _ _ _, ?_⟩
  · rw [gm_inv]; exact mono_gm _ _ _
  · rw [eq_mul_inv_iff_mul_eq, gm_mul, gm_mul]
    congr 1
    · simp [hp, mul_assoc]
    · funext b
      simp [heq]

end ArtinGaloisProofs.bruhat
