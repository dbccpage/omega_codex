import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerGauge
open SymplecticTransfer AdelicSymplecticBasics

variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

theorem iwasawa_decomposition_conj (g : GL (Fin n) (Fv F v)) (d : Fin n → (Fv F v)ˣ) :
    ∃ (u : GL (Fin n) (Fv F v)) (b : Fin n → ℤ) (c : Fin n → (Fv F v)ˣ), ∃ k' ∈ IntegralGLSubgroup v (Fin n),
      UniT u ∧ (∀ i, ‖(c i).val‖ = 1) ∧ g = u * tμ n v b * dg c * (dg d * k' * (dg d)⁻¹) := by
  obtain ⟨u, l, k', hk', hu, e⟩ := iwasawa_GL (g * dg d)
  choose b c hc ec using fun i => exists_unif_zpow (unif v ^ l i * (d i)⁻¹)
  refine ⟨u, b, c, k', hk', hu, hc, ?_⟩
  have h1 : tμ n v l * (dg d)⁻¹ = tμ n v b * dg c := by
    rw [← diagonalGL_inv₃, tμ, tμ, ← diagonalGL_mul₂, ← diagonalGL_mul₂]
    congr 1; funext i; exact ec i
  calc g = g * dg d * (dg d)⁻¹ := by group
    _ = u * tμ n v l * k' * (dg d)⁻¹ := by rw [e]
    _ = u * (tμ n v l * (dg d)⁻¹) * (dg d * k' * (dg d)⁻¹) := by group
    _ = _ := by rw [h1]; group

theorem ent_mul {A B : Matrix (Fin n) (Fin n) (Fv F v)} {a b : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖B i j‖ ≤ b) (_hb0 : 0 ≤ b) : ∀ i j, ‖(A * B) i j‖ ≤ n * (a * b) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ l ∈ Finset.univ, ‖A i l * B l j‖ ≤ a * b := fun l _ => by
    rw [norm_mul]; exact mul_le_mul (ha i l) (hb l j) (norm_nonneg _) ((norm_nonneg _).trans (ha i l))
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp

theorem norm_diagonal_entry_le_sum (d : Fin n → (Fv F v)ˣ) : ∀ i j, ‖(dg d).val i j‖ ≤ ∑ l, ‖(d l).val‖ := by
  intro i j
  rw [diagonalGL_val, diagonal_apply]
  split_ifs with h
  · exact Finset.single_le_sum (f := fun l => ‖(d l).val‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem ent_K {g : GL (Fin n) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin n)) : ∀ i j, ‖g.val i j‖ ≤ 1 :=
  (mem_integralGLSubgroup.1 hg).1

theorem det_uni {u : GL (Fin n) (Fv F v)} (hu : UniT u) : u.val.det = 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [hu i i le_rfl, one_apply_eq]
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simpa [one_apply, hne] using hu i j hij.le

theorem exp_bd (d : Fin n → (Fv F v)ˣ) : ∃ r : ℕ, ∀ (μ b : Fin n → ℤ) (u kk k' : GL (Fin n) (Fv F v))
    (c : Fin n → (Fv F v)ˣ), kk ∈ IntegralGLSubgroup v (Fin n) → k' ∈ IntegralGLSubgroup v (Fin n) → UniT u → (∀ i, ‖(c i).val‖ = 1) →
    tμ n v μ * kk = u * tμ n v b * dg c * (dg d * k' * (dg d)⁻¹) →
    ∀ i, b i ≤ μ i + r ∧ μ i ≤ b i + r := by
  set Dd : ℝ := ∑ l, ‖(d l).val‖
  set Di : ℝ := ∑ l, ‖((d l)⁻¹ : (Fv F v)ˣ).val‖
  have hDd : 0 ≤ Dd := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDi : 0 ≤ Di := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set RX : ℝ := n * ((n * (Dd * 1)) * Di)
  have hRX : 0 ≤ RX := by positivity
  set R : ℝ := n * ((n * (1 * RX)) * 1)
  obtain ⟨r0, hr0⟩ := pow_unbounded_of_one_lt R (one_lt_residueCard₇ v)
  refine ⟨(n + 1) * r0, fun μ b u kk k' c hkk hk' hu hc e => ?_⟩
  have e1 : (tμ n v b)⁻¹ * u⁻¹ * tμ n v μ = dg c * (dg d * k' * (dg d)⁻¹) * kk⁻¹ := by
    calc _ = (tμ n v b)⁻¹ * u⁻¹ * (tμ n v μ * kk) * kk⁻¹ := by group
      _ = _ := by rw [e]; group
  have hX : ∀ i j, ‖(dg d * k' * (dg d)⁻¹).val i j‖ ≤ RX := by
    rw [Units.val_mul, Units.val_mul, ← diagonalGL_inv₃]
    exact ent_mul (ent_mul (norm_diagonal_entry_le_sum d) (ent_K hk') zero_le_one) (norm_diagonal_entry_le_sum _) hDi
  have hZ : ∀ i j, ‖(dg c * (dg d * k' * (dg d)⁻¹) * kk⁻¹).val i j‖ ≤ R := by
    rw [Units.val_mul, Units.val_mul]
    exact ent_mul (ent_mul (ent_K (diagonal_mem_integralGL_iff.2 hc)) hX hRX) (ent_K (inv_mem hkk)) zero_le_one
  have up : ∀ i, b i - μ i ≤ r0 := fun i => by
    have h1 := hZ i i
    have h2 := (hu.inv) i i le_rfl
    rw [← e1, ← tμ_neg, Units.val_mul, Units.val_mul, tμ, tμ, diagonalGL_val, diagonalGL_val, mul_diagonal,
      diagonal_mul, h2, one_apply_eq, mul_one, norm_mul, norm_unif_zpow, norm_unif_zpow,
      ← zpow_add₀ (residueCard_ne_zero₄ v)] at h1
    have h3 : qv v ^ (b i - μ i) ≤ qv v ^ (r0 : ℤ) := by
      rw [zpow_natCast]
      refine le_trans (le_of_eq ?_) (h1.trans hr0.le)
      congr 1; simp only [Pi.neg_apply]; ring
    exact (zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 h3
  have hXd : (dg d * k' * (dg d)⁻¹).val.det = k'.val.det := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, det_one, one_mul]
  generalize hXg : dg d * k' * (dg d)⁻¹ = X at e hXd
  have hdet := congrArg (fun g : GL (Fin n) (Fv F v) => ‖g.val.det‖) e
  simp only [Units.val_mul, det_mul, norm_mul] at hdet
  rw [hXd, norm_det_K hkk, norm_det_K hk', norm_det_K (diagonal_mem_integralGL_iff.2 hc),
    det_uni hu, norm_one, norm_det_tμ, norm_det_tμ] at hdet
  have hs : ∑ i, b i = ∑ i, μ i := by
    have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' (by simpa using hdet)
    simpa using this.symm
  intro i
  have hr : (0:ℤ) ≤ r0 := by positivity
  have hnn : (0:ℤ) ≤ n := by positivity
  push_cast
  refine ⟨by nlinarith [up i], ?_⟩
  have hsum : ∑ j, (b j - μ j) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have hle : ∑ j ∈ Finset.univ.erase i, (b j - μ j) ≤ ∑ j ∈ Finset.univ.erase i, (r0 : ℤ) :=
    Finset.sum_le_sum fun j _ => up j
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  have hn : ((n - 1 : ℕ) : ℤ) ≤ n + 1 := by omega
  nlinarith [mul_le_mul_of_nonneg_right hn hr]

end ArtinGaloisProofs.UnramifiedWhittakerGauge
