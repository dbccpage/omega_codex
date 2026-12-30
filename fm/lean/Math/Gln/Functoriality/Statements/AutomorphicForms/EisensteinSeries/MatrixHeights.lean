import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.ForMathlib.Compatibility.MemLp
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.WeightBoundOnSiegelSet
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eA aT)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem aT_val (τ : Fin n → ℝ) : (aT τ : GL (Fin n) (AdeleRingProduct K)).val = diagonal fun i => eA (τ i) :=
  Matrix.ext fun a b => by rw [UnitaryWhittaker.B1.aT_ent, diagonal_apply]

theorem aT_zero : (aT (0 : Fin n → ℝ) : GL (Fin n) (AdeleRingProduct K)) = 1 :=
  Units.ext (Matrix.ext fun a b => by
    rw [UnitaryWhittaker.B1.aT_ent, Units.val_one, one_apply]; split_ifs <;> simp [LocalHarmonicAnalysis.FlathNumberField.e_zero])

theorem aT_inv (τ : Fin n → ℝ) : (aT τ : GL (Fin n) (AdeleRingProduct K))⁻¹ = aT (-τ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← LocalHarmonicAnalysis.FlathNumberField.aT_add, add_neg_cancel, aT_zero]

theorem upperTriangular_inv₃ {u : GL (Fin n) (AdeleRingProduct K)} (h : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u⁻¹ := by
  obtain ⟨wt, hw⟩ := SymplecticTransfer.exists_strictAnti (Fin n)
  exact (LocalHarmonicAnalysis.Red.isUpperUnitriangular_iff_rad hw).2 (SymplecticTransfer.Rad.inv ((LocalHarmonicAnalysis.Red.isUpperUnitriangular_iff_rad hw).1 h) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]))

theorem int_big {a : 𝓞 K} (ha : a ≠ 0) : 1 ≤ ‖(φK K (a : K)).1‖ := by
  by_contra hlt
  push Not at hlt
  have le : ∀ w : InfinitePlace K, w (a : K) ≤ ‖(φK K (a : K)).1‖ := fun w => by
    rcases w.isReal_or_isComplex with h | h
    · exact (InfinitePlace.norm_embedding_of_isReal h _).ge.trans ((norm_le_pi_norm (φK K (a : K)).1.1 ⟨w, h⟩).trans (norm_fst_le _))
    · exact (InfinitePlace.norm_embedding_eq w _).ge.trans ((norm_le_pi_norm (φK K (a : K)).1.2 ⟨w, h⟩).trans (norm_snd_le _))
  have p := InfinitePlace.prod_eq_abs_norm (a : K)
  have n1 : (1 : ℝ) ≤ |((Algebra.norm ℚ (a : K) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]
    have : Algebra.norm ℤ a ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
    push_cast
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have lt : ∏ w : InfinitePlace K, w (a : K) ^ w.mult < 1 := by
    obtain ⟨w0⟩ : Nonempty (InfinitePlace K) := inferInstance
    calc _ < ∏ w : InfinitePlace K, (1 : ℝ) := Finset.prod_lt_prod_of_nonempty₀ (fun w _ => by
            have : (a : K) ≠ 0 := by exact_mod_cast ha
            exact pow_pos (w.pos_iff.2 this) _) (fun w _ => pow_lt_one₀ (apply_nonneg _ _) ((le w).trans_lt hlt)
              (InfinitePlace.mult_ne_zero)) Finset.univ_nonempty
      _ = 1 := by simp
  rw [p] at lt
  push_cast at lt n1
  linarith

theorem norm_entry_le_RR (g : GL (Fin n) (AdeleRingProduct K)) (a b) : ‖(g.val a b).1‖ ≤ UnitaryWhittaker.AdelicUnitaryHeight.RR g.val := by
  have h1 : ‖(g.val a b).1‖ ≤ ∑ i, ∑ j, ‖(g.val i j).1‖ :=
    (Finset.single_le_sum (f := fun j => ‖(g.val a j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(g.val i j).1‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ a))
  show _ ≤ 1 + _
  linarith

theorem ht_ent_ge (g : GL (Fin n) (AdeleRingProduct K)) (a b) (r : ℝ) (x : K) (hx : x ≠ 0) (h : g.val a b = eA r * φK K x) :
    Real.exp r ≤ UnitaryWhittaker.ht g := by
  obtain ⟨N, N0, NP, hN⟩ := UnitaryWhittaker.AdelicUnitaryHeight.den (UnitaryWhittaker.AdelicUnitaryHeight.fM g.val)
  have e2 : UnitaryWhittaker.AdelicUnitaryHeight.fM g.val a b = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x := by
    show (g.val a b).2 = _
    rw [h, LocalHarmonicAnalysis.FlathNumberField.e_snd]; rfl
  have hm := hN a b
  rw [e2, AutomorphicRepresentationsGL.mem_integralFiniteAdeles] at hm
  obtain ⟨o, ho⟩ := LocalHarmonicAnalysis.Red.int_of (x := (N : K) * x) fun v => by
    have := hm v
    rwa [← map_natCast (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ← map_mul, AutomorphicRepresentationsGL.ev_alg] at this
  have o0 : o ≠ 0 := by
    rintro rfl
    have : (N : K) * x = 0 := by rw [← ho]; simp
    rcases mul_eq_zero.1 this with h' | h'
    · exact N0.ne' (by exact_mod_cast h')
    · exact hx h'
  have big := int_big o0
  rw [ho, map_mul, map_natCast, Prod.fst_mul, Prod.fst_natCast] at big
  have b2 : 1 ≤ (N : ℝ) * ‖(φK K x).1‖ := big.trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [norm_one, mul_one] using Nat.norm_cast_le (α := ArchimedeanCompletionProduct K) N) (norm_nonneg _)))
  have ent := norm_entry_le_RR g a b
  rw [h, LocalHarmonicAnalysis.FlathNumberField.e_norm] at ent
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq]
  have ep := Real.exp_pos r
  have P0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc Real.exp r ≤ Real.exp r * ((N : ℝ) * ‖(φK K x).1‖) := le_mul_of_one_le_right ep.le b2
    _ = (Real.exp r * ‖(φK K x).1‖) * N := by ring
    _ ≤ _ := mul_le_mul ent NP P0 (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_archimedeanEntrySize g.val])

theorem ht_le_of (g u : GL (Fin n) (AdeleRingProduct K)) (h1 : ∀ i j, ‖(g.val i j).1‖ ≤ ‖(u.val i j).1‖)
    (h2 : ∀ i j, (g.val i j).2 = (u.val i j).2) : UnitaryWhittaker.ht g ≤ UnitaryWhittaker.ht u := by
  have e : UnitaryWhittaker.AdelicUnitaryHeight.fM g.val = UnitaryWhittaker.AdelicUnitaryHeight.fM u.val := Matrix.ext fun i j => h2 i j
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, e]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight (UnitaryWhittaker.AdelicUnitaryHeight.fM u.val)])
  show 1 + _ ≤ 1 + _
  gcongr with i _ j _
  exact h1 i j

theorem conj_le (t : Fin n → ℝ) (hA : Antitone t) (u : GL (Fin n) (AdeleRingProduct K)) (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) :
    UnitaryWhittaker.ht ((aT t)⁻¹ * u * aT t) ≤ UnitaryWhittaker.ht u := by
  refine ht_le_of _ _ (fun i j => ?_) (fun i j => ?_)
  · rw [LocalHarmonicAnalysis.FlathNumberField.aT_conj, LocalHarmonicAnalysis.FlathNumberField.e_norm]
    rcases le_or_gt i j with hij | hij
    · have : t j - t i ≤ 0 := by linarith [hA hij]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 this)
    · rw [hu i j hij.le, one_apply_ne hij.ne']; simp
  · rw [LocalHarmonicAnalysis.FlathNumberField.aT_conj, LocalHarmonicAnalysis.FlathNumberField.e_snd]

theorem col_ent (c d : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (V : GL (Fin n) (AdeleRingProduct K)) (hV : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL V)
    (i z : Fin n) (hz : ∀ b, z ≤ b) :
    ((aT c : GL (Fin n) (AdeleRingProduct K)).val * M * V.val * (aT d : GL (Fin n) (AdeleRingProduct K)).val) i z = eA (c i) * M i z * eA (d z) := by
  have hc : ∀ b, V.val b z = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) b z := fun b => hV b z (hz b)
  rw [aT_val, aT_val, mul_diagonal, Matrix.mul_apply]
  simp only [hc]
  rw [← Matrix.mul_apply, Matrix.mul_one, diagonal_mul]

theorem row_ent (d c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (V : GL (Fin n) (AdeleRingProduct K)) (hV : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL V)
    (l b : Fin n) (hl : ∀ k, k ≤ l) :
    ((aT d : GL (Fin n) (AdeleRingProduct K)).val * V.val * M * (aT c : GL (Fin n) (AdeleRingProduct K)).val) l b = eA (d l) * M l b * eA (c b) := by
  have hc : ∀ k, V.val l k = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) l k := fun k => hV l k (hl k)
  rw [aT_val, aT_val, mul_diagonal, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply]
  simp only [hc]
  rw [← Matrix.mul_apply, Matrix.one_mul]

theorem inv_ent (γ : GL (Fin n) K) (z : Fin n) : ∃ k, (γ⁻¹).val z k ≠ 0 ∧ γ.val k z ≠ 0 := by
  have e := congrArg (fun M : GL (Fin n) K => M.val z z) (inv_mul_cancel γ)
  simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, one_apply_eq] at e
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem lowHt (U : GL (Fin n) (AdeleRingProduct K)) (hU : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL U) (τ : Fin n → ℝ) (t : ℝ) (γ : GL (Fin n) K) (z l : Fin n)
    (hz : ∀ b, z ≤ b) (hl : ∀ b, b ≤ l) :
    Real.exp (τ z - τ l) ≤ UnitaryWhittaker.ht (aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ) *
      UnitaryWhittaker.ht (aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ)⁻¹ := by
  obtain ⟨i, -, hi⟩ := inv_ent γ z
  obtain ⟨b, hb, -⟩ := inv_ent γ l
  have e1 : (aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ : GL (Fin n) (AdeleRingProduct K)).val i z =
      eA (t + τ z) * φK K (γ.val i z) := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, col_ent _ τ _ U hU i z hz, LocalHarmonicAnalysis.FlathNumberField.e_add]
    show eA t * φK K (γ.val i z) * eA (τ z) = _
    ring
  have e2 : (aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ : GL (Fin n) (AdeleRingProduct K))⁻¹ =
      aT (-τ) * U⁻¹ * GeneralLinearGroup.map (φK K) γ⁻¹ * aT (-fun _ => t) := by
    simp only [_root_.mul_inv_rev, aT_inv, map_inv, mul_assoc]
  have e3 : ((aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ : GL (Fin n) (AdeleRingProduct K))⁻¹).val l b =
      eA (-τ l + -t) * φK K ((γ⁻¹).val l b) := by
    rw [e2, Units.val_mul, Units.val_mul, Units.val_mul, row_ent _ _ _ _ (upperTriangular_inv₃ hU) l b hl, LocalHarmonicAnalysis.FlathNumberField.e_add]
    show eA (-τ l) * φK K ((γ⁻¹).val l b) * eA (-t) = _
    ring
  have h1 := ht_ent_ge _ i z _ _ hi e1
  have h2 := ht_ent_ge _ l b _ _ hb e3
  have h0 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (aT (fun _ => t) * GeneralLinearGroup.map (φK K) γ * U * aT τ : GL (Fin n) (AdeleRingProduct K))
  calc Real.exp (τ z - τ l) = Real.exp (t + τ z) * Real.exp (-τ l + -t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)

end IsobaricSumTheory.WeightBoundOnSiegelSet
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT φK)
namespace WeightBoundOnSiegelSet
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem jG_splitTorusElement (τ : Fin n → ℝ) : jG (splitTorusElement τ : G K n) = aT τ := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _

theorem Hgt_aTo (μ : Fin n → ℝ) :
    Hgt (splitTorusElement μ : G K n) ≤ (1 + ∑ i, Real.exp (μ i)) * (1 + ∑ i, Real.exp (-μ i)) := by
  show UnitaryWhittaker.ht (jG (splitTorusElement μ : G K n)) * UnitaryWhittaker.ht (jG (splitTorusElement μ : G K n))⁻¹ ≤ _
  rw [jG_splitTorusElement, aT_inv]
  have h1 := UnitaryWhittaker.B1.ht_aT (K := K) μ
  have h2 := UnitaryWhittaker.B1.ht_aT (K := K) (-μ)
  simp only [Pi.neg_apply] at h2
  have h0 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (aT (-μ) : GL (Fin n) (AdeleRingProduct K))
  exact mul_le_mul h1 h2 (by linarith) (by positivity)

theorem Hgt_conj (ε : Fin n → ℝ) (hε : Monotone ε) (u : G K n) (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL (jG u)) :
    Hgt (splitTorusElement ε * u * splitTorusElement (-ε) : G K n) ≤ Hgt u := by
  have e : jG (splitTorusElement ε * u * splitTorusElement (-ε) : G K n) = (aT (-ε))⁻¹ * jG u * aT (-ε) := by
    rw [map_mul, map_mul, jG_splitTorusElement, jG_splitTorusElement, aT_inv, neg_neg]
  have e' : (jG (splitTorusElement ε * u * splitTorusElement (-ε) : G K n))⁻¹ = (aT (-ε))⁻¹ * (jG u)⁻¹ * aT (-ε) := by
    rw [e]; simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
  show UnitaryWhittaker.ht (jG _) * UnitaryWhittaker.ht (jG _)⁻¹ ≤ UnitaryWhittaker.ht (jG u) * UnitaryWhittaker.ht (jG u)⁻¹
  rw [e', e]
  have A : Antitone (-ε) := fun a b h => neg_le_neg (hε h)
  have h0 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht ((aT (-ε))⁻¹ * (jG u)⁻¹ * aT (-ε))
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG u)
  exact mul_le_mul (conj_le _ A _ hu) (conj_le _ A _ (upperTriangular_inv₃ hu)) (by linarith) (by linarith)

theorem Hgt_low (hSc : ∀ t : ℝ, (aSc t : G K n) = splitTorusElement fun _ => t) (u : G K n) (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL (jG u))
    (τ : Fin n → ℝ) (z l : Fin n) (hz : ∀ b, z ≤ b) (hl : ∀ b, b ≤ l) :
    Real.exp (τ z - τ l) ≤ omg (u * splitTorusElement τ) := by
  refine le_ciInf fun p => ?_
  have e : jG (aSc p.2 * rationalToAdelicGL₄ K _ p.1 * (u * splitTorusElement τ) : G K n) =
      aT (fun _ => p.2) * GeneralLinearGroup.map (φK K) p.1 * jG u * aT τ := by
    rw [hSc, map_mul, map_mul, map_mul, jG_splitTorusElement, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, jG_splitTorusElement]; simp only [mul_assoc]
  show _ ≤ UnitaryWhittaker.ht (jG _) * UnitaryWhittaker.ht (jG _)⁻¹
  rw [e]
  exact lowHt _ hu τ p.2 p.1 z l hz hl

theorem cpt_bd (hc : Continuous (Hgt : G K n → ℝ)) {S : Set (G K n)} (hS : IsCompact S) :
    ∃ B, 1 ≤ B ∧ ∀ x ∈ S, Hgt x ≤ B := by
  obtain ⟨B, hB⟩ := hS.bddAbove_image hc.continuousOn
  exact ⟨max 1 B, le_max_left _ _, fun x hx => (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

def epsSh (j : ℕ) (σ : ℝ) : Fin n → ℝ := fun a => if a.val < j then 0 else σ

theorem eps_mono {j : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) : Monotone (epsSh (n := n) j σ) := fun a b h => by
  have h' := Fin.le_iff_val_le_val.1 h
  unfold epsSh
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact hσ
  · omega
  · exact le_rfl

theorem mu_bd {j : ℕ} (hj : 0 < j) (hjn : j < n) (τ : Fin n → ℝ) (c σ : ℝ)
    (hcone : ∀ a b : Fin n, a ≤ b → -c ≤ τ a - τ b) (hgap : Gap j τ σ) (z l : Fin n) (hz0 : z.val = 0)
    (hl : l.val = n - 1) :
    (1 + ∑ i, Real.exp ((epsSh j σ i + τ i) - (epsSh j σ l + τ l))) *
      (1 + ∑ i, Real.exp (-((epsSh j σ i + τ i) - (epsSh j σ l + τ l)))) ≤
      (1 + n) * Real.exp c * (1 + n * Real.exp c) * Real.exp (-σ) * Real.exp (τ z - τ l) := by
  have c0 : 0 ≤ c := by have := hcone z z le_rfl; linarith
  have el : epsSh j σ l = σ := if_neg (by omega)
  have D0 : 0 ≤ τ z - τ l - σ := by have := hgap z l (by omega) (by omega); linarith
  have up : ∀ i, (epsSh j σ i + τ i) - (epsSh j σ l + τ l) ≤ c + (τ z - τ l - σ) := fun i => by
    rw [el]; unfold epsSh; split_ifs with h
    · have := hcone z i (Fin.le_iff_val_le_val.2 (by omega)); linarith
    · have := hgap z i (by omega) (by omega); linarith
  have lo : ∀ i, -c ≤ (epsSh j σ i + τ i) - (epsSh j σ l + τ l) := fun i => by
    rw [el]; unfold epsSh; split_ifs with h
    · have := hgap i l h (by omega); linarith
    · have := hcone i l (Fin.le_iff_val_le_val.2 (by omega)); linarith
  have s1 : 1 + ∑ i, Real.exp ((epsSh j σ i + τ i) - (epsSh j σ l + τ l)) ≤
      (1 + n) * Real.exp (c + (τ z - τ l - σ)) := by
    have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Real.exp_le_exp.2 (up i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
    have b := Real.one_le_exp (by linarith : 0 ≤ c + (τ z - τ l - σ))
    linarith
  have s2 : 1 + ∑ i, Real.exp (-((epsSh j σ i + τ i) - (epsSh j σ l + τ l))) ≤ 1 + n * Real.exp c := by
    have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Real.exp_le_exp.2 (by linarith [lo i] :
      -((epsSh j σ i + τ i) - (epsSh j σ l + τ l)) ≤ c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
    linarith
  have p1 : 0 ≤ 1 + ∑ i, Real.exp ((epsSh j σ i + τ i) - (epsSh j σ l + τ l)) := by positivity
  calc _ ≤ (1 + n) * Real.exp (c + (τ z - τ l - σ)) * (1 + n * Real.exp c) :=
        mul_le_mul s1 s2 (by positivity) (by positivity)
    _ = _ := by
      rw [show c + (τ z - τ l - σ) = c + -σ + (τ z - τ l) by ring, Real.exp_add, Real.exp_add]; ring

end WeightBoundOnSiegelSet

theorem weightBoundOnSiegelSet_holds : WeightBoundOnSiegelSet := by
  intro hB hW K _ _ n Ω Ck Q c j hD hQ hj hjn
  obtain ⟨-, -, -, -, -, hSc, hAdd, -, hCen, -, -, -, -, -, hHc, hH1, hHm, -, -⟩ := hB K n
  obtain ⟨-, hW2, hW3, -⟩ := hW hB K n
  obtain ⟨hΩ, hCk, hUT⟩ := hD
  obtain ⟨BΩ, BΩ1, hBΩ⟩ := WeightBoundOnSiegelSet.cpt_bd hHc hΩ
  obtain ⟨BC, BC1, hBC⟩ := WeightBoundOnSiegelSet.cpt_bd hHc hCk
  obtain ⟨BQ, BQ1, hBQ⟩ := WeightBoundOnSiegelSet.cpt_bd hHc hQ
  have hn : 0 < n := by omega
  let z : Fin n := ⟨0, hn⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hz : ∀ b, z ≤ b := fun b => Fin.le_iff_val_le_val.2 (Nat.zero_le _)
  have hl : ∀ b, b ≤ l := fun b => Fin.le_iff_val_le_val.2 (by show b.val ≤ n - 1; omega)
  refine ⟨max 1 (BQ * BΩ * ((1 + n) * Real.exp c * (1 + n * Real.exp c)) * BC * BC), le_max_left _ _, ?_⟩
  intro σ hσ y hy q hq
  obtain ⟨τ, ⟨u, hu, k, hk, hcone, rfl⟩, hgap⟩ := hy
  set ε : Fin n → ℝ := WeightBoundOnSiegelSet.epsSh j σ with hε
  set w : G K n := splitTorusElement ε * u * splitTorusElement (-ε) with hw
  set μ : Fin n → ℝ := fun i => (ε i + τ i) - (ε l + τ l) with hμ
  set s : ℝ := -(ε l + τ l) with hs
  have h1 : splitTorusElement (-ε) * splitTorusElement (ε + τ) = (splitTorusElement τ : G K n) := by rw [← hAdd]; congr 1; funext i; simp
  have h2 : aSc s * splitTorusElement (ε + τ) = (splitTorusElement μ : G K n) := by
    rw [hSc, ← hAdd]; congr 1; funext i; simp only [Pi.add_apply, hμ, hs]; ring
  have dec : aSc s * rationalToAdelicGL₄ K (Fin n) 1 * (q * aSh j σ * (u * splitTorusElement τ * k)) = q * w * splitTorusElement μ * k := by
    have h3 : (aSh j σ : G K n) = splitTorusElement ε := rfl
    rw [map_one, mul_one, h3]
    calc aSc s * (q * splitTorusElement ε * (u * splitTorusElement τ * k)) = (q * splitTorusElement ε * (u * splitTorusElement τ * k)) * aSc s := hCen _ _
      _ = q * w * splitTorusElement (ε + τ) * (k * aSc s) := by rw [← h1]; simp only [hw, mul_assoc]
      _ = q * w * splitTorusElement (ε + τ) * (aSc s * k) := by rw [hCen s k]
      _ = q * w * (aSc s * splitTorusElement (ε + τ)) * k := by rw [hCen s (splitTorusElement (ε + τ))]; simp only [mul_assoc]
      _ = q * w * splitTorusElement μ * k := by rw [h2]
  have up : omg (q * aSh j σ * (u * splitTorusElement τ * k)) ≤ Hgt (q * w * splitTorusElement μ * k) := by
    rw [← dec]; exact ((hW2 _).2 _ _).1
  have H0 : ∀ g : G K n, 0 ≤ Hgt g := fun g => by linarith [(hH1 g).1]
  have hm : Hgt (q * w * splitTorusElement μ * k) ≤ Hgt q * Hgt w * Hgt (splitTorusElement μ) * Hgt k :=
    (hHm _ _).trans (mul_le_mul_of_nonneg_right ((hHm _ _).trans
      (mul_le_mul_of_nonneg_right (hHm _ _) (H0 _))) (H0 _))
  have hwb : Hgt w ≤ BΩ := (WeightBoundOnSiegelSet.Hgt_conj ε (WeightBoundOnSiegelSet.eps_mono hσ) u (hUT u hu)).trans (hBΩ u hu)
  have hA : Hgt (splitTorusElement μ : G K n) ≤ (1 + n) * Real.exp c * (1 + n * Real.exp c) * Real.exp (-σ) * Real.exp (τ z - τ l) := by
    refine (WeightBoundOnSiegelSet.Hgt_aTo μ).trans ?_
    exact WeightBoundOnSiegelSet.mu_bd hj hjn τ c σ hcone hgap z l rfl rfl
  have hL : Real.exp (τ z - τ l) ≤ omg (u * splitTorusElement τ * k) * BC := by
    have a := WeightBoundOnSiegelSet.Hgt_low hSc u (hUT u hu) τ z l hz hl
    have b := hW3 (u * splitTorusElement τ * k) k⁻¹
    rw [mul_inv_cancel_right, (hH1 k).2] at b
    have o1 := (hW2 (u * splitTorusElement τ * k)).1
    have := mul_le_mul_of_nonneg_left (hBC k hk) (by linarith : 0 ≤ omg (u * splitTorusElement τ * k))
    linarith
  have o1 := (hW2 (u * splitTorusElement τ * k)).1
  have hq' := hBQ q hq
  have hk' := hBC k hk
  set A0 := (1 + (n : ℝ)) * Real.exp c * (1 + n * Real.exp c) with hA0
  have A00 : 0 ≤ A0 := by positivity
  have es := Real.exp_pos (-σ)
  have st1 : Hgt (splitTorusElement μ : G K n) ≤ A0 * Real.exp (-σ) * (omg (u * splitTorusElement τ * k) * BC) :=
    hA.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have st2 : Hgt q * Hgt w * Hgt (splitTorusElement μ) * Hgt k ≤ BQ * BΩ * (A0 * Real.exp (-σ) * (omg (u * splitTorusElement τ * k) * BC)) * BC :=
    mul_le_mul (mul_le_mul (mul_le_mul hq' hwb (H0 _) (by linarith)) st1 (H0 _) (by positivity)) hk' (H0 _)
      (by positivity)
  have st3 : BQ * BΩ * (A0 * Real.exp (-σ) * (omg (u * splitTorusElement τ * k) * BC)) * BC =
      (BQ * BΩ * A0 * BC * BC) * Real.exp (-σ) * omg (u * splitTorusElement τ * k) := by ring
  have st4 : (BQ * BΩ * A0 * BC * BC) * Real.exp (-σ) * omg (u * splitTorusElement τ * k) ≤
      max 1 (BQ * BΩ * A0 * BC * BC) * Real.exp (-σ) * omg (u * splitTorusElement τ * k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) es.le) (by linarith)
  linarith

end IsobaricSumTheory
end
end
