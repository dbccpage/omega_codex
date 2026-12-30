import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open scoped Classical
noncomputable section
namespace GeneralLinearForms.OneLevel.Spherical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Steinberg GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k} {ϖ : (v.adicCompletion k)ˣ}

lemma uni_mul {R : Type} [CommRing R] {y z : GL (Fin n) R} (a : Uni y) (b : Uni z) : Uni (y * z) :=
  have M := reductionTheory_matrix_holds R n
  (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 a) ((M.z0 _).1.1 b))
lemma uni_inv {R : Type} [CommRing R] {y : GL (Fin n) R} (a : Uni y) : Uni y⁻¹ :=
  have M := reductionTheory_matrix_holds R n
  (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 a))
lemma uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := fun a b _ => Matrix.one_apply
lemma sup_one {R : Type} [CommRing R] : sup 0 (1 : GL (Fin n) R) = 0 := by
  simpa using (reductionTheory_matrix_holds R n).sup 0 1 1 uni_one uni_one

lemma two (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (hϖ : Unif v ϖ) {l : Fin n → ℤ} (h : Antitone l) {y y' x x' : AdicGeneralLinear v n} (a : Uni y) (a' : Uni y')
    (b : x ∈ KO v n) (b' : x' ∈ KO v n) (e : y * dg (fun j => ϖ ^ l j) * x = y' * dg (fun j => ϖ ^ l j) * x') : ps v (sup 0 y) = ps v (sup 0 y') := by
  have e1 : y'⁻¹ * y = dg (fun j => ϖ ^ l j) * (x' * x⁻¹) * (dg fun j => ϖ ^ l j)⁻¹ := by
    rw [eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq e)]; group
  have : ps v (sup 0 (y'⁻¹ * y)) = 1 := by
    have m := mul_mem b' (inv_mem b)
    refine ps_int hU _ (sup_int _ fun a b hab => ?_)
    have hab' : a ≤ b := show a.val ≤ b.val by omega
    rw [e1, diagonal_conj_apply₅, ← _root_.zpow_sub, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
    exact mul_le_one' (v_zpow_le hϖ (by have := h hab'; omega)) (mem_integralGL_iff_valuation_le.1 m a b).1
  rw [← mul_inv_cancel_left y' y, (reductionTheory_matrix_holds _ n).sup 0 _ _ a' (uni_mul (uni_inv a') a), AddChar.map_add_eq_mul, this, mul_one]

lemma ex_fun (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) (t : (Fin n → ℤ) → ℂ) (ht : ∀ l, ¬Antitone l → t l = 0) : ∃ W : AdicGeneralLinear v n → ℂ, IsLocalWhittakerFunction v W ∧
    (∀ x ∈ KO v n, ∀ g, W (g * x) = W g) ∧ ∀ ϖ, Unif v ϖ → ∀ l, W (dg fun j => ϖ ^ l j) = t l := by
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.SphericalFunctionProduct.ux v
  have I := everyPlace_iwa_holds k v n ϖ hϖ
  choose l y x hy hx e using fun g => (I g).exists
  have F : ∀ y' l' x', Uni y' → x' ∈ KO v n → ∀ g, g = y' * dg (fun j => ϖ ^ l' j) * x' → ps v (sup 0 (y g)) * t (l g) = ps v (sup 0 y') * t l' := by
    intro y' l' x' a b g eg
    obtain rfl : l g = l' := (I g).unique ⟨_, _, hy g, hx g, e g⟩ ⟨_, _, a, b, eg⟩
    by_cases h : Antitone (l g)
    · rw [two hU hϖ h (hy g) a (hx g) b ((e g).symm.trans eg)]
    · rw [ht _ h, mul_zero, mul_zero]
  refine ⟨fun g => ps v (sup 0 (y g)) * t (l g), fun z g hz => ?_, fun κ hκ g => ?_, fun ϖ' h' m => ?_⟩
  · refine (F (z * y g) (l g) (x g) (uni_mul hz (hy g)) (hx g) _ ?_).trans ?_
    · rw [mul_assoc z, mul_assoc z, ← e g]
    · rw [(reductionTheory_matrix_holds _ n).sup 0 _ _ hz (hy g), AddChar.map_add_eq_mul, mul_assoc]; rfl
  · exact F (y g) (l g) (x g * κ) (hy g) (mul_mem (hx g) hκ) _ (by rw [← mul_assoc, ← e g])
  · refine (F 1 m (dg fun j => ϖ ^ (-m j) * ϖ' ^ m j) uni_one (Proofs₂.MirabolicFactorization.diagonalUnits_mem_maximalCompact (adelicAnalysis_aux_three_holds k n) v _ fun j => ?_) _ ?_).trans ?_
    · rw [Units.val_mul, norm_mul, norm_unif hϖ, norm_unif h', ← zpow_add₀ (one_pos.trans (one_lt_q v)).ne']; simp
    · rw [one_mul, ← diagonalUnits_mul₆]; congr 1; funext j; simp
    · rw [sup_one, AddChar.map_zero_eq_one, one_mul]

lemma ex_loc (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) {a : Multiset ℂ} (c : a.card = n) (p : a.prod ≠ 0) : ∃ W : AdicGeneralLinear v n → ℂ, IsLocalWhittakerFunction v W ∧
    (∀ x ∈ KO v n, ∀ g, W (g * x) = W g) ∧ W 1 = 1 ∧ ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g, hk v (.id _) (blockScalarDiagonal i ϖ) W g = √(q v) ^ (i * (n - i)) * a.esymm i * W g := by
  obtain ⟨s, P, s0⟩ := s_GodementJacquet_pieriRecursionHasSolution n a c p
  have hQ : ((√(q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans (one_lt_q v))).ne'
  obtain ⟨W, w, f, t⟩ := ex_fun hU (fun l => s l / (√(q v) : ℂ) ^ twoRhoPairing l) fun l h => by simp [P.zero l h]
  refine ⟨W, w, f, ?_, fun ϖ hϖ i hi g => ?_⟩
  · obtain ⟨ϖ, hϖ⟩ := Proofs₂.SphericalFunctionProduct.ux v
    have := t ϖ hϖ 0
    rw [show (dg fun j => ϖ ^ (0 : Fin n → ℤ) j) = 1 from Units.ext (by simp [dg])] at this
    simp [this, s0, twoRhoPairing]
  obtain ⟨l, y, x, hy, hx, rfl⟩ := (everyPlace_iwa_holds k v n ϖ hϖ g).exists
  rw [hecke_mul_maximalCompact f _ x hx, f x hx, isLocalWhittakerFunction_hecke w _ _ _ hy, w _ _ hy, mul_left_comm]
  congr 1
  by_cases h : Antitone l
  · rw [hecke_whittaker_torus_sum hU hϖ w f hi h, mul_assoc, t ϖ hϖ, ← mul_div_assoc, ← P.rule l h i hi, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    have : ∀ m m' : Fin n → ℤ, m = m' → (√(q v) : ℂ) ^ twoRhoPairing m * W (dg fun j => ϖ ^ (l j + m j)) = s (l + m') / (√(q v) : ℂ) ^ twoRhoPairing l := by
      rintro m _ rfl
      rw [show W (dg fun j => ϖ ^ (l j + m j)) = _ from t ϖ hϖ (l + m), twoRho_add₅, zpow_add₀ hQ]
      field_simp
    exact this _ _ (by congr!)
  · rw [zero_part (ps v) _ hϖ (ps_ne hU hϖ) (isLocalWhittakerFunction_hecke w _) (hecke_mul_maximalCompact f _) l h, zero_part (ps v) _ hϖ (ps_ne hU hϖ) w f l h, mul_zero]

end GeneralLinearForms.OneLevel.Spherical
