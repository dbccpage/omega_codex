import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
set_option autoImplicit false
noncomputable section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (qv one_lt_residueCard₇ residueCard_pos₃ norm_unif_zpow tμ tμ_add tμ_neg mem_integralGLSubgroup IntegralGLSubgroup IsIntegralMatrix₃ UniT dg unif)
namespace ArtinAllFieldsLemmas.JO3_d11_LineSpan
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {w : Pl E}

def Bd (C : ℝ) (a : Matrix (Fin N) (Fin N) (Fv E w)) : Prop := ∀ i j, ‖a i j‖ ≤ C

theorem Bd.mul {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {a b : Matrix (Fin N) (Fin N) (Fv E w)} (ha : Bd C a) (hb : Bd D b) :
    Bd (C * D) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hD) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha i l) (hb l j) (norm_nonneg _) hC

theorem bounded_of_mem_integralGL {k : GL (Fin N) (Fv E w)} (hk : k ∈ IntegralGLSubgroup w (Fin N)) : Bd 1 k.val ∧ Bd 1 k⁻¹.val := mem_integralGLSubgroup.1 hk

theorem congruenceLevel_le_integralGL (r : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r ≤ IntegralGLSubgroup w (Fin N) := (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem conj_mem_congruenceLevel {r : ℕ} {k j : GL (Fin N) (Fv E w)} (hk : k ∈ IntegralGLSubgroup w (Fin N)) (hj : j ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r) :
    k * j * k⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r := by
  suffices h : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r ≤ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r).comap (MulAut.conj k).toMonoidHom from h hj
  unfold UnitaryTraceFormula.PrincipalCongruenceSubgroup₆
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨mul_mem (mul_mem hk hg.1) (inv_mem hk), ?_⟩
  intro i l
  have hq : (0 : ℝ) ≤ (qv w)⁻¹ ^ r := pow_nonneg (inv_nonneg.2 (residueCard_pos₃ (v := w)).le) r
  have : Bd (1 * (qv w)⁻¹ ^ r * 1) (k.val * (g.val - 1) * k⁻¹.val) :=
    ((bounded_of_mem_integralGL hk).1.mul zero_le_one hq (hg.2)).mul (by linarith) zero_le_one (bounded_of_mem_integralGL hk).2
  rw [one_mul, mul_one] at this
  have e : k.val * (g.val - 1) * k⁻¹.val = (k * g * k⁻¹ : GL (Fin N) (Fv E w)).val - 1 := by
    simp [mul_sub, sub_mul, mul_assoc]
  rw [e] at this
  exact this i l

theorem norm_diagonal_mul_entry (μ : Fin N → ℤ) (a : GL (Fin N) (Fv E w)) (i l : Fin N) :
    ‖(tμ N w μ * a).val i l‖ = qv w ^ (-μ i) * ‖a.val i l‖ ∧
      ‖(a * tμ N w μ).val i l‖ = ‖a.val i l‖ * qv w ^ (-μ l) := by
  constructor
  · rw [Units.val_mul]
    show ‖(Matrix.diagonal (fun i => ((unif w ^ μ i : (Fv E w)ˣ) : Fv E w)) * a.val) i l‖ = _
    rw [Matrix.diagonal_mul, norm_mul, norm_unif_zpow]
  · rw [Units.val_mul]
    show ‖(a.val * Matrix.diagonal (fun i => ((unif w ^ μ i : (Fv E w)ˣ) : Fv E w))) i l‖ = _
    rw [Matrix.mul_diagonal, norm_mul, norm_unif_zpow]

def ladderExponent (M : ℕ) (i : Fin N) : ℤ := (M : ℤ) * (i : ℤ)

theorem monotone_lad (M : ℕ) : Monotone (ladderExponent (N := N) M) := fun i j h => by
  unfold ladderExponent
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Int.natCast_nonneg M)

theorem le_lad_sub_lad (M : ℕ) {i j : Fin N} (h : i < j) : (M : ℤ) ≤ ladderExponent M j - ladderExponent M i := by
  unfold ladderExponent
  rw [← mul_sub]
  refine le_mul_of_one_le_right (Int.natCast_nonneg M) ?_
  have : (i : ℕ) < (j : ℕ) := h
  omega

theorem conj_gen {B : ℝ} (hB : 0 ≤ B) {r M : ℕ} (hM : B * (qv w)⁻¹ ^ M ≤ (qv w)⁻¹ ^ r)
    {u : GL (Fin N) (Fv E w)} (hu : UniT u) (hb : Bd B u.val) (hb' : Bd B u⁻¹.val) :
    (tμ N w (ladderExponent M))⁻¹ * u * tμ N w (ladderExponent M) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r := by
  have hq := residueCard_pos₃ (v := w)
  have one_ : ∀ a : GL (Fin N) (Fv E w), UniT a → Bd B a.val → ∀ i l,
      ‖(((tμ N w (ladderExponent M))⁻¹ * a * tμ N w (ladderExponent M) : GL (Fin N) (Fv E w)).val - 1) i l‖ ≤ (qv w)⁻¹ ^ r := by
    intro a ha hba i l
    set v := (tμ N w (ladderExponent M))⁻¹ * a * tμ N w (ladderExponent M) with hv
    have he : v.val i l = (tμ N w (-ladderExponent M) * a).val i l * ((unif w ^ ladderExponent M l : (Fv E w)ˣ) : Fv E w) := by
      rw [hv, ← tμ_neg, Units.val_mul]
      exact Matrix.mul_diagonal ..
    rcases lt_or_ge i l with h | h
    · have n := congrArg norm he
      rw [norm_mul, (norm_diagonal_mul_entry _ a i l).1, norm_unif_zpow] at n
      rw [Matrix.sub_apply, Matrix.one_apply_ne h.ne, sub_zero, n]
      calc qv w ^ (-(-ladderExponent M i)) * ‖a.val i l‖ * qv w ^ (-ladderExponent M l)
          = ‖a.val i l‖ * qv w ^ (ladderExponent M i - ladderExponent M l) := by
            rw [sub_eq_add_neg, zpow_add₀ hq.ne', neg_neg]; ring
        _ ≤ B * qv w ^ (-(M : ℤ)) := by
            refine mul_le_mul (hba i l) (zpow_le_zpow_right₀ (one_lt_residueCard₇ (v := w)).le ?_) (zpow_nonneg hq.le _) hB
            have := le_lad_sub_lad M h; omega
        _ ≤ _ := by simpa [zpow_neg, inv_pow] using hM
    · have hv0 : v.val i l = (1 : Matrix (Fin N) (Fin N) (Fv E w)) i l := by
        rw [he, Units.val_mul]
        erw [Matrix.diagonal_mul, ha i l h]
        rcases eq_or_ne i l with rfl | h'
        · simp [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero (unif w)))]
        · simp [Matrix.one_apply_ne h']
      rw [Matrix.sub_apply, hv0, sub_self, norm_zero]
      exact pow_nonneg (inv_nonneg.2 hq.le) r
  refine Subgroup.subset_closure ⟨mem_integralGLSubgroup.2 ?_, one_ u hu hb⟩
  have int : ∀ a : GL (Fin N) (Fv E w), UniT a → Bd B a.val →
      IsIntegralMatrix₃ w (((tμ N w (ladderExponent M))⁻¹ * a * tμ N w (ladderExponent M) : GL (Fin N) (Fv E w)).val) := by
    intro a ha hba i l
    rw [← sub_add_cancel (((tμ N w (ladderExponent M))⁻¹ * a * tμ N w (ladderExponent M) : GL (Fin N) (Fv E w)).val)
      (1 : Matrix (Fin N) (Fin N) (Fv E w)), Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((one_ a ha hba i l).trans
      (pow_le_one₀ (inv_nonneg.2 hq.le) (inv_le_one_of_one_le₀ (one_lt_residueCard₇ (v := w)).le))) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨int u hu hb, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  exact int u⁻¹ hu.inv hb'

theorem local_decomp (g : GL (Fin N) (Fv E w)) (r : ℕ) : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ a ∈ IntegralGLSubgroup w (Fin N),
    ∃ b ∈ IntegralGLSubgroup w (Fin N), ∃ f : Fin N → ℤ, Monotone f ∧ ∃ j ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r,
      g * a * tμ N w (ladderExponent M) = b * tμ N w f * j := by
  have hq := residueCard_pos₃ (v := w)
  obtain ⟨C, hC1, hg, hg'⟩ : ∃ C : ℝ, 1 ≤ C ∧ Bd C g.val ∧ Bd C g⁻¹.val := by
    refine ⟨1 + ∑ p : Fin N × Fin N, (‖g.val p.1 p.2‖ + ‖g⁻¹.val p.1 p.2‖),
      le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => by positivity), fun i l => ?_, fun i l => ?_⟩ <;>
    · have := Finset.single_le_sum (f := fun p : Fin N × Fin N => ‖g.val p.1 p.2‖ + ‖g⁻¹.val p.1 p.2‖)
        (fun p _ => by positivity) (Finset.mem_univ (i, l))
      simp only at this
      linarith [norm_nonneg (g.val i l), norm_nonneg (g⁻¹.val i l)]
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (show 0 < (qv w)⁻¹ ^ r / (C * C) by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ (v := w)))
  refine ⟨M₀, fun M hM a ha => ?_⟩
  have hB : C * C * (qv w)⁻¹ ^ M ≤ (qv w)⁻¹ ^ r := by
    have h1 := (pow_le_pow_of_le_one (inv_nonneg.2 hq.le) (inv_le_one_of_one_le₀ (one_lt_residueCard₇ (v := w)).le) hM).trans
      hM₀.le
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL (v := w) (g * a)⁻¹
  set b := k * g * a with hb
  have e1 : b = tμ N w (-μ) * u⁻¹ := by
    rw [hb, tμ_neg, mul_assoc k g a, ← inv_inv (g * a), e]; group
  have e2 : b⁻¹ = u * tμ N w μ := by rw [e1, tμ_neg]; group
  have bb : Bd C b.val := by
    have := ((bounded_of_mem_integralGL hk).1.mul zero_le_one hC0 hg).mul (by linarith) zero_le_one (bounded_of_mem_integralGL ha).1
    simpa [hb] using this
  have bb' : Bd C b⁻¹.val := by
    have := ((bounded_of_mem_integralGL ha).2.mul zero_le_one hC0 hg').mul (by linarith) zero_le_one (bounded_of_mem_integralGL hk).2
    simpa [hb, mul_assoc] using this
  have hd1 : ∀ i, qv w ^ μ i ≤ C := fun i => by
    have := bb i i
    rw [e1, (norm_diagonal_mul_entry _ _ i i).1, hu.inv i i le_rfl] at this
    simpa using this
  have hd2 : ∀ i, qv w ^ (-μ i) ≤ C := fun i => by
    have := bb' i i
    rw [e2, (norm_diagonal_mul_entry _ _ i i).2, hu i i le_rfl] at this
    simpa using this
  have hu' : Bd (C * C) u⁻¹.val := fun i l => by
    have : u⁻¹ = tμ N w μ * b := by rw [e1, tμ_neg, mul_inv_cancel_left]
    rw [this, (norm_diagonal_mul_entry _ _ i l).1]
    exact mul_le_mul (hd2 i) (bb i l) (norm_nonneg _) hC0
  have hub : Bd (C * C) u.val := fun i l => by
    have : u = b⁻¹ * tμ N w (-μ) := by rw [e2, tμ_neg, mul_inv_cancel_right]
    rw [this, (norm_diagonal_mul_entry _ _ i l).2, Pi.neg_apply, neg_neg]
    exact mul_le_mul (bb' i l) (hd1 l) (zpow_nonneg hq.le _) hC0
  refine ⟨k⁻¹, inv_mem hk, -μ + ladderExponent M, fun i l hil => ?_, _,
    conj_gen (mul_nonneg hC0 hC0) hB hu.inv hu' (by rw [inv_inv]; exact hub), ?_⟩
  · rcases hil.lt_or_eq with h | rfl
    swap
    · exact le_rfl
    have h1 : qv w ^ (μ l - μ i) ≤ qv w ^ (M : ℤ) := by
      rw [sub_eq_add_neg, zpow_add₀ hq.ne']
      refine (mul_le_mul (hd1 l) (hd2 i) (zpow_nonneg hq.le _) hC0).trans ?_
      have h2 : C * C * (qv w)⁻¹ ^ M ≤ 1 :=
        hB.trans (pow_le_one₀ (inv_nonneg.2 hq.le) (inv_le_one_of_one_le₀ (one_lt_residueCard₇ (v := w)).le))
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h2
      simpa using h2
    have h3 := (zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ (v := w))).1 h1
    have := le_lad_sub_lad M h
    show -μ i + ladderExponent M i ≤ -μ l + ladderExponent M l
    omega
  · have : g * a = k⁻¹ * b := by rw [hb]; group
    rw [this, e1, tμ_add]; group

end ArtinAllFieldsLemmas.JO3_d11_LineSpan
