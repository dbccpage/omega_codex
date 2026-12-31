import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Majorant
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.ParametersAndSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.FiniteIwasawaMinors
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Main
import Gln.Functoriality.SmallRank.Heights.SymplecticFrames.Defs
import Gln.Functoriality.SmallRank.Heights.SymplecticFrames.LocalIntegrality
import Gln.Functoriality.SmallRank.Heights.SymplecticFrames.RealPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellReindexing
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.BasicIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Main
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem a_integrable (n : ℕ) {e : ℝ} (ς : ℝ) (he : e = 1 ∨ e = -1) {Γ W : ℝ → ℂ} {C B x U : ℝ}
    {m : ℕ} (hΓ : ∀ t, ‖Γ t‖ ≤ C * (1 + |t|) ^ m) (hW : ∀ t, ‖W t‖ ≤ B) (hx : 0 < x) (hU : 0 < U)
    (cΓ : Continuous Γ) (cW : Continuous W) : Integrable (dJ n e ς Γ W x U) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (C * Real.exp (ς ^ 2 + m ^ 2 / 2))).const_mul (U ^ (e * ς) * x ^ (ς + 1 + n / 2) * B))
    (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall (norm_dJ_le_gaussian (n := n) he hΓ hW hx hU))
  unfold dJ
  refine ((((by fun_prop : Continuous _).mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))).mul
    cΓ).mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))).mul cW
  · exact_mod_cast hU.ne'
  · exact_mod_cast hx.ne'

theorem a_int_le (n : ℕ) {e : ℝ} (ς : ℝ) (he : e = 1 ∨ e = -1) {Γ : ℝ → ℂ} {C : ℝ} {m : ℕ}
    (hΓ : ∀ t, ‖Γ t‖ ≤ C * (1 + |t|) ^ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (W : ℝ → ℂ) (B x U : ℝ),
      (∀ t, ‖W t‖ ≤ B) → 0 < x → 0 < U →
      ∫ t, ‖dJ n e ς Γ W x U t‖ ≤ K * (U ^ e) ^ ς * x ^ (ς + 1 + n / 2) * B := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hΓ 0)
  refine ⟨∫ t : ℝ, C * Real.exp (ς ^ 2 + m ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2),
    integral_nonneg fun t => by positivity, fun W B x U hW hx hU => ?_⟩
  have h := integral_mono_of_nonneg (μ := volume)
    (Filter.Eventually.of_forall fun t => norm_nonneg (dJ n e ς Γ W x U t))
    (((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (C * Real.exp (ς ^ 2 + m ^ 2 / 2))).const_mul (U ^ (e * ς) * x ^ (ς + 1 + n / 2) * B))
    (Filter.Eventually.of_forall (norm_dJ_le_gaussian (n := n) he hΓ hW hx hU))
  rw [integral_const_mul] at h
  rw [← Real.rpow_mul hU.le]
  refine h.trans (le_of_eq ?_)
  ring

def aTerm (se : Series F n 𝓛 P) (S : Finset (FinitePrime F)) (pa : Params F n P) (e ς : ℝ)
    (L : 𝓛) (T : ℕ) (a : Matrix (Fin n) (Fin n) F) (p : P) : ℝ :=
  ‖se.w L T a p‖ * ∫ t : ℝ, ‖dJ n e ς se.Γ (fun t => se.W L t a)
    (finiteAbsOutside S a.det) (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) t‖

theorem a_term [IsTotallyReal F] {fr : Frames S n 𝓛} {pa : Params F n P} {se : Series F n 𝓛 P}
    {b₁ κ' ς e : ℝ} (hn : 1 ≤ n) (hb₁ : 0 ≤ b₁) (hς : 0 ≤ ς) (he : e = 1 ∨ e = -1)
    (hκ : ς + db n (Module.finrank ℚ F) b₁ ≤ κ') (hB : se.Bounds fr pa b₁ κ')
    (hG : ∀ L T p σ, 1 ≤ T → (gram (fr.c L) (fr.c' L) T (pa.g p) σ).PosDef)
    {A' : ℝ} (hA : 0 ≤ A') : ∃ (C : ℝ) (E : ℕ), 0 ≤ C ∧ 1 ≤ E ∧
      ∀ L T (q : ℕ) y p (l : ℝ), IsPrimeToExceptionalSet S T → 1 ≤ q → (∀ j, (q : F) * y j ∈ SIntegerRing₂ S) →
      ((E * q : ℕ) : ℝ) ≤ l → (∀ σ, entrySupNorm (gram (fr.c L) (fr.c' L) T (pa.g p) σ) ≤ l ^ 2) →
      ∀ a ∈ se.reps, (∀ i : Fin n, i.1 + 1 = n → a i = y) →
      aTerm se S pa e ς L T a p ≤ C * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
        htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * l ^ db n (Module.finrank ℚ F) b₁ *
        archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-A') *
        dPsi ((E * q) ^ n) (dm n (Module.finrank ℚ F)) (dMin a) := by
  obtain ⟨CΓ, m, hΓ⟩ := hB.Γ_growth
  obtain ⟨Cv, hCv, hsupp⟩ := hB.W1_supp
  obtain ⟨CW, hW⟩ := hB.W1_size
  obtain ⟨C₂, hS⟩ := hB.W2_S
  obtain ⟨Cw, hw⟩ := hB.W2_inf A' hA
  obtain ⟨K, hK, hI⟩ := a_int_le n ς he hΓ
  obtain ⟨E, hE, hfin⟩ := d_fin S n Cv hCv C₂
  set d := Module.finrank ℚ F with hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨|Cw| * K * |CW| * (max 1 C₂ ^ S.card) ^ ς * (max 1 C₂ ^ S.card * n.factorial ^ d) ^ b₁ *
    (2 * (n ^ n * n.factorial)) ^ dm n d, E, by positivity, hE,
    fun L T q y p l hT hq hy hl hGl a ha hay => ?_⟩
  have hT1 := hT.one_le
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hU : 0 < pa.u p / (T : ℝ) ^ (n * d) := div_pos (pa.u_pos p) (by positivity)
  have hG' := fun σ => hG L T p σ hT1
  have hH := d_htT_pos hG'
  have hN : 1 ≤ E * q := Nat.mul_pos hE hq
  have hl1 : 1 ≤ l := le_trans (by exact_mod_cast hN) hl
  have hβ := archimedeanBracket_ge_one (c := fr.c L) (c' := fr.c' L) (T := T) (g := pa.g p) y
  have hψ := dPsi_nonneg ((E * q) ^ n) (dm n d) (dMin a)
  by_cases h0 : aTerm se S pa e ς L T a p = 0
  · rw [h0]; positivity
  have hw0 : se.w L T a p ≠ 0 := norm_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  obtain ⟨t₀, ht₀⟩ : ∃ t, se.W L t a ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [aTerm, dJ, h])
  have hdet := hB.reps_unit a ha
  have hSa := hS L T p a ha hT hw0
  obtain ⟨hlat, hF⟩ := hfin q hq a hdet (hsupp L t₀ a ha ht₀) (fun v hv k hk => (hSa v hv k hk).2)
    fun i hi j => by rw [hay i hi]; exact hy j
  have hx := finiteAbsOutside_pos (S := S) hdet
  have hτ := d_one_le_tau hG' hdet
  obtain ⟨s1, s2⟩ := d_S_part S hdet (C := C₂) fun v hv => by
    rw [← d_wedgeF_zero]; exact hSa v hv 0 hn
  obtain ⟨x1, x2⟩ := d_x_bounds (Finset.prod_pos fun σ _ => abs_pos.2 (by simpa using hdet))
    (Finset.prod_pos fun v _ => finitePlaceAbs₂_pos v hdet) hx hH (product_formula S hdet) s1 s2
    (d_det_tau hG' hdet).1 (d_det_tau hG' hdet).2
  have hF1 := d_one_le_dFin S hdet
  have hI' := hI (fun t => se.W L t a) (|CW| * dFin S a ^ b₁) _ _ (fun t => (hW L t a ha).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (zero_le_one.trans hF1) _))) hx hU
  have hw' := hw L T p a ha hT
  have hw2 := d_w_le hG' hdet κ' A' ⟨n - 1, by omega⟩ (by simp; omega)
  rw [hay _ (by simp; omega)] at hw2
  have hw3 : ‖se.w L T a p‖ ≤ |Cw| * (dTau (fr.c L) (fr.c' L) T (pa.g p) a ^ ((n : ℝ) - κ') *
      archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-A')) := by
    refine hw'.trans (mul_le_mul (le_abs_self _) hw2 (Finset.prod_nonneg fun σ _ =>
      Finset.prod_nonneg fun i _ => ?_) (abs_nonneg _))
    have := realTorusAbs_pos (hG' σ) hdet i
    split_ifs <;> positivity
  rw [dPsi, Set.indicator_of_mem (show dMin a ∈ {y : dIdx n → F | ∀ i, ∃ a : 𝓞 F,
    (a : F) = ((E * q) ^ n : ℕ) * y i} from fun x => hlat x.1 x.2), aTerm]
  rw [add_assoc] at hI'
  have hm := zero_le_dm n d
  refine mul_le_of_exponent_bounds (k := n * d) (abs_nonneg _) hK (abs_nonneg _) (Real.rpow_pos_of_pos hU _) hx hτ hH
    hl1 (by positivity) (by positivity) (by positivity) hς hb₁ (by positivity) hm hF1
    (integral_nonneg fun _ => norm_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hf) (by positivity)
    (norm_nonneg _) hw3 hI' x1 x2 ?_ ?_ ?_ ?_ ?_ ?_
  · refine (d_htT_le (by linarith) hGl).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  · refine hF.trans ?_
    rw [← pow_mul, mul_assoc]
    gcongr
  · push_cast at hl ⊢; gcongr
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    refine (d_minor_le_tau hG' hdet hl1 hGl σ x.1 x.2).trans (le_of_eq ?_)
    ring
  · have : (0 : ℝ) ≤ 2 * (n * d : ℕ) * (1 + n / 2) + 3 * (n * d : ℕ) * b₁ + 2 * n * dm n d := by
      positivity
    unfold db at hκ; linarith
  · unfold db; linarith

theorem stFubini (h41 : StLemma41) : StFubini := by
  intro F _ _ _ S n 𝓛 P _ fr pa se b₁ κ' ς e hn hb₁ hς he hκ hB L T y p hT
  obtain ⟨c₀, C₁, h1⟩ := h41 F S n 𝓛 fr hn
  have hG : ∀ L T p σ, 1 ≤ T → (gram (fr.c L) (fr.c' L) T (pa.g p) σ).PosDef :=
    fun L T p σ hT => h1.gram_pos L T _ σ hT (pa.g_unit p)
  obtain ⟨Cs, -, hsum⟩ := d_sum (F := F) (dIdx n) (t := dm n (Module.finrank ℚ F))
    (by unfold dm; linarith)
  obtain ⟨C, E, hC, hE, h⟩ := a_term hn hb₁ hς he hκ hB hG le_rfl
  obtain ⟨q, hq, hy⟩ := d_common_den (S := S) y
  obtain ⟨hs1, -⟩ := hsum ((E * q) ^ n) (Nat.one_le_pow _ _ (Nat.mul_pos hE hq)) _ _ (d_inj hB y)
  have hb := fun a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y} =>
    h L T q y p ((E * q : ℕ) + |C₁ * htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p)|) hT hq hy
      (le_add_of_nonneg_right (abs_nonneg _)) (fun σ => (h1.gram_le L T _ σ hT.one_le
        (pa.g_unit p)).1.trans (by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)) 2))
      a a.2.1 a.2.2
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT.one_le
  have hU : 0 < pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) := div_pos (pa.u_pos p) (by positivity)
  obtain ⟨CΓ, m, hΓ⟩ := hB.Γ_growth
  obtain ⟨CW, hW⟩ := hB.W1_size
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  haveI : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (Fin n → Fin n → F))
  rw [← integral_tsum_of_summable_integral_norm, d_coef_eq, ← tsum_mul_left]
  · refine tsum_congr fun a => ?_
    rw [integral_const_mul, dTerm, mul_left_comm]
  · exact fun a => (a_integrable n ς he hΓ (fun t => hW L t a a.2.1)
      (finiteAbsOutside_pos (hB.reps_unit _ a.2.1)) hU hB.Γ_cont (hB.W_cont L a)).const_mul _
  · refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun _ => norm_nonneg _)
      (fun a => le_trans (le_of_eq ?_) (hb a)) (hs1.mul_left _)
    simp only [norm_mul (se.w L T _ p), integral_const_mul, aTerm]
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem a_den {ι : Type} [Fintype ι] (x : ι → F) :
    ∃ D : 𝓞 F, PrimeTo S D ∧ ∀ i, (D : F) * x i ∈ SIntegerRing₂ S := by
  classical
  choose D hD using fun i => exists_primeTo_den S (x i)
  refine ⟨∏ i, D i, Finset.prod_induction _ _ (fun _ _ => PrimeTo.mul) primeTo_one
    fun i _ => (hD i).1, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ico_mul, mul_assoc]
  exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hD i).2

theorem a_cell_sum [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} {cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ}
    (h43 : FrameIndicatorProperties fr aA) (h42 : Lemma42 fr pa 1 ς b cA) :
    ∀ (N N' : 𝓞 F) r', PrimeTo S N → PrimeTo S N' → N ∣ N' → (∀ i, (N' : F) * r' i ∈ SIntegerRing₂ S) →
    ∃ (e₀ : 𝓞 F) (C₁ : ℝ), e₀ ≠ 0 ∧ 0 ≤ C₁ ∧ ∀ L T p, IsPrimeToExceptionalSet S T →
      (Summable fun y => ‖aA L r' N y * cA L T y p‖) ∧ ∑' y, ‖aA L r' N y * cA L T y p‖ ≤
        C₁ * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) / htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς *
          cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p ^ (b + 2 * n * Module.finrank ℚ F)) := by
  intro N N' r' hN₀ hN hd hr
  obtain ⟨-, e₀, C₃, he₀, h43⟩ := h43
  have h43 := fun L y => h43 L r' N N' y hN₀ hN hd hr
  generalize C₃ * (nrm N' / nrm N) ^ ((n : ℝ) / 2) = C₃ at h43
  obtain ⟨-, ⟨Cs, hCs⟩, h42⟩ := h42
  obtain ⟨C₂, h42⟩ := h42 (n * Module.finrank ℚ F + 1) (by positivity)
  obtain ⟨C₄, hc⟩ := hc F S n 𝓛 P fr pa Cs hn
  refine ⟨e₀, |C₃| * |C₂| * |C₄|, he₀.1, by positivity, fun L T p hT => ?_⟩
  have hq : Ideal.span {e₀ * N'} ≠ ⊥ := by simp [he₀.1, hN.1]
  obtain ⟨hs, hle⟩ := hc L T _ p hT hq
  have hQ : 0 < cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p :=
    lt_of_lt_of_le (pow_pos h.c₀_pos 2) (h.sq_le_cellHeightBound pa L hT.one_le hq p)
  have hx : 0 ≤ (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς := by
    have := pa.u_pos p
    have : 0 ≤ htT (fr.c L) (fr.c' L) T (pa.g p) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    positivity
  have hw : ∀ y, 0 ≤ archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) :=
    fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _
  obtain ⟨h1, h2⟩ := tsum_le_of_inj hs hw id Function.injective_id
    (fun y => ‖aA L r' N y * cA L T y p‖) (fun _ => norm_nonneg _)
    (a := |C₃| * (|C₂| * (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p ^ b))
    (by positivity) fun y hy => by
      obtain ⟨ha, hcA⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 hy)
      obtain ⟨s1, s2⟩ := h43 L y
      have hm : ∀ a ∈ Ideal.span {e₀ * N'}, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S := fun a ha' i => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
        have := mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) c) (s1 ha i)
        simpa [mul_assoc] using this
      refine ⟨⟨hm, (hCs L T y p hT hcA).2⟩, ?_⟩
      have s3 := h42 L T _ y p hT hq hm
      rw [Real.rpow_one] at s3
      rw [norm_mul, mul_assoc]
      refine mul_le_mul (s2.trans (le_abs_self _)) (s3.trans ?_) (norm_nonneg _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) hx) (Real.rpow_nonneg hQ.le _)) (hw y)
  refine ⟨h1, h2.trans ?_⟩
  have e : cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p ^ (b + 2 * n * Module.finrank ℚ F) =
      cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p ^ b *
      cellHeightBound fr pa L T (Ideal.span {e₀ * N'}) p ^ (2 * n * Module.finrank ℚ F) := by
    rw [Real.rpow_add hQ]; norm_cast
  rw [e]
  refine (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C₄)
    (by positivity))) (by positivity)).trans (le_of_eq (by ring))

theorem summable_basicIdentityLeft [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C) (hb : 0 ≤ b)
    (hς : 2 * (b + 2 * n * Module.finrank ℚ F + (2 * n ^ 2 * Module.finrank ℚ F + 1)) ≤ ς)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} {cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ}
    (h43 : FrameIndicatorProperties fr aA) (h42 : Lemma42 fr pa 1 ς b cA) (T : ℕ) (r' : Fin n → F) (N : 𝓞 F) (p : P)
    (hT : IsPrimeToExceptionalSet S T) (hN : PrimeTo S N) :
    Summable fun Ly : 𝓛 × (Fin n → F) => aA Ly.1 r' N Ly.2 * cA Ly.1 T Ly.2 p := by
  obtain ⟨D, hD, hr⟩ := a_den (S := S) r'
  obtain ⟨e₀, C₁, he₀, hC₁, hs⟩ := a_cell_sum hc hn h h43 h42 N (N * D) r' hN (hN.mul hD)
    (dvd_mul_right _ _) fun i => by
      rw [ico_mul, mul_assoc]; exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hr i)
  have hq : Ideal.span {e₀ * (N * D)} ≠ ⊥ := by simp [he₀, hN.1, hD.1]
  have hq1 := one_le_absNorm hq
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT.one_le
  have hu := pa.u_pos p
  have hc₀ := h.c₀_pos
  have hC := h.one_le_C
  have hg := hc₀.trans_le (h.gnorm_ge _ (pa.g_unit p))
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2
    ⟨fun L => (hs L T p hT).1, ?_⟩)
  have hH := fun L => d_htT_pos fun σ => h.gram_pos L T _ σ hT.one_le (pa.g_unit p)
  have hA := fun L => h.H_le_A L T hT.one_le
  have key := fun L => cell_real (D := 1) (Λ := 1) (k := 0) (c₀ := c₀)
    (x := pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) / htT (fr.c L) (fr.c' L) T (pa.g p))
    (C := pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) *
      (C * gnorm (pa.g p) ^ (n * Module.finrank ℚ F) * (T : ℝ) ^ (n * Module.finrank ℚ F)))
    (K := (T : ℝ) ^ Module.finrank ℚ F * Ideal.absNorm (Ideal.span {e₀ * (N * D)}) * gnorm (pa.g p))
    (by have := hH L; positivity) hc₀ (h.H_ge L) (hA L) one_pos
    (by simpa using (h.H_ge L).trans (hA L)) one_pos (by positivity)
    (by
      rw [Real.rpow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ (hH L), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.A_le_T L T _ hT.one_le (pa.g_unit p)) (by positivity))
    (lt_of_lt_of_le (pow_pos hc₀ 2) (h.sq_le_cellHeightBound pa L hT.one_le hq p))
    (by positivity) (le_of_eq (by rw [cellHeightBound]; ring)) (le_trans (by positivity) hς) (by positivity) hς
  exact Summable.of_nonneg_of_le (fun L => tsum_nonneg fun _ => norm_nonneg _)
    (fun L => (hs L T p hT).2.trans (mul_le_mul_of_nonneg_left (key L) hC₁))
    ((h.summable.mul_left _).mul_left C₁)

def gaussIntegralPhase (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (r' : Fin n → F) (N : 𝓞 F) (y : Fin n → F)
    (z : Fin n → 𝓞 F) : ℂ :=
  ψ.f ((fun i => r' i + N * z i) ⬝ᵥ (β *ᵥ fun i => r' i + N * z i) / 2 + (fun i => r' i + N * z i) ⬝ᵥ y)

theorem aPh_add {ψ : Psi S} (hψ : ψ.Good) {β : Matrix (Fin n) (Fin n) F} (hβ : β.IsSymm)
    {r' : Fin n → F} {D : 𝓞 F} (hr : ∀ i, (D : F) * r' i ∈ SIntegerRing₂ S) (N : 𝓞 F) (y : Fin n → F)
    {a : 𝓞 F} (ha : a ∈ den S β) (z w : Fin n → 𝓞 F) :
    gaussIntegralPhase ψ β r' N y (z + (2 * a * D) • w) =
      ψ.f (2 * a * D * N * (vF w ⬝ᵥ y)) * gaussIntegralPhase ψ β r' N y z := by
  set x : Fin n → F := fun i => r' i + N * z i with hx
  have e1 : (fun i => r' i + N * ((z + (2 * a * D) • w) i : 𝓞 F)) =
      x + (2 * a * D * N : F) • vF w := by
    funext i
    simp only [hx, vF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_add, map_mul, map_ofNat]
    ring
  have h1 := bil_mem ha (u := (D : F) • x) (v := vF w) (fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hx, mul_add]
    exact add_mem (hr i) (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (coe_ringOfIntegers_mem_sIntegerRing _))))
    fun i => coe_ringOfIntegers_mem_sIntegerRing _
  have h2 := bil_mem ha (u := vF w) (v := vF w) (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => coe_ringOfIntegers_mem_sIntegerRing _
  have h3 := add_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) (2 * N)) h1)
    (mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) (2 * a * D * D * N * N)) h2)
  rw [gaussIntegralPhase, gaussIntegralPhase, e1, ← hx, ← ψ.f_add, ← hψ.f_add_mem (_ + (_ + x ⬝ᵥ y)) h3]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, bil_symm hβ (vF w) x, RingOfIntegers.coe_eq_algebraMap,
    map_mul, map_ofNat]
  ring

theorem a_gauss_supp {ψ : Psi S} (hψ : ψ.Good) (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) :
    ∃ N₁ : 𝓞 F, N₁ ≠ 0 ∧ ∀ (β : Matrix (Fin n) (Fin n) F) (y : Fin n → F), β.IsSymm →
      gauss ψ β r' N y ≠ 0 → ∀ a ∈ den S β, ∀ i, ((N₁ * a : 𝓞 F) : F) * y i ∈ SIntegerRing₂ S := by
  classical
  obtain ⟨e, he, hψe⟩ := hψ.2
  obtain ⟨D, hD, hr⟩ := a_den (S := S) r'
  refine ⟨e * 2 * D * N, mul_ne_zero (mul_ne_zero (mul_ne_zero he.1 two_ne_zero) hD.1) hN,
    fun β y hβ h0 a ha i => ?_⟩
  obtain ⟨a₁, ha₁, ha₁0⟩ := (Submodule.ne_bot_iff _).1 (den_ne_bot S β)
  obtain ⟨a₂, ha₂0, ha₂⟩ := exists_common_den (S := S) y
  have ha₀ : a₁ * a₂ ∈ den S β := Ideal.mul_mem_right _ _ ha₁
  have hM : 2 * (a₁ * a₂) * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero ha₁0 ha₂0)) hD.1
  have hper : Per (2 * (a₁ * a₂) * D) (gaussIntegralPhase ψ β r' N y) := fun z w => by
    rw [aPh_add hψ hβ hr N y ha₀, hψ.1, one_mul]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have : (2 : F) * (a₁ * a₂ : 𝓞 F) * D * N * (vF w i * y i) =
        ((2 * N * D * a₁ * w i : 𝓞 F) : F) * (a₂ * y i) := by
      simp only [vF, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat]; ring
    rw [this]
    exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (ha₂ i)
  have h : avgMod (2 * (a₁ * a₂) * D) (gaussIntegralPhase ψ β r' N y) ≠ 0 := by
    rw [← mean_eq hM hper]; exact right_ne_zero_of_mul h0
  have h3 : ∀ t : 𝓞 F, ψ.f (2 * a * D * N * y i * t) = 1 := fun t => by
    have h4 := avgMod_add hM hper ((2 * a * D) • Pi.single i t)
    simp only [aPh_add hψ hβ hr N y ha] at h4
    rw [avgMod_const_mul hM, mul_eq_right₀ h] at h4
    rw [← h4]
    have : vF (Pi.single i t) = Pi.single i (t : F) := by
      funext j; by_cases hj : j = i <;> simp [vF, hj]
    rw [this, single_dotProduct]
    congr 1; ring
  convert hψe _ (hψ.of_int h3) using 1
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat]
  ring

theorem a_gauss_le (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (r' : Fin n → F) {N : 𝓞 F}
    (hN : N ≠ 0) (y : Fin n → F) : ‖gauss ψ β r' N y‖ ≤ 1 := by
  rw [gauss, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg _)]
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_nrm hN))) (norm_nonneg _)
    (norm_mean_le fun z => (ψ.norm_f _).le)

theorem stSums (h41 : StLemma41) (hc : StCount) (hM : CellMajorantBound) : StSums := by
  intro n d b hn hb
  obtain ⟨b', b'', hb', -, hM⟩ := hM n d 0 b hn le_rfl hb
  refine ⟨max b' (2 * (b + 2 * n * d + (2 * n ^ 2 * d + 1))), fun ς hς F _ _ _ S hd 𝓛 P _ fr pa => ?_⟩
  obtain ⟨c₀, C, h⟩ := h41 F S n 𝓛 fr hn
  subst hd
  refine ⟨fun aA cA h43 h42 => summable_basicIdentityLeft hc hn h hb (le_of_max_le_right hς) h43 h42,
    fun ψ cB γ₀ μ hψ hμ h42 T r' N p hT hN => ?_⟩
  have hς' := le_of_max_le_left hς
  obtain ⟨M, -, hM⟩ := hM 0 ς (by simpa using hς')
  obtain ⟨N₁, hN₁, hs⟩ := a_gauss_supp hψ r' hN.1
  obtain ⟨C', -, hM⟩ := hM F S rfl 𝓛 P fr pa cB c₀ C
    (max ((T : ℝ) ^ Module.finrank ℚ F) (nrm N₁)) h42 h
  obtain ⟨w, hw0, hw, -, hle⟩ := hM 1 T N₁ le_rfl hT (by simp) hN₁ (by simp) (max 2 (pa.parameterSizeBound p)) p
    (le_max_left _ _) (le_max_right _ _)
  refine Summable.of_norm_bounded (hw.mul_left ‖γ₀‖) fun i => ?_
  by_cases h0 : gauss ψ ((fr.c i.1)⁻¹ * fr.c' i.1) r' N i.2 = 0
  · rw [h0, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) (hw0 i)
  obtain ⟨R, -, -, -, hR⟩ := hle i p (le_max_right _ _) (hs _ _ (h.β_symm _ i.1.2) h0)
  rw [mul_zero, Real.rpow_zero, one_mul, pow_zero, mul_one] at hR
  have h1 : (htδ (fr.c i.1) / c₀) ^ (-ς / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div h.c₀_pos).2 (h.δ_ge _ i.1.2)) (by linarith)
  have h2 := hR.trans (mul_le_of_le_one_right (hw0 i) h1)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hμ, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (finiteAbsOutside_pos i.1.2).le _), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left ?_ (a_gauss_le _ _ _ hN.1 _)) h2)
    (norm_nonneg _)
  exact mul_nonneg (Real.rpow_nonneg (finiteAbsOutside_pos i.1.2).le _) (norm_nonneg _)
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics

theorem tsum_cells {A V : Type} [Zero V] (f : A × V → ℂ) (hf : Summable f) (h0 : ∀ a, f (a, 0) = 0) :
    ∑' p, f p = ∑' a, ∑' y : {y : V // y ≠ 0}, f (a, y.1) := by
  rw [hf.tsum_prod]
  refine tsum_congr fun a => (tsum_subtype_eq_of_support_subset (s := {y : V | y ≠ 0})
    (f := fun y => f (a, y)) fun y hy h => hy ?_).symm
  rw [h]; exact h0 a

theorem identity_of {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
    {n : ℕ} {𝓕 : Frames F S0 n} {b0 b1 ς κ B : ℝ} (𝒟 : Data 𝓕 b0 b1 ς κ)
    {fr : CellEstimates.Frames S0 n 𝓕.Lag} (hc : Compat 𝓕 fr) {ψ' : CellEstimates.Psi S0} (hψ : ∀ q, ψ'.f q = 𝒟.ψ.f q)
    (hg : ψ'.Good) {cA cB : 𝓕.Lag → ℕ → (Fin n → F) → PB F S0 n B → ℂ}
    (eA : ∀ L T y p, IsPrimeToPlaces S0 T → cA L T y p =
      coeff 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS 𝒟.WA 1 1 ς L T y p.1.1 p.1.2)
    (eB : ∀ L T y p, IsPrimeToPlaces S0 T → cB L T y p =
      coeff 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS 𝒟.WB 𝒟.γ (-1) ς L T y p.1.1 p.1.2)
    (zA : ∀ L T p, IsPrimeToPlaces S0 T → cA L T 0 p = 0) (zB : ∀ L T p, IsPrimeToPlaces S0 T → cB L T 0 p = 0)
    (sA : ∀ T r' N p, IsPrimeToPlaces S0 T → PrimeTo S0 N →
      Summable fun Ly : 𝓕.Lag × (Fin n → F) => 𝒟.Ω Ly.1 r' N Ly.2 * cA Ly.1 T Ly.2 p)
    (sB : ∀ T r' N p, IsPrimeToPlaces S0 T → PrimeTo S0 N →
      Summable fun Ly : {L // (fr.c L).det ≠ 0} × (Fin n → F) =>
        𝒟.γ0 * CellEstimates.gauss ψ' ((fr.c Ly.1)⁻¹ * fr.c' Ly.1) r' N Ly.2 *
          (𝒟.ph Ly.1 Ly.2 * (CellEstimates.finiteAbsOutside S0 (fr.c Ly.1).det ^ (-(1 / 2) : ℝ) : ℝ) *
            cB Ly.1 T (-(fr.c Ly.1 *ᵥ Ly.2)) p)) :
    CellEstimates.BasicIdentity fr ψ' b0 𝒟.Ω cA cB := by
  refine ⟨⟨𝒟.γ0, 𝒟.ph, 𝒟.phaseNormEqOne, fun T r' N p hT hN => ?_⟩, ?_⟩
  · rw [tsum_cells _ (sA T r' N p hT hN) fun L => by simp only [zA L T p hT, mul_zero],
      tsum_cells _ (sB T r' N p hT hN) fun L => by
        simp only [mulVec_zero, neg_zero, zB L T p hT, mul_zero]]
    have h := 𝒟.AB T p.1.1 p.1.2 r' N hT p.2.2 hN
    have e1 : fr.c = fun L => (𝓕.g L).toBlocks₂₁ := funext hc.1
    have e2 : fr.c' = fun L => (𝓕.g L).toBlocks₂₂ := funext hc.2.1
    rw [e1, e2]
    simp only [eA _ T _ p hT, eB _ T _ p hT]
    rw [h]
    simp only [gaussFourierIntegral_eq 𝒟.ψ hψ hg _ _ hN, betaOf, finiteAbsAway_eq_finiteAbsOutside, vecMul_transpose, neg_div]
  · refine ⟨fun T => 𝒟.ωf T * ((absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) : ℂ)⁻¹,
      fun T hT => ?_⟩
    have hT' : IsPrimeToPlaces S0 T := hT
    have h1 : (1 : ℝ) ≤ absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) := by
      rw [absR_nat hT']
      exact Real.one_le_rpow (one_le_pow₀ (by exact_mod_cast hT.one_le)) (by positivity)
    obtain ⟨h2, h3, -⟩ := 𝒟.ωf_bd T hT'
    refine ⟨?_, fun r p => ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1),
        ← absR_nat hT']
      exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans h3
    · by_cases hr : r = 0
      · subst hr
        have : (fun i => (0 : Fin n → F) i / T) = 0 := by funext i; simp
        rw [this, zA _ _ _ hT', zA _ _ _ CellEstimates.isPrimeToExceptionalSet_one, mul_zero]
      · rw [eA _ _ _ _ hT', eA _ _ _ _ CellEstimates.isPrimeToExceptionalSet_one, hc.2.2, 𝒟.primeToPlacesIdentity T r _ _ hT' hr p.2.2]
        have : ((absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (by linarith)
        beta_reduce
        generalize ((absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) : ℂ) = x at this
        field_simp

theorem bridge (h41 : CellEstimates.StLemma41) (h42 : CellEstimates.StLemma42) (hc : CellEstimates.StCount) (h : CellEstimates.CellEstimateTheorem) :
    PoincareSeriesProperties := by
  intro n d n0 b0 b1 hn hb0 hb1
  obtain ⟨ς₁, h⟩ := h n d n0 b0 b1 hn hb0 hb1
  obtain ⟨b, hb, h42⟩ := h42 n d b1 hn hb1
  obtain ⟨ς₂, hs⟩ := CellEstimates.stSums h41 hc (CellEstimates.maj hc) n d b hn hb
  refine ⟨max 0 (max ς₁ ς₂), fun ς hς => ?_⟩
  have hς0 : 0 ≤ ς := le_trans (le_max_left _ _) hς
  obtain ⟨κ₁, M, h⟩ := h ς (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hς)
  replace hs := hs ς (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hς)
  obtain ⟨κ', k1, k2, k3⟩ : ∃ κ', κ₁ ≤ κ' ∧ ς + b ≤ κ' ∧ ς + CellEstimates.db n d b1 ≤ κ' :=
    ⟨max κ₁ (max (ς + b) (ς + CellEstimates.db n d b1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨κ' + 1, M, fun κ hκ F _ _ _ S0 hd hS 𝓕 h𝓕 𝒟 => glue _ M fun B => ?_⟩
  have hκ' : κ' < κ := by linarith
  obtain ⟨fr, hfr⟩ := stFrames F S0 n 𝓕 hn h𝓕
  obtain ⟨ψ', hψ⟩ := exists_psi 𝒟.ψ
  have hg := psi_good 𝒟.ψ hψ 𝒟.ψ_cond
  have bA := ser_bounds stReal stFinS stW1 hn hfr 𝒟.hRep (γ := 1) hb1 hκ' 𝒟.w1A 𝒟.contA 𝒟.realTorusDecay
    𝒟.w2fin continuous_const ⟨1, 0, fun τ => by simp⟩ B
  have bB := ser_bounds stReal stFinS stW1 hn hfr 𝒟.hRep hb1 hκ' 𝒟.w1B 𝒟.contB 𝒟.realTorusDecay
    𝒟.w2fin 𝒟.γ_cont 𝒟.γ_growth B
  have lA := h42 ς κ' 1 hς0 k2 (Or.inl rfl) F S0 hd _ _ fr _ _ bA
  have lB := h42 ς κ' (-1) hς0 k2 (Or.inr rfl) F S0 hd _ _ fr _ _ bB
  have eA := fun L T y p hT => ser_coef (CellEstimates.stFubini h41) hn 𝒟.hRep hb1 hς0 (sg := 1) (Or.inl rfl)
    (hd ▸ k3) bA L (T := T) hT y p
  have eB := fun L T y p hT => ser_coef (CellEstimates.stFubini h41) hn 𝒟.hRep hb1 hς0 (sg := -1)
    (Or.inr rfl) (hd ▸ k3) bB L (T := T) hT y p
  simp only [Int.cast_one, Int.cast_neg] at eA eB
  obtain ⟨CA, zA⟩ := lA.2.1
  obtain ⟨CB, zB⟩ := lB.2.1
  have zA' := fun L T p hT => not_not.1 fun h0 => (zA L T 0 p hT h0).1 rfl
  have zB' := fun L T p hT => not_not.1 fun h0 => (zB L T 0 p hT h0).1 rfl
  have l43 := lemma43_of 𝒟 hfr
  obtain ⟨sA, sB⟩ := hs F S0 hd _ _ fr (par F S0 n B)
  have key := h κ' k1 F S0 hd hS _ _ fr _ ψ' 𝒟.Ω _ _ hg l43 bA bB
    (identity_of 𝒟 hfr hψ hg eA eB zA' zB' (sA _ _ l43 lA) (sB ψ' _ _ _ hg 𝒟.phaseNormEqOne lB))
  convert key using 1
  funext r p
  rw [Data.c]
  split_ifs with hr
  · rw [hr, zA' _ _ _ CellEstimates.isPrimeToExceptionalSet_one]
  · rw [eA _ _ _ _ CellEstimates.isPrimeToExceptionalSet_one, hfr.2.2]
end AdelicSymplecticBasics
end
end
section
namespace AdelicSymplecticBasics
theorem poincareSeriesProperties_holds : PoincareSeriesProperties :=
  bridge CellEstimates.lemma41 (CellEstimates.lemma42 CellEstimates.lemma41 CellEstimates.szCont) (CellEstimates.stCount CellEstimates.lemma41) CellEstimates.section4
end AdelicSymplecticBasics
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def Min (R : Rows F n) : Prop := (∀ i, IsInt (R i)) ∧ (∀ i, R i ≠ 0) ∧
  ∀ y, IsInt (y ᵥ* R) → ∀ k, y k ≠ 0 → ‖ev (R k)‖ ≤ 2 * ‖ev (y ᵥ* R)‖
theorem Min.one_le {R : Rows F n} (h : Min R) (i : Fin n) : 1 ≤ ‖ev (R i)‖ :=
  (h.1 i).one_le (h.2.1 i)

theorem exists_min (R : Rows F n) (hR : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ a : GL (Fin n) F, Min (a.val * R) := by
  classical
  let A : Set (Matrix (Fin n) (Fin n) F) := {a | a.det ≠ 0 ∧ ∀ i, IsInt ((a * R) i)}
  let P : Matrix (Fin n) (Fin n) F → ℝ := fun a => ∏ i, ‖ev ((a * R) i)‖
  have hne : ∀ a ∈ A, ∀ i, (a * R) i ≠ 0 := fun a ha i h => by
    have : a i = 0 := hR _ (by rw [← h]; rfl)
    exact ha.1 (det_eq_zero_of_row_eq_zero i fun j => congrFun this j)
  have h1 : ∀ a ∈ A, ∀ i, 1 ≤ ‖ev ((a * R) i)‖ := fun a ha i => (ha.2 i).one_le (hne a ha i)
  have hP : ∀ x ∈ P '' A, 1 ≤ x := by
    rintro _ ⟨a, ha, rfl⟩
    exact le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      fun i _ => h1 a ha i)
  have hA : (P '' A).Nonempty := by
    choose m hm b hb using fun p : Fin n × (Fin n ⊕ Fin n) => CellEstimates.exists_den (R p.1 p.2)
    have h0 : ((∏ p, m p : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => by have := hm p; omega)
    refine ⟨_, ((∏ p, m p : ℕ) : F) • 1, ⟨by simp only [det_smul, det_one, mul_one]; exact pow_ne_zero _ h0,
      fun i j => ?_⟩, rfl⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (i, j))
    refine ⟨c * b (i, j), ?_⟩
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    have : algebraMap (𝓞 F) F (b (i, j)) = _ := hb (i, j)
    simp only [map_mul, map_natCast, Nat.cast_mul]
    rw [this]; ring
  have hs : 1 ≤ sInf (P '' A) := le_csInf hA hP
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hA (b := 2 * sInf (P '' A)) (by linarith)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero a ha.1, ha.2, hne a ha, fun y hy k hk => ?_⟩
  change IsInt (y ᵥ* (a * R)) at hy
  change ‖ev ((a * R) k)‖ ≤ 2 * ‖ev (y ᵥ* (a * R))‖
  have e : a.updateRow k (y ᵥ* a) * R = (a * R).updateRow k (y ᵥ* (a * R)) := by
    rw [updateRow_mul, vecMul_vecMul]
  have hA' : a.updateRow k (y ᵥ* a) ∈ A := by
    refine ⟨?_, fun i => ?_⟩
    · rw [vecMul_eq_sum, det_updateRow_sum]
      exact smul_ne_zero hk ha.1
    · rw [e]
      by_cases h : i = k
      · subst h; rwa [updateRow_self]
      · rw [updateRow_ne h]; exact ha.2 i
  have hle : sInf (P '' A) ≤ P _ := csInf_le ⟨1, hP⟩ ⟨_, hA', rfl⟩
  have e1 : P a = ‖ev ((a * R) k)‖ * ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  have e2 : P (a.updateRow k (y ᵥ* a)) =
      ‖ev (y ᵥ* (a * R))‖ * ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ := by
    simp only [P, e]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), updateRow_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [updateRow_ne (Finset.ne_of_mem_erase hi)]
  have hpos : 0 < ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (h1 a ha i)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← e1, mul_assoc, ← e2]; linarith

def act (u : InfinitePlace F → Fin n → ℝ) (R : Rows F n) : InfinitePlace F → Fin n ⊕ Fin n → ℝ :=
  fun w => u w ᵥ* R.map (re w)
theorem act_ev (y : Fin n → F) (R : Rows F n) : act (ev y) R = ev (y ᵥ* R) := by
  ext w j; simp [act, ev, vecMul, dotProduct]
theorem act_sub (u u' : InfinitePlace F → Fin n → ℝ) (R : Rows F n) :
    act (u - u') R = act u R - act u' R := by
  ext w j; simp [act, sub_vecMul]
theorem act_smul (c : ℝ) (u : InfinitePlace F → Fin n → ℝ) (R : Rows F n) :
    act (c • u) R = c • act u R := by
  ext w j; simp [act, smul_vecMul]
theorem norm_act_le {u : InfinitePlace F → Fin n → ℝ} {R : Rows F n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w i, |u w i| * ‖ev (R i)‖ ≤ b) : ‖act u R‖ ≤ n * b := by
  refine pi_pi_norm_le_of_abs_le (by positivity) fun w j => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ b fun i _ => le_trans ?_ (h w i)).trans (by simp))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_apply_apply_le_pi_norm (ev (R i)) w j) (abs_nonneg _)

theorem eps_bd (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : (n : ℝ) * ((4 * (n + 1 : ℝ))⁻¹ * l) ≤ l / 4 := by
  rw [← mul_assoc, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

theorem index_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ R : Rows F n, Min R → HasBoundedIndex e R := by
  classical
  obtain ⟨Q, hQ⟩ := dirichlet F (Fin n) (ε := (4 * (n + 1 : ℝ))⁻¹) (by positivity)
  refine ⟨Q.factorial, Q.factorial_pos, fun R hR => ⟨hR.1, fun y hy => ?_⟩⟩
  obtain ⟨q, hq1, hqQ, z, hz, h⟩ := hQ (ev y)
  have e : (q : ℝ) • ev y - ev z = ev ((q : F) • y - z) := by ext w j; simp [ev]
  rw [e] at h
  have hx : IsInt (((q : F) • y - z) ᵥ* R) := by
    rw [sub_vecMul, smul_vecMul]; exact (hy.nsmul1 q).sub1 (hz.vecMul1 hR.1)
  have h0 : (q : F) • y - z = 0 := by
    generalize (q : F) • y - z = x at h hx
    by_contra h0
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => x i ≠ 0)
      (fun i => ‖ev (R i)‖) (by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
        exact ⟨j, by simpa using hj⟩)
    have h1 := hR.2.2 x hx k (by simpa using hk)
    have h2 := norm_act_le (u := ev x) (R := R) (b := (4 * (n + 1 : ℝ))⁻¹ * ‖ev (R k)‖)
      (by positivity) fun w i => by
        by_cases hi : x i = 0
        · simp only [ev, hi, map_zero, abs_zero, zero_mul]; positivity
        · exact mul_le_mul ((abs_apply_apply_le_pi_norm _ w i).trans h) (hmax i (by simpa using hi))
            (norm_nonneg _) (by positivity)
    rw [act_ev] at h2
    linarith [eps_bd n (norm_nonneg (ev (R k))), hR.one_le k]
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hq1 hqQ
  rw [hc, mul_comm, Nat.cast_mul, mul_smul, sub_eq_zero.1 h0]
  exact hz.nsmul1 c

theorem top_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : Rows F n, Min R → ∀ k (u : InfinitePlace F → Fin n → ℝ),
      (∀ w i, u w i ≠ 0 → ‖ev (R i)‖ ≤ ‖ev (R k)‖) →
      ∀ w, |u w k| * ‖ev (R k)‖ ≤ K * ‖act u R‖ := by
  classical
  obtain ⟨Q, hQ⟩ := dirichlet F (Fin n) (ε := (4 * (n + 1 : ℝ))⁻¹) (by positivity)
  refine ⟨4 * Q, by positivity, fun R hR k u hu w => ?_⟩
  by_cases h0 : u w k = 0
  · rw [h0, abs_zero, zero_mul]; positivity
  have hp : 0 < |u w k| := abs_pos.2 h0
  obtain ⟨q, hq1, hqQ, z, hz, h⟩ := hQ (|u w k|⁻¹ • u)
  let z' : Fin n → F := fun i => if ‖ev (R i)‖ ≤ ‖ev (R k)‖ then z i else 0
  have hz' : IsInt z' := fun i => by
    simp only [z']; split_ifs
    exacts [hz i, ⟨0, by simp⟩]
  have hk : z' k ≠ 0 := fun hk => by
    have hk' : z k = 0 := by simpa [z'] using hk
    have := (abs_apply_apply_le_pi_norm _ w k).trans h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ev, hk', map_zero, sub_zero, abs_mul,
      abs_inv, abs_abs, inv_mul_cancel₀ hp.ne', mul_one, Nat.abs_cast] at this
    have h3 : (4 * (n + 1 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h4 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have h1 := hR.2.2 z' (hz'.vecMul1 hR.1) k hk
  have h2 := norm_act_le (u := (q : ℝ) • |u w k|⁻¹ • u - ev z') (R := R)
    (b := (4 * (n + 1 : ℝ))⁻¹ * ‖ev (R k)‖) (by positivity) fun w' i => by
      by_cases hi : ‖ev (R i)‖ ≤ ‖ev (R k)‖
      · refine mul_le_mul (le_trans (le_of_eq ?_) ((abs_apply_apply_le_pi_norm _ w' i).trans h)) hi
          (norm_nonneg _) (by positivity)
        simp [ev, z', if_pos hi]
      · have : u w' i = 0 := by by_contra h; exact hi (hu _ _ h)
        have e : ((q : ℝ) • |u w k|⁻¹ • u - ev z') w' i = 0 := by
          simp [ev, z', if_neg hi, this]
        rw [e, abs_zero, zero_mul]; positivity
  rw [act_sub, act_smul, act_smul, act_ev] at h2
  have h3 := norm_sub_norm_le (ev (z' ᵥ* R)) ((q : ℝ) • |u w k|⁻¹ • act u R)
  rw [norm_sub_rev, norm_smul, norm_smul, Real.norm_natCast, Real.norm_eq_abs, abs_inv, abs_abs] at h3
  have h4 : (q : ℝ) * (|u w k|⁻¹ * ‖act u R‖) ≤ Q * (|u w k|⁻¹ * ‖act u R‖) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (by positivity)
  have h5 : ‖ev (R k)‖ ≤ 4 * Q * (|u w k|⁻¹ * ‖act u R‖) := by
    linarith [eps_bd n (norm_nonneg (ev (R k)))]
  refine (mul_le_mul_of_nonneg_left h5 hp.le).trans (le_of_eq ?_)
  field_simp
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem all_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Rows F n, Min R → ∀ (u : InfinitePlace F → Fin n → ℝ) w i,
      |u w i| * ‖ev (R i)‖ ≤ C * ‖act u R‖ := by
  classical
  obtain ⟨K, hK, h⟩ := top_bd F n
  refine ⟨K * (1 + n * K) ^ n, by positivity, fun R hR => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + n * K := le_add_of_nonneg_right (by positivity)
  have key : ∀ T : Finset (Fin n), ∀ u : InfinitePlace F → Fin n → ℝ,
      (∀ w i, u w i ≠ 0 → i ∈ T) →
      ∀ w i, |u w i| * ‖ev (R i)‖ ≤ K * (1 + n * K) ^ T.card * ‖act u R‖ := by
    intro T
    induction T using Finset.induction_on_max_value (fun i => ‖ev (R i)‖) with
    | empty =>
      intro u hu w i
      have : u w i = 0 := by by_contra h; simpa using hu w i h
      rw [this, abs_zero, zero_mul]; positivity
    | insert k T hk hmax ih =>
      intro u hu w i
      have hb : ∀ w, |u w k| * ‖ev (R k)‖ ≤ K * ‖act u R‖ := h R hR k u fun w i hi => by
        rcases Finset.mem_insert.1 (hu w i hi) with rfl | h
        exacts [le_rfl, hmax i h]
      rw [Finset.card_insert_of_notMem hk]
      by_cases hi : i = k
      · subst hi
        refine (hb w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact le_mul_of_one_le_right hK (one_le_pow₀ h1)
      let uk : InfinitePlace F → Fin n → ℝ := fun w j => if j = k then u w j else 0
      have h2 : ‖act uk R‖ ≤ n * (K * ‖act u R‖) := norm_act_le (by positivity) fun w j => by
        by_cases hj : j = k
        · subst hj; simpa [uk] using hb w
        · simp only [uk, if_neg hj, abs_zero, zero_mul]; positivity
      have h3 := ih (u - uk) (fun w j hj => by
        by_cases hj' : j = k
        · simp [uk, hj'] at hj
        · exact (Finset.mem_insert.1 (hu w j (by simpa [uk, hj'] using hj))).resolve_left hj') w i
      have e : (u - uk) w i = u w i := by simp [uk, hi]
      rw [e, act_sub] at h3
      refine h3.trans ?_
      rw [pow_succ, ← mul_assoc, mul_assoc _ (1 + n * K)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
      linarith
  intro u w i
  simpa using key Finset.univ u (fun _ _ _ => Finset.mem_univ _) w i

theorem loc_bd {C : ℝ} {R : Rows F n} (h : ∀ (u : InfinitePlace F → Fin n → ℝ) w i,
      |u w i| * ‖ev (R i)‖ ≤ C * ‖act u R‖) (w : InfinitePlace F) (u : Fin n → ℝ) (i : Fin n) :
    |u i| * ‖ev (R i)‖ ≤ C * ‖u ᵥ* R.map (re w)‖ := by
  classical
  have := h (Pi.single w u) w i
  have e : act (Pi.single w u) R = Pi.single w (u ᵥ* R.map (re w)) := by
    funext w'
    by_cases hw : w' = w
    · subst hw; simp [act]
    · simp [act, Pi.single_eq_of_ne hw]
  rwa [e, Pi.norm_single, Pi.single_eq_same] at this

theorem prod_le_minor {κ : Type} [Fintype κ] (A : Matrix (Fin n) κ ℝ) (l : Fin n → ℝ)
    (hl : ∀ i, 1 ≤ l i) {C : ℝ} (hC : 0 ≤ C) (h : ∀ (u : Fin n → ℝ) i, |u i| * l i ≤ C * ‖u ᵥ* A‖) :
    ∏ i, l i ≤ n.factorial * C ^ n * ⨆ σ : Fin n → κ, |(A.submatrix id σ).det| := by
  classical
  obtain ⟨σ0, h0⟩ := exists_minor_ne A fun y hy => funext fun i => by
    have := h y i
    rw [hy, norm_zero, mul_zero] at this
    have h2 := abs_nonneg (y i)
    exact abs_eq_zero.1 (le_antisymm (by nlinarith [hl i]) h2)
  have : Nonempty (Fin n → κ) := ⟨σ0⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : Fin n → κ => |(A.submatrix id σ).det|
  have hp : 0 < |(A.submatrix id σ).det| := (abs_pos.2 h0).trans_le (hσ σ0)
  have hne := abs_pos.1 hp
  have hB : ∀ i j, |((A.submatrix id σ)⁻¹ * A) i j| ≤ 1 := fun i j => by
    have := hσ (Function.update σ i j)
    rw [← cramer_minor A σ hne, abs_mul] at this
    exact (mul_le_iff_le_one_right hp).1 this
  have hD : ∀ i j, |((A.submatrix id σ)⁻¹ * diagonal l) i j| ≤ C := fun i j => by
    rw [mul_diagonal, abs_mul, abs_of_nonneg (by linarith [hl j] : 0 ≤ l j)]
    refine (h _ j).trans (mul_le_of_le_one_right hC ?_)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t => hB i t
  have h2 := Matrix.det_le (abv := AbsoluteValue.abs) (A := (A.submatrix id σ)⁻¹ * diagonal l)
    (x := C) hD
  simp only [det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply,
    abs_mul, abs_inv, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [inv_mul_le_iff₀ hp] at h2
  refine (le_abs_self _).trans (h2.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun σ : Fin n → κ => |(A.submatrix id σ).det|) (Finite.bddAbove_range _) σ)
    (by positivity)

theorem one_le_prod_of {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    fun i _ => h i)
theorem le_prod_of {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) (i : ι) :
    f i ≤ ∏ j, f j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by linarith [h i]) (one_le_prod_of _ h)

theorem red_of_min (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Rows F n, Min R → Red C R := by
  obtain ⟨C, hC, h⟩ := all_bd F n
  let D : ℝ := n.factorial * C ^ n
  refine ⟨max (D ^ Fintype.card (InfinitePlace F)) C, le_max_of_le_right hC, fun R hR => ?_⟩
  have hl := loc_bd (h R hR)
  let p : InfinitePlace F → ℝ := fun w => D * ⨆ σ : Fin n → Fin n ⊕ Fin n, w (R.submatrix id σ).det
  have h1 : ∀ w, ∏ i, ‖ev (R i)‖ ≤ p w := fun w => by
    refine (prod_le_minor _ _ hR.one_le hC (hl w)).trans (le_of_eq ?_)
    refine congrArg _ (iSup_congr fun σ => ?_)
    rw [← abs_re, RingHom.map_det]; rfl
  have h2 : ∀ w, 1 ≤ p w := fun w => (one_le_prod_of _ hR.one_le).trans (h1 w)
  have h3 : ∏ w, p w ≤ max (D ^ Fintype.card (InfinitePlace F)) C * RowsHeight R := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rowHeight_HR_nonneg R)
  refine ⟨(one_le_prod_of _ h2).trans h3, fun w => ⟨fun i j => ?_, fun u => ?_⟩⟩
  · rw [← abs_re]
    exact (abs_apply_apply_le_pi_norm (ev (R i)) w j).trans ((le_prod_of hR.one_le i).trans
      ((h1 w).trans ((le_prod_of h2 w).trans h3)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ?_ (hl w u i)
    exact le_mul_of_one_le_right (abs_nonneg _) (hR.one_le i)

theorem core : StCore F n := by
  obtain ⟨e, he, h1⟩ := index_bd F n
  obtain ⟨C, hC, h2⟩ := red_of_min F n
  refine ⟨e, C, he, hC, fun R hR => ?_⟩
  obtain ⟨a, ha⟩ := exists_min R hR
  exact ⟨a, h1 _ ha, h2 _ ha⟩
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem J_mInt (v : Pl F) : IsIntegralMatrixAt v (J (Fin n) F) := by
  rintro (i | i) (j | j) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, CellEstimates.finitePlaceAbs₂_neg,
    CellEstimates.finitePlaceAbs₂_zero, zero_le_one] <;> exact IsIntegralMatrixAt.one i j

theorem rows_inj {g : Mat n F} (hg : g ∈ Sp n F) (y : Fin n → F) (h : y ᵥ* g.toRows₂ = 0) :
    y = 0 := by
  have hu := SymplecticGroup.symplectic_det hg
  have : y ᵥ* (g * g⁻¹).toRows₂ = 0 := by rw [toRows₂_mul', ← vecMul_vecMul, h, zero_vecMul]
  rw [mul_nonsing_inv _ hu] at this
  ext j
  simpa [vecMul, dotProduct, toRows₂, one_apply] using congrFun this (Sum.inr j)

theorem rows_isotropic {g : Mat n F} (hg : g ∈ Sp n F) :
    g.toRows₂ * J (Fin n) F * g.toRows₂ᵀ = 0 := by
  have := SymplecticGroup.mem_iff.1 hg
  ext i j
  exact congrFun (congrFun this (Sum.inr i)) (Sum.inr j)

theorem exists_completion {v : Pl F} {R : Rows F n} (hR : R * J (Fin n) F * Rᵀ = 0)
    (hinj : ∀ y, y ᵥ* R = 0 → y = 0) (hP : Prim v R) :
    ∃ k ∈ Sp n F, IsIntegralMatrixAt v k ∧ k.toRows₂ = R := by
  obtain ⟨σ, hσ, hI⟩ := exists_max_minor v R hinj
  have h1 : IsIntegralMatrixAt v (R.submatrix id σ)⁻¹ := fun i => (hP ((R.submatrix id σ)⁻¹ i)).1 (hI i)
  obtain ⟨S, hS, hRS⟩ : ∃ S : Matrix (Fin n ⊕ Fin n) (Fin n) F, IsIntegralMatrixAt v S ∧ R * S = 1 := by
    refine ⟨(1 : Mat n F).submatrix id σ * (R.submatrix id σ)⁻¹,
      IsIntegralMatrixAt.mul (fun i j => IsIntegralMatrixAt.one i (σ j)) h1, ?_⟩
    have : R * (1 : Mat n F).submatrix id σ = R.submatrix id σ := by
      ext i j; simp [mul_apply, one_apply]
    rw [← Matrix.mul_assoc, this, mul_nonsing_inv _ (Ne.isUnit hσ)]
  have hJ : ∀ {m : Type} (X : Matrix (Fin n ⊕ Fin n) m F), J (Fin n) F * (J (Fin n) F * X) = -X := by
    intro m X; rw [← Matrix.mul_assoc, J_squared]; simp
  have hSR : Sᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRS, transpose_one]
  set B := Sᵀ * (J (Fin n) F * S) with hB
  have hBI : IsIntegralMatrixAt v B := hS.transpose.mul ((J_mInt v).mul hS)
  have hBT : Bᵀ = -B := by
    simp [hB, transpose_mul, J_transpose, Matrix.mul_assoc]
  let β : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i < j then -B i j else 0
  have hβI : IsIntegralMatrixAt v β := fun i j => by
    simp only [β, of_apply]; split_ifs
    · rw [CellEstimates.finitePlaceAbs₂_neg]; exact hBI i j
    · rw [CellEstimates.finitePlaceAbs₂_zero]; exact zero_le_one
  have hβ : B + β - βᵀ = 0 := by
    ext i j
    have e : B j i = -B i j := congrFun (congrFun hBT i) j
    simp only [β, Matrix.sub_apply, Matrix.add_apply, transpose_apply, of_apply, Matrix.zero_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp only [lt_irrefl, if_false]; linear_combination e / 2
    · simp [h, h.not_gt, e]
  have hR' : R * (J (Fin n) F * Rᵀ) = 0 := by rw [← Matrix.mul_assoc, hR]
  have hA : IsIntegralMatrixAt v (Sᵀ * J (Fin n) F + β * R) := (hS.transpose.mul (J_mInt v)).add (hβI.mul hP.mInt)
  have e12 : (Sᵀ * J (Fin n) F + β * R) * J (Fin n) F * Rᵀ = -1 := by
    simp [Matrix.add_mul, Matrix.mul_assoc, hJ, hR', hSR]
  have e21 : R * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = 1 := by
    have := congrArg transpose e12
    simp only [transpose_mul, transpose_transpose, J_transpose, transpose_neg, transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_inj] at this
    rw [Matrix.mul_assoc, this]
  have e11 : (Sᵀ * J (Fin n) F + β * R) * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = 0 := by
    rw [← hβ]
    have a1 : Sᵀ * J (Fin n) F * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = B - βᵀ := by
      simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_assoc,
        hJ, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, neg_neg]
      rw [← Matrix.mul_assoc Sᵀ Rᵀ, hSR, Matrix.one_mul, sub_eq_add_neg]
    have a2 : β * R * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = β := by
      rw [Matrix.mul_assoc β, Matrix.mul_assoc β, e21, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.add_mul, a1, a2]; abel
  refine ⟨fromRows (Sᵀ * J (Fin n) F + β * R) R, ?_, ?_, toRows₂_fromRows _ _⟩
  · rw [SymplecticGroup.mem_iff, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols,
      e11, e12, e21, hR]
    rfl
  · rintro (i | i) j
    · exact hA i j
    · exact hP.mInt i j

theorem inLocalMaxCompactSp_of {v : Pl F} {k : Mat n F} (hk : k ∈ Sp n F) (hI : IsIntegralMatrixAt v k) :
    InLocalMaxCompactSp (k.map (toV v)) := by
  refine ⟨SymplecticGroup.map_mem hk (toV v), fun i j => ?_⟩
  rw [map_apply, norm_toCompletion_eq_finitePlaceAbs]; exact hI i j

theorem frame : StFrame F n := by
  intro g hg c v hP
  have hc : c.valᵀ.det ≠ 0 := by
    rw [det_transpose]; exact ((isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero
  have h1 : c.valᵀ * g.toRows₂ * J (Fin n) F * (c.valᵀ * g.toRows₂)ᵀ = 0 := by
    have : c.valᵀ * g.toRows₂ * J (Fin n) F * (c.valᵀ * g.toRows₂)ᵀ =
        c.valᵀ * (g.toRows₂ * J (Fin n) F * g.toRows₂ᵀ) * c.valᵀᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, rows_isotropic hg, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : ∀ y, y ᵥ* (c.valᵀ * g.toRows₂) = 0 → y = 0 := fun y hy => by
    rw [← vecMul_vecMul] at hy
    by_contra h
    exact hc (exists_vecMul_eq_zero_iff.1 ⟨y, h, rows_inj hg _ hy⟩)
  obtain ⟨k, hk, hI, e⟩ := exists_completion h1 h2 hP
  have h3 : g.toRows₂ = (siegelLeviBlockMatrix c * k).toRows₂ := by
    rw [lowerRows_siegelLeviMatrix_mul, e, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one,
      Matrix.one_mul]
  obtain ⟨b, hb, e'⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq hg (mul_mem (mM_mem_symplectic c) hk) h3
  exact ⟨b, k, hb, inLocalMaxCompactSp_of hk hI, by rw [Matrix.mul_assoc]; exact e'⟩
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def Rel (γ γ' : Mat n F) : Prop := ∃ a : GL (Fin n) F, γ.toRows₂ = a.val * γ'.toRows₂
theorem Rel.refl (γ : Mat n F) : Rel γ γ := ⟨1, by simp⟩
theorem Rel.symm {γ γ' : Mat n F} (h : Rel γ γ') : Rel γ' γ := by
  obtain ⟨a, h⟩ := h
  exact ⟨a⁻¹, by rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
theorem Rel.trans {γ γ' γ'' : Mat n F} (h : Rel γ γ') (h' : Rel γ' γ'') : Rel γ γ'' := by
  obtain ⟨a, h⟩ := h
  obtain ⟨a', h'⟩ := h'
  exact ⟨a * a', by rw [h, h', Units.val_mul, Matrix.mul_assoc]⟩
def lagrangianSetoid (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) : Setoid (Sp n F) :=
  ⟨fun γ γ' => Rel γ.val γ'.val, fun γ => Rel.refl γ.val, Rel.symm, Rel.trans⟩

theorem rows_inj1 {γ : Mat n F} (h : γ ∈ Sp n F) (y : Fin n → F) (hy : y ᵥ* γ.toRows₂ = 0) :
    y = 0 := by
  have hu := SymplecticGroup.symplectic_det h
  have e : y ᵥ* (γ * γ⁻¹).toRows₂ = 0 := by rw [toRows₂_mul', ← vecMul_vecMul, hy, zero_vecMul]
  rw [mul_nonsing_inv _ hu] at e
  ext i
  simpa [vecMul, dotProduct, toRows₂, one_apply] using congrFun e (Sum.inr i)
theorem exists_sp_rows {γ : Mat n F} (h : γ ∈ Sp n F) (a : GL (Fin n) F) :
    ∃ g ∈ Sp n F, g.toRows₂ = a.val * γ.toRows₂ := by
  let b : GL (Fin n) F := ⟨(a⁻¹).valᵀ, a.valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  exact ⟨siegelLeviBlockMatrix b * γ, mul_mem (mM_mem_symplectic b) h, by rw [lowerRows_siegelLeviMatrix_mul]; rfl⟩

def IsFrame (c : Pl F → GL (Fin n) F) (g : Mat n F) : Prop :=
  ∀ v, ∃ (b : Matrix (Fin n) (Fin n) F) (k : Mat n F), b.IsSymm ∧ InLocalMaxCompactSp (k.map (toV v)) ∧
    g = siegelUnipotentMatrix b * siegelLeviBlockMatrix (c v) * k
theorem isFrame_one : IsFrame (fun _ => 1) (1 : Mat n F) := fun v => by
  refine ⟨0, 1, isSymm_zero, ?_, by simp [siegelUnipotentMatrix, siegelLeviMatrix_one]⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨one_mem _, fun i j => ?_⟩
  rw [one_apply]; split_ifs <;> simp

theorem good_reps {S0 : Finset (Pl F)} (hcore : StCore F n) (hcl : StClasses F S0 n)
    (hfr : StFrame F n) : ∃ (ι : Type) (_ : Finite ι) (cls : ι → Pl F → GL (Fin n) F) (C : ℝ),
      (∀ i, {v | cls i v ≠ 1}.Finite) ∧ (∀ i, ∀ v ∈ S0, cls i v = 1) ∧
      ∀ γ ∈ Sp n F, ∃ g ∈ Sp n F, Rel g γ ∧ Red C g.toRows₂ ∧ ∃ i, IsFrame (cls i) g := by
  obtain ⟨e, C, he, -, hcore⟩ := hcore
  obtain ⟨ι, hι, δ, cls, h1, h2, h3⟩ := hcl e he
  choose C' hC' using fun i => red_mul (δ i) C
  obtain ⟨B, hB⟩ := Finite.exists_le C'
  refine ⟨ι, hι, cls, B, h1, h2, fun γ hγ => ?_⟩
  obtain ⟨a, ha, hr⟩ := hcore γ.toRows₂ (rows_inj1 hγ)
  obtain ⟨i, hi⟩ := h3 _ ha
  obtain ⟨g, hg, e⟩ := exists_sp_rows hγ (δ i * a)
  have e' : g.toRows₂ = (δ i).val * (a.val * γ.toRows₂) := by
    rw [e, Units.val_mul, Matrix.mul_assoc]
  refine ⟨g, hg, ⟨_, e⟩, ?_, i, fun v => hfr g hg _ v ?_⟩
  · rw [e']; exact (hC' i _ hr).mono (hB i)
  · rw [e']; exact hi v

theorem frames_of {S0 : Finset (Pl F)} (hcore : StCore F n) (hcl : StClasses F S0 n)
    (hfr : StFrame F n) : ∃ 𝓕 : Frames F S0 n, LeviPartRealBound 𝓕 := by
  obtain ⟨ι, hι, cls, C, h1, h2, h3⟩ := good_reps hcore hcl hfr
  let cls' : Option ι → Pl F → GL (Fin n) F := fun o => o.elim (fun _ => 1) cls
  let X : Quotient (lagrangianSetoid F n) := Quotient.mk _ 1
  have key : ∀ L : Quotient (lagrangianSetoid F n), ∃ g : Sp n F, Quotient.mk _ g = L ∧
      Red (max C 1) g.val.toRows₂ ∧ (∃ o, IsFrame (cls' o) g.val) ∧ (L = X → g = 1) := by
    intro L
    by_cases hL : L = X
    · exact ⟨1, hL.symm, red_one.mono (le_max_right _ _), ⟨none, isFrame_one⟩, fun _ => rfl⟩
    · obtain ⟨γ, rfl⟩ := Quotient.exists_rep L
      obtain ⟨g, hg, hr, hred, i, hi⟩ := h3 γ.val γ.2
      exact ⟨⟨g, hg⟩, Quotient.sound hr, hred.mono (le_max_left _ _), ⟨some i, hi⟩,
        fun h => absurd h hL⟩
  choose g hg hred hfrm hX using key
  choose cl hcl' using hfrm
  refine ⟨{ ι := Option ι, cls := cls', cls_fin := ?_, cls_S0 := ?_, Lag := _,
            g := fun L => (g L).val, mem := fun L => (g L).2, cl := cl, frame := hcl',
            bij := ?_, X := X, gX := ?_ }, leviPartRealBound_of_red _ hred⟩
  · rintro (_ | i)
    · simp [cls']
    · exact h1 i
  · rintro (_ | i) v hv
    · rfl
    · exact h2 i v hv
  · intro γ hγ
    refine ⟨Quotient.mk _ ⟨γ, hγ⟩, ?_, fun L hL => ?_⟩
    · exact Quotient.exact (hg (Quotient.mk _ ⟨γ, hγ⟩)).symm
    · rw [← hg L]
      exact (Quotient.sound (s := lagrangianSetoid F n) (a := ⟨γ, hγ⟩) (b := g L) hL).symm
  · simp only [hX X rfl]; rfl

theorem framesExist_of
    (hcore : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ), StCore F n)
    (hcl : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ),
      StClasses F S0 n)
    (hfr : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ), StFrame F n) :
    FramesExist :=
  fun F _ _ _ S0 n _ => frames_of (hcore F n) (hcl F S0 n) (hfr F n)
end Fr
end AdelicSymplecticBasics
end
end
section
namespace AdelicSymplecticBasics
theorem framesExist : FramesExist :=
  fun _ _ _ _ S0 _ _ => Fr.frames_of Fr.core (Fr.classes S0) Fr.frame
end AdelicSymplecticBasics
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ}

theorem transverse_of_cell {K : Type} [Field K] (f : F →+* K) {g : Mat n F} {a : GL (Fin n) K}
    {b β : Matrix (Fin n) (Fin n) K} (e : g.map f = siegelLeviBlockMatrix a * siegelUnipotentMatrix b * symplecticWeylMatrix n K * siegelUnipotentMatrix β) :
    g.toBlocks₂₁.det ≠ 0 := by
  intro h0
  have e1 : g.toBlocks₂₁.map f = -(a⁻¹).valᵀ := by
    change (g.map f).toBlocks₂₁ = _
    rw [e]; simp [siegelLeviBlockMatrix, siegelUnipotentMatrix, symplecticWeylMatrix, fromBlocks_multiply]
  have e2 := congrArg det e1
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, det_neg, det_transpose] at e2
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Matrix.isUnits_det_units a⁻¹).ne_zero e2.symm
theorem transverse_iff {g : Mat n F} (hg : g ∈ Sp n F) : g.toBlocks₂₁.det ≠ 0 ↔
    ∃ (a : GL (Fin n) F) (b β : Matrix (Fin n) (Fin n) F), b.IsSymm ∧ β.IsSymm ∧
      g = siegelLeviBlockMatrix a * siegelUnipotentMatrix b * symplecticWeylMatrix n F * siegelUnipotentMatrix β := by
  refine ⟨fun hc => ?_, fun ⟨a, b, β, _, _, e⟩ => transverse_of_cell (RingHom.id F) (by simpa using e)⟩
  have hβ := betaOf_symm hg hc
  have r : Rel (negTransposeLowerLeft g hc) (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf g)) g := toRows_weyl_mul_siegelUnipotent hc
  obtain ⟨b, hb, e⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq hg (mul_mem (mM_mem_symplectic (negTransposeLowerLeft g hc)⁻¹) (mul_mem wM_mem_Sp (nM_mem_symplectic_of_isSymm hβ)))
    (by rw [lowerRows_siegelLeviMatrix_mul]; exact r.symm)
  refine ⟨_, _, _, ?_, hβ, by rw [← nM_mul_mM_eq_mM_mul_nM, Matrix.mul_assoc, Matrix.mul_assoc]; exact e⟩
  simp [IsSymm, transpose_mul, hb.eq, Matrix.mul_assoc]
theorem Weil.gauss {ψ : Psi F S0} {C : Cover F n} {γ0 : ℂ} (ω : Weil ψ C γ0)
    {β : Matrix (Fin n) (Fin n) F} (hβ : β.IsSymm) (r' : Fin n → F) {N : 𝓞 F} (hN : PrimeTo S0 N)
    (y : Fin n → F) : ω.ev (ω.act (C.wt * C.nt β) (ω.ind r' N)) y = γ0 * gaussFourierIntegral ψ β r' N y := by
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast hN.1
  rw [ω.act_mul, ω.ev_w _ r' N y hN fun x hx => ?_, gaussFourierIntegral]
  · congr 3
    funext z
    rw [ω.ev_n _ _ _ hβ, ω.ev_ind _ _ _ hN, if_pos fun i => ?_, mul_one, ← ψ.f_add]
    · rfl
    · simp [hN0]
  · rw [ω.ev_n _ _ _ hβ, ω.ev_ind _ _ _ hN] at hx
    by_contra h
    exact hx (by rw [if_neg h, mul_zero])

def Data''.toData' (hn : 1 ≤ n) (𝒟 : Data'' 𝓕 b0 b1 ς κ) : Data' 𝓕 b0 b1 ς κ where
  toBase := 𝒟.toBase
  Ω := fun L r' N => 𝒟.ω.ev (𝒟.ω.act (𝒟.lift L) (𝒟.ω.ind r' N))
  ΩX := fun r' N y hN => by rw [𝒟.liftX, 𝒟.ω.act_one, 𝒟.ω.ev_ind _ _ _ hN]
  l43 := 𝒟.l43
  AB := fun T g u r' N hT hu hN => by
    have hp : ∀ β : {β : Matrix (Fin n) (Fin n) F // β.IsSymm},
        𝒟.C.pr (𝒟.C.wt * 𝒟.C.nt β) = symplecticWeylMatrix n F * siegelUnipotentMatrix β := fun β => by
      rw [Cover.coverProjection_map_mul, 𝒟.C.proj_weylLift, 𝒟.C.proj_unipotentLift _ β.2]
    have hA := poincare_cells hn 𝒟.hRep 𝒟.wN 𝒟.ω 𝒟.sA 𝒟.hRG 𝒟.lift (fun i j a h => by
        rw [𝒟.projLiftEqFrame, 𝒟.projLiftEqFrame] at h
        obtain ⟨L, -, hL⟩ := 𝓕.bij _ (𝓕.mem i)
        exact (hL i ⟨1, by simp⟩).trans (hL j (rel_iff.2 ⟨a, h⟩)).symm)
      (fun _ x _ => by
        obtain ⟨L, hL, -⟩ := 𝓕.bij _ (𝒟.C.proj_mem₂ x)
        exact ⟨L, by rw [𝒟.projLiftEqFrame]; exact rel_iff.1 hL⟩)
      (γ := 1) continuous_const ⟨1, 0, fun _ => by simp⟩ (𝒟.ω.ind r' N) hT g hu (𝒟.absA _ T g hT)
    have hB := poincare_cells hn 𝒟.hRep 𝒟.wN 𝒟.ω 𝒟.sB 𝒟.hRG
      (fun β : {β : Matrix (Fin n) (Fin n) F // β.IsSymm} => 𝒟.C.wt * 𝒟.C.nt β) (fun i j a h => by
        rw [hp, hp, Rel, symplecticWeyl_mul_siegelUnipotent, symplecticWeyl_mul_siegelUnipotent, rows_eq, rows_eq, mul_fromCols, fromCols_ext_iff] at h
        simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_neg, Matrix.mul_one,
          neg_inj] at h
        rw [← h.1, Matrix.one_mul] at h
        exact Subtype.ext h.2)
      (fun τ x hx => by
        obtain ⟨a, b, β, -, -, e⟩ := 𝒟.supp τ x hx
        have hc := transverse_of_cell _ e
        have r : Rel (negTransposeLowerLeft _ hc) (symplecticWeylMatrix n F * siegelUnipotentMatrix (betaOf (𝒟.C.pr x))) (𝒟.C.pr x) := toRows_weyl_mul_siegelUnipotent hc
        exact ⟨⟨_, betaOf_symm (𝒟.C.proj_mem₂ x) hc⟩, _, by rw [hp]; exact r.symm⟩)
      𝒟.γ_cont 𝒟.γ_growth (𝒟.ω.ind r' N) hT g hu (𝒟.absB _ T g hT)
    simp only [𝒟.projLiftEqFrame] at hA
    rw [← hA, 𝒟.AB _ T g u hT hu, hB]
    refine tsum_congr fun β => tsum_congr fun y => ?_
    rw [hp, 𝒟.ω.gauss β.2 r' hN]
theorem section4BlindSecond_of_first (h : PoincareCellProperties) : PoincareCellPropertiesVariant := by
  intro n d n0 b0 b1 hn h0 h1
  obtain ⟨ς0, h⟩ := h n d n0 b0 b1 hn h0 h1
  refine ⟨ς0, fun ς hς => ?_⟩
  obtain ⟨κ0, M, h⟩ := h ς hς
  exact ⟨κ0, M, fun κ hκ F _ _ _ S0 hd hS 𝓕 hL 𝒟 => h κ hκ F S0 hd hS 𝓕 hL (𝒟.toData' hn)⟩
theorem section4BlindSecond_of_section4Blind (h : PoincareSeriesProperties) : PoincareCellPropertiesVariant :=
  section4BlindSecond_of_first (cellReindexing_variant_of_base h)
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem superdiagSum_inv {ν : GL (Fin n) F} (h : UpperUni ν.val) (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    (ν⁻¹).val i j = -ν.val i j := by
  have hne : i ≠ j := by rintro rfl; omega
  have e : ((ν⁻¹).val * ν.val) i j = 0 := by simp [one_apply_ne hne]
  rw [mul_apply, Finset.sum_eq_add_of_mem i j (by simp) (by simp) hne fun k _ hk => ?_, h.inv.1, h.1]
    at e
  · linear_combination e
  rcases lt_or_gt_of_ne hk.1 with l | l
  · rw [h.inv.2 i k l, zero_mul]
  · rw [h.2 k j (by have := hk.2; rw [Ne, Fin.ext_iff] at this; rw [Fin.lt_def] at l
                    rw [Fin.lt_def]; omega), mul_zero]
theorem dual_whittaker_functional_equivariant (χ : F → ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (rep : GL (Fin n) F →* Module.End ℂ V) (Λ : V →ₗ[ℂ] ℂ)
    (whit : ∀ (ν : GL (Fin n) F) ξ, UpperUni ν.val → Λ (rep ν ξ) = χ (superdiagSum ν.val) * Λ ξ)
    (J d ν ν' : GL (Fin n) F) (hJ : ∀ i j, J.val i j = if j = i.rev then 1 else 0)
    (hd : d.val = diagonal fun i : Fin n => (-1) ^ ((i : ℕ) + 1)) (hν : UpperUni ν.val)
    (hν' : ν'.val = J.val * (ν⁻¹).valᵀ * J.val) (ξ : V) :
    Λ (rep d (rep ν' ξ)) = χ (superdiagSum ν.val) * Λ (rep d ξ) := by
  have hdd : d⁻¹ = d := by
    refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
    rw [Units.val_mul, hd, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
    congr 1; funext i; rw [← mul_pow]; simp
  have hent : ∀ i j, (d * ν' * d⁻¹).val i j =
      (-1) ^ ((i : ℕ) + 1) * (ν⁻¹).val j.rev i.rev * (-1) ^ ((j : ℕ) + 1) := by
    intro i j
    rw [hdd, Units.val_mul, Units.val_mul, hd, mul_diagonal, diagonal_mul, hν']
    simp only [mul_apply, hJ, transpose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single j.rev (fun k _ hk => if_neg fun e => hk (by rw [e, Fin.rev_rev]))
      (by simp), if_pos (Fin.rev_rev j).symm]
  have hU : UpperUni (d * ν' * d⁻¹).val := by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · rw [hent, hν.inv.1, mul_one, ← mul_pow]; simp
    · rw [hent, hν.inv.2 _ _ (Fin.rev_lt_rev.2 h)]; simp
  have hs : superdiagSum (d * ν' * d⁻¹).val = superdiagSum ν.val := by
    rw [superdiagSum, superdiagSum, Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := i.2
    have hj := j.2
    simp only [Fin.revPerm_apply]
    by_cases h : (j : ℕ) = i + 1
    · have h' : (i.rev : ℕ) = j.rev + 1 := by simp only [Fin.val_rev]; omega
      rw [if_pos h, if_pos h', hent, Fin.rev_rev, Fin.rev_rev, superdiagSum_inv hν i j h, h', pow_succ _ (_ + 1)]
      have : ((-1 : F) ^ ((j.rev : ℕ) + 1)) * (-1) ^ ((j.rev : ℕ) + 1) = 1 := by rw [← mul_pow]; simp
      linear_combination ν.val i j * this
    · rw [if_neg h, if_neg (by simp only [Fin.val_rev]; omega)]
  rw [← hs, ← whit _ _ hU, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

theorem coeff_eq_mellin_kernel_of_abs_convergent {Rep : (Fin n → F) → Set (GL (Fin n) F)} {wre : InfinitePlace F → Mat n ℝ → ℂ}
    {wS : (v : S0) → Mat n (Fv F v) → ℂ} {ς : ℝ} (P : ℝ → ℂ) (cP : Continuous P)
    (hP : ∃ C m : ℝ, ∀ τ, ‖P τ‖ ≤ C * (1 + |τ|) ^ m) (W : GL (Fin n) F → ℂ) (r : Fin n → F)
    (g : SAdicSymplecticGroup F S0 n) {u : ℝ} (hu : 0 < u)
    (hs : Summable fun a : Rep r =>
      ‖wR wre wS (siegelLeviBlockMatrix a.1) g‖ * finiteAbsAway S0 a.1.val.det ^ (ς + 1 + n / 2) * ‖W a‖) :
    representativeCoefficient Rep wre wS 1 (fun τ a => P τ * W a) 1 1 ς 1 r g u =
      leviWhittakerSum Rep wre wS (fun x => (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ,
        Complex.exp ((ς + τ * Complex.I) ^ 2) * (x : ℂ) ^ (ς + τ * Complex.I : ℂ) * P τ) W r 1 g u := by
  obtain ⟨c, m, hP⟩ := hP
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (Fin n → Fin n → F))
  have : Countable (GL (Fin n) F) := Units.val_injective.countable
  have h1 : absR S0 ((1 : ℕ) : F) = 1 := by simp [absR, finitePlaceNormalisedAbs]
  have h2 : scalarLeviMatrix n F 1 = 1 := by simp [scalarLeviMatrix]
  set K : GL (Fin n) F → ℂ := fun a =>
    wR wre wS (siegelLeviBlockMatrix a) g * (finiteAbsAway S0 a.val.det ^ (1 + n / 2 : ℝ) : ℝ) * W a with hK
  set G : GL (Fin n) F → ℝ → ℂ := fun a τ => K a * (Complex.exp ((ς + τ * Complex.I) ^ 2) *
    ((u * finiteAbsAway S0 a.val.det : ℝ) : ℂ) ^ (ς + τ * Complex.I : ℂ) * P τ) with hG
  have hi : ∀ a, Integrable (G a) := fun a =>
    (weight_int ς _ (mul_pos hu (finiteAbsAway_det_pos a)) cP hP).const_mul _
  have hn : ∀ a τ, ‖G a τ‖ = ‖wR wre wS (siegelLeviBlockMatrix a) g‖ * finiteAbsAway S0 a.val.det ^ (ς + 1 + n / 2) * ‖W a‖ *
      ‖Complex.exp ((ς + τ * Complex.I) ^ 2) * (u : ℂ) ^ (ς + τ * Complex.I : ℂ) * P τ‖ := by
    intro a τ
    have hp := finiteAbsAway_det_pos (S0 := S0) a
    simp only [hG, hK, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hu hp),
      Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.mul_rpow hu.le hp.le, add_assoc ς,
      Real.rpow_add hp ς]
    simp; ring
  have key := integral_tsum_of_summable_integral_norm (F := fun a : Rep r => G a) (fun a => hi a)
    (by simp only [hn, integral_const_mul]; exact hs.mul_right _)
  have e : ∀ τ : ℝ, Complex.exp ((((1 : ℤ) : ℂ) * ς + τ * Complex.I) ^ 2) *
      ((u * (absR S0 ((1 : ℕ) : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (((1 : ℤ) : ℂ) * ς + τ * Complex.I : ℂ) *
      (1 : ℝ → ℂ) τ * ∑' a : Rep r, term wre wS 1 (fun τ a => P τ * W a) 1 ς 1 g τ a =
      ∑' a : Rep r, G a τ := by
    intro τ
    rw [← tsum_mul_left]
    refine tsum_congr fun a => ?_
    have hp := finiteAbsAway_det_pos (S0 := S0) a.1
    have hp' : (finiteAbsAway S0 a.1.val.det : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [term_eq, h1, h2, hG, hK, Int.cast_one, one_mul, mul_one, one_pow, inv_one, Pi.one_apply,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu.le hp.le, Complex.ofReal_cpow hp.le]
    rw [add_assoc (ς + τ * Complex.I : ℂ), Complex.cpow_add _ _ hp']
    push_cast; ring
  rw [representativeCoefficient, funext e, ← key, ← tsum_mul_left, leviWhittakerSum]
  refine tsum_congr fun a => ?_
  simp only [hG, hK, integral_const_mul, siegelLeviMatrix_one, Matrix.mul_one]
  ring
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem norm_rho (ω : ℕ → ℂ) (T : ℕ) : ‖rho F n ω T‖ =
    ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * (1 + n / 2) : ℝ) * ‖ω T‖⁻¹ := by
  rw [rho, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem one_le_rho {ω : ℕ → ℂ} {T : ℕ} (hT : 1 ≤ T) {b₀ : ℝ} (hb : b₀ ≤ 1 + n / 2) (h0 : ω T ≠ 0)
    (h : ‖ω T‖ ≤ ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * b₀)) : 1 ≤ ‖rho F n ω T‖ := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  rw [norm_rho, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 h0)]
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hT1)
    (mul_le_mul_of_nonneg_left hb n.cast_nonneg))

theorem eV_mem (i : Fin n) : lastUnitVector F n i ∈ SIntegerRing₂ S := by
  rw [lastUnitVector]; split_ifs; exacts [one_mem _, zero_mem _]

theorem norm_cell_coeff_le_rpow [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b b₀ : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} (h43 : FrameIndicatorProperties fr aA)
    {cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ} (h42 : Lemma42 fr pa 1 ς b cA) (hb : 0 ≤ b) (hς : 0 ≤ ς)
    (hb₀ : 0 ≤ b₀) {ω : ℕ → ℂ} (hω : FrameCharacterIdentityBound fr b₀ ω cA) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T p, IsPrimeToExceptionalSet S T → gnorm (pa.g p) ≤ Λ →
      ‖∑' y, basicIdentityLeftTerm aA cA T p (fr.X, y) - rho F n ω T * cA fr.X 1 (lastUnitVector F n) p‖ ≤
        K * (pa.u p ^ ς * ((T : ℝ) ^ Module.finrank ℚ F) ^ (-(2 * ς))) ∧
      ‖cA fr.X 1 (lastUnitVector F n) p‖ ≤ K * pa.u p ^ ς := by
  set d := Module.finrank ℚ F with hd
  obtain ⟨-, ⟨Cs, hCs⟩, h42⟩ := h42
  obtain ⟨Cc, hCc⟩ := hc F S n 𝓛 P fr pa Cs hn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * ς + (n * (1 + n / 2) + n * b₀) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨C₁, hC₁⟩ := h42 (n * d + 1 + d * s) (by positivity)
  set H := htH (fr.c fr.X) (fr.c' fr.X) with hH
  have hc₀ := h.c₀_pos
  have hC := h.one_le_C
  have hH0 : 0 < H := hc₀.trans_le (h.H_ge _)
  set Cs' := max 1 Cs
  have hCs' : 0 ≤ Cs' := zero_le_one.trans (le_max_left _ _)
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = Cs' ^ S.card * (1 + C * H * Λ) ^ d := ⟨_, rfl⟩
  have hA0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = |C₁| * (C / c₀ * Λ ^ (n * d)) ^ ς * (H * Λ) ^ b := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK2 : 0 ≤ K₁ * A₃ ^ s * (|Cc| * (H * Λ) ^ (2 * n * d)) := by positivity
  refine ⟨K₁ * A₃ ^ s * (|Cc| * (H * Λ) ^ (2 * n * d)) + K₁, by positivity, fun T p hT hg => ?_⟩
  have hT0 : (T : F) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hT.one_le
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.one_le
  have ht : (1 : ℝ) ≤ (T : ℝ) ^ d := one_le_pow₀ hT1
  have hg0 := hc₀.trans_le (h.gnorm_ge _ (pa.g_unit p))
  have hu := pa.u_pos p
  obtain ⟨-, -, hω2, hϱ⟩ := hω T hT
  set f : (Fin n → F) → ℂ := fun x => aA fr.X (eT F n T) 1 (fun i => x i / T) * cA fr.X 1 x p
    with hf
  have e1 : ∑' y, basicIdentityLeftTerm aA cA T p (fr.X, y) = rho F n ω T * ∑' x, f x := by
    rw [← tsum_mul_left, ← (Equiv.piCongrRight fun _ : Fin n => Equiv.divRight₀ (T : F) hT0).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [hf]
    rw [mul_left_comm, ← hϱ x p]; rfl
  have e2 : cA fr.X 1 (lastUnitVector F n) p = f (lastUnitVector F n) := by
    simp only [hf]
    rw [(h43.1 _ _ _ primeTo_one).1 fun i => ⟨0, zero_mem _, by simp [eT]⟩, one_mul]
  have hq : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  have hbq : cellHeightBound fr pa fr.X 1 ⊤ p ≤ H * Λ := by
    rw [cellHeightBound, Ideal.absNorm_top, Nat.cast_one, one_pow, mul_one, mul_one]; gcongr
  have hbq0 : 0 ≤ cellHeightBound fr pa fr.X 1 ⊤ p := (sq_nonneg _).trans (h.sq_le_cellHeightBound pa _ le_rfl hq p)
  have hht : (pa.u p / ((1 : ℕ) : ℝ) ^ (n * d)) ^ (1 : ℝ) / htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) ≤
      C / c₀ * Λ ^ (n * d) * pa.u p := by
    have h1 := (h.H_ge _).trans ((h.H_le_A fr.X 1 le_rfl).trans (h.A_le_T _ 1 _ le_rfl (pa.g_unit p)))
    rw [Nat.cast_one, one_pow, mul_one] at h1
    have h2 : 0 < htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) :=
      (mul_pos_iff_of_pos_left (by positivity)).1 (hc₀.trans_le h1)
    rw [Nat.cast_one, one_pow, div_one, Real.rpow_one, div_le_iff₀ h2, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₀]
    calc pa.u p * c₀ ≤ pa.u p * (C * Λ ^ (n * d) * htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hu.le
          gcongr
      _ = _ := by ring
  have hht0 : 0 ≤ (pa.u p / ((1 : ℕ) : ℝ) ^ (n * d)) ^ (1 : ℝ) /
      htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) :=
    div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hpt : ∀ x : Fin n → F, (∀ i, x i ∈ SIntegerRing₂ S) → ‖cA fr.X 1 x p‖ ≤ K₁ * pa.u p ^ ς *
      archimedeanBracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) x ^ (-(n * d + 1 + d * s)) := fun x hx => by
    refine (hC₁ _ 1 ⊤ x p isPrimeToExceptionalSet_one hq fun a _ i => mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hx i)).trans ?_
    have := zero_le_one.trans (one_le_bracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) x)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ |C₁| * (C / c₀ * Λ ^ (n * d) * pa.u p) ^ ς * (H * Λ) ^ b := by
          gcongr; exact le_abs_self _
      _ = _ := by rw [Real.mul_rpow (by positivity) hu.le, hK₁]; ring
  refine ⟨?_, (hpt _ eV_mem).trans ?_⟩
  swap
  · refine (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_bracket _ _ _ _ _) (neg_nonpos.2 (by positivity)))).trans ?_
    gcongr; linarith
  obtain ⟨hsum, hle⟩ := hCc fr.X 1 ⊤ p isPrimeToExceptionalSet_one hq
  have hρ : ‖rho F n ω T‖ ≤ ((T : ℝ) ^ d) ^ (n * (1 + n / 2) + n * b₀ : ℝ) := by
    rw [norm_rho, Real.rpow_add (by positivity)]; gcongr
  rw [e1, e2, ← mul_sub, norm_mul, norm_sub_rev]
  refine (mul_le_mul hρ (tail_bound _
    (fun y => archimedeanBracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) y ^ (-(n * d + 1 : ℝ)))
    (fun x => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _) hsum f (lastUnitVector F n)
    (K := K₁ * pa.u p ^ ς * (A₃ / (T : ℝ) ^ d) ^ s)
    (by positivity) fun x hx hfx => ?_) (norm_nonneg _) (by positivity)).trans ?_
  · have hmem : ∀ i, ∃ z ∈ SIntegerRing₂ S, x i / T = eT F n T i + ((1 : 𝓞 F) : F) * z := by
      by_contra hcon
      exact hfx (by simp only [hf]; rw [(h43.1 _ _ _ primeTo_one).2 hcon, zero_mul])
    have hfx' : f x = cA fr.X 1 x p := by
      simp only [hf]; rw [(h43.1 _ _ _ primeTo_one).1 hmem, one_mul]
    choose z hz hxz using hmem
    have hxz' : ∀ i, x i - lastUnitVector F n i = ((T : 𝓞 F) : F) * ((1 : 𝓞 F) : F) * z i := fun i => by
      have := hxz i
      simp only [map_one, map_natCast, eT] at this ⊢
      field_simp at this ⊢
      linear_combination this
    have hxS := (hCs _ _ _ _ isPrimeToExceptionalSet_one (hfx' ▸ hfx)).2
    have hY : ∀ i, x i ∈ SIntegerRing₂ S := fun i => by
      rw [sub_eq_iff_eq_add.1 (hxz' i)]
      exact add_mem (mul_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (coe_ringOfIntegers_mem_sIntegerRing _)) (hz i)) (eV_mem i)
    refine ⟨⟨fun a _ i => mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hY i), hxS⟩, ?_⟩
    have hp := hpt x hY
    set B := archimedeanBracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) x with hB
    have hB1 : 1 ≤ B := one_le_bracket _ _ _ _ _
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hz0 : z i ≠ 0 := fun h0 => hi (sub_eq_zero.1 (by rw [hxz', h0, mul_zero]))
    have hfar := far hT primeTo_one (hz i) hz0 hCs' (B := (1 + C * H * Λ) * B)
      (fun v hv => ?_) fun σ => ?_
    · rw [nrm_natCast] at hfar
      have hBs : B ^ (-(d * s)) ≤ (A₃ / (T : ℝ) ^ d) ^ s := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast_mul (by linarith),
          ← Real.inv_rpow (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hs0
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        refine hfar.trans_eq ?_
        rw [hA₃, mul_pow]; ring
      rw [hfx']
      refine hp.trans ?_
      rw [neg_add, Real.rpow_add (by linarith)]
      calc _ ≤ K₁ * pa.u p ^ ς * (B ^ (-(n * d + 1 : ℝ)) * (A₃ / (T : ℝ) ^ d) ^ s) := by gcongr
        _ = _ := by ring
    · rw [← hxz']
      refine (finitePlaceAbs₂_sub_le v _ _).trans (max_le (le_max_of_le_right (hxS v hv i))
        (le_max_of_le_left ?_))
      rw [lastUnitVector]; split_ifs <;> simp [finitePlaceAbs₂_one, finitePlaceAbs₂_zero]
    · rw [← hxz', map_sub]
      have h1 := h.abs_realPlace_le_mul_archimedeanBracket_sub_one fr.X le_rfl (pa.g_unit p) x σ i
      rw [Nat.cast_one, mul_one, ← hB, ← hH] at h1
      have h2 : |σ (lastUnitVector F n i)| ≤ 1 := by rw [lastUnitVector]; split_ifs <;> simp
      have h3 : C * H * gnorm (pa.g p) * (B - 1) ≤ C * H * Λ * B := by gcongr; linarith
      refine (abs_sub _ _).trans ?_
      nlinarith
  · have h1 : Cc * cellHeightBound fr pa fr.X 1 ⊤ p ^ (2 * n * d) ≤
        |Cc| * (H * Λ) ^ (2 * n * d) := by gcongr; exact le_abs_self _
    have h2 : ((T : ℝ) ^ d) ^ (n * (1 + n / 2) + n * b₀ : ℝ) * (A₃ / (T : ℝ) ^ d) ^ s =
        A₃ ^ s * ((T : ℝ) ^ d) ^ (-(2 * ς)) := by
      rw [Real.div_rpow hA0 (by positivity), mul_div_left_comm, ← Real.rpow_sub (by positivity)]
      congr 2; rw [hs]; ring
    calc _ ≤ ((T : ℝ) ^ d) ^ (n * (1 + n / 2) + n * b₀ : ℝ) * (K₁ * pa.u p ^ ς *
          (A₃ / (T : ℝ) ^ d) ^ s * (|Cc| * (H * Λ) ^ (2 * n * d))) := by
          gcongr; exact hle.trans h1
      _ = K₁ * A₃ ^ s * (|Cc| * (H * Λ) ^ (2 * n * d)) *
          (pa.u p ^ ς * ((T : ℝ) ^ d) ^ (-(2 * ς))) := by
          linear_combination K₁ * pa.u p ^ ς * (|Cc| * (H * Λ) ^ (2 * n * d)) * h2
      _ ≤ _ := by gcongr; linarith
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem mul_rpow_le_height_rpow_neg {x Q G H t U c₀ K₁ K₂ K₃ ν β s m j E ς : ℝ} (hx : 0 < x) (hQ : 0 < Q)
    (hH : 0 < H) (ht : 1 ≤ t) (hU : 0 < U) (hc : 0 < c₀) (h1 : 0 < K₁) (h2 : 0 < K₂) (h3 : 0 < K₃)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hxG : x * G ≤ K₁ * U) (hQH : Q ≤ K₂ * H ^ 2 * t ^ 2)
    (hG1 : c₀ * t ^ j ≤ G) (hG2 : H ≤ G * t ^ m) (hα : 1 + 2 * β + s ≤ ς)
    (hE : ν + 2 * β + (m + j) * (1 + 2 * β + s) ≤ E) :
    K₃ * H * t ^ ν * (x ^ ς * Q ^ β) ≤ K₃ * K₁ ^ ς * K₂ ^ β * c₀ ^ (1 + 2 * β + s - ς) *
      (U ^ ς * t ^ (E - j * ς)) * H ^ (-s) := by
  have ht0 : 0 < t := by linarith
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hG1
  have l0 := Real.log_nonneg ht
  have l1 := Real.log_le_log (by positivity) hxG
  have l2 := Real.log_le_log hQ hQH
  have l3 := Real.log_le_log (by positivity) hG1
  have l4 := Real.log_le_log hH hG2
  rw [Real.log_mul hx.ne' hG.ne', Real.log_mul h1.ne' hU.ne'] at l1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at l2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ht0] at l3 l4
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow, hx, hQ, hH, ht0, hU, hc, h1, h2]
  push_cast at l2
  have m1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ ς)
  have m2 := mul_le_mul_of_nonneg_left l2 hβ
  have m3 := mul_le_mul_of_nonneg_left l3 (by linarith : 0 ≤ ς - (1 + 2 * β + s))
  have m4 := mul_le_mul_of_nonneg_left l4 (by linarith : 0 ≤ 1 + 2 * β + s)
  have m5 := mul_le_mul_of_nonneg_right hE l0
  linarith

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem cell_gen [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C e ς b : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {cf : 𝓛 → ℕ → (Fin n → F) → P → ℂ} (h42 : Lemma42 fr pa e ς b cf) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ L T (𝔮 : Ideal (𝓞 F)) p (τ : (Fin n → F) → Fin n → F)
      (a : (Fin n → F) → ℂ) (W : ℝ), IsPrimeToExceptionalSet S T → 𝔮 ≠ ⊥ → Function.Injective τ → 0 ≤ W →
      (∀ y, a y ≠ 0 → (∀ x ∈ 𝔮, ∀ i, (x : F) * τ y i ∈ SIntegerRing₂ S) ∧ ‖a y‖ ≤ W) →
      (Summable fun y => ‖a y * cf L T (τ y) p‖) ∧ ∑' y, ‖a y * cf L T (τ y) p‖ ≤
        C₁ * (W * (((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
          htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς *
          cellHeightBound fr pa L T 𝔮 p ^ (b + 2 * n * Module.finrank ℚ F))) := by
  obtain ⟨-, ⟨Cs, hCs⟩, h42⟩ := h42
  obtain ⟨C₂, h42⟩ := h42 (n * Module.finrank ℚ F + 1) (by positivity)
  obtain ⟨C₄, hc⟩ := hc F S n 𝓛 P fr pa Cs hn
  refine ⟨|C₂| * |C₄|, by positivity, fun L T 𝔮 p τ a W hT hq hτ hW ha => ?_⟩
  obtain ⟨hs, hle⟩ := hc L T _ p hT hq
  have hQ : 0 < cellHeightBound fr pa L T 𝔮 p :=
    lt_of_lt_of_le (pow_pos h.c₀_pos 2) (h.sq_le_cellHeightBound pa L hT.one_le hq p)
  have hx : 0 ≤ ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς := by
    have := pa.u_pos p
    have : 0 ≤ htT (fr.c L) (fr.c' L) T (pa.g p) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    positivity
  have hw : ∀ y, 0 ≤ archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) :=
    fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _
  obtain ⟨h1, h2⟩ := tsum_le_of_inj hs hw τ hτ
    (fun y => ‖a y * cf L T (τ y) p‖) (fun _ => norm_nonneg _)
    (a := W * (|C₂| * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * cellHeightBound fr pa L T 𝔮 p ^ b))
    (by positivity) fun y hy => by
      obtain ⟨ha', hcA⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 hy)
      obtain ⟨hm, s2⟩ := ha y ha'
      refine ⟨⟨hm, (hCs L T _ p hT hcA).2⟩, ?_⟩
      have s3 := h42 L T _ _ p hT hq hm
      rw [norm_mul, mul_assoc]
      refine mul_le_mul s2 (s3.trans ?_) (norm_nonneg _) hW
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) hx) (Real.rpow_nonneg hQ.le _)) (hw _)
  refine ⟨h1, h2.trans ?_⟩
  have e : cellHeightBound fr pa L T 𝔮 p ^ (b + 2 * n * Module.finrank ℚ F) =
      cellHeightBound fr pa L T 𝔮 p ^ b * cellHeightBound fr pa L T 𝔮 p ^ (2 * n * Module.finrank ℚ F) := by
    rw [Real.rpow_add hQ]; norm_cast
  rw [e]
  refine (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C₄)
    (by positivity))) (by positivity)).trans (le_of_eq (by ring))

theorem norm_gauss_one (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (r' y : Fin n → F) :
    ‖gauss ψ β r' 1 y‖ ≤ 1 := by
  rw [gauss, nrm_one]
  simpa using norm_mean_le fun z => (ψ.norm_f _).le

theorem gauss_supp (ψ : Psi S) (hψ : ψ.Good) : ∃ e₀ : 𝓞 F, PrimeTo S e₀ ∧
    ∀ (β : Matrix (Fin n) (Fin n) F) (N' : 𝓞 F) (r' y : Fin n → F), β.IsSymm → N' ≠ 0 →
      (∀ i, (N' : F) * r' i ∈ SIntegerRing₂ S) → gauss ψ β r' 1 y ≠ 0 →
      ∀ a ∈ den S β, ∀ i, ((e₀ * N' * a : 𝓞 F) : F) * y i ∈ SIntegerRing₂ S := by
  classical
  obtain ⟨e, he, hψe⟩ := hψ.2
  obtain ⟨e₂, he₂, h2⟩ := exists_primeTo_den S (2 : F)⁻¹
  refine ⟨e * e₂, he.mul he₂, fun β N r' y hβ hN hr hg a ha i => ?_⟩
  obtain ⟨a₁, ha₁, ha₁0⟩ := (Submodule.ne_bot_iff _).1 (den_ne_bot S β)
  obtain ⟨a₂, ha₂0, ha₂⟩ := exists_common_den (S := S) y
  have ha₀ : a₁ * a₂ ∈ den S β := Ideal.mul_mem_right _ _ ha₁
  have hM : 2 * N * (a₁ * a₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hN) (mul_ne_zero ha₁0 ha₂0)
  let Φ : (Fin n → 𝓞 F) → ℂ := fun z =>
    ψ.f ((r' + vF z) ⬝ᵥ (β *ᵥ (r' + vF z)) / 2 + (r' + vF z) ⬝ᵥ y)
  have hΦ : ∀ a ∈ den S β, ∀ z w,
      Φ (z + (2 * N * a) • w) = ψ.f (2 * N * a * (vF w ⬝ᵥ y)) * Φ z := fun a ha z w => by
    have h1 := bil_mem ha (u := (N : F) • (r' + vF z)) (v := vF w) (fun i => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
      exact add_mem (hr i) (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (coe_ringOfIntegers_mem_sIntegerRing _))) fun i => coe_ringOfIntegers_mem_sIntegerRing _
    have h2 := bil_mem ha (u := vF w) (v := vF w) (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => coe_ringOfIntegers_mem_sIntegerRing _
    have h3 := add_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) 2) h1)
      (mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) (2 * N ^ 2 * a)) h2)
    simp only [Φ]
    rw [← ψ.f_add, ← hψ.f_add_mem (2 * (N : F) * a * _ + _) h3, integralVectorCoe_add_smul, ← add_assoc]
    congr 1
    generalize r' + vF z = x
    simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, bil_symm hβ (vF w) x, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_pow, map_ofNat]
    ring
  have h1 : ∀ w, ψ.f (2 * N * (a₁ * a₂ : 𝓞 F) * (vF w ⬝ᵥ y)) = 1 := fun w => by
    refine hψ.1 _ ?_
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have : (2 : F) * N * (a₁ * a₂ : 𝓞 F) * (vF w i * y i) =
        ((2 * N * a₁ * w i : 𝓞 F) : F) * (a₂ * y i) := by
      simp only [vF, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat]; ring
    rw [this]
    exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (ha₂ i)
  have hper : Per (2 * N * (a₁ * a₂)) Φ := fun z w => by rw [hΦ _ ha₀, h1, one_mul]
  have h : avgMod (2 * N * (a₁ * a₂)) Φ ≠ 0 := by
    rw [← mean_eq hM hper]
    refine fun h0 => hg ?_
    have : ∀ z : Fin n → 𝓞 F, (fun i => r' i + ((1 : 𝓞 F) : F) * z i) = r' + vF z := fun z => by
      funext i; simp [vF]
    simp only [gauss, this]
    exact mul_eq_zero_of_right _ h0
  have h3 : ∀ t : 𝓞 F, ψ.f (2 * N * a * y i * t) = 1 := fun t => by
    have h4 := avgMod_add hM hper ((2 * N * a) • Pi.single i t)
    simp only [hΦ a ha] at h4
    rw [avgMod_const_mul hM, mul_eq_right₀ h] at h4
    rw [← h4]
    have : vF (Pi.single i t) = Pi.single i (t : F) := by
      funext j; by_cases hj : j = i <;> simp [vF, hj]
    rw [this, single_dotProduct]
    congr 1; ring
  have h5 := mul_mem h2 (hψe _ (hψ.of_int h3))
  convert h5 using 1
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
  field_simp
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem cell_asm {fr : Frames S n 𝓛} {pa : Params F n P} {c₀ C : ℝ}
    (h : Lemma41 fr (Module.finrank ℚ F) c₀ C) {T : ℕ} (hT : 1 ≤ T) (L : 𝓛) (p : P)
    {𝔮 : Ideal (𝓞 F)} (hq : 𝔮 ≠ ⊥) {e Λ k K₃ G β s m j E ς : ℝ} (hΛ : gnorm (pa.g p) ≤ Λ)
    (hk : 0 < k) (h3 : 0 < K₃) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hN : (Ideal.absNorm 𝔮 : ℝ) ≤ k * htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F)
    (hxG : ((T : ℝ) ^ (n * Module.finrank ℚ F)) ^ (-e) * G ≤
      C * gnorm (pa.g p) ^ (n * Module.finrank ℚ F) * htT (fr.c L) (fr.c' L) T (pa.g p))
    (hG1 : c₀ * ((T : ℝ) ^ Module.finrank ℚ F) ^ j ≤ G)
    (hG2 : htH (fr.c L) (fr.c' L) ≤ G * ((T : ℝ) ^ Module.finrank ℚ F) ^ m)
    (hα : 1 + 2 * β + s ≤ ς) (hE : n + 2 * β + (m + j) * (1 + 2 * β + s) ≤ E) :
    K₃ * htH (fr.c L) (fr.c' L) * ((T : ℝ) ^ Module.finrank ℚ F) ^ (n : ℝ) *
      (((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
        htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * cellHeightBound fr pa L T 𝔮 p ^ β) ≤
      K₃ * (C * Λ ^ (n * Module.finrank ℚ F)) ^ ς * (k * Λ) ^ β * c₀ ^ (1 + 2 * β + s - ς) *
        (pa.u p ^ (e * ς) * ((T : ℝ) ^ Module.finrank ℚ F) ^ (E - j * ς)) *
        htH (fr.c L) (fr.c' L) ^ (-s) := by
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  have hu := pa.u_pos p
  have hg := h0.trans_le (h.gnorm_ge _ (pa.g_unit p))
  have hΛ0 : 0 < Λ := hg.trans_le hΛ
  have hH0 := h0.trans_le (h.H_ge L)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hG1
  have hHT : 0 < htT (fr.c L) (fr.c' L) T (pa.g p) :=
    (mul_pos_iff_of_pos_left (by positivity)).1 (lt_of_lt_of_le (by positivity) hxG)
  rw [Real.rpow_mul hu.le]
  refine mul_rpow_le_height_rpow_neg (G := G) (by positivity)
    (lt_of_lt_of_le (pow_pos h0 2) (h.sq_le_cellHeightBound pa L hT hq p)) hH0 (one_le_pow₀ hT1) (by positivity)
    h0 (by positivity) (by positivity) h3 hβ hs ?_ ?_ hG1 hG2 hα hE
  · rw [Real.div_rpow hu.le (by positivity), div_mul_eq_mul_div, div_le_iff₀ hHT, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), mul_assoc]
    refine (mul_le_mul_of_nonneg_left hxG (by positivity)).trans ?_
    calc _ ≤ pa.u p ^ e * (C * Λ ^ (n * Module.finrank ℚ F) *
          htT (fr.c L) (fr.c' L) T (pa.g p)) := by gcongr
      _ = _ := by ring
  · rw [cellHeightBound]
    calc _ ≤ htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F *
          (k * htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F) * Λ := by gcongr
      _ = _ := by ring

theorem eT_mem {T : ℕ} (hT : IsPrimeToExceptionalSet S T) (i : Fin n) :
    (((T : 𝓞 F) : 𝓞 F) : F) * eT F n T i ∈ SIntegerRing₂ S := by
  have h4 : (T : F) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 hT.one_le
  have : (((T : 𝓞 F) : 𝓞 F) : F) * eT F n T i = lastUnitVector F n i := by
    simp only [eT, map_natCast]; field_simp
  rw [this, lastUnitVector]
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem aA_support_and_norm_le {fr : Frames S n 𝓛} {c₀ C : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} (h43 : FrameIndicatorProperties fr aA) :
    ∃ (e₀ : 𝓞 F) (K₃ : ℝ), e₀ ≠ 0 ∧ 0 < K₃ ∧ ∀ L T, IsPrimeToExceptionalSet S T → ∀ y, aA L (eT F n T) 1 y ≠ 0 →
      (∀ x ∈ Ideal.span {e₀ * (T : 𝓞 F)}, ∀ i, (x : F) * y i ∈ SIntegerRing₂ S) ∧ ‖aA L (eT F n T) 1 y‖ ≤
        K₃ * htH (fr.c L) (fr.c' L) * ((T : ℝ) ^ Module.finrank ℚ F) ^ (n : ℝ) := by
  obtain ⟨-, e₀, C₃, he₀, h43⟩ := h43
  have h0 := h.c₀_pos
  refine ⟨e₀, (|C₃| + 1) / c₀, he₀.1, by positivity, fun L T hT y ha => ?_⟩
  obtain ⟨s1, s2⟩ := h43 L _ 1 T y primeTo_one hT (one_dvd _) (eT_mem hT)
  refine ⟨fun a ha' i => ?_, s2.trans ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    have := mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) c) (s1 ha i)
    simpa [mul_assoc] using this
  · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.one_le
    rw [nrm_one, div_one, nrm_natCast]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hT1)
      (half_le_self n.cast_nonneg)) (by positivity) (mul_nonneg (by positivity)
        (h0.le.trans (h.H_ge L)))
    calc C₃ ≤ (|C₃| + 1) / c₀ * c₀ := by rw [div_mul_cancel₀ _ h0.ne']; linarith [le_abs_self C₃]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.H_ge L) (by positivity)

theorem absNorm_eT_le {fr : Frames S n 𝓛} {c₀ C : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    (L : 𝓛) (e₀ : 𝓞 F) (T : ℕ) : (Ideal.absNorm (Ideal.span {e₀ * (T : 𝓞 F)}) : ℝ) ≤
      nrm e₀ / c₀ * htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F := by
  have h0 := h.c₀_pos
  have := nrm_nonneg e₀
  rw [← nrm_eq_absNorm, nrm_mul, nrm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc nrm e₀ = nrm e₀ / c₀ * c₀ := by rw [div_mul_cancel₀ _ h0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.H_ge L) (by positivity)

theorem basicIdentityLeftTerm_tsum_le [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b s E : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} (h43 : FrameIndicatorProperties fr aA)
    {cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ} (h42 : Lemma42 fr pa 1 ς b cA) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hα : 1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s ≤ ς)
    (hE : n + 2 * (b + 2 * n * Module.finrank ℚ F) +
      2 * (1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s) ≤ E) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T p L, IsPrimeToExceptionalSet S T → gnorm (pa.g p) ≤ Λ →
      (Summable fun y => ‖basicIdentityLeftTerm aA cA T p (L, y)‖) ∧ (L ≠ fr.X → ∑' y, ‖basicIdentityLeftTerm aA cA T p (L, y)‖ ≤
        K * (pa.u p ^ ς * ((T : ℝ) ^ Module.finrank ℚ F) ^ (E - 2 * ς)) *
          htH (fr.c L) (fr.c' L) ^ (-s)) := by
  obtain ⟨e₀, K₃, he₀, hK₃, ha⟩ := aA_support_and_norm_le h h43
  obtain ⟨C₁, hC₁, hcell⟩ := cell_gen hc hn h h42
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  have he := nrm_pos he₀
  refine ⟨C₁ * (K₃ * (C * Λ ^ (n * Module.finrank ℚ F)) ^ ς * (nrm e₀ / c₀ * Λ) ^
    (b + 2 * n * Module.finrank ℚ F) * c₀ ^ (1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s - ς)),
    by positivity, fun T p L hT hΛ => ?_⟩
  have hq : Ideal.span {e₀ * (T : 𝓞 F)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 (mul_ne_zero he₀ hT.1)
  have hH0 := h0.trans_le (h.H_ge L)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT.one_le
  obtain ⟨h1, h2⟩ := hcell L T _ p id _ _ hT hq Function.injective_id (by positivity) (ha L T hT)
  refine ⟨h1, fun hL => h2.trans ?_⟩
  have := cell_asm (pa := pa) h hT.one_le L p hq (e := 1) (G := htA (fr.c L) (fr.c' L) T) (m := 0)
    (j := 2) (E := E) hΛ (div_pos he h0) hK₃ (by positivity) hs (absNorm_eT_le h L e₀ T)
    (by rw [Real.rpow_neg_one, inv_mul_le_iff₀ (by positivity)]
        exact (h.A_le_T L T _ hT.one_le (pa.g_unit p)).trans_eq (by ring))
    (by rw [Real.rpow_two, ← pow_mul, mul_comm _ 2]; exact h.A_ge L T hT.one_le hL)
    (by rw [Real.rpow_zero, mul_one]; exact h.H_le_A L T hT.one_le) hα (by rwa [zero_add])
  rw [one_mul] at this
  exact (mul_le_mul_of_nonneg_left this hC₁).trans_eq (by ring)

theorem sideB_gen [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b s E k K₃ : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ} (h42 : Lemma42 fr pa (-1) ς b cB) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hα : 1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s ≤ ς)
    (hE : n + 2 * (b + 2 * n * Module.finrank ℚ F) +
      2 * n * (1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s) ≤ E) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hsum : Summable fun L => htH (fr.c L) (fr.c' L) ^ (-s)) (hk : 0 < k) (hK₃ : 0 < K₃) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T p (𝔮 : 𝓛 → Ideal (𝓞 F)) (τ : 𝓛 → (Fin n → F) → Fin n → F)
      (a : 𝓛 → (Fin n → F) → ℂ), IsPrimeToExceptionalSet S T → gnorm (pa.g p) ≤ Λ →
      (∀ L, (fr.c L).det ≠ 0 → 𝔮 L ≠ ⊥ ∧ Function.Injective (τ L) ∧
        (Ideal.absNorm (𝔮 L) : ℝ) ≤ k * htH (fr.c L) (fr.c' L) * (T : ℝ) ^ Module.finrank ℚ F ∧
        ∀ y, a L y ≠ 0 → (∀ x ∈ 𝔮 L, ∀ i, (x : F) * τ L y i ∈ SIntegerRing₂ S) ∧ ‖a L y‖ ≤
          K₃ * htH (fr.c L) (fr.c' L) * ((T : ℝ) ^ Module.finrank ℚ F) ^ (n : ℝ)) →
      (Summable fun Ly : InvertibleFrameVectorIndex fr => ‖a Ly.1 Ly.2 * cB Ly.1 T (τ Ly.1 Ly.2) p‖) ∧
        ‖∑' Ly : InvertibleFrameVectorIndex fr, a Ly.1 Ly.2 * cB Ly.1 T (τ Ly.1 Ly.2) p‖ ≤
        K * (pa.u p ^ (-ς) * ((T : ℝ) ^ Module.finrank ℚ F) ^ E) := by
  obtain ⟨C₁, hC₁, hcell⟩ := cell_gen hc hn h h42
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * (K₃ * (C * Λ ^ (n * Module.finrank ℚ F)) ^ ς * (k * Λ) ^
    (b + 2 * n * Module.finrank ℚ F) * c₀ ^ (1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s - ς)) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hH : ∀ L, 0 ≤ htH (fr.c L) (fr.c' L) ^ (-s) := fun L =>
    Real.rpow_nonneg (h0.le.trans (h.H_ge L)) _
  have hs' := hsum.subtype {L | (fr.c L).det ≠ 0}
  refine ⟨K * ∑' L : {L // (fr.c L).det ≠ 0}, htH (fr.c L) (fr.c' L) ^ (-s),
    mul_nonneg hK0 (tsum_nonneg fun L => hH L), fun T p 𝔮 τ a hT hΛ ha => ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT.one_le
  have key : ∀ L : {L // (fr.c L).det ≠ 0},
      (Summable fun y => ‖a L y * cB L T (τ L y) p‖) ∧ ∑' y, ‖a L y * cB L T (τ L y) p‖ ≤
        K * (pa.u p ^ (-ς) * ((T : ℝ) ^ Module.finrank ℚ F) ^ E) *
          htH (fr.c L) (fr.c' L) ^ (-s) := fun ⟨L, hL⟩ => by
    obtain ⟨hq, hτ, hN, ha⟩ := ha L hL
    have hH0 := h0.trans_le (h.H_ge L)
    obtain ⟨h1, h2⟩ := hcell L T _ p _ _ _ hT hq hτ (by positivity) ha
    refine ⟨h1, h2.trans ?_⟩
    have := cell_asm (pa := pa) h hT.one_le L p hq (e := -1) (G := htB (fr.c L) (fr.c' L) T)
      (m := 2 * n) (j := 0) (E := E) hΛ hk hK₃ (by positivity) hs hN
      (by rw [neg_neg, Real.rpow_one, mul_comm]; exact h.B_le_T L T _ hT.one_le (pa.g_unit p))
      (by rw [Real.rpow_zero, mul_one]; exact (h.δ_ge L hL).trans (h.δ_le_B L T hT.one_le))
      (by refine (h.H_le_B L T hT.one_le).trans_eq ?_
          rw [mul_comm (2 * n), pow_mul]; norm_cast) hα (by rwa [add_zero])
    rw [neg_one_mul, zero_mul, sub_zero] at this
    exact (mul_le_mul_of_nonneg_left this hC₁).trans_eq (by rw [hK]; ring)
  have h3 := hs'.mul_left (K * (pa.u p ^ (-ς) * ((T : ℝ) ^ Module.finrank ℚ F) ^ E))
  have h4 : Summable fun L : {L // (fr.c L).det ≠ 0} => ∑' y, ‖a L y * cB L T (τ L y) p‖ :=
    h3.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun L => (key L).2
  have h5 : Summable fun Ly : InvertibleFrameVectorIndex fr => ‖a Ly.1 Ly.2 * cB Ly.1 T (τ Ly.1 Ly.2) p‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun L => (key L).1, h4⟩
  refine ⟨h5, (norm_tsum_le_tsum_norm h5).trans ?_⟩
  rw [h5.tsum_prod]
  refine (h4.tsum_le_tsum (fun L => (key L).2) h3).trans_eq ?_
  rw [tsum_mul_left]
  ring
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem rpow_neg_half_le {f c₀ C H : ℝ} (hf : 0 < f) (hc : 0 < c₀) (hC : 1 ≤ C) (hH : c₀ ≤ H)
    (h : f⁻¹ ≤ C * H) : f ^ (-(1 / 2) : ℝ) ≤ (C + c₀⁻¹) * H := by
  have h1 : 1 ≤ c₀⁻¹ * H := by rw [inv_mul_eq_div, one_le_div hc]; exact hH
  have h2 : 0 ≤ C * H := by nlinarith
  rw [Real.rpow_neg hf.le, ← Real.inv_rpow hf.le, add_mul]
  rcases le_total f⁻¹ 1 with h3 | h3
  · linarith [Real.rpow_le_one (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · linarith [Real.rpow_le_self_of_one_le h3 (by norm_num : (1 / 2 : ℝ) ≤ 1)]

theorem lemma56 : BasicIdentityTermBound := by
  intro n d b hn hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * n ^ 2 * d + 1 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hβ : 0 ≤ b + 2 * n * d := by positivity
  have hα : 0 ≤ 1 + 2 * (b + 2 * n * d) + s := by positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = n + 2 * (b + 2 * n * d) + 2 * n * (1 + 2 * (b + 2 * n * d) + s) :=
    ⟨_, rfl⟩
  have hE1 : n + 2 * (b + 2 * n * d) + 2 * (1 + 2 * (b + 2 * n * d) + s) ≤ E := by
    rw [hE]; nlinarith
  refine ⟨E, fun ς hς b₀ hb₀ F _ _ _ S hd 𝓛 P _ fr pa ψ aA cA cB ω γ₀ μ hψ h43 hA hB hω hμ Λ' => ?_⟩
  subst hd
  have hας : 1 + 2 * (b + 2 * n * Module.finrank ℚ F) + s ≤ ς := by linarith
  have hc := stCount lemma41
  obtain ⟨c₀, C, h⟩ := lemma41 F S n 𝓛 fr hn
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  have hΛ : 0 ≤ |Λ'| := abs_nonneg _
  have hsum : Summable fun L => htH (fr.c L) (fr.c' L) ^ (-s) := hs ▸ h.summable
  have hH : ∀ L, 0 ≤ htH (fr.c L) (fr.c' L) ^ (-s) := fun L =>
    Real.rpow_nonneg (h0.le.trans (h.H_ge L)) _
  obtain ⟨K₁, hK₁, h1⟩ := basicIdentityLeftTerm_tsum_le hc hn h h43 hA hb hs0 hας hE1 hΛ
  obtain ⟨K₂, hK₂, h2⟩ := norm_cell_coeff_le_rpow hc hn h h43 hA hb (by linarith) hb₀ hω hΛ
  obtain ⟨e₀, K₃, he₀, hK₃, ha⟩ := aA_support_and_norm_le h h43
  obtain ⟨K₄, hK₄, h4⟩ := sideB_gen hc hn h hB hb hs0 hας hE.ge hΛ hsum
    (div_pos (nrm_pos he₀) h0) hK₃
  obtain ⟨e₂, he₂, hg⟩ := gauss_supp (n := n) ψ hψ
  have he₁ := nrm_pos fr.e₁_prime.1
  have he₂' := nrm_pos he₂.1
  obtain ⟨K₅, hK₅, h5⟩ := sideB_gen hc hn h hB hb hs0 hας hE.ge hΛ hsum
    (k := nrm fr.e₁ * nrm e₂ * C) (K₃ := (‖γ₀‖ + 1) * (C + c₀⁻¹)) (by positivity) (by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑' L, htH (fr.c L) (fr.c' L) ^ (-s) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := hZ ▸ tsum_nonneg hH
  have hKZ := mul_nonneg hK₁ hZ0
  refine ⟨K₁ * Z + K₂ + K₄ + K₅, fun T p hT hp' => ?_⟩
  have hp := hp'.trans (le_abs_self _)
  have hu := pa.u_pos p
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.one_le
  have ht : (1 : ℝ) ≤ (T : ℝ) ^ Module.finrank ℚ F := one_le_pow₀ hT1
  obtain ⟨x1, x2⟩ := h2 T p hT hp
  obtain ⟨b1, b2⟩ := h4 T p (fun _ => Ideal.span {e₀ * (T : 𝓞 F)}) (fun _ => id)
    (fun L => aA L (eT F n T) 1) hT hp fun L _ =>
      ⟨mt Ideal.span_singleton_eq_bot.1 (mul_ne_zero he₀ hT.1), Function.injective_id,
        absNorm_eT_le h L e₀ T, ha L T hT⟩
  obtain ⟨b3, b4⟩ := h5 T p
    (fun L => Ideal.span {fr.e₁ * (e₂ * (T : 𝓞 F))} * den S ((fr.c L)⁻¹ * fr.c' L))
    (fun L y => -(fr.c L *ᵥ y))
    (fun L y => γ₀ * gauss ψ ((fr.c L)⁻¹ * fr.c' L) (eT F n T) 1 y *
      (μ L y * (finiteAbsOutside S (fr.c L).det ^ (-(1 / 2) : ℝ) : ℝ))) hT hp fun L hL => by
      have hH0 := h0.trans_le (h.H_ge L)
      refine ⟨mul_ne_zero (mt Ideal.span_singleton_eq_bot.1
        (mul_ne_zero fr.e₁_prime.1 (mul_ne_zero he₂.1 hT.1))) (h.den_ne L hL), fun y y' hyy =>
        Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hL))
          (neg_injective hyy), ?_, fun y hy => ⟨mul_neg_mulVec_mem_sIntegerRing fr L _ _ y (hg _ _ _ y (h.β_symm L hL)
            hT.1 (eT_mem hT) (right_ne_zero_of_mul (left_ne_zero_of_mul hy))), ?_⟩⟩
      · rw [map_mul, Nat.cast_mul, ← nrm_eq_absNorm, nrm_mul, nrm_mul, nrm_natCast]
        calc _ ≤ nrm fr.e₁ * (nrm e₂ * (T : ℝ) ^ Module.finrank ℚ F) *
              (C * htH (fr.c L) (fr.c' L)) := by
              gcongr
              exact (h.den_le L hL).trans (mul_le_mul_of_nonneg_left (h.δ_le_H L) (by linarith))
          _ = _ := by ring
      · obtain ⟨f0, f1⟩ := h.abs_finite_det L hL
        have f2 := rpow_neg_half_le f0 h0 hC (h.H_ge L)
          (f1.trans (mul_le_mul_of_nonneg_left (h.δ_le_H L) (by linarith)))
        rw [norm_mul, norm_mul, norm_mul, hμ, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have f3 := norm_gauss_one ψ ((fr.c L)⁻¹ * fr.c' L) (eT F n T) y
        have f4 := Real.one_le_rpow ht (n.cast_nonneg (α := ℝ))
        calc _ ≤ (‖γ₀‖ + 1) * 1 * ((C + c₀⁻¹) * htH (fr.c L) (fr.c' L)) := by gcongr; linarith
          _ = (‖γ₀‖ + 1) * (C + c₀⁻¹) * htH (fr.c L) (fr.c' L) * 1 := by ring
          _ ≤ _ := by gcongr
  have eB : basicIdentityRightTerm fr ψ γ₀ μ cB T p = fun Ly : InvertibleFrameVectorIndex fr =>
      γ₀ * gauss ψ ((fr.c Ly.1)⁻¹ * fr.c' Ly.1) (eT F n T) 1 Ly.2 *
      (μ Ly.1 Ly.2 * (finiteAbsOutside S (fr.c Ly.1).det ^ (-(1 / 2) : ℝ) : ℝ)) *
        cB Ly.1 T (-(fr.c Ly.1 *ᵥ Ly.2)) p := by
    funext Ly; rw [basicIdentityRightTerm]; ring
  obtain ⟨W, hW⟩ : ∃ W, W = pa.u p ^ ς * ((T : ℝ) ^ Module.finrank ℚ F) ^ (E - 2 * ς) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have a1 : Summable fun L => ∑' y, ‖basicIdentityLeftTerm aA cA T p (L, y)‖ := by
    refine Summable.of_norm_bounded_eventually (hsum.mul_left (K₁ * W)) ?_
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton fr.X).subset fun L hL => ?_)
    by_contra hne
    apply hL
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _), hW]
    exact (h1 T p L hT hp).2 hne
  have a2 := tsum_split (basicIdentityLeftTerm aA cA T p) fr.X _ (hsum.mul_left (K₁ * W))
    (fun L => mul_nonneg (by positivity) (hH L)) (fun L => (h1 T p L hT hp).1)
    fun L hL => hW ▸ (h1 T p L hT hp).2 hL
  rw [tsum_mul_left, ← hZ] at a2
  have a3 : pa.u p ^ ς * ((T : ℝ) ^ Module.finrank ℚ F) ^ (-(2 * ς)) ≤ W := by
    rw [hW]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      (by positivity)
  refine ⟨(summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun L => (h1 T p L hT hp).1, a1⟩,
    by rw [eB]; exact b3, b1, ?_, ?_, b2.trans ?_, x2.trans ?_⟩
  · rw [← hW]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a2 x1).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left a3 hK₂, mul_nonneg hK₄ hW0, mul_nonneg hK₅ hW0]
  · rw [eB]; refine b4.trans ?_
    gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith

theorem lemma56Bounds : BasicIdentityDerivedBounds := by
  intro n d b₁ hn hb₁
  obtain ⟨b, hb, h42⟩ := lemma42 lemma41 szCont n d b₁ hn hb₁
  obtain ⟨C, h56⟩ := lemma56 n d b hn hb
  refine ⟨max C 0, b, fun ς hς κ' hκ b₀ hb₀ hb₀' F _ _ _ S hd 𝓛 P _ fr pa ψ aA sA sB ω γ₀ μ g₀ q hψ
    h43 hA hB hω hμ hq hAB => ?_⟩
  have hς0 : 0 ≤ ς := by linarith [le_max_right C 0]
  obtain ⟨K, hK⟩ := h56 ς (by linarith [le_max_left C 0]) b₀ hb₀ F S hd 𝓛 P fr pa ψ aA _ _ ω γ₀ μ
    hψ h43 (h42 ς κ' 1 hς0 hκ (Or.inl rfl) F S hd 𝓛 P fr pa sA hA)
    (h42 ς κ' (-1) hς0 hκ (Or.inr rfl) F S hd 𝓛 P fr pa sB hB) hω hμ (gnorm g₀)
  refine ⟨?_, fun T => one_le_rho T.2.one_le hb₀' (hω _ T.2).1 (hω _ T.2).2.1,
    fun T u _ => hAB _ _ T.2, |K|, fun T u hu => ?_⟩
  · obtain ⟨E, hE⟩ := stT F S
    refine ⟨E, fun u hu => ?_⟩
    obtain ⟨T, hT, h1, h2⟩ := hE u hu
    exact ⟨⟨T, hT⟩, hd ▸ h1, hd ▸ h2⟩
  · obtain ⟨-, -, -, h1, h2, -, h3⟩ := hK T.1 (q u) T.2 (congrArg gnorm (hq u hu).1).le
    rw [(hq u hu).2] at h1 h2 h3
    have hT1 : (1 : ℝ) ≤ T.1 := by exact_mod_cast T.2.one_le
    have ht : (1 : ℝ) ≤ (T.1 : ℝ) ^ d := one_le_pow₀ hT1
    have hk := le_abs_self K
    have hm := le_max_left C 0
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
end CellEstimates
end
end
section
namespace FunFinal
theorem section4 : CellEstimates.CellEstimateTheorem := CellEstimates.section4
theorem poincareSeriesProperties_adelic : AdelicSymplecticBasics.PoincareSeriesProperties := AdelicSymplecticBasics.poincareSeriesProperties_holds
theorem section4Cells : AdelicSymplecticBasics.PoincareCellProperties := AdelicSymplecticBasics.cellReindexing_variant_of_base AdelicSymplecticBasics.poincareSeriesProperties_holds
theorem section4Poincare : AdelicSymplecticBasics.PoincareCellPropertiesVariant := AdelicSymplecticBasics.section4BlindSecond_of_section4Blind AdelicSymplecticBasics.poincareSeriesProperties_holds
theorem framesExist : AdelicSymplecticBasics.FramesExist := AdelicSymplecticBasics.framesExist
theorem whittakerCoeffTranslation_holds : AdelicSymplecticBasics.WhittakerCoeffTranslation := AdelicSymplecticBasics.whittakerCoeffTranslation_holds₂
theorem lemma43 : CellEstimates.StLemma43 := CellEstimates.lemma43
theorem lemma56 : CellEstimates.BasicIdentityTermBound := CellEstimates.lemma56
theorem lemma56Bounds : CellEstimates.BasicIdentityDerivedBounds := CellEstimates.lemma56Bounds
end FunFinal
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
def TransferHypotheses₂ {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) : Prop :=
  InputsAB ψ m ∧ InputsExt F S0 n ∧ InputsLoc ψ m σ0 ℒ M ∧ LBasic ψ m σ0 ℒ
def TheoremA : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n b0),
  TransferHypotheses₂ ψ m σ0 ℒ M → GammaRatioProportional ψ m σ0 ℒ M → IsGenericAtExceptionalPlaces ψ m σ0 → Nice ψ m σ0 ℒ φ → ExistsMapsToInduced ψ φ
theorem theoremA_of_simplexLevelFamily (h1a : AnalyticTierStatement) (h1b : ConverseTierStatement) (h2 : LocalTierStatement) : TheoremA := by
  intro n d n0 b0 hn hb
  obtain ⟨κ0, h⟩ := h1a n d n0 b0 hn hb
  refine ⟨κ0, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M φ ⟨a, e, l, b⟩ h31 hg hN => ?_⟩
  obtain ⟨H⟩ := h κ hκ F S0 hd h0 ψ m σ0 ℒ φ M a b hg hN (h2 F S0 n b0 κ ψ m σ0 ℒ M φ l b h31 hn)
  exact h1b F S0 n b0 ψ φ hn e H
theorem theoremA_of (sm : TSm) (a : TestWhittakerDecayObligation) (gam : GammaObligation) (k : LocalDataObligation) (cnt : TCount) (de : TDense) (b : TestOperatorCuspObligation)
    (c : TestNonvanishingObligation) (wb : WhittakerBoundedObligation) (l : LocalL1NormObligation) (p : UniformBoundObligation) (un : TUnfold) (e : GlobalZetaUnfoldingObligation) (we : WeilRepresentationObligation) (da : GlobalDataObligation)
    (co : ConvergenceObligation) (asm : TAsm1a)
    (hI : IwasawaGLObligation) (hP : FiniteWhittakerSpaceObligation) (h1 : AutomorphicFamilyObligation) (h2 : SphericalGrowthObligation) (h2b : FamilyModerateGrowthObligation) (hD : TDecay) (ha : MinimalParabolicObligation) (hb : HeckeRelationsObligation)
    (hc : LocalConclusionObligation)
    (s : SectionObligation) (mt : MatrixObligation) (z : LocalZetaObligation) (t24 : GammaFactorObligation) (t33 : SectionNormalisationObligation) (ad : AdmissibleSectionObligation) : TheoremA :=
  theoremA_of_simplexLevelFamily
    (analyticTierStatement_of sm a gam k cnt de b c wb l p un e we da co asm FunFinal.section4Poincare FunFinal.framesExist)
    (converseTierStatement_of hI hP h1 h2 h2b hD ha hb hc) (localTierStatement_of s mt z t24 t33 ad)
end SymplecticTransfer
end
end
