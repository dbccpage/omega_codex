import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.DoubleCosetEquivalence
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.Part02
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem triangular_centralElementAtPlace_mul (V₀ : P ka K) (t : Kˣ) (ht : B.IsUnif V₀ (t : K)) (m : ℤ) {g : Fam ka K k} {D : Fin k → B.HDiv ka K}
    (h : Tri g D) : Tri (CentralElementAtPlace V₀ t m * g) (fun i => D i + Finsupp.single V₀ m) := by
  refine ⟨adelic_mul (isAdelicFamily_centralElementAtPlace V₀ t m) h.1, fun V => ?_⟩
  obtain ⟨b, h1, h2, h3⟩ := h.2 V
  have hv := centralElementAtPlace_mul_val V₀ t m (cst b) V
  refine ⟨(CentralElementAtPlace V₀ t m * cst b : Fam ka K k) V, ?_, fun i j hij => ?_, fun i t' ht' => ?_⟩
  · have : ((CentralElementAtPlace V₀ t m * cst b : Fam ka K k) V)⁻¹ * (CentralElementAtPlace V₀ t m * g : Fam ka K k) V = b⁻¹ * g V := by
      simp only [Pi.mul_apply, cst]; group
    rw [this]; exact h1
  · rw [hv]; simp [cst, h2 i j hij]
  · rw [hv]
    have h0 := B.Voc_unif_ne_zero V ht'
    simp only [cst, Matrix.smul_apply, smul_eq_mul, map_mul, h3 i t' ht', Finsupp.add_apply]
    rw [zpow_add₀ h0, mul_comm]
    congr 1
    by_cases hV : V = V₀
    · subst hV
      simp only [PowerFactorAtPlace, if_true, Finsupp.single_eq_same]
      rw [map_zpow₀, valuation_eq_of_isUniformizer₃ ht ht']
    · simp [PowerFactorAtPlace, hV]

theorem triangular_of_mul_congruenceSubgroup {N : B.HDiv ka K} {g h : Fam ka K k} {D : Fin k → B.HDiv ka K} (hg : IsAdelicFamily g) (hh : IsInPrincipalCongruenceLevel N h)
    (H : Tri (g * h) D) : Tri g D := by
  refine ⟨hg, fun V => ?_⟩
  obtain ⟨b, h1, h2⟩ := H.2 V
  refine ⟨b, ?_, h2⟩
  rw [Pi.mul_apply, ← mul_assoc] at h1
  exact (mul_mem_cancel_right (hh V).1).1 h1

theorem partialDegree_add_single (V₀ : P ka K) (m : ℤ) (D : Fin k → B.HDiv ka K) {j : ℕ} (hj : j ≤ k) :
    hd (fun i => D i + Finsupp.single V₀ m) j = hd D j + j * (m * V₀.deg) := by
  have h1 : ∀ i, B.HDiv.deg (D i + Finsupp.single V₀ m) = (D i).deg + m * V₀.deg := fun i => by
    have : B.HDiv.deg (Finsupp.single V₀ m) = m * V₀.deg := by
      unfold B.HDiv.deg; rw [Finsupp.sum_single_index (by simp)]
    rw [← this]; exact (B.degHom ka K).map_add _ _
  have h2 : ∑ i : Fin k, (if (i : ℕ) < j then (m * V₀.deg : ℤ) else 0) = j * (m * V₀.deg) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then (m * V₀.deg : ℤ) else 0), ← Finset.sum_filter]
    have : (Finset.range k).filter (· < j) = Finset.range j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]; simp
  unfold hd
  rw [← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact h1 i
  · simp
end

theorem sl_of_fSup_of_t1 : CuspFormsFiniteSupport → T1 → SL := by
  intro hFS hT1 ka K Om _ _ _ _ gen K0 om ψ k hFr N
  have hG := adelic_group_properties_holds ka K Om gen K0 om ψ k hFr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun φ g D j _ _ _ hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp
  by_cases hpl : ∃ V₀ : P ka K, 0 < V₀.deg
  swap
  · push Not at hpl
    have h0 : ∀ D : B.HDiv ka K, D.deg = 0 := fun D => by
      unfold B.HDiv.deg
      exact Finset.sum_eq_zero fun V _ => by simp [Nat.le_zero.1 (hpl V)]
    refine ⟨0, fun φ g D j _ _ _ hj => ?_⟩
    simp [hd, h0]
  obtain ⟨V₀, he⟩ := hpl
  have hpi : ∀ V : P ka K, ∃ t : Kˣ, B.IsUnif V (t : K) := fun V => by
    obtain ⟨t, ht⟩ := hFr.2.2.2.2.1.2.2.1 V
    exact ⟨Units.mk0 t fun h => B.Voc_unif_ne_zero V ht (by rw [h, map_zero]), ht⟩
  obtain ⟨tu, htu⟩ := hpi V₀
  choose pi hpi using hpi
  set E : ℤ := (k : ℤ) * (V₀.deg : ℤ) with hEdef
  have hE : 0 < E := Int.mul_pos (by omega) (by exact_mod_cast he)
  set C : Set (Cls N k) := {c | IsAdelicFamily (Quot.out c) ∧ (∃ r, 0 ≤ r ∧ r < E ∧ IsDeg (Quot.out c) r) ∧
    ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ (Quot.out c) ≠ 0} with hC
  have hCfin : C.Finite := by
    refine (Set.Finite.biUnion (Set.finite_Ico (0 : ℤ) E) fun r _ => hFS ka K Om gen K0 om ψ k hFr N r).subset ?_
    rintro c ⟨h1, ⟨r, h0, hr, hd⟩, h3⟩
    exact Set.mem_biUnion (x := r) ⟨h0, hr⟩ ⟨h1, hd, h3⟩
  have hthr : ∀ c ∈ C, ∀ᶠ n₁ : ℤ in Filter.atTop, ∀ γ D j, Tri (cst γ * Quot.out c) D → -n₁ ≤ hd D j := by
    rintro c ⟨h1, -⟩
    obtain ⟨n₀, hA⟩ := hT1 ka K Om gen K0 om ψ k hFr _ h1
    exact Filter.eventually_atTop.2 ⟨n₀, fun n₁ hn₁ γ D j h => le_trans (by omega) (hA γ D j h)⟩
  obtain ⟨n₁, hn₁⟩ := ((Filter.eventually_all_finite hCfin).2 hthr).exists
  refine ⟨k * E + k * n₁, fun φ g D j hφ hT hφg hj => ?_⟩
  have hg := hT.1
  have hdd := ((iwasawa_type_holds ka K Om gen K0 om ψ k hFr g hg).2 D pi hpi).2 hT
  set d := hd D k
  have hdr : d = E * (d / E) + d % E := (Int.mul_ediv_add_emod d E).symm
  have hr0 : 0 ≤ d % E := Int.emod_nonneg d hE.ne'
  have hrE : d % E < E := Int.emod_lt_of_pos d hE
  set n := d / E
  set r := d % E
  have hT₀ := triangular_centralElementAtPlace_mul V₀ tu htu (-n) hT
  set g₀ := (CentralElementAtPlace V₀ tu (-n) : Fam ka K k) * g with hg₀def
  have hg₀ : IsAdelicFamily g₀ := hT₀.1
  have hdg₀ : IsDeg g₀ r := by
    have := isDeg_mul_add₂ (isDeg_centralElementAtPlace V₀ tu htu (-n) (k := k)) hdd
    convert this using 1
    rw [hEdef] at hdr
    linear_combination (-1 : ℤ) * hdr
  have hφ₀ := cuspForm_central_translate V₀ tu n hφ
  have hback : (CentralElementAtPlace V₀ tu n : Fam ka K k) * g₀ = g := by
    rw [hg₀def, ← mul_assoc, centralElementAtPlace_add, add_neg_cancel, centralElementAtPlace_zero, one_mul]
  have heq := equivalence_adelic_doubleCoset (hG.2.2 N hφ.1).1
  set c : Cls N k := Quot.mk _ g₀ with hcdef
  have hrel : ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g₀ = cst γ * Quot.out c * h :=
    (heq.eqvGen_iff).1 (Quot.eqvGen_exact (Quot.out_eq c))
  obtain ⟨γ, h, hh, hg₀eq⟩ := hrel
  obtain ⟨γ', h', hh', hceq⟩ := heq.symm ⟨γ, h, hh, hg₀eq⟩
  have hcst : ∀ γ : GL (Fin k) K, IsAdelicFamily (cst γ : Fam ka K k) ∧ IsDeg (cst γ : Fam ka K k) 0 := hG.2.1
  have hA1 : IsAdelicFamily (cst γ' * g₀) := adelic_mul (hcst γ').1 hg₀
  have hAdc : IsAdelicFamily (Quot.out c) := by rw [hceq]; exact adelic_mul hA1 (ad_of_kn hh')
  have hdc : IsDeg (Quot.out c) r := by
    rw [hceq]
    have := isDeg_mul_add₂ (isDeg_mul_add₂ (hcst γ').2 hdg₀) (isDeg_zero_of_kn hh')
    simpa using this
  have hcC : c ∈ C := by
    refine ⟨hAdc, ⟨r, hr0, hrE, hdc⟩, ⟨_, hφ₀, ?_⟩⟩
    have e1 := hφ₀.2.2.1 _ h' hA1 hh'
    have e2 := hφ₀.2.1 g₀ hg₀ γ'
    beta_reduce at e1 e2 ⊢
    rw [hceq, e1, e2, hback]
    exact hφg
  have hT₁ : Tri (cst γ * Quot.out c * h) _ := hg₀eq ▸ hT₀
  have hb := hn₁ c hcC γ _ j (triangular_of_mul_congruenceSubgroup (adelic_mul (hcst γ).1 hAdc) hh hT₁)
  rw [partialDegree_add_single V₀ (-n) D hj] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg k)
  have hjr : (j : ℤ) * r ≤ k * E := mul_le_mul (by exact_mod_cast hj) hrE.le hr0 (Int.natCast_nonneg k)
  have hjd : (j : ℤ) * d = j * (k * (V₀.deg : ℤ) * n + r) := congrArg _ hdr
  linarith
end PadicSections.G.FunctionFieldLanglands.B2
