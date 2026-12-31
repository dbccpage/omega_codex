import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.MatrixEntrySizes
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.LatticePointCounting
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix
namespace ArtinGaloisProofs.AutomorphicKernelBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem chi_ex : Nonempty (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct k →ₐ[ℝ] ℂ) := by
  rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ k with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · exact ⟨(Algebra.ofId ℝ ℂ).comp ((Pi.evalAlgHom ℝ (fun _ => ℝ) w).comp (AlgHom.fst ℝ _ _))⟩
  · exact ⟨(Pi.evalAlgHom ℝ (fun _ => ℂ) w).comp (AlgHom.snd ℝ _ _)⟩

theorem ent_le (w : InfinitePlace k) (x : RamanujanSelberg.G k r) (i j : Fin r) : ‖RamanujanSelberg.evI w (x.val i j)‖ ≤ mx w x :=
  (Finset.single_le_sum (f := fun j => ‖RamanujanSelberg.evI w (x.val i j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖RamanujanSelberg.evI w (x.val i j)‖) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem exists_entrySize_le_of_isCompact {C : Set (RamanujanSelberg.G k r)} (hC : IsCompact C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C, ∀ w, mx w x ≤ B := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (f := fun x => ∑ w, mx w x)
    (continuous_finsetSum _ fun w _ => continuous_entrySize w).continuousOn
  refine ⟨|B|, abs_nonneg _, fun x hx w => ?_⟩
  have h1 := hB x hx
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun w _ => entrySize_nonneg w x)] at h1
  exact (Finset.single_le_sum (fun w _ => entrySize_nonneg w x) (Finset.mem_univ w)).trans (h1.trans (le_abs_self _))

theorem finite_GQ_mem_of_isCompact : ∀ C : Set (RamanujanSelberg.G k r), IsCompact C → {a : RationalGeneralLinear k r | (a : RamanujanSelberg.G k r) ∈ C}.Finite := by
  intro C hC
  obtain ⟨χ⟩ := chi_ex (k := k)
  obtain ⟨B, B0, hB⟩ := exists_entrySize_le_of_isCompact hC
  obtain ⟨c, p, c0, h⟩ := LocalHarmonicAnalysis.FlathNumberField.card_rational_points_le_pow (LocalHarmonicAnalysis.FlathNumberField.adK χ) (ι := Fin r) (hC.image continuous_finitePart₄)
  have hS := (h (max B 1) (le_max_right _ _) {γ | ιQ γ ∈ C} fun γ hγ =>
    ⟨norm_archimedeanMatrix_rational_le χ γ (B0.trans (le_max_left _ _)) fun w i j => by
      rw [← ev_rat]; exact ((ent_le w _ i j).trans (hB _ hγ w)).trans (le_max_left _ _),
     by rw [finitePart_rational₂]; exact ⟨_, hγ, rfl⟩⟩).1
  refine (hS.image fun γ => (⟨ιQ γ, γ, rfl⟩ : RationalGeneralLinear k r)).subset fun a ha => ?_
  obtain ⟨γ, hγ⟩ := a.2
  exact ⟨γ, by show ιQ γ ∈ C; rw [hγ]; exact ha, Subtype.ext hγ⟩

theorem cnt_bd [IsTotallyComplex k] {Ω K : Set (RamanujanSelberg.G k r)} (hΩ : IsCompact Ω) (hK : IsCompact K) :
    ∃ c : ℝ, ∃ p : ℕ, 0 ≤ c ∧ ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g →
      (cnt (RationalGeneralLinear k r) (ConjugatedQuotientSet (a * g * b) K) : ℝ) ≤ c * htI g ^ p := by
  obtain ⟨χ⟩ := chi_ex (k := k)
  have hK₂ : IsCompact ((fun p : RamanujanSelberg.G k r × (RamanujanSelberg.G k r × RamanujanSelberg.G k r) => p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) ''
      (Ω ×ˢ (K ×ˢ K))) := (hΩ.prod (hK.prod hK)).image (by fun_prop)
  have hpf := continuous_finitePart₄ (k := k) (r := r)
  have hKf := (hΩ.prod hK₂).image (show Continuous fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r =>
    pf k r p.1 * pf k r p.2 * (pf k r p.1)⁻¹ by fun_prop)
  obtain ⟨B1, B10, hB1⟩ := exists_entrySize_le_of_isCompact hΩ
  obtain ⟨B2, B20, hB2⟩ := exists_entrySize_le_of_isCompact (hΩ.image continuous_inv)
  obtain ⟨B3, B30, hB3⟩ := exists_entrySize_le_of_isCompact hK₂
  obtain ⟨c, p, c0, h⟩ := LocalHarmonicAnalysis.FlathNumberField.card_rational_points_le_pow (LocalHarmonicAnalysis.FlathNumberField.adK χ) (ι := Fin r) hKf
  refine ⟨c * (B1 * B3 * B2 + 1) ^ p, 2 * p, by positivity, fun a ha b hb g hg => ?_⟩
  have H1 : 1 ≤ htI g := one_le_ht g
  have H0 : 0 ≤ htI g := zero_le_one.trans H1
  have T1 : 1 ≤ (B1 * B3 * B2 + 1) * htI g ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg (mul_nonneg B10 B30) B20]) (one_le_pow₀ H1)
  have hmem : ∀ γ ∈ {γ : GL (Fin r) k | ιQ γ ∈ ConjugatedQuotientSet (a * g * b) K},
      ‖LocalHarmonicAnalysis.FlathNumberField.matL ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ)‖ ≤ (B1 * B3 * B2 + 1) * htI g ^ 2 ∧
        LocalHarmonicAnalysis.FlathNumberField.pF ((LocalHarmonicAnalysis.FlathNumberField.adK χ).rat γ) ∈ (fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r =>
          pf k r p.1 * pf k r p.2 * (pf k r p.1)⁻¹) '' (Ω ×ˢ ((fun p : RamanujanSelberg.G k r × (RamanujanSelberg.G k r × RamanujanSelberg.G k r) =>
            p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) '' (Ω ×ˢ (K ×ˢ K)))) := by
    intro γ hγ
    obtain ⟨⟨c1, d1⟩, ⟨hc1, hd1⟩, he⟩ := hγ
    have hc' : b * (c1 * d1⁻¹) * b⁻¹ ∈ (fun p : RamanujanSelberg.G k r × (RamanujanSelberg.G k r × RamanujanSelberg.G k r) =>
        p.1 * (p.2.1 * p.2.2⁻¹) * p.1⁻¹) '' (Ω ×ˢ (K ×ˢ K)) := ⟨(b, (c1, d1)), ⟨hb, hc1, hd1⟩, rfl⟩
    have eq : ιQ γ = a * g * (b * (c1 * d1⁻¹) * b⁻¹) * g⁻¹ * a⁻¹ := by
      rw [← he]; simp only; group
    constructor
    · refine norm_archimedeanMatrix_rational_le χ γ (by positivity) fun w i j => ?_
      rw [← ev_rat]
      set c' := b * (c1 * d1⁻¹) * b⁻¹
      have hA := hB1 a ha w
      have hG := (mx_le_htI_and_mx_inv_le_htI w g).1
      have hC := hB3 c' hc' w
      have hGi := (mx_le_htI_and_mx_inv_le_htI w g).2
      have hAi := hB2 a⁻¹ ⟨a, ha, rfl⟩ w
      have n1 := entrySize_nonneg w a
      have n2 := entrySize_nonneg w g
      have n3 := entrySize_nonneg w c'
      have n4 := entrySize_nonneg w g⁻¹
      have n5 := entrySize_nonneg w a⁻¹
      calc ‖RamanujanSelberg.evI w ((ιQ γ).val i j)‖ ≤ mx w (ιQ γ) := ent_le w _ i j
        _ ≤ mx w a * mx w g * mx w c' * mx w g⁻¹ * mx w a⁻¹ := by
          rw [eq]
          refine (entrySize_mul_le w _ _).trans (mul_le_mul_of_nonneg_right ?_ n5)
          refine (entrySize_mul_le w _ _).trans (mul_le_mul_of_nonneg_right ?_ n4)
          refine (entrySize_mul_le w _ _).trans (mul_le_mul_of_nonneg_right ?_ n3)
          exact entrySize_mul_le w _ _
        _ ≤ B1 * htI g * B3 * htI g * B2 := by gcongr
        _ = (B1 * B3 * B2) * htI g ^ 2 := by ring
        _ ≤ (B1 * B3 * B2 + 1) * htI g ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [finitePart_rational₂, eq]
      refine ⟨(a, b * (c1 * d1⁻¹) * b⁻¹), ⟨ha, hc'⟩, ?_⟩
      simp only [map_mul, map_inv, finitePart_eq_one_of_archimedean hg]
      group
  obtain ⟨hfS, hcS⟩ := h _ T1 _ hmem
  have hsub : {x : RationalGeneralLinear k r | (x : RamanujanSelberg.G k r) ∈ ConjugatedQuotientSet (a * g * b) K} ⊆
      (fun γ => (⟨ιQ γ, γ, rfl⟩ : RationalGeneralLinear k r)) '' {γ : GL (Fin r) k | ιQ γ ∈ ConjugatedQuotientSet (a * g * b) K} := fun x hx => by
    obtain ⟨γ, hγ⟩ := x.2
    exact ⟨γ, by show ιQ γ ∈ ConjugatedQuotientSet (a * g * b) K; rw [hγ]; exact hx, Subtype.ext hγ⟩
  calc (cnt (RationalGeneralLinear k r) (ConjugatedQuotientSet (a * g * b) K) : ℝ) ≤ ({γ : GL (Fin r) k | ιQ γ ∈ ConjugatedQuotientSet (a * g * b) K}.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub (hfS.image _)).trans (Set.ncard_image_le hfS)
    _ ≤ c * ((B1 * B3 * B2 + 1) * htI g ^ 2) ^ p := hcS
    _ = c * (B1 * B3 * B2 + 1) ^ p * htI g ^ (2 * p) := by rw [mul_pow, ← pow_mul]; ring

end ArtinGaloisProofs.AutomorphicKernelBound
