import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.EqualRankIntegrands
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.ConductorOfProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
section
open Matrix Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.LittlewoodOddColumns
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
variable {n : ℕ}
def cc {n : ℕ} (μ : Fin n → ℤ) : ℤ := ∑ i, μ i - 2 * ev2 μ
theorem ev2_castSucc_add_last (μ : Fin (n + 1) → ℤ) :
    ev2 μ = ev2 (fun i : Fin n => μ i.castSucc) + if Odd n then μ (Fin.last n) else 0 := by
  simp only [ev2, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp
theorem cc_step (μ : Fin (n + 1) → ℤ) :
    cc μ = cc (fun i : Fin n => μ i.castSucc) + if Odd n then - μ (Fin.last n) else μ (Fin.last n) := by
  simp only [cc]
  rw [ev2_castSucc_add_last, Fin.sum_univ_castSucc]
  split_ifs <;> ring
theorem ev2_add_one : ∀ (n : ℕ) (μ : Fin n → ℤ), ev2 (fun i => μ i + 1) = ev2 μ + (n / 2 : ℕ) := by
  intro n
  induction n with
  | zero => intro μ; simp [ev2]
  | succ n ih =>
    intro μ
    rw [ev2_castSucc_add_last, ev2_castSucc_add_last μ, ih]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [if_neg (by simp), if_neg (by simp)]
      push_cast; omega
    · rw [if_pos (by simp), if_pos (by simp)]
      push_cast; omega
theorem cc_add (μ : Fin n → ℤ) : cc (fun i => μ i + 1) = cc μ + (n % 2 : ℕ) := by
  simp only [cc]
  rw [ev2_add_one, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; omega
theorem ev2_nonneg_of_dominant (μ : Dom n) : 0 ≤ ev2 μ.1 := Finset.sum_nonneg fun i _ => Dom.nonneg μ i
theorem cc_nn' : ∀ (n : ℕ) (μ : Fin n → ℤ), Antitone μ → (∀ i, 0 ≤ μ i) →
    (Even n → 0 ≤ cc μ) ∧ (Odd n → ∀ m, (∀ i, m ≤ μ i) → m ≤ cc μ) := by
  intro n
  induction n with
  | zero => intro μ _ _; exact ⟨fun _ => by simp [cc, ev2], fun h => by simp at h⟩
  | succ n ih =>
    intro μ a p
    have := ih (fun i => μ i.castSucc) (fun i j l => a (Fin.castSucc_le_castSucc_iff.2 l)) (fun i => p _)
    rw [cc_step]
    refine ⟨fun e => ?_, fun o m hm => ?_⟩
    · have o : Odd n := by
        rcases Nat.even_or_odd n with h | h
        · exact absurd e (by simpa [Nat.even_add_one] using h)
        · exact h
      rw [if_pos o]
      have := this.2 o (μ (Fin.last n)) fun i => a (Fin.le_last _)
      omega
    · have e : ¬ Odd n := by
        intro h
        exact (Nat.not_even_iff_odd.2 o) (by simpa [Nat.even_add_one] using h)
      rw [if_neg e]
      have := this.1 (Nat.not_odd_iff_even.1 e)
      have := hm (Fin.last n)
      omega
theorem cc_nn (μ : Dom n) : 0 ≤ cc μ.1 := by
  have := cc_nn' n μ.1 μ.2.1 (Dom.nonneg μ)
  rcases Nat.even_or_odd n with h | h
  · exact this.1 h
  · exact this.2 h 0 (Dom.nonneg μ)
theorem sum_eq (μ : Fin n → ℤ) : ∑ i, μ i = cc μ + 2 * ev2 μ := by simp [cc]
theorem pw {A B r : ℝ} (A0 : 0 < A) (B0 : 0 < B) (hA : A ≤ r) (hB : B ≤ r) (μ : Dom n) :
    A ^ cc μ.1 * B ^ (2 * ev2 μ.1) ≤ r ^ ∑ i, μ.1 i := by
  have r0 : 0 < r := A0.trans_le hA
  rw [sum_eq, zpow_add₀ r0.ne']
  have c := cc_nn μ
  have e := ev2_nonneg_of_dominant μ
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le c
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * ev2 μ.1 by omega)
  rw [ha, hb, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ A0.le hA _) (pow_le_pow_left₀ B0.le hB _) (by positivity) (by positivity)
def LittlewoodDenominator₂ {n : ℕ} (t : ℂ) (y : Fin n → ℂ) : ℂ := (∏ i, (1 - t * y i)) * PairDenominator y
theorem DT_eq_mul_DT_succAbove (t : ℂ) (y : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    LittlewoodDenominator₂ t y = ((1 - t * y k) * ∏ l, (1 - y k * y (k.succAbove l))) * LittlewoodDenominator₂ t (fun l => y (k.succAbove l)) := by
  rw [LittlewoodDenominator₂, LittlewoodDenominator₂, pairDenominator_succAbove n y k, Fin.prod_univ_succAbove _ k]; ring
theorem DT_ne_zero_of_norm_lt_one {t : ℂ} {y : Fin n → ℂ} (h1 : ∀ i, ‖y i‖ < 1) (h2 : ∀ i, ‖t * y i‖ < 1) : LittlewoodDenominator₂ t y ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => one_sub_ne (h2 i)) (prod_ne_zero_iff.2 fun i _ =>
    prod_ne_zero_iff.2 fun j _ => one_sub_ne (by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1 i) (h1 j).le))
theorem lagrange_identity_parameter (t : ℂ) {y : Fin (n + 1) → ℂ} (h : Function.Injective y) (h0 : ∀ i, y i ≠ 0) (h1 : ∀ i, y i ≠ -1)
    (h2 : ∀ i, y i ≠ 1) :
    ∑ k, (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * ((1 - t * y k) * ∏ l, (1 - y k * y (k.succAbove l))) =
      1 - (∏ i, y i) * t ^ ((n + 1) % 2) := by
  have a := lag h h0 h1
  have b := lag (y := fun i => - y i) (fun i j e => h (neg_injective e)) (fun i => neg_ne_zero.2 (h0 i))
    (fun i e => h2 i (neg_injective (by simpa using e)))
  have pe : ∀ (w : Fin (n + 1) → ℂ) (k : Fin (n + 1)), PP w k = ∏ l, (w k - w (k.succAbove l)) := fun w k => by
    rw [PP, ← filter_ne', prod_filter, Fin.prod_univ_succAbove _ k]
    simp [Fin.succAbove_ne]
  have pn : ∀ (m : ℕ) (g : Fin m → ℂ), ∏ l, - g l = (-1) ^ m * ∏ l, g l := fun m g => by
    rw [show (-1 : ℂ) ^ m = ∏ _i : Fin m, (-1 : ℂ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  have ep : ∀ k : Fin (n + 1), PP (fun i => - y i) k = (-1) ^ n * PP y k := fun k => by
    rw [pe, pe, show (-1 : ℂ) ^ n = ∏ _i : Fin n, (-1 : ℂ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  have s0 : ((-1 : ℂ) ^ n) ≠ 0 := by simp
  have e : ∀ k : Fin (n + 1), (-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * ((1 - t * y k) * ∏ l, (1 - y k * y (k.succAbove l))) =
      (1 + t) / 2 * ((-1) ^ n * (∏ l, y (k.succAbove l)) / PP y k * ((1 - y k) * ∏ l, (1 - y k * y (k.succAbove l)))) +
      (1 - t) / 2 * ((-1) ^ n * (∏ l, - y (k.succAbove l)) / PP (fun i => - y i) k *
        ((1 - - y k) * ∏ l, (1 - - y k * - y (k.succAbove l)))) := fun k => by
    have := PP_ne_zero_of_injective h k
    rw [ep, pn]
    simp only [neg_mul_neg]
    field_simp
    ring
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← mul_sum, ← mul_sum, a, b, pn]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul]
    simp
    ring
  · have o : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; simp
    rw [show (2 * m + 1 + 1) % 2 = 0 by omega, o]
    simp
    ring
end CyclicBaseChange.BumpFriedbergIntegral.LittlewoodOddColumns
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergArchimedean
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
theorem ent_J (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) (i j : Fin k) :
    ent (InfiniteBlockEmbedding σ h h') i j = ((BlockEmbedding σ (jG ((h, 1) : G K a)) (jG ((h', 1) : G K b))).val i j).1 :=
  (adelicMatrix_entry_fst (LocalHarmonicAnalysis.FlathNumberField.tG (BlockEmbedding σ (jG ((h, 1) : G K a)) (jG ((h', 1) : G K b)))) i j).symm.trans (by rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
theorem blockEmbedding_apply {A : Type} [CommRing A] (σ : Fin a ⊕ Fin b ≃ Fin k) (g : GL (Fin a) A) (g' : GL (Fin b) A) (x y) :
    (BlockEmbedding σ g g').val (σ x) (σ y) = fromBlocks g.val 0 0 g'.val x y := by
  simp [BlockEmbedding, reindex_apply, submatrix_apply]
theorem infiniteBlockEmbedding_inl_inl (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) (i j) :
    ent (InfiniteBlockEmbedding σ h h') (σ (.inl i)) (σ (.inl j)) = ent h i j := by
  rw [ent_J, blockEmbedding_apply, fromBlocks_apply₁₁]; exact adelicMatrix_entry_fst ((h, 1) : G K a) i j
theorem infiniteBlockEmbedding_inr_inr (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) (i j) :
    ent (InfiniteBlockEmbedding σ h h') (σ (.inr i)) (σ (.inr j)) = ent h' i j := by
  rw [ent_J, blockEmbedding_apply, fromBlocks_apply₂₂]; exact adelicMatrix_entry_fst ((h', 1) : G K b) i j
theorem ent_lr (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) (i j) :
    ent (InfiniteBlockEmbedding σ h h') (σ (.inl i)) (σ (.inr j)) = 0 := by
  rw [ent_J, blockEmbedding_apply, fromBlocks_apply₁₂]; rfl
theorem infiniteBlockEmbedding_inr_inl (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) (i j) :
    ent (InfiniteBlockEmbedding σ h h') (σ (.inr i)) (σ (.inl j)) = 0 := by
  rw [ent_J, blockEmbedding_apply, fromBlocks_apply₂₁]; rfl
theorem Dg_JI_of_Dg (σ : Fin a ⊕ Fin b ≃ Fin k) {h : ArchimedeanGL₃ K a} {h' : ArchimedeanGL₃ K b} (d : IsDiagonalElement₃ h) (d' : IsDiagonalElement₃ h') : IsDiagonalElement₃ (InfiniteBlockEmbedding σ h h') := fun i j e => by
  obtain ⟨x, rfl⟩ := σ.surjective i
  obtain ⟨y, rfl⟩ := σ.surjective j
  rcases x with x | x <;> rcases y with y | y
  · rw [infiniteBlockEmbedding_inl_inl]; exact d x y fun z => e (by rw [z])
  · exact ent_lr σ h h' x y
  · exact infiniteBlockEmbedding_inr_inl σ h h' x y
  · rw [infiniteBlockEmbedding_inr_inr]; exact d' x y fun z => e (by rw [z])
theorem one_inj {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {R : Type} [Semiring R] (e : ι → κ) (he : Function.Injective e) (i j : ι) :
    (1 : Matrix κ κ R) (e i) (e j) = (1 : Matrix ι ι R) i j := by
  by_cases x : i = j
  · subst x; rw [one_apply_eq, one_apply_eq]
  · rw [one_apply_ne x, one_apply_ne fun z => x (he z)]
def NP (u : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) : Prop := IsArchimedeanUnitriangular u.1 ∧ IsArchimedeanUnitriangular u.2
theorem NP_mul_of_NP {u v : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b} (x : NP u) (y : NP v) : NP (u * v) := ⟨inN_mul x.1 y.1, inN_mul x.2 y.2⟩
section main
variable {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (hG : CmG)
include hσ
theorem N_of {s : ArchimedeanGL₃ K a} {s' : ArchimedeanGL₃ K b} (h : IsArchimedeanUnitriangular (InfiniteBlockEmbedding σ s s')) : IsArchimedeanUnitriangular s ∧ IsArchimedeanUnitriangular s' := by
  refine ⟨inN_iff_entries.2 fun i j l => ?_, inN_iff_entries.2 fun i j l => ?_⟩
  · have m : σ (.inl j) ≤ σ (.inl i) := by
      have := hσ.1 i; have := hσ.1 j; have : j.val ≤ i.val := l
      exact Fin.le_def.2 (by omega)
    have := inN_iff_entries.1 h _ _ m
    rw [infiniteBlockEmbedding_inl_inl, one_inj (fun i => σ (.inl i)) (fun x y z => Sum.inl_injective (σ.injective z))] at this
    exact this
  · have m : σ (.inr j) ≤ σ (.inr i) := by
      have := hσ.2 i; have := hσ.2 j; have : j.val ≤ i.val := l
      exact Fin.le_def.2 (by omega)
    have := inN_iff_entries.1 h _ _ m
    rw [infiniteBlockEmbedding_inr_inr, one_inj (fun i => σ (.inr i)) (fun x y z => Sum.inr_injective (σ.injective z))] at this
    exact this
include hG
theorem J_mul (h h₁ : ArchimedeanGL₃ K a) (h' h₁' : ArchimedeanGL₃ K b) : InfiniteBlockEmbedding σ (h * h₁) (h' * h₁') = InfiniteBlockEmbedding σ h h' * InfiniteBlockEmbedding σ h₁ h₁' := by
  have e : ((h * h₁, 1) : G K a) = (h, 1) * (h₁, 1) := Prod.ext rfl (mul_one 1).symm
  have e' : ((h' * h₁', 1) : G K b) = (h', 1) * (h₁', 1) := Prod.ext rfl (mul_one 1).symm
  rw [InfiniteBlockEmbedding, e, e', (hG K a b k σ hσ).2.1]; rfl
def BlockEmbeddingHom : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b →* ArchimedeanGL₃ K k := MonoidHom.mk' (fun p => InfiniteBlockEmbedding σ p.1 p.2) fun p q => J_mul hσ hG p.1 q.1 p.2 q.2
theorem JH_apply_eq_JI (p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) : BlockEmbeddingHom hσ hG p = InfiniteBlockEmbedding σ p.1 p.2 := rfl
theorem continuous_infiniteBlockEmbedding : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => InfiniteBlockEmbedding σ p.1 p.2 := by
  have c : Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2 := (hG K a b k σ hσ).1
  have c₁ : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((p.1, 1) : G K a) := continuous_fst.prodMk continuous_const
  have c₂ : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((p.2, 1) : G K b) := continuous_snd.prodMk continuous_const
  have c₃ : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => AdelicBlockEmbedding σ ((p.1, 1) : G K a) ((p.2, 1) : G K b) :=
    c.comp (f := fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => (((p.1, 1) : G K a), ((p.2, 1) : G K b))) (c₁.prodMk c₂)
  exact continuous_fst.comp c₃
theorem J_cont : Continuous (BlockEmbeddingHom hσ hG : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ArchimedeanGL₃ K k) := continuous_infiniteBlockEmbedding hσ hG
theorem J_N {u : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b} (h : NP u) : IsArchimedeanUnitriangular (BlockEmbeddingHom hσ hG u) ∧ cb true (BlockEmbeddingHom hσ hG u) = 1 :=
  (hG K a b k σ hσ).2.2.2.2.2.2.2.1 u.1 u.2 h.1 h.2
theorem blockEmbeddingHom_compact_mod_unipotent {Q : Set (ArchimedeanGL₃ K k)} (hQ : IsCompact Q) : ∃ C : Set (ArchimedeanGL₃ K a × ArchimedeanGL₃ K b), IsCompact C ∧
    ∀ p u, IsArchimedeanUnitriangular u → ∀ ρ ∈ Q, BlockEmbeddingHom hσ hG p = u * ρ → ∃ u₀, NP u₀ ∧ ∃ c ∈ C, p = u₀ * c := by
  have cK := ((isCompact_archimedeanMaximalCompact (K := K) (n := a)).prod (isCompact_archimedeanMaximalCompact (K := K) (n := b))).image (J_cont hσ hG)
  have cQ := hQ.mul cK
  let F : ArchimedeanGL₃ K k → ℝ := fun c => ∑ i, ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖)
  have cF : Continuous F := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (ent_cont i j).norm.add ((ent_cont i j).comp continuous_inv).norm
  obtain ⟨M, hM⟩ := cQ.exists_bound_of_continuousOn cF.continuousOn
  have bd : ∀ c ∈ Q * BlockEmbeddingHom hσ hG '' (ArchimedeanMaximalCompact₂ K a ×ˢ ArchimedeanMaximalCompact₂ K b), ∀ i j, ‖ent c i j‖ ≤ |M| ∧ ‖ent c⁻¹ i j‖ ≤ |M| := fun c hc i j => by
    have nn : ∀ i j, 0 ≤ ‖ent c i j‖ + ‖ent c⁻¹ i j‖ := fun i j => by positivity
    have a1 : ‖ent c i j‖ + ‖ent c⁻¹ i j‖ ≤ ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖) :=
      Finset.single_le_sum (f := fun j => ‖ent c i j‖ + ‖ent c⁻¹ i j‖) (fun j _ => nn i j) (Finset.mem_univ j)
    have a2 : ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖) ≤ F c :=
      Finset.single_le_sum (f := fun i => ∑ j, (‖ent c i j‖ + ‖ent c⁻¹ i j‖))
        (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ i)
    have a3 : F c ≤ |M| := (le_abs_self _).trans ((hM c hc).trans (le_abs_self _))
    have := norm_nonneg (ent c i j)
    have := norm_nonneg (ent c⁻¹ i j)
    constructor <;> linarith
  refine ⟨(BoundedEntriesBox K a |M| ×ˢ BoundedEntriesBox K b |M|) * (ArchimedeanMaximalCompact₂ K a ×ˢ ArchimedeanMaximalCompact₂ K b)⁻¹, ((isCompact_boundedEntriesBox _).prod (isCompact_boundedEntriesBox _)).mul (isCompact_archimedeanMaximalCompact.prod isCompact_archimedeanMaximalCompact).inv,
    fun p u hu ρ hρ e => ?_⟩
  obtain ⟨k₁, hk₁, v₁, a₁, hv₁, ha₁, ha₁', e₁⟩ := exists_mul_compact_eq_unipotent_mul_diagonal p.1
  obtain ⟨k₂, hk₂, v₂, a₂, hv₂, ha₂, ha₂', e₂⟩ := exists_mul_compact_eq_unipotent_mul_diagonal p.2
  let kk : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b := (k₁, k₂)
  let v₀ : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b := (v₁, v₂)
  let aa : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b := (a₁, a₂)
  have e₀ : p * kk = v₀ * aa := Prod.ext e₁ e₂
  have hv₀ : NP v₀ := ⟨hv₁, hv₂⟩
  let c := ρ * BlockEmbeddingHom hσ hG kk
  have hc : c ∈ Q * BlockEmbeddingHom hσ hG '' (ArchimedeanMaximalCompact₂ K a ×ˢ ArchimedeanMaximalCompact₂ K b) := Set.mul_mem_mul hρ ⟨kk, ⟨hk₁, hk₂⟩, rfl⟩
  let w := u⁻¹ * BlockEmbeddingHom hσ hG v₀
  have hw : IsArchimedeanUnitriangular w := inN_mul (inN_inv hu) (J_N hσ hG hv₀).1
  have ec : c = w * BlockEmbeddingHom hσ hG aa := by
    have := congrArg (BlockEmbeddingHom hσ hG) e₀
    rw [map_mul, map_mul, e] at this
    simp only [c, w, mul_assoc]
    rw [← this]; group
  have ec' : c⁻¹ = BlockEmbeddingHom hσ hG aa⁻¹ * w⁻¹ := by rw [ec, _root_.mul_inv_rev, map_inv]
  have b1 : ∀ i, ent c i i = ent (InfiniteBlockEmbedding σ a₁ a₂) i i := fun i => by
    rw [ec]; exact diag_unipotent_mul_diagonal hw (Dg_JI_of_Dg σ ha₁ ha₂) i
  have b2 : ∀ i, ent c⁻¹ i i = ent (InfiniteBlockEmbedding σ a₁⁻¹ a₂⁻¹) i i := fun i => by
    rw [ec']; exact diag_diagonal_mul_unipotent (inN_inv hw) (Dg_JI_of_Dg σ ha₁' ha₂') i
  have m1 : a₁ ∈ BoundedEntriesBox K a |M| := mem_boundedEntriesBox fun i j => by
    by_cases x : i = j
    · subst x
      have := bd c hc (σ (.inl i)) (σ (.inl i))
      rw [b1, b2, infiniteBlockEmbedding_inl_inl, infiniteBlockEmbedding_inl_inl] at this
      exact this
    · rw [ha₁ i j x, ha₁' i j x, norm_zero]; exact ⟨abs_nonneg _, abs_nonneg _⟩
  have m2 : a₂ ∈ BoundedEntriesBox K b |M| := mem_boundedEntriesBox fun i j => by
    by_cases x : i = j
    · subst x
      have := bd c hc (σ (.inr i)) (σ (.inr i))
      rw [b1, b2, infiniteBlockEmbedding_inr_inr, infiniteBlockEmbedding_inr_inr] at this
      exact this
    · rw [ha₂ i j x, ha₂' i j x, norm_zero]; exact ⟨abs_nonneg _, abs_nonneg _⟩
  refine ⟨v₀, hv₀, aa * kk⁻¹, Set.mul_mem_mul ⟨m1, m2⟩ (Set.inv_mem_inv.2 ⟨hk₁, hk₂⟩), ?_⟩
  rw [← mul_assoc, ← e₀]; group
theorem blockEmbeddingHom_nhds_mod_unipotent {O : Set (ArchimedeanGL₃ K a × ArchimedeanGL₃ K b)} (hO : O ∈ 𝓝 (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b)) {Q : Set (ArchimedeanGL₃ K k)} (hQ : IsCompact Q) :
    ∃ V ∈ 𝓝 (1 : ArchimedeanGL₃ K k), ∀ p u, IsArchimedeanUnitriangular u → ∀ ρ ∈ Q ∩ V, BlockEmbeddingHom hσ hG p = u * ρ → ∃ u₀, NP u₀ ∧ ∃ o ∈ O, p = u₀ * o := by
  obtain ⟨C, cC, hAC⟩ := blockEmbeddingHom_compact_mod_unipotent hσ hG hQ
  let Sat : Set (ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) := {u | NP u} * interior O
  have oS : IsOpen Sat := isOpen_interior.mul_left
  have cS := (cC.diff oS).image (J_cont hσ hG)
  have sub : BlockEmbeddingHom hσ hG '' (C \ Sat) ⊆ {u : ArchimedeanGL₃ K k | IsArchimedeanUnitriangular u}ᶜ := by
    rintro _ ⟨s, ⟨-, hs⟩, rfl⟩ hN
    exact hs ⟨s, N_of hσ hN, 1, mem_interior_iff_mem_nhds.2 hO, mul_one s⟩
  obtain ⟨V, hV, hV2⟩ := compact_open_separated_mul_right cS isClosed_setOf_inN.isOpen_compl sub
  refine ⟨V⁻¹, inv_mem_nhds_one _ hV, fun p u hu ρ hρ e => ?_⟩
  obtain ⟨u₀, hu₀, c, hc, rfl⟩ := hAC p u hu ρ hρ.1 e
  by_cases x : c ∈ Sat
  · obtain ⟨u₁, hu₁, o, ho, rfl⟩ := x
    exact ⟨u₀ * u₁, NP_mul_of_NP hu₀ hu₁, o, interior_subset ho, (mul_assoc _ _ _).symm⟩
  · exfalso
    have m := hV2 (Set.mul_mem_mul ⟨c, ⟨hc, x⟩, rfl⟩ (Set.mem_inv.1 hρ.2))
    apply m
    have : BlockEmbeddingHom hσ hG c * ρ⁻¹ = (BlockEmbeddingHom hσ hG u₀)⁻¹ * u := by
      rw [map_mul] at e
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e]; group
    rw [this]
    exact inN_mul (inN_inv (J_N hσ hG hu₀).1) hu
end main
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergArchimedean
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergArchimedean
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.ArchimedeanIwasawa
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one archimedeanAbsDet_unipotent_mul archimedeanAbsDet_pos continuous_archimedeanAbsDet₂ cpow_cont diff_exp sat' archimedeanAbsDet_cpow_eq_exp log_bd)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
theorem secondCountableTopology_infiniteGL (n : ℕ) : SecondCountableTopology (ArchimedeanGL₃ K n) := by
  have i1 : SecondCountableTopology (GL (Fin n) ℝ) := SymplecticTransfer.glSecondCountable
  have i2 : SecondCountableTopology (GL (Fin n) ℂ) := SymplecticTransfer.glSecondCountable
  infer_instance
theorem omP : OpensMeasurableSpace (ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) := by
  have i1 := secondCountableTopology_infiniteGL (K := K) a
  have i2 := secondCountableTopology_infiniteGL (K := K) b
  infer_instance
theorem aestronglyMeasurable_pair_of_continuous {ν : Measure (ArchimedeanGL₃ K a × ArchimedeanGL₃ K b)} {g : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ} (hc : Continuous g) : AEStronglyMeasurable g ν := by
  have i1 := secondCountableTopology_infiniteGL (K := K) a
  have i2 := secondCountableTopology_infiniteGL (K := K) b
  have i3 := omP (K := K) (a := a) (b := b)
  exact hc.aestronglyMeasurable
theorem integrable_prod_of_support_saturation {ν : Measure (ArchimedeanGL₃ K a)} {ν' : Measure (ArchimedeanGL₃ K b)} [SFinite ν'] {C : Set (ArchimedeanGL₃ K a)} {C' : Set (ArchimedeanGL₃ K b)}
    (hC : IsCompact C) (hC' : IsCompact C') (h1 : ν (sat' C) < ∞) (h2 : ν' (sat' C') < ∞) {g : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ}
    (hc : Continuous g) (hN : ∀ u, NP u → ∀ x, ‖g (u * x)‖ = ‖g x‖) (hs : ∀ x, g x ≠ 0 → x ∈ sat' C ×ˢ sat' C') :
    Integrable g (ν.prod ν') := by
  obtain ⟨M, hM⟩ := (hC.prod hC').exists_bound_of_continuousOn hc.continuousOn
  let T := toMeasurable ν (sat' C) ×ˢ toMeasurable ν' (sat' C')
  have mT : MeasurableSet T := (measurableSet_toMeasurable _ _).prod (measurableSet_toMeasurable _ _)
  have ht : (ν.prod ν') T < ∞ := by
    rw [Measure.prod_prod, measure_toMeasurable, measure_toMeasurable]
    exact ENNReal.mul_lt_top h1 h2
  refine Integrable.mono' (g := T.indicator fun _ => |M|) ?_ (aestronglyMeasurable_pair_of_continuous hc) (ae_of_all _ fun x => ?_)
  · exact (integrable_indicator_iff mT).2 (integrableOn_const ht.ne)
  · by_cases e : g x = 0
    · rw [e, norm_zero]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    · have m := hs x e
      have m' : x ∈ T := ⟨subset_toMeasurable _ _ m.1, subset_toMeasurable _ _ m.2⟩
      obtain ⟨⟨u, hu, ρ, hρ, e₁⟩, ⟨u', hu', ρ', hρ', e₂⟩⟩ := m
      have ex : x = (u, u') * (ρ, ρ') := Prod.ext e₁ e₂
      rw [Set.indicator_of_mem m', ex, hN (u, u') ⟨hu, hu'⟩]
      exact (hM (ρ, ρ') ⟨hρ, hρ'⟩).trans (le_abs_self _)
theorem differentiable_and_integral_ne_zero {ν : Measure (ArchimedeanGL₃ K a)} {ν' : Measure (ArchimedeanGL₃ K b)} (hν : IsSec ν) (hν' : IsSec ν') {O₁ : Set (ArchimedeanGL₃ K a)} {O₂ : Set (ArchimedeanGL₃ K b)}
    (c₁ : IsCompact O₁) (c₂ : IsCompact O₂) {s₀ : ℂ} (hOa : ∀ x ∈ O₁, 1 / 2 ≤ adI x ∧ adI x ≤ 2)
    {g d : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ} (gc : Continuous g) (dc : Continuous d) (g1 : g 1 = 1)
    (gN : ∀ u, NP u → ∀ x, g (u * x) = g x) (dN : ∀ u, NP u → ∀ x, d (u * x) = d x)
    (hOs : ∀ x ∈ O₁ ×ˢ O₂, ‖d x * ((adI x.1 : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8)
    (key : ∀ x, g x ≠ 0 → ∃ u, NP u ∧ ∃ o ∈ O₁ ×ˢ O₂, x = u * o ∧ ∃ r : ℝ, 0 ≤ r ∧ ∃ z : ℂ, ‖z - 1‖ < 1 / 8 ∧ g o = r * z) :
    (∀ s : ℂ, Integrable (fun p => g p * d p * ((adI p.1 : ℝ) : ℂ) ^ s) (ν.prod ν')) ∧
    Differentiable ℂ (fun s : ℂ => ∫ p, g p * d p * ((adI p.1 : ℝ) : ℂ) ^ s ∂ν.prod ν') ∧
    ∫ p, g p * d p * ((adI p.1 : ℝ) : ℂ) ^ s₀ ∂ν.prod ν' ≠ 0 := by
  have := hν.1
  have := hν'.1
  obtain ⟨s1, s2, -⟩ := (RankinSelbergTheory.L1.sec K a).2 ν hν
  obtain ⟨t1, t2, -⟩ := (RankinSelbergTheory.L1.sec K b).2 ν' hν'
  have hsat : ∀ x, g x ≠ 0 → x ∈ sat' O₁ ×ˢ sat' O₂ := fun x e => by
    obtain ⟨u, hu, o, ho, rfl, -⟩ := key x e
    exact ⟨⟨u.1, hu.1, o.1, ho.1, rfl⟩, ⟨u.2, hu.2, o.2, ho.2, rfl⟩⟩
  have hb : ∀ x, g x ≠ 0 → 1 / 2 ≤ adI x.1 ∧ adI x.1 ≤ 2 := fun x e => by
    obtain ⟨u, hu, o, ho, rfl, -⟩ := key x e
    rw [Prod.fst_mul, archimedeanAbsDet_unipotent_mul hu.1]; exact hOa _ ho.1
  have cA : ∀ s : ℂ, Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((adI p.1 : ℝ) : ℂ) ^ s := fun s => (cpow_cont s).comp continuous_fst
  have Ig : Integrable g (ν.prod ν') := integrable_prod_of_support_saturation c₁ c₂ (s1 O₁ c₁) (t1 O₂ c₂) gc (fun u hu x => by rw [gN u hu]) hsat
  have Igd : Integrable (fun p => g p * d p) (ν.prod ν') :=
    integrable_prod_of_support_saturation c₁ c₂ (s1 O₁ c₁) (t1 O₂ c₂) (gc.mul dc) (fun u hu x => by rw [gN u hu, dN u hu]) fun x e => hsat x (left_ne_zero_of_mul e)
  have Is : ∀ s : ℂ, Integrable (fun p => g p * d p * ((adI p.1 : ℝ) : ℂ) ^ s) (ν.prod ν') := fun s =>
    integrable_prod_of_support_saturation c₁ c₂ (s1 O₁ c₁) (t1 O₂ c₂) ((gc.mul dc).mul (cA s)) (fun u hu x => by rw [gN u hu, dN u hu, Prod.fst_mul, archimedeanAbsDet_unipotent_mul hu.1])
      fun x e => hsat x (left_ne_zero_of_mul (left_ne_zero_of_mul e))
  refine ⟨Is, ?_, fun e0 => ?_⟩
  · have hR : ∀ x : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b, g x * d x ≠ 0 → |Real.log (adI x.1)| ≤ Real.log 2 := fun x h =>
      log_bd (hb x (left_ne_zero_of_mul h))
    have hL : Measurable fun x : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => Real.log (adI x.1) :=
      (continuous_archimedeanAbsDet₂ (K := K) (n := a)).measurable.log.comp measurable_fst
    have := diff_exp Igd hL hR
    have e : (fun s : ℂ => ∫ p, g p * d p * ((adI p.1 : ℝ) : ℂ) ^ s ∂ν.prod ν') =
        fun s : ℂ => ∫ x, g x * d x * Complex.exp (s * (Real.log (adI x.1) : ℝ)) ∂ν.prod ν' :=
      funext fun s => integral_congr_ae (ae_of_all _ fun p => by simp only [archimedeanAbsDet_cpow_eq_exp])
    rw [e]; exact this
  have low : ∀ x, 1 / 4 * ‖g x‖ ≤ (g x * d x * ((adI x.1 : ℝ) : ℂ) ^ s₀).re := fun x => by
    by_cases z0 : g x = 0
    · simp [z0]
    obtain ⟨u, hu, o, ho, rfl, r, r0, z, hz, e⟩ := key x z0
    have E : g (u * o) * d (u * o) * ((adI (u * o).1 : ℝ) : ℂ) ^ s₀ = r * (z * (d o * ((adI o.1 : ℝ) : ℂ) ^ s₀)) := by
      rw [gN u hu, dN u hu, Prod.fst_mul, archimedeanAbsDet_unipotent_mul hu.1, e]; ring
    rw [E, gN u hu, e, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]
    have h1 := re_half hz (hOs o ho)
    have h2 : ‖z‖ ≤ 2 := by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    nlinarith [norm_nonneg z]
  have p : 0 < ∫ x, ‖g x‖ ∂ν.prod ν' := by
    rw [integral_pos_iff_support_of_nonneg (fun x => norm_nonneg _) Ig.norm]
    have O' : IsOpen {x | g x ≠ 0} := isOpen_ne_fun gc continuous_const
    have m1 : ((1, 1) : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) ∈ {x | g x ≠ 0} := by
      show g 1 ≠ 0
      simp [g1]
    obtain ⟨A, B, oA, hA, oB, hB, sub⟩ := mem_nhds_prod_iff'.1 (O'.mem_nhds m1)
    have q : 0 < (ν.prod ν') (sat' A ×ˢ sat' B) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (s2 A oA ⟨1, hA⟩).ne' (t2 B oB ⟨1, hB⟩).ne'
    refine q.trans_le (measure_mono ?_)
    rintro ⟨_, _⟩ ⟨⟨u, hu, ρ, hρ, rfl⟩, ⟨u', hu', ρ', hρ', rfl⟩⟩
    have e := gN (u, u') ⟨hu, hu'⟩ (ρ, ρ')
    have n : g (ρ, ρ') ≠ 0 := sub (Set.mk_mem_prod hρ hρ')
    simp only [Function.mem_support, ne_eq, norm_eq_zero]
    rw [show ((u * ρ, u' * ρ') : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) = (u, u') * (ρ, ρ') from rfl, e]
    exact n
  have e1 : (∫ x, g x * d x * ((adI x.1 : ℝ) : ℂ) ^ s₀ ∂ν.prod ν').re = ∫ x, (g x * d x * ((adI x.1 : ℝ) : ℂ) ^ s₀).re ∂ν.prod ν' :=
    (Complex.reCLM.integral_comp_comm (Is s₀)).symm
  have e2 : ∫ x, 1 / 4 * ‖g x‖ ∂ν.prod ν' ≤ ∫ x, (g x * d x * ((adI x.1 : ℝ) : ℂ) ^ s₀).re ∂ν.prod ν' :=
    integral_mono (Ig.norm.const_mul _) (Is s₀).re low
  rw [integral_const_mul, ← e1, e0, Complex.zero_re] at e2
  linarith
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergArchimedean
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexOrder ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.ArchimedeanIwasawa BumpFriedbergArchimedean
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one archimedeanAbsDet_unipotent_mul archimedeanAbsDet_pos continuous_archimedeanAbsDet₂ cpow_cont)
theorem BumpFriedbergArchimedean.uni {K : Type} [Field K] [NumberField K] {n : ℕ} {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : SymplecticTransfer.UniT (jG ((u, 1) : G K n)) := fun a b l =>
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (hu.1 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]))
    (fun w => (hu.2 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]))
    ((SymplecticTransfer.UniT.one a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
theorem arch (hE : InterleavingExists) (hM : CmM) (hG : CmG) : Arch := by
  intro K _ _ a b k σ hσ ν ν' χ s₀ t hν hν'
  have hχ := (hG K a b k σ hσ).2.2.2.2.2.2.2.2 χ
  have c_cont : Continuous (cD χ : G K b → ℂ) := hχ.1
  have c_mul := hχ.2.1
  have c_uni := hχ.2.2.2.1
  let d : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ := fun p => cD χ ((p.2, 1) : G K b) * ((adI p.2 : ℝ) : ℂ) ^ t
  have c₀ : Continuous fun p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ((p.2, 1) : G K b) := continuous_snd.prodMk continuous_const
  have dc : Continuous d := (c_cont.comp c₀).mul ((cpow_cont t).comp continuous_snd)
  have d1 : d 1 = 1 := by
    have e1 : cD χ ((1, 1) : G K b) = 1 := c_uni _ (by
      show SymplecticTransfer.UniT (jG (1 : G K b))
      rw [map_one]; intro i j l; rfl)
    show cD χ ((1, 1) : G K b) * ((adI (1 : ArchimedeanGL₃ K b) : ℝ) : ℂ) ^ t = 1
    rw [e1, archimedeanAbsDet_one]; simp
  have dN : ∀ u, NP u → ∀ x, d (u * x) = d x := fun u hu x => by
    have e : (((u * x).2, 1) : G K b) = (u.2, 1) * (x.2, 1) := Prod.ext rfl (mul_one 1).symm
    show cD χ (((u * x).2, 1) : G K b) * ((adI (u * x).2 : ℝ) : ℂ) ^ t = cD χ ((x.2, 1) : G K b) * ((adI x.2 : ℝ) : ℂ) ^ t
    rw [e, c_mul, c_uni _ (uni hu.2), one_mul, Prod.snd_mul, archimedeanAbsDet_unipotent_mul hu.2]
  let J : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b →* ArchimedeanGL₃ K k := BlockEmbeddingHom hσ hG
  have hJ : Continuous J := J_cont hσ hG
  have one_cb : cb true (1 : ArchimedeanGL₃ K k) = 1 := by
    have := (J_N hσ hG (u := (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b)) ⟨RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (one_mem _), RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 (one_mem _)⟩).2
    rwa [map_one] at this
  have Vc : {x : ArchimedeanGL₃ K k | ‖cb true x - 1‖ < 1 / 8} ∈ 𝓝 (1 : ArchimedeanGL₃ K k) := by
    have c : Continuous fun x : ArchimedeanGL₃ K k => ‖cb true x - 1‖ := ((RankinSelbergTheory.A1.continuous_cb true).sub continuous_const).norm
    exact (isOpen_lt c continuous_const).mem_nhds (by simp [one_cb])
  obtain ⟨W, hW, hW2⟩ := exists_nhds_split_inv Vc
  have cE : Continuous fun x : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => d x * ((adI x.1 : ℝ) : ℂ) ^ s₀ := dc.mul ((cpow_cont s₀).comp continuous_fst)
  have O1 : {x : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b | ‖d x * ((adI x.1 : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8} ∈ 𝓝 (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) := by
    have c : Continuous fun x : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b => ‖d x * ((adI x.1 : ℝ) : ℂ) ^ s₀ - 1‖ := (cE.sub continuous_const).norm
    refine (isOpen_lt c continuous_const).mem_nhds ?_
    show ‖d 1 * ((adI (1 : ArchimedeanGL₃ K a) : ℝ) : ℂ) ^ s₀ - 1‖ < 1 / 8
    simp [archimedeanAbsDet_one, d1]
  have O2 : {x : ArchimedeanGL₃ K a | 1 / 2 < adI x} ∈ 𝓝 (1 : ArchimedeanGL₃ K a) :=
    (isOpen_lt continuous_const continuous_archimedeanAbsDet₂).mem_nhds (by simp [archimedeanAbsDet_one]; norm_num)
  have O3 : {x : ArchimedeanGL₃ K a | adI x < 2} ∈ 𝓝 (1 : ArchimedeanGL₃ K a) :=
    (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const).mem_nhds (by simp [archimedeanAbsDet_one])
  have O4 : J ⁻¹' W ∈ 𝓝 (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) := hJ.continuousAt.preimage_mem_nhds (by rwa [map_one])
  have O5 : Prod.fst ⁻¹' ({x : ArchimedeanGL₃ K a | 1 / 2 < adI x} ∩ {x : ArchimedeanGL₃ K a | adI x < 2}) ∈ 𝓝 (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Filter.inter_mem O2 O3)
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.1 (show _ ∈ 𝓝 ((1, 1) : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) from Filter.inter_mem (Filter.inter_mem O1 O4) O5)
  obtain ⟨O₁, hO₁, s₁, c₁⟩ := local_compact_nhds hA
  obtain ⟨O₂, hO₂, s₂, c₂⟩ := local_compact_nhds hB
  have hO : O₁ ×ˢ O₂ ∈ 𝓝 (1 : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) := prod_mem_nhds hO₁ hO₂
  have hOs : ∀ {x}, x ∈ O₁ ×ˢ O₂ → _ := fun {x} (hx : x ∈ O₁ ×ˢ O₂) => sub (Set.prod_mono s₁ s₂ hx)
  obtain ⟨Q, cQ, hQ⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₃ K k)
  obtain ⟨V, hV, hB'⟩ := blockEmbeddingHom_nhds_mod_unipotent hσ hG hO cQ
  refine ⟨Q ∩ V ∩ W, Filter.inter_mem (Filter.inter_mem hQ hV) hW, fun f hf => ?_⟩
  obtain ⟨fc, f1, fN, fs⟩ := hf
  have hO1a : ∀ x ∈ O₁, 1 / 2 ≤ adI x ∧ adI x ≤ 2 := fun x hx => by
    obtain ⟨y, hy⟩ : (O₂).Nonempty := ⟨1, mem_of_mem_nhds hO₂⟩
    have := (hOs (x := (x, y)) ⟨hx, hy⟩).2
    exact ⟨this.1.le, this.2.le⟩
  have C := differentiable_and_integral_ne_zero hν hν' c₁ c₂ (s₀ := s₀) hO1a (g := fun p => f (J p)) (d := d) (fc.comp hJ) dc
    (by simp [f1]) (fun u hu x => ?_) dN (fun x hx => (hOs hx).1.1) fun x hx => ?_
  · have e : ∀ s : ℂ, fI σ f χ s t = fun p => f (J p) * d p * ((adI p.1 : ℝ) : ℂ) ^ s := fun s => funext fun p => by
      show f (InfiniteBlockEmbedding σ p.1 p.2) * _ * _ = f (InfiniteBlockEmbedding σ p.1 p.2) * (_ * _) * _
      ring
    simp only [e]
    exact C
  · obtain ⟨a', b'⟩ := J_N hσ hG hu
    show f (J (u * x)) = f (J x)
    rw [map_mul, fN _ a', b', one_mul]
  obtain ⟨u, hu, ρ, hρ, e, f0⟩ := fs _ hx
  obtain ⟨u₀, hu₀, o, ho, rfl⟩ := hB' x u hu ρ hρ.1 e
  have N₀ := (J_N hσ hG hu₀).1
  let u' := (J u₀)⁻¹ * u
  have hu' : IsArchimedeanUnitriangular u' := inN_mul (inN_inv N₀) hu
  have eo : J o = u' * ρ := by
    rw [map_mul] at e
    simp only [u', mul_assoc]
    rw [← e]; group
  have mc : ‖cb true u' - 1‖ < 1 / 8 := by
    have := hW2 _ (hOs ho).1.2 _ hρ.2
    rwa [eo, mul_div_cancel_right] at this
  have hre := Complex.le_def.1 f0
  have e1 : f ρ = ((f ρ).re : ℝ) := Complex.ext rfl (by simpa using hre.2.symm)
  refine ⟨u₀, hu₀, o, ho, rfl, (f ρ).re, by simpa using hre.1, cb true u', mc, ?_⟩
  show f (J o) = _
  rw [eo, fN _ hu', e1]
  simp [mul_comm]
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : Emb K L)
variable (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n)))
def FundamentalDomainPeriod (φ : G L n → ℂ) : ℂ := ∫ g in D₁, φ (E.ι g.1) ∂μ₁
structure Gd (z : ℂ) (φ : G L n → ℂ) : Prop where
  sc : IsSmoothBoundedCuspidal φ
  ce : ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (z * t) * φ g
variable {μ₁ D₁} {z : ℂ} {φ : G L n → ℂ}
theorem Gd.rt (h : Gd z φ) (x : G L n) : Gd z (SymplecticTransfer.rt x φ) :=
  ⟨L2.smoothCuspidal_rightTranslate h.sc x, fun t g => by simpa [SymplecticTransfer.rt, mul_assoc] using h.ce t (g * x)⟩
theorem productFunction_rt (hn : 0 < n) [μ₁.IsHaarMeasure] (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) (h : Gd z φ) (x : G K n) :
    FundamentalDomainPeriod E μ₁ D₁ (SymplecticTransfer.rt (E.ι x) φ) = Complex.exp (z * AutomorphicRepresentationsGL.tG x) * FundamentalDomainPeriod E μ₁ D₁ φ := by
  have : NeZero n := ⟨hn.ne'⟩
  have := WhittakerFunctionals.right_of_lattice μ₁ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance hD).1
  have e : ∫ g in D₁, φ (E.ι (g * pj x).1) ∂μ₁ = ∫ g in D₁, φ (E.ι g.1) ∂μ₁ :=
    SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right hD (f := fun g : G1 K (Fin n) => φ (E.ι g.1)) (fun γ hγ g => by
      obtain ⟨c, hc⟩ := hγ
      have hc' : rationalToAdelicGL₄ K _ c = γ.1 := hc
      show φ (E.ι (γ.1 * g.1)) = _
      rw [map_mul, ← hc', RankinSelbergTheory.AsC.ι_rat]
      exact h.sc.inv _ _) (pj x)
  simp only [FundamentalDomainPeriod, SymplecticTransfer.rt]
  rw [← e, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have e1 : E.ι x = scA (aI (AutomorphicRepresentationsGL.tG x)) * E.ι (pj x).1 := by
    conv_lhs => rw [← adelicScalar_mul_normOneProj x]
    rw [map_mul, RankinSelbergTheory.AsC.ι_sc, RankinSelbergTheory.AsC.iA_aI]
  show φ (E.ι g.1 * E.ι x) = _ * φ (E.ι (g.1 * (pj x).1))
  rw [e1, ← mul_assoc, ← adelicScalar_comm, mul_assoc, h.ce, map_mul]
theorem integrableOn_period_fundamentalDomain [μ₁.IsHaarMeasure] (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) (h : IsSmoothBoundedCuspidal φ) :
    IntegrableOn (fun g : G1 K (Fin n) => φ (E.ι g.1)) D₁ μ₁ := by
  obtain ⟨B, hB⟩ := h.bd 0
  have hc : Continuous fun g : G1 K (Fin n) => φ (E.ι g.1) :=
    h.cont.comp ((RankinSelbergTheory.AsC.ι_cont E).comp continuous_subtype_val)
  exact Measure.integrableOn_of_bounded (M := B) (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance hD).1.ne
    hc.aestronglyMeasurable (.of_forall fun g => EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hB _)
theorem period_sum_rightTranslate {X : Type} [μ₁.IsHaarMeasure] (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) (h : IsSmoothBoundedCuspidal φ) (S : Finset X) (f : X → G L n) (c : ℂ)
    (e : ∀ g, ∑ x ∈ S, φ (g * f x) = c * φ g) : ∑ x ∈ S, FundamentalDomainPeriod E μ₁ D₁ (SymplecticTransfer.rt (f x) φ) = c * FundamentalDomainPeriod E μ₁ D₁ φ := by
  simp only [FundamentalDomainPeriod]
  rw [← integral_finsetSum _ fun x _ => integrableOn_period_fundamentalDomain E hD (L2.smoothCuspidal_rightTranslate h (f x)), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun g => e _)
theorem mem_dn {v : Pl K} {w : Pl L} : w ∈ placesOver₃ L v ↔ SimpleTraceFormula.CompletionExtension₄.dn w = v := by
  rw [mem_placesOver_iff₃]; exact SimpleTraceFormula.CompletionExtension₄.liesOver_iff_placeBelow_eq
variable {v : Pl K} {w w' : Pl L}
theorem embedding_local_eq_mul_of_split (hw : w ∈ placesOver₃ L v) (hw' : w' ∈ placesOver₃ L v) (hne : w ≠ w') (hs : ∀ u ∈ placesOver₃ L v, u = w ∨ u = w') (h : GLv (Fin n) v) :
    E.ι (finitePlaceEmbeddingGL v h) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map (lcm ⟨w, hw⟩) h) * finitePlaceEmbeddingGL w' (GeneralLinearGroup.map (lcm ⟨w', hw'⟩) h) := by
  refine Prod.ext ?_ (Loc.gl_ext fun u => ?_)
  · rw [RankinSelbergTheory.AsC.ι_fst E (finitePlaceEmbeddingGL v h)]
    have : (((finitePlaceEmbeddingGL v h).1, 1) : G K n) = 1 := rfl
    have j1 : ∀ (u : Pl L) (a : GLv (Fin n) u), (finitePlaceEmbeddingGL u a).1 = 1 := fun _ _ => rfl
    rw [this, map_one, Prod.fst_mul, j1, j1, mul_one]
    rfl
  · have hu : u ∈ placesOver₃ L (SimpleTraceFormula.CompletionExtension₄.dn u : Pl K) := mem_dn.2 rfl
    rw [show Loc.cp u (E.ι (finitePlaceEmbeddingGL v h)).2 = _ from RankinSelbergTheory.AsC.localComponent_baseChange E ⟨u, hu⟩ (finitePlaceEmbeddingGL v h), Prod.snd_mul, map_mul]
    by_cases c : (SimpleTraceFormula.CompletionExtension₄.dn u : Pl K) = v
    · subst c
      rw [Loc.cp_jF_snd]
      rcases hs u hu with rfl | rfl
      · rw [Loc.cp_jF_snd, Loc.localComponent_finiteEmbedding_of_ne₂ hne, mul_one]
      · rw [Loc.cp_jF_snd, Loc.localComponent_finiteEmbedding_of_ne₂ hne.symm, one_mul]
    · have h1 : u ≠ w := fun e => c (e ▸ mem_dn.1 hw)
      have h2 : u ≠ w' := fun e => c (e ▸ mem_dn.1 hw')
      rw [Loc.localComponent_finiteEmbedding_of_ne₂ c, Loc.localComponent_finiteEmbedding_of_ne₂ h1, Loc.localComponent_finiteEmbedding_of_ne₂ h2, map_one, one_mul]
theorem jF_mul_comm_of_ne (hne : w ≠ w') (a : GLv (Fin n) w) (b : GLv (Fin n) w') : finitePlaceEmbeddingGL w a * finitePlaceEmbeddingGL w' b = finitePlaceEmbeddingGL w' b * finitePlaceEmbeddingGL w a :=
  Prod.ext rfl (Loc.gl_ext fun u => by
    by_cases c : u = w
    · subst c
      rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, Loc.cp_jF_snd, Loc.localComponent_finiteEmbedding_of_ne₂ hne, mul_one, one_mul]
    · rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, Loc.localComponent_finiteEmbedding_of_ne₂ c, one_mul, mul_one])
include E in
theorem fin2 : Module.finrank K L = 2 := by
  have a : ∀ (F : Type) [Field F] [NumberField F], dK F = Module.finrank ℚ F := fun F _ _ => by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    unfold dK InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces
    congr!
  have d := E.dk
  rw [a, a, ← Module.finrank_mul_finrank ℚ K L, mul_comm] at d
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos d
include E in
theorem lcm_surj (hS : Spl L v) (x : placesOver₃ L v) : Function.Surjective (lcm x) := by
  have T : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v = placesOver₃ L v := Finset.ext fun u => by
    rw [SimpleTraceFormula.CompletionExtension₄.mem_Tv', mem_dn]
  have ex : ∀ {u} (hu : u ∈ placesOver₃ L v), SimpleTraceFormula.IsExt (lcm ⟨u, hu⟩) := fun hu => (exists_completion_hom_of_mem_plOv hu).choose_spec
  have sm := SimpleTraceFormula.CompletionExtension₄.sum_localDegree_eq_finrank (F := K) (L := L) v
  rw [fin2 E] at sm
  have hx : x.1 ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v := by rw [T]; exact x.2
  rw [← SimpleTraceFormula.CompletionExtension₄.dg_eq_one_iff_surjective (ex x.2), ← SimpleTraceFormula.CompletionExtension₄.dg_exT_eq_dg (ex x.2) hx]
  have pos : ∀ y : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v, 1 ≤ SimpleTraceFormula.CompletionExtension₄.dg (WeilDeligneTheory.F.exT y) := fun y =>
    SimpleTraceFormula.CompletionExtension₄.localDegree_pos₂ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom y)
  have c2 : (Finset.univ : Finset (WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v)).card = 2 := by
    rw [Finset.card_univ, Fintype.card_coe, T]; exact hS.1
  have e := Finset.add_sum_erase Finset.univ (fun y => SimpleTraceFormula.CompletionExtension₄.dg (WeilDeligneTheory.F.exT y)) (Finset.mem_univ (⟨x.1, hx⟩ : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v))
  have l := Finset.card_nsmul_le_sum (Finset.univ.erase (⟨x.1, hx⟩ : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v)) (fun y => SimpleTraceFormula.CompletionExtension₄.dg (WeilDeligneTheory.F.exT y)) 1 fun y _ => pos y
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), c2] at l
  have p := pos ⟨x.1, hx⟩
  have fin : ∀ a b : ℕ, a + b = 2 → 1 ≤ b → 1 ≤ a → a = 1 := by omega
  exact fin _ _ (e.trans sm) (by simpa using l) p
theorem fix_ae (h : IsSmoothBoundedCuspidal φ) : ∃ S : Finset (Pl L), ∀ u ∉ S, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL u k) φ = φ := by
  obtain ⟨U, hU, hF⟩ := h.lev
  obtain ⟨S, m, hm⟩ := RankinSelbergTheory.LevelSatakeConductor.level L n U hU
  refine ⟨S, fun u hu k hk => funext fun g => ?_⟩
  have hy : (finitePlaceEmbeddingGL u k).2 ∈ U := hm _ (fun v hv => ?_) (fun v hv => ?_)
  · exact hF _ hy g
  · have : v ≠ u := fun e => hu (e ▸ hv)
    rw [Loc.localComponent_finiteEmbedding_of_ne₂ this]
    intro a b
    show ‖((1 : GLv (Fin n) v).val a b) - _‖ ≤ _
    rw [Units.val_one, sub_self, norm_zero]
    exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  · by_cases c : v = u
    · subst c; rw [Loc.cp_jF_snd]; exact hk
    · rw [Loc.localComponent_finiteEmbedding_of_ne₂ c]; exact one_mem _
end CyclicBaseChange.A.DistinguishedPeriods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (dg diagonalGL_val invTranspose Jn IntegralGLSubgroup)
section alg
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
abbrev InitialScalarDiagonal (n i : ℕ) (x : Aˣ) : GL (Fin n) A := dg fun a : Fin n => if a.val < i then x else 1
abbrev FinalScalarDiagonal (n i : ℕ) (x : Aˣ) : GL (Fin n) A := dg fun a : Fin n => if a.val < i then 1 else x
theorem Tt_map (f : A →+* B) (i : ℕ) (x : Aˣ) :
    GeneralLinearGroup.map f (InitialScalarDiagonal n i x) = InitialScalarDiagonal n i (Units.map f.toMonoidHom x) :=
  Units.ext (Matrix.ext fun a b => by
    show f ((InitialScalarDiagonal n i x).val a b) = _
    by_cases e : a = b
    · subst e
      by_cases c : a.val < i <;> simp [diagonalGL_val, c]
    · simp [diagonalGL_val, e])
theorem initialScalarDiagonal_comm (x : Aˣ) (g : GL (Fin n) A) : InitialScalarDiagonal n n x * g = g * InitialScalarDiagonal n n x :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, Units.val_mul, diagonalGL_val, diagonal_mul, mul_diagonal]
    simp [mul_comm])
theorem invTranspose_diagonal (t : Fin n → Aˣ) : invTranspose (dg t) = (dg t)⁻¹ :=
  Units.ext (by
    show ((dg t)⁻¹).valᵀ = ((dg t)⁻¹).val
    show (Matrix.diagonal fun i => ((t i)⁻¹ : Aˣ).val)ᵀ = Matrix.diagonal fun i => ((t i)⁻¹ : Aˣ).val
    exact diagonal_transpose _)
theorem S_T (i : ℕ) (hi : i ≤ n) (x : Aˣ) : InitialScalarDiagonal n n x * (InitialScalarDiagonal n i x)⁻¹ = FinalScalarDiagonal n i x :=
  Units.ext (by
    show (Matrix.diagonal _) * (Matrix.diagonal fun a : Fin n => (((if a.val < i then x else 1 : Aˣ))⁻¹ : Aˣ).val) = Matrix.diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext a
    have := a.2
    by_cases c : a.val < i <;> simp [c, this])
theorem Jn_mul_Tp_eq_Tt_mul_Jn (i : ℕ) (hi : i ≤ n) (x : Aˣ) : Jn n A * FinalScalarDiagonal n i x = InitialScalarDiagonal n (n - i) x * Jn n A :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, Units.val_mul, diagonalGL_val, diagonalGL_val, mul_diagonal, diagonal_mul, SymplecticTransfer.Jn_val]
    by_cases e : b = a.rev
    · subst e
      have r : (a.rev).val = n - (a.val + 1) := Fin.val_rev a
      have := a.2
      by_cases c : a.val < n - i
      · have c' : ¬ n - (a.val + 1) < i := by omega
        simp [c, c', r]
      · have c' : n - (a.val + 1) < i := by omega
        simp [c, c', r]
    · simp [e])
theorem Tp_eq_conj_initialScalarDiagonal (i : ℕ) (hi : i ≤ n) (x : Aˣ) : FinalScalarDiagonal n i x = Jn n A * InitialScalarDiagonal n (n - i) x * Jn n A := by
  rw [mul_assoc, ← Jn_mul_Tp_eq_Tt_mul_Jn i hi x, ← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
end alg
theorem prod_lt {M : Type} [CommMonoid M] {n i : ℕ} (hi : i ≤ n) (c : M) :
    ∏ a : Fin n, (if a.val < i then c else 1) = c ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then c else 1) n, ← Finset.prod_filter]
  have : (Finset.range n).filter (· < i) = Finset.range i := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.prod_const, Finset.card_range]
section card
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {H : Subgroup Γ} {H' : Subgroup Γ'}
theorem card_hom (e : Γ ≃* Γ') (hK : ∀ g, e g ∈ H' ↔ g ∈ H) {t : Γ} {t' : Γ'} (ht : e t = t') :
    (MulAction.orbit H ((t : Γ) : Γ ⧸ H)).ncard = (MulAction.orbit H' ((t' : Γ') : Γ' ⧸ H')).ncard := by
  refine card_congr e.toEquiv (fun x y => ?_) fun g => ⟨?_, ?_⟩
  · show _ ↔ (e x)⁻¹ * e y ∈ H'
    rw [← map_inv, ← map_mul, hK]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨e a, (hK a).2 ha, e b, (hK b).2 hb, by show e _ = _; simp [ht]⟩
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨e.symm a, (hK _).1 (by simpa using ha), e.symm b, (hK _).1 (by simpa using hb), ?_⟩
    apply e.injective
    have h' : e g = a * t' * b := h
    simp [h', ht]
end card
section deg
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {u : Pl F} {u' : Pl F'} {n : ℕ}
def dd (n i : ℕ) (x : (Fv F u)ˣ) : ℕ :=
  (MulAction.orbit (IntegralGLSubgroup u (Fin n)) ((InitialScalarDiagonal n i x : GLv (Fin n) u) : GLv (Fin n) u ⧸ IntegralGLSubgroup u (Fin n))).ncard
theorem finite_orbit_integral_coset (t : GLv (Fin n) u) : (MulAction.orbit (IntegralGLSubgroup u (Fin n)) ((t : GLv (Fin n) u) : GLv (Fin n) u ⧸ IntegralGLSubgroup u (Fin n))).Finite :=
  orbit_fin SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open t
theorem scalar_diagonal_factor_pos (i : ℕ) (x : (Fv F u)ˣ) : 0 < dd n i x :=
  (Set.ncard_pos (finite_orbit_integral_coset _)).2 ⟨_, MulAction.mem_orbit_self _⟩
theorem dd_map_ringEquiv (c : Fv F u ≃+* Fv F' u') (hc : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (i : ℕ) (x : (Fv F u)ˣ) :
    dd n i x = dd n i (Units.map c.toRingHom.toMonoidHom x) := by
  let e : GLv (Fin n) u ≃* GLv (Fin n) u' :=
    { toFun := AutomorphicRepresentationsGL.Ld.gm c, invFun := AutomorphicRepresentationsGL.Ld.gm c.symm,
      left_inv := fun g => AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) g, right_inv := fun g => AutomorphicRepresentationsGL.Ld.gm_gm g,
      map_mul' := map_mul _ }
  exact card_hom e (fun g => hc.map_mem_integralGL_iff₃) (Tt_map c.toRingHom i x)
def th (x : (Fv F u)ˣ) (g : GLv (Fin n) u) : GLv (Fin n) u := InitialScalarDiagonal n n x * invTranspose g
theorem th_th (x : (Fv F u)ˣ) (g : GLv (Fin n) u) : th x (th x g) = g := by
  rw [th, th, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, invTranspose_diagonal, RankinSelbergTheory.E5.localInvTranspose_localInvTranspose, mul_inv_cancel_left]
theorem th_fwd {i : ℕ} (hi : i ≤ n) (x : (Fv F u)ˣ) {g : GLv (Fin n) u}
    (h : ∃ a ∈ IntegralGLSubgroup u (Fin n), ∃ b ∈ IntegralGLSubgroup u (Fin n), g = a * InitialScalarDiagonal n i x * b) :
    ∃ a ∈ IntegralGLSubgroup u (Fin n), ∃ b ∈ IntegralGLSubgroup u (Fin n), th x g = a * InitialScalarDiagonal n (n - i) x * b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  refine ⟨invTranspose a * Jn n _, mul_mem (RankinSelbergTheory.E5.invT_mem_integralGL_iff.2 ha) SymplecticTransfer.Jn_mem_integralGL, Jn n _ * invTranspose b, mul_mem SymplecticTransfer.Jn_mem_integralGL (RankinSelbergTheory.E5.invT_mem_integralGL_iff.2 hb), ?_⟩
  have e := S_T i hi x
  rw [Tp_eq_conj_initialScalarDiagonal i hi x] at e
  rw [th, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, invTranspose_diagonal]
  calc InitialScalarDiagonal n n x * (invTranspose a * (InitialScalarDiagonal n i x)⁻¹ * invTranspose b) = invTranspose a * (InitialScalarDiagonal n n x * (InitialScalarDiagonal n i x)⁻¹) * invTranspose b := by
        rw [← mul_assoc, ← mul_assoc, initialScalarDiagonal_comm, mul_assoc (invTranspose a)]
    _ = _ := by rw [e]; simp only [mul_assoc]
theorem dd_eq_dd_sub {i : ℕ} (hi : i ≤ n) (x : (Fv F u)ˣ) : dd n i x = dd n (n - i) x := by
  let e : GLv (Fin n) u ≃ GLv (Fin n) u := ⟨th x, th x, th_th x, th_th x⟩
  refine card_congr e (fun a b => ?_) fun g => ⟨th_fwd hi x, fun h => ?_⟩
  · show _ ↔ (th x a)⁻¹ * th x b ∈ _
    have : (th x a)⁻¹ * th x b = invTranspose (a⁻¹ * b) := by
      have one : invTranspose (1 : GLv (Fin n) u) = 1 := Units.ext (by simp [invTranspose])
      have hi' : invTranspose a⁻¹ = (invTranspose a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, inv_mul_cancel, one])
      rw [th, th, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, hi']
      group
    rw [this, RankinSelbergTheory.E5.invT_mem_integralGL_iff]
  · have := th_fwd (i := n - i) (by omega) x h
    rwa [show n - (n - i) = i by omega, show th x (e g) = g from th_th x g] at this
end deg
end CyclicBaseChange.A.DistinguishedPeriods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Sph (es)
open SymplecticTransfer (dg diagonalGL_val invTranspose Jn IntegralGLSubgroup)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : Emb K L)
theorem rightTranslate_rightTranslate₅ (a b : G L n) (f : G L n → ℂ) : SymplecticTransfer.rt a (SymplecticTransfer.rt b f) = SymplecticTransfer.rt (a * b) f :=
  funext fun g => by simp [SymplecticTransfer.rt, mul_assoc]
theorem rightTranslate_one₆ (f : G L n → ℂ) : SymplecticTransfer.rt (1 : G L n) f = f := funext fun g => by simp [SymplecticTransfer.rt]
structure SplitPlaceData (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))) (z : ℂ) (ψ : G L n → ℂ) (v : Pl K) (w w' : Pl L) : Prop where
  pos : 0 < n
  haar : μ₁.IsHaarMeasure
  fd : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁
  gd : Gd z ψ
  hw : w ∈ placesOver₃ L v
  hw' : w' ∈ placesOver₃ L v
  ne : w ≠ w'
  cov : ∀ u ∈ placesOver₃ L v, u = w ∨ u = w'
  spl : Spl L v
  fw : ∀ k ∈ IntegralGLSubgroup w (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL w k) ψ = ψ
  fw' : ∀ k ∈ IntegralGLSubgroup w' (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL w' k) ψ = ψ
variable {μ₁ : Measure (G1 K (Fin n))} {D₁ : Set (G1 K (Fin n))} {z : ℂ} {ψ : G L n → ℂ} {v : Pl K} {w w' : Pl L}
theorem SplitPlaceData.swap (h : SplitPlaceData μ₁ D₁ z ψ v w w') : SplitPlaceData μ₁ D₁ z ψ v w' w :=
  ⟨h.pos, h.haar, h.fd, h.gd, h.hw', h.hw, h.ne.symm, fun u hu => (h.cov u hu).symm, h.spl, h.fw', h.fw⟩
abbrev lw (hw : w ∈ placesOver₃ L v) : GLv (Fin n) v →* GLv (Fin n) w := GeneralLinearGroup.map (CMBaseChange.lcm ⟨w, hw⟩)
def ce (hS : Spl L v) (hw : w ∈ placesOver₃ L v) : Fv K v ≃+* Fv L w :=
  RingEquiv.ofBijective (CMBaseChange.lcm ⟨w, hw⟩) ⟨RingHom.injective _, lcm_surj E hS _⟩
theorem TP_ce_of_mem_plOv (hS : Spl L v) (hw : w ∈ placesOver₃ L v) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (ce E hS hw) :=
  ⟨(hS.2 ⟨w, hw⟩).2, (hS.2 ⟨w, hw⟩).1.symm⟩
theorem lw_eq_gm_ce (hS : Spl L v) (hw : w ∈ placesOver₃ L v) (k : GLv (Fin n) v) : lw hw k = AutomorphicRepresentationsGL.Ld.gm (ce E hS hw) k :=
  Units.ext (Matrix.ext fun a b => rfl)
include E in
theorem lw_mem_integralGL (hS : Spl L v) (hw : w ∈ placesOver₃ L v) {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : lw hw k ∈ IntegralGLSubgroup w (Fin n) := by
  rw [lw_eq_gm_ce E hS hw]; exact (TP_ce_of_mem_plOv E hS hw).map_mem_integralGL_iff₃.2 hk
include E in
theorem exists_integral_lw_eq (hS : Spl L v) (hw : w ∈ placesOver₃ L v) {k : GLv (Fin n) w} (hk : k ∈ IntegralGLSubgroup w (Fin n)) :
    ∃ k₀ ∈ IntegralGLSubgroup v (Fin n), lw hw k₀ = k :=
  ⟨AutomorphicRepresentationsGL.Ld.gm (ce E hS hw).symm k, (TP_ce_of_mem_plOv E hS hw).symm.map_mem_integralGL_iff₃.2 hk, by rw [lw_eq_gm_ce E hS hw]; exact AutomorphicRepresentationsGL.Ld.gm_gm k⟩
theorem SplitPlaceData.rel (h : SplitPlaceData μ₁ D₁ z ψ v w w') {φ : G L n → ℂ} (hφ : Gd z φ) (g : GLv (Fin n) v) :
    FundamentalDomainPeriod E μ₁ D₁ (SymplecticTransfer.rt (finitePlaceEmbeddingGL w (lw h.hw g)) (SymplecticTransfer.rt (finitePlaceEmbeddingGL w' (lw h.hw' g)) φ)) =
      Complex.exp (z * AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v g : G K n)) * FundamentalDomainPeriod E μ₁ D₁ φ := by
  have := h.haar
  rw [rightTranslate_rightTranslate₅, ← embedding_local_eq_mul_of_split E h.hw h.hw' h.ne h.cov g]
  exact productFunction_rt E h.pos h.fd hφ _
def ff (E : Emb K L) (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))) (ψ : G L n → ℂ) (w : Pl L) (h : GLv (Fin n) w) : ℂ :=
  FundamentalDomainPeriod E μ₁ D₁ (SymplecticTransfer.rt (finitePlaceEmbeddingGL w h) ψ)
theorem SplitPlaceData.hr (h : SplitPlaceData μ₁ D₁ z ψ v w w') (b) (hb : b ∈ IntegralGLSubgroup w (Fin n)) (g) : ff E μ₁ D₁ ψ w (g * b) = ff E μ₁ D₁ ψ w g := by
  simp only [ff]
  rw [map_mul, ← rightTranslate_rightTranslate₅, h.fw b hb]
theorem SplitPlaceData.hl (h : SplitPlaceData μ₁ D₁ z ψ v w w') (a) (ha : a ∈ IntegralGLSubgroup w (Fin n)) (g) : ff E μ₁ D₁ ψ w (a * g) = ff E μ₁ D₁ ψ w g := by
  obtain ⟨k₀, hk, rfl⟩ := exists_integral_lw_eq E h.spl h.hw ha
  have r := h.rel E (h.gd.rt (finitePlaceEmbeddingGL w g)) k₀
  have t0 : AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v k₀ : G K n) = 0 := by
    rw [UnitaryTraceComparison.ConstantTermAnalysis.logDet_localEmbedding, SymplecticTransfer.norm_det_integralGLSubgroup hk, Real.log_one, zero_div]
  have c : SymplecticTransfer.rt (finitePlaceEmbeddingGL w' (lw h.hw' k₀)) (SymplecticTransfer.rt (finitePlaceEmbeddingGL w g) ψ) = SymplecticTransfer.rt (finitePlaceEmbeddingGL w g) ψ := by
    rw [rightTranslate_rightTranslate₅, ← jF_mul_comm_of_ne h.ne, ← rightTranslate_rightTranslate₅, h.fw' _ (lw_mem_integralGL E h.spl h.hw' hk)]
  rw [c, t0] at r
  simp only [ff]
  rw [map_mul, ← rightTranslate_rightTranslate₅]
  simpa using r
section hk
variable {π : Cusp L (Fin n)}
theorem SplitPlaceData.hk (HK : HkE) (h : SplitPlaceData μ₁ D₁ z ψ v w w') (hz : z.re = 0) (hC : Cen π.1 z) (hψ : ψ ∈ π.1)
    {α : Fin n → ℂ} (hα : HeckeM (π.loc w) α) {ϖ : (Fv L w)ˣ} (hϖ : ‖ϖ.val‖ = (SymplecticTransfer.qv w)⁻¹) {i : ℕ} (hi : i ≤ n) :
    (dd n i ϖ : ℂ) * ff E μ₁ D₁ ψ w (InitialScalarDiagonal n i ϖ) = (√(SymplecticTransfer.qv w) : ℂ) ^ (i * (n - i)) * (ms α).esymm i * FundamentalDomainPeriod E μ₁ D₁ ψ := by
  have := h.haar
  have H := HK L n π w α h.pos ⟨z, hz, hC⟩ hα ψ hψ h.gd.sc h.fw ϖ hϖ i hi
  have hf := finite_orbit_integral_coset (InitialScalarDiagonal n i ϖ : GLv (Fin n) w)
  have s := sum_orbit hf (ff E μ₁ D₁ ψ w) (h.hl E) (h.hr E)
  have p := period_sum_rightTranslate E h.fd h.gd.sc hf.toFinset (fun x => finitePlaceEmbeddingGL w (Quotient.out x)) _ fun g => by
    rw [← finsum_mem_eq_finite_toFinset_sum]; exact H g
  exact s.symm.trans p
theorem SplitPlaceData.cen (HK : HkE) (h : SplitPlaceData μ₁ D₁ z ψ v w w') (hz : z.re = 0) (hC : Cen π.1 z) (hψ : ψ ∈ π.1)
    {α : Fin n → ℂ} (hα : HeckeM (π.loc w) α) {ϖ : (Fv L w)ˣ} (hϖ : ‖ϖ.val‖ = (SymplecticTransfer.qv w)⁻¹) (g : G L n) :
    ψ (g * finitePlaceEmbeddingGL w (InitialScalarDiagonal n n ϖ)) = (ms α).esymm n * ψ g := by
  have H := HK L n π w α h.pos ⟨z, hz, hC⟩ hα ψ hψ h.gd.sc h.fw ϖ hϖ n le_rfl g
  have O : MulAction.orbit (IntegralGLSubgroup w (Fin n)) ((InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n)) =
      {((InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n))} := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n)) = _
      refine QuotientGroup.eq.2 ?_
      rw [← initialScalarDiagonal_comm, _root_.mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem k.2
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [O, finsum_mem_singleton] at H
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (IntegralGLSubgroup w (Fin n)) (InitialScalarDiagonal n n ϖ : GLv (Fin n) w)
  rw [hc, map_mul, ← mul_assoc] at H
  have e := congrFun (h.fw c.1 c.2) (g * finitePlaceEmbeddingGL w (InitialScalarDiagonal n n ϖ))
  simp only [SymplecticTransfer.rt] at e
  rw [e] at H
  simpa using H
end hk
theorem SplitPlaceData.sw (h : SplitPlaceData μ₁ D₁ z ψ v w w') (ϖ : (Fv K v)ˣ) {i : ℕ} (hi : i ≤ n) {c : ℂ}
    (cn : ∀ g, ψ (g * finitePlaceEmbeddingGL w' (InitialScalarDiagonal n n (Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom ϖ))) = c * ψ g) :
    c * ff E μ₁ D₁ ψ w (InitialScalarDiagonal n i (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom ϖ)) =
      Complex.exp (z * AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v (InitialScalarDiagonal n i ϖ) : G K n)) * ff E μ₁ D₁ ψ w' (InitialScalarDiagonal n (n - i) (Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom ϖ)) := by
  set x' := Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom ϖ
  set T' : GLv (Fin n) w' := InitialScalarDiagonal n i x'
  have r := h.rel E (h.gd.rt (finitePlaceEmbeddingGL w' T'⁻¹)) (InitialScalarDiagonal n i ϖ)
  rw [lw, lw, Tt_map, Tt_map, rightTranslate_rightTranslate₅ (finitePlaceEmbeddingGL w' _), ← map_mul, mul_inv_cancel, map_one, rightTranslate_one₆] at r
  have e2 : ff E μ₁ D₁ ψ w' (InitialScalarDiagonal n (n - i) x') = c * ff E μ₁ D₁ ψ w' T'⁻¹ := by
    have e3 : ff E μ₁ D₁ ψ w' (InitialScalarDiagonal n (n - i) x') = ff E μ₁ D₁ ψ w' (FinalScalarDiagonal n i x') := by
      rw [Tp_eq_conj_initialScalarDiagonal i hi x', h.swap.hr E _ SymplecticTransfer.Jn_mem_integralGL, h.swap.hl E _ SymplecticTransfer.Jn_mem_integralGL]
    rw [e3, ← S_T i hi x', initialScalarDiagonal_comm]
    simp only [ff]
    rw [map_mul, ← rightTranslate_rightTranslate₅]
    have e4 : SymplecticTransfer.rt (finitePlaceEmbeddingGL w' (InitialScalarDiagonal n n x')) ψ = fun g => c * ψ g := funext cn
    rw [e4]
    simp only [FundamentalDomainPeriod, SymplecticTransfer.rt]
    exact integral_const_mul _ _
  rw [e2]
  have r' : ff E μ₁ D₁ ψ w (InitialScalarDiagonal n i (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom ϖ)) =
      Complex.exp (z * AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v (InitialScalarDiagonal n i ϖ) : G K n)) * ff E μ₁ D₁ ψ w' T'⁻¹ := r
  rw [r']
  ring
theorem exp_mul_tG_jF_Tt (z : ℂ) {ϖ : (Fv K v)ˣ} (hϖ : ‖ϖ.val‖ = (SymplecticTransfer.qv v)⁻¹) {i : ℕ} (hi : i ≤ n) :
    Complex.exp (z * AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v (InitialScalarDiagonal n i ϖ) : G K n)) = ((SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n)))) ^ i := by
  have hq := SymplecticTransfer.residueCard_pos₃ v
  have d : (InitialScalarDiagonal n i ϖ : GLv (Fin n) v).val.det = ϖ.val ^ i := by
    rw [diagonalGL_val, det_diagonal, ← prod_lt hi]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [UnitaryTraceComparison.ConstantTermAnalysis.logDet_localEmbedding, d, norm_pow, hϖ, Real.log_pow, Real.log_inv,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq.ne'), ← Complex.ofReal_log hq.le, ← Complex.exp_nat_mul]
  congr 1
  simp only [nd, Fintype.card_fin]
  push_cast
  ring
end CyclicBaseChange.A.DistinguishedPeriods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Sph (es)
open SymplecticTransfer (IntegralGLSubgroup)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : Emb K L)
variable {μ₁ : Measure (G1 K (Fin n))} {D₁ : Set (G1 K (Fin n))} {z : ℂ} {ψ : G L n → ℂ} {v : Pl K} {w w' : Pl L}
theorem esymm_multiset_eq_elementary (α : Fin n → ℂ) (i : ℕ) : (ms α).esymm i = es i α := Finset.esymm_map_val _ _ _
theorem core (HK : HkE) (h : SplitPlaceData μ₁ D₁ z ψ v w w') {π : Cusp L (Fin n)} (hz : z.re = 0) (hC : Cen π.1 z) (hψ : ψ ∈ π.1)
    (hP : FundamentalDomainPeriod E μ₁ D₁ ψ ≠ 0) {α β : Fin n → ℂ} (hα : HeckeM (π.loc w) α) (hβ : HeckeM (π.loc w') β) :
    ms β = (ms α).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n))) * a⁻¹ := by
  have hq := SymplecticTransfer.residueCard_pos₃ v
  have hϖ := SymplecticTransfer.norm_unif v
  have qw := (h.spl.2 ⟨w, h.hw⟩).1
  have qw' := (h.spl.2 ⟨w', h.hw'⟩).1
  have nx : ‖(Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom (SymplecticTransfer.unif v)).val‖ = (SymplecticTransfer.qv w)⁻¹ := by
    show ‖CMBaseChange.lcm ⟨w, h.hw⟩ (SymplecticTransfer.unif v).val‖ = _
    rw [(h.spl.2 ⟨w, h.hw⟩).2, hϖ, qw]
  have nx' : ‖(Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom (SymplecticTransfer.unif v)).val‖ = (SymplecticTransfer.qv w')⁻¹ := by
    show ‖CMBaseChange.lcm ⟨w', h.hw'⟩ (SymplecticTransfer.unif v).val‖ = _
    rw [(h.spl.2 ⟨w', h.hw'⟩).2, hϖ, qw']
  have hY : (SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n))) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq.ne')]; exact Complex.exp_ne_zero _
  refine multiset_eq_map_inv_of_esymm α β (RankinSelbergTheory.hecke_ne hβ) hY fun i hi => ?_
  have A := h.hk E HK hz hC hψ hα nx hi
  have B := h.swap.hk E HK hz hC hψ hβ nx' (i := n - i) (Nat.sub_le _ _)
  have Cn := h.swap.cen HK hz hC hψ hβ nx'
  have Sw := h.sw E (SymplecticTransfer.unif v) hi Cn
  rw [exp_mul_tG_jF_Tt z hϖ hi] at Sw
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso ((ce E h.spl h.hw).symm.trans (ce E h.spl h.hw')) :=
    ⟨fun a => by
      show ‖ce E h.spl h.hw' ((ce E h.spl h.hw).symm a)‖ = _
      rw [(TP_ce_of_mem_plOv E h.spl h.hw').nrm, (TP_ce_of_mem_plOv E h.spl h.hw).symm.nrm],
      (TP_ce_of_mem_plOv E h.spl h.hw).symm.q.trans (TP_ce_of_mem_plOv E h.spl h.hw').q⟩
  have dE : dd n i (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom (SymplecticTransfer.unif v)) =
      dd n (n - i) (Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom (SymplecticTransfer.unif v)) := by
    have c := dd_map_ringEquiv (n := n) _ tp i (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom (SymplecticTransfer.unif v))
    have u : Units.map ((ce E h.spl h.hw).symm.trans (ce E h.spl h.hw')).toRingHom.toMonoidHom
        (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom (SymplecticTransfer.unif v)) = Units.map (CMBaseChange.lcm ⟨w', h.hw'⟩).toMonoidHom (SymplecticTransfer.unif v) :=
      Units.ext (by
        show ce E h.spl h.hw' ((ce E h.spl h.hw).symm (ce E h.spl h.hw (SymplecticTransfer.unif v).val)) = ce E h.spl h.hw' (SymplecticTransfer.unif v).val
        rw [RingEquiv.symm_apply_apply])
    rw [u] at c
    exact c.trans (dd_eq_dd_sub hi _)
  rw [qw] at A
  rw [qw', show n - (n - i) = i by omega, mul_comm (n - i) i, ← dE] at B
  rw [esymm_multiset_eq_elementary] at A B Sw
  have Q0 : (√(SymplecticTransfer.qv v) : ℂ) ^ (i * (n - i)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq))
  apply mul_left_cancel₀ (mul_ne_zero Q0 hP)
  linear_combination (-(es n β)) * A + ((SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n)))) ^ i * B +
    (dd n i (Units.map (CMBaseChange.lcm ⟨w, h.hw⟩).toMonoidHom (SymplecticTransfer.unif v)) : ℂ) * Sw
end CyclicBaseChange.A.DistinguishedPeriods
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange DistinguishedPeriods
theorem dist (h : HkE) : Dist := by
  intro K L _ _ _ _ _ E n π z hn hz hC hP
  obtain ⟨μ₁, D₁, hμ, hD, ψ, hψ, hSC, hne⟩ := hP
  obtain ⟨S, hS⟩ := fix_ae hSC
  have hf : ((fun w : Pl L => (SimpleTraceFormula.CompletionExtension₄.dn w : Pl K)) '' (S : Set (Pl L))).Finite := S.finite_toSet.image _
  filter_upwards [hf.compl_mem_cofinite] with v hv spl w hw w' hw' hne' α β hα hβ
  have hout : ∀ u ∈ placesOver₃ L v, u ∉ S := fun u hu us => hv ⟨u, us, mem_dn.1 hu⟩
  have cov : ∀ u ∈ placesOver₃ L v, u = w ∨ u = w' := fun u hu => by
    have e : ({w, w'} : Finset (Pl L)) = placesOver₃ L v :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hw, hw']) (by rw [spl.1, Finset.card_pair hne'])
    rw [← e] at hu
    simpa using hu
  have gd : Gd z ψ := ⟨hSC, hC ψ hψ⟩
  exact core E h ⟨hn, hμ, hD, gd, hw, hw', hne', cov, spl, hS w (hout w hw), hS w' (hout w' hw')⟩ hz hC hψ hne hα hβ
end CyclicBaseChange.A
end
end
