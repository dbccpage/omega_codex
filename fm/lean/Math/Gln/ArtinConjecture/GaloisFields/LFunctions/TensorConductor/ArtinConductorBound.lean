import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.TensorProductConductor

variable {x : LF}

def fixP {n : ℕ} (P : x.W → Prop) (V : WD x n) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, ⨅ _ : P w, LinearMap.ker (V.ρ w - 1).mulVecLin

lemma mat_eq_one {n : ℕ} (A : Mat n) (h : ∀ v : Fin n → ℂ, A *ᵥ v = v) : A = 1 := by
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  have h2 : (A *ᵥ Pi.single j 1) i = A i j := by simp
  rw [← h2, h1]
  simp [Matrix.one_apply, Pi.single_apply]

lemma fixed_subspace_eq_top_iff {n : ℕ} (P : x.W → Prop) (V : WD x n) : fixP P V = ⊤ ↔ ∀ w, P w → V.ρ w = 1 := by
  unfold fixP
  simp only [iInf_eq_top, LinearMap.ker_eq_top]
  constructor
  · intro h w hw
    apply mat_eq_one
    intro v
    have h1 := LinearMap.congr_fun (h w hw) v
    simp only [Matrix.mulVecLin_apply, LinearMap.zero_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h1
    exact h1
  · intro h w hw
    rw [h w hw, sub_self]
    ext v
    simp

lemma tensor_apply_eq_one₂ {n m l : ℕ} {V : WD x n} {W : WD x m} {U : WD x l} (h : V.IsTensorProductWD W U) (w : x.W)
    (hV : V.ρ w = 1) (hW : W.ρ w = 1) : U.ρ w = 1 := by
  obtain ⟨-, t, hspan, ht⟩ := h
  apply mat_eq_one
  have hS : Submodule.span ℂ {c | ∃ a b, c = t a b} ≤ LinearMap.ker ((U.ρ w - 1).mulVecLin) := by
    rw [Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    simp [(ht a b).2 w, hV, hW]
  rw [hspan] at hS
  intro v
  have h1 := hS (Submodule.mem_top (x := v))
  simpa [Matrix.sub_mulVec, sub_eq_zero] using h1

lemma finrank_le_n {n : ℕ} (S : Submodule ℂ (Fin n → ℂ)) : Module.finrank ℂ S ≤ n := by
  simpa using Submodule.finrank_le S

lemma codim_fixed_tensor_le₂ (P : x.W → Prop) {n m k l : ℕ} {V : WD x n} {W : WD x k} {U : WD x l}
    (h : V.IsTensorProductWD W U) (hk : k ≤ m) :
    ((l : ℚ) - Module.finrank ℂ (fixP P U)) ≤
      (n * m : ℚ) * (((n : ℚ) - Module.finrank ℂ (fixP P V)) + ((k : ℚ) - Module.finrank ℂ (fixP P W))) := by
  have hl : l = n * k := h.1
  have hV := finrank_le_n (fixP P V)
  have hW := finrank_le_n (fixP P W)
  have hVq : (Module.finrank ℂ (fixP P V) : ℚ) ≤ n := by exact_mod_cast hV
  have hWq : (Module.finrank ℂ (fixP P W) : ℚ) ≤ k := by exact_mod_cast hW
  have hnm : (0:ℚ) ≤ n * m := by positivity
  by_cases hfull : fixP P V = ⊤ ∧ fixP P W = ⊤
  · have hUtop : fixP P U = ⊤ := by
      simp only [fixed_subspace_eq_top_iff] at hfull ⊢
      intro w hw
      exact tensor_apply_eq_one₂ h w (hfull.1 w hw) (hfull.2 w hw)
    rw [hUtop, finrank_top, Module.finrank_fin_fun]
    have : (0:ℚ) ≤ ((n : ℚ) - Module.finrank ℂ (fixP P V)) + ((k : ℚ) - Module.finrank ℂ (fixP P W)) := by
      linarith
    simp only [sub_self]
    positivity
  · have hlt : Module.finrank ℂ (fixP P V) < n ∨ Module.finrank ℂ (fixP P W) < k := by
      by_contra hc
      push Not at hc
      apply hfull
      exact ⟨Submodule.eq_top_of_finrank_eq (by simp; omega), Submodule.eq_top_of_finrank_eq (by simp; omega)⟩
    have h1 : (1:ℚ) ≤ ((n : ℚ) - Module.finrank ℂ (fixP P V)) + ((k : ℚ) - Module.finrank ℂ (fixP P W)) := by
      rcases hlt with h' | h'
      · have : (Module.finrank ℂ (fixP P V) : ℚ) + 1 ≤ n := by exact_mod_cast h'
        linarith
      · have : (Module.finrank ℂ (fixP P W) : ℚ) + 1 ≤ k := by exact_mod_cast h'
        linarith
    have hlq : (l : ℚ) ≤ n * m := by
      rw [hl]; push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
    have : (0:ℚ) ≤ Module.finrank ℂ (fixP P U) := by positivity
    nlinarith

def ActsThroughRamificationGroup (L : IntermediateField x.K x.Kb) (i : ℕ) (w : x.W) : Prop :=
  deg w = 0 ∧ ∃ σ ∈ WeilDeligneDictionary.ramGroup L i, ∀ z : L, (σ z : x.Kb) = w.1.1 z

lemma ramFix_eq {n : ℕ} (V : WD x n) (L : IntermediateField x.K x.Kb) (i : ℕ) :
    WeilDeligneDictionary.ramFix V L i = fixP (ActsThroughRamificationGroup L i) V := rfl

def RamFin (L : IntermediateField x.K x.Kb) (N : ℕ) : Prop :=
  ∀ i, N ≤ i → ∀ w, ActsThroughRamificationGroup L i w → ∀ z ∈ L, w.1.1 z = z

lemma fix_top_of {n : ℕ} {V : WD x n} {L : IntermediateField x.K x.Kb} {N : ℕ} (hT : WeilDeligneDictionary.Through V L)
    (hR : RamFin L N) (i : ℕ) (hi : N ≤ i) : fixP (ActsThroughRamificationGroup L i) V = ⊤ := by
  rw [fixed_subspace_eq_top_iff]
  intro w hw
  exact hT.2.2 w hw.1 (hR i hi w hw)

def wild {n : ℕ} (V : WD x n) (L : IntermediateField x.K x.Kb) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (WeilDeligneDictionary.ramGroup L i) : ℚ) / Nat.card (WeilDeligneDictionary.ramGroup L 0) * (n - Module.finrank ℂ (WeilDeligneDictionary.ramFix V L i))

lemma artin_eq {n : ℕ} (V : WD x n) (L : IntermediateField x.K x.Kb) :
    WeilDeligneDictionary.artinCond V L = wild V L + ((Module.finrank ℂ V.inv : ℚ) - Module.finrank ℂ V.inertiaInvariantsKerMonodromy) := rfl

lemma through_tensor {n k l : ℕ} {V : WD x n} {W : WD x k} {U : WD x l} {L : IntermediateField x.K x.Kb}
    (h : V.IsTensorProductWD W U) (hV : WeilDeligneDictionary.Through V L) (hW : WeilDeligneDictionary.Through W L) : WeilDeligneDictionary.Through U L :=
  ⟨hV.1, hV.2.1, fun w hw hz => tensor_apply_eq_one₂ h w (hV.2.2 w hw hz) (hW.2.2 w hw hz)⟩

lemma through_sup {n k : ℕ} {V : WD x n} {W : WD x k} {L₁ L₂ : IntermediateField x.K x.Kb}
    (h₁ : WeilDeligneDictionary.Through V L₁) (h₂ : WeilDeligneDictionary.Through W L₂) : WeilDeligneDictionary.Through V (L₁ ⊔ L₂) ∧ WeilDeligneDictionary.Through W (L₁ ⊔ L₂) := by
  obtain ⟨hfd1, hg1, hρ1⟩ := h₁
  obtain ⟨hfd2, hg2, hρ2⟩ := h₂
  have := hfd1; have := hfd2; have := hg1; have := hg2
  refine ⟨⟨inferInstance, inferInstance, fun w hw hz => hρ1 w hw fun z hz1 => hz z ?_⟩,
    ⟨inferInstance, inferInstance, fun w hw hz => hρ2 w hw fun z hz1 => hz z ?_⟩⟩
  · exact (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hz1
  · exact (le_sup_right : L₂ ≤ L₁ ⊔ L₂) hz1

def term {d : ℕ} (X : WD x d) (L : IntermediateField x.K x.Kb) (i : ℕ) : ℚ :=
  (Nat.card (WeilDeligneDictionary.ramGroup L i) : ℚ) / Nat.card (WeilDeligneDictionary.ramGroup L 0) * (d - Module.finrank ℂ (WeilDeligneDictionary.ramFix X L i))

lemma wild_eq_sum {d : ℕ} {X : WD x d} {L : IntermediateField x.K x.Kb} {N : ℕ} (hX : WeilDeligneDictionary.Through X L)
    (hR : RamFin L N) : wild X L = ∑ i ∈ Finset.range N, term X L i := by
  show ∑ᶠ i, term X L i = _
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  push Not at hc
  apply hi
  rw [term, ramFix_eq, fix_top_of hX hR i hc, finrank_top, Module.finrank_fin_fun, sub_self, mul_zero]

lemma term_nonneg {d : ℕ} (X : WD x d) (L : IntermediateField x.K x.Kb) (i : ℕ) : 0 ≤ term X L i := by
  unfold term
  have : (Module.finrank ℂ (WeilDeligneDictionary.ramFix X L i) : ℚ) ≤ d := by exact_mod_cast finrank_le_n _
  have : (0 : ℚ) ≤ d - Module.finrank ℂ (WeilDeligneDictionary.ramFix X L i) := by linarith
  positivity

lemma conductor_term_tensor_le {n m k l : ℕ} {V : WD x n} {W : WD x k} {U : WD x l} (L : IntermediateField x.K x.Kb)
    (h : V.IsTensorProductWD W U) (hk : k ≤ m) (i : ℕ) : term U L i ≤ (n * m : ℚ) * (term V L i + term W L i) := by
  have hg : (0:ℚ) ≤ (Nat.card (WeilDeligneDictionary.ramGroup L i) : ℚ) / Nat.card (WeilDeligneDictionary.ramGroup L 0) := by positivity
  have h0 := codim_fixed_tensor_le₂ (ActsThroughRamificationGroup L i) h hk
  rw [← ramFix_eq, ← ramFix_eq, ← ramFix_eq] at h0
  have h1 := mul_le_mul_of_nonneg_left h0 hg
  unfold term
  exact h1.trans (le_of_eq (by ring))

lemma nPart {d : ℕ} (X : WD x d) : (0 : ℚ) ≤ (Module.finrank ℂ X.inv : ℚ) - Module.finrank ℂ X.inertiaInvariantsKerMonodromy ∧
    (Module.finrank ℂ X.inv : ℚ) - Module.finrank ℂ X.inertiaInvariantsKerMonodromy ≤ d := by
  have h1 : Module.finrank ℂ X.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ X.inv := Submodule.finrank_mono inf_le_left
  have h2 := finrank_le_n X.inv
  constructor
  · have : (Module.finrank ℂ X.inertiaInvariantsKerMonodromy : ℚ) ≤ Module.finrank ℂ X.inv := by exact_mod_cast h1
    linarith
  · have : (Module.finrank ℂ X.inv : ℚ) ≤ d := by exact_mod_cast h2
    have : (0:ℚ) ≤ Module.finrank ℂ X.inertiaInvariantsKerMonodromy := by positivity
    linarith

lemma artinCond_tensor_le {n m k l : ℕ} {V : WD x n} {W : WD x k} {U : WD x l} {L : IntermediateField x.K x.Kb} {N : ℕ}
    (h : V.IsTensorProductWD W U) (hk : k ≤ m) (hV : WeilDeligneDictionary.Through V L) (hW : WeilDeligneDictionary.Through W L) (hR : RamFin L N) :
    WeilDeligneDictionary.artinCond U L ≤ (n * m : ℚ) * (WeilDeligneDictionary.artinCond V L + WeilDeligneDictionary.artinCond W L) + n * m := by
  have hU := through_tensor h hV hW
  rw [artin_eq, artin_eq, artin_eq, wild_eq_sum hU hR, wild_eq_sum hV hR, wild_eq_sum hW hR]
  have hs : ∑ i ∈ Finset.range N, term U L i ≤
      (n * m : ℚ) * (∑ i ∈ Finset.range N, term V L i + ∑ i ∈ Finset.range N, term W L i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => conductor_term_tensor_le L h hk i
  have hl : l = n * k := h.1
  have hlq : (l : ℚ) ≤ n * m := by
    rw [hl]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  obtain ⟨-, hU2⟩ := nPart U
  obtain ⟨hV1, -⟩ := nPart V
  obtain ⟨hW1, -⟩ := nPart W
  have hnm : (0:ℚ) ≤ n * m := by positivity
  nlinarith

end ArtinGaloisProofs.TensorProductConductor
