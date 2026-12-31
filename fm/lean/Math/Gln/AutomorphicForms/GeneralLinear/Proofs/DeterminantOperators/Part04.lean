import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DerivationWords
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

section abs
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ι → (E → ℂ) → (E → ℂ))

def IsCommutingOperatorFamily : Prop := ∀ (i : ι) (b : E → ℂ), ContDiff ℝ (⊤ : ℕ∞) b →
  ContDiff ℝ (⊤ : ℕ∞) (d i b) ∧ tsupport (d i b) ⊆ tsupport b ∧ (∀ j, d i (d j b) = d j (d i b)) ∧
  (∀ b', ContDiff ℝ (⊤ : ℕ∞) b' → d i (fun x => b x + b' x) = fun x => d i b x + d i b' x) ∧ ∀ c : ℂ, d i (fun x => c * b x) = fun x => c * d i b x

def W (L : List ι) (b : E → ℂ) : E → ℂ := L.foldr (fun i h => d i h) b

variable {d}

theorem Wsm (H : IsCommutingOperatorFamily d) (L : List ι) (b : E → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (W d L b) ∧ tsupport (W d L b) ⊆ tsupport b := by
  induction L with
  | nil => exact ⟨hb, subset_rfl⟩
  | cons i L ih => exact ⟨(H i _ ih.1).1, (H i _ ih.1).2.1.trans ih.2⟩

theorem word_apply_add (H : IsCommutingOperatorFamily d) (L : List ι) (b b' : E → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hb' : ContDiff ℝ (⊤ : ℕ∞) b') :
    W d L (fun x => b x + b' x) = fun x => W d L b x + W d L b' x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change d i (W d L _) = fun x => d i (W d L b) x + d i (W d L b') x
    rw [ih]; exact (H i _ (Wsm H L b hb).1).2.2.2.1 _ (Wsm H L b' hb').1

theorem word_apply_const_mul (H : IsCommutingOperatorFamily d) (L : List ι) (b : E → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (c : ℂ) :
    W d L (fun x => c * b x) = fun x => c * W d L b x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change d i (W d L _) = fun x => c * d i (W d L b) x
    rw [ih]; exact (H i _ (Wsm H L b hb).1).2.2.2.2 c

theorem derivationWord_sum (H : IsCommutingOperatorFamily d) (L : List ι) {T : Type} (s : Finset T) (c : T → ℂ) (g : T → E → ℂ) (hg : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (g t)) :
    W d L (fun x => ∑ t ∈ s, c t * g t x) = fun x => ∑ t ∈ s, c t * W d L (g t) x := by
  induction s using Finset.induction_on with
  | empty =>
    have := word_apply_const_mul H L (fun _ => (0 : ℂ)) contDiff_const 0
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [word_apply_add H L (fun x => c a * g a x) (fun x => ∑ t ∈ s, c t * g t x) (contDiff_const.mul (hg a))
      (ContDiff.sum fun t _ => contDiff_const.mul (hg t)), ih, word_apply_const_mul H L _ (hg a)]

theorem dW (H : IsCommutingOperatorFamily d) (i : ι) (L : List ι) (b : E → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    d i (W d L b) = W d L (d i b) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change d i (d j (W d L b)) = d j (W d L (d i b))
    rw [(H i _ (Wsm H L b hb).1).2.2.1 j, ih]

theorem WW (H : IsCommutingOperatorFamily d) (L L' : List ι) (b : E → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    W d L (W d L' b) = W d L' (W d L b) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change d i (W d L (W d L' b)) = W d L' (d i (W d L b))
    rw [ih, dW H i L' _ (Wsm H L b hb).1]

end abs

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def dd (i : (k →+* ℂ) × Fin (n * n)) (b : (Fin (n * n) → EE k) → ℂ) : (Fin (n * n) → EE k) → ℂ := dS i.1 i.2 b

def LL (σ : k →+* ℂ) (τ : Equiv.Perm (Fin n)) : List ((k →+* ℂ) × Fin (n * n)) :=
  (List.finRange n).map fun c => (σ, finProdFinEquiv (τ c, c))

theorem Dsg_eq (σ : k →+* ℂ) (b : (Fin (n * n) → EE k) → ℂ) :
    Dsg σ b = fun x => ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (((τ.sign : ℤ) : ℂ)) * W dd (LL σ τ) b x := by
  funext x
  simp only [Dsg, W, LL, List.foldr_map, dd]

theorem main : PartialDerivativeSmoothCommute → DeterminantOperatorSmoothCommute := by
  intro h k _ _ n σ b hb
  have H : IsCommutingOperatorFamily (dd (k := k) (n := n)) := fun i b hb => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h k (n * n) i.1 i.2 b hb
    exact ⟨h1, h2, fun j => h3 j.1 j.2, h4, h5⟩
  have hs : ∀ σ τ, ContDiff ℝ (⊤ : ℕ∞) (W dd (LL (n := n) σ τ) b) := fun σ τ => (Wsm H _ b hb).1
  refine ⟨?_, ?_, fun σ' => ?_⟩
  · rw [Dsg_eq]; exact ContDiff.sum fun t _ => contDiff_const.mul (hs σ t)
  · refine closure_minimal (fun x hx => ?_) (isClosed_tsupport b)
    by_contra hx'
    apply hx
    rw [Dsg_eq]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have : x ∉ tsupport (W dd (LL σ τ) b) := fun h' => hx' ((Wsm H _ b hb).2 h')
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  · rw [Dsg_eq σ' b, Dsg_eq σ b, Dsg_eq, Dsg_eq]
    funext x
    simp only [derivationWord_sum H _ _ _ _ (hs _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [WW H _ _ b hb]; ring

end GeneralLinearForms.Proofs₂.DerivationWords
