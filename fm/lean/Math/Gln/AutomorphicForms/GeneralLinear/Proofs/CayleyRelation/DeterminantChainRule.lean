import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantChainRule
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable (k : Type) [Field k] [NumberField k]

def SmoothFunctionSubmodule (m : ℕ) : Submodule ℂ ((Fin m → EE k) → ℂ) where
  carrier := {b | ContDiff ℝ (⊤ : ℕ∞) b}
  add_mem' := fun {a b} ha hb => by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    exact ContDiff.add ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact contDiff_const
  smul_mem' := fun c b hb => by
    rw [Set.mem_ofPred_eq] at hb ⊢
    exact ContDiff.const_smul c hb

variable {k}

theorem sm {m : ℕ} (b : SmoothFunctionSubmodule k m) : ContDiff ℝ (⊤ : ℕ∞) b.1 := by
  have h : b.1 ∈ {b : (Fin m → EE k) → ℂ | ContDiff ℝ (⊤ : ℕ∞) b} := b.2
  rwa [Set.mem_ofPred_eq] at h

theorem ms {m : ℕ} {b : (Fin m → EE k) → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) b) : b ∈ SmoothFunctionSubmodule k m := by
  have h' : b ∈ {b : (Fin m → EE k) → ℂ | ContDiff ℝ (⊤ : ℕ∞) b} := by rwa [Set.mem_ofPred_eq]
  exact h'

def D (hd : DeterminantOperators.PartialDerivativeSmoothCommute) {m : ℕ} (σ : k →+* ℂ) (p : Fin m) : Module.End ℂ (SmoothFunctionSubmodule k m) where
  toFun b := ⟨dS σ p b.1, ms (hd k m σ p b.1 (sm b)).1⟩
  map_add' b b' := Subtype.ext ((hd k m σ p b.1 (sm b)).2.2.2.1 b'.1 (sm b'))
  map_smul' c b := Subtype.ext ((hd k m σ p b.1 (sm b)).2.2.2.2 c)

theorem D_comm (hd : DeterminantOperators.PartialDerivativeSmoothCommute) {m : ℕ} (σ : k →+* ℂ) (p p' : Fin m) : Commute (D hd σ p) (D hd σ p') := by
  refine LinearMap.ext fun b => Subtype.ext ?_
  exact (hd k m σ p b.1 (sm b)).2.2.1 σ p'

theorem fold_d (hd : DeterminantOperators.PartialDerivativeSmoothCommute) {m n : ℕ} (σ : k →+* ℂ) (g : Fin n → Fin m) (l : List (Fin n)) (b : SmoothFunctionSubmodule k m) :
    l.foldr (fun c h => dS σ (g c) h) b.1 = ((l.map fun c => D hd σ (g c)).prod b).1 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    rfl

theorem fold_p {m n : ℕ} {T : Type} (Φ : ((Fin m → EE k) → ℂ) → T) (P : Fin n → Fin n → T → T) (E : Fin n → Fin n → Module.End ℂ (SmoothFunctionSubmodule k m))
    (h : ∀ a c (b : SmoothFunctionSubmodule k m), P a c (Φ b.1) = Φ (E a c b).1) (g : Fin n → Fin n) (l : List (Fin n)) (b : SmoothFunctionSubmodule k m) :
    l.foldr (fun c h => P (g c) c h) (Φ b.1) = Φ ((l.map fun c => E (g c) c).prod b).1 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ih, h]

theorem det_map_placeProjection (hs : DeterminantOperators.EmbeddingRingMapSection) {n : ℕ} (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) :
    (Matrix.of fun r a => sS σ (Y r a)).det = sS σ Y.det := by
  obtain ⟨h1, hm, ha, -⟩ := hs k σ
  let f : EE k →+* ℂ :=
    { toFun := sS σ, map_one' := h1, map_mul' := hm, map_add' := ha
      map_zero' := by have := ha 0 0; simpa using this }
  exact (RingHom.map_det f Y).symm

theorem core (hs : DeterminantOperators.EmbeddingRingMapSection) (hd : DeterminantOperators.PartialDerivativeSmoothCommute) (hO : DetCommutingOperatorsMul) {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k))
    (h1 : ∀ b : (Fin (n * n) → EE k) → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → ∀ a c : Fin n,
      pM a c (fun x : Mx n 𝕜 => b (aS σ Y x)) = fun x => ∑ r, sS σ (Y r a) * dS σ (finProdFinEquiv (r, c)) b (aS σ Y x))
    (b : (Fin (n * n) → EE k) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : Mx n 𝕜) :
    ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) * (List.finRange n).foldr (fun c h => pM (τ c) c h) (fun x : Mx n 𝕜 => b (aS σ Y x)) x
      = sS σ Y.det * Dsg σ b (aS σ Y x) := by
  let B : SmoothFunctionSubmodule k (n * n) := ⟨b, ms hb⟩
  let d : Fin n → Fin n → Module.End ℂ (SmoothFunctionSubmodule k (n * n)) := fun a c => D hd σ (finProdFinEquiv (a, c))
  let y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r a => sS σ (Y r a)
  have O := hO (SmoothFunctionSubmodule k (n * n)) n d y (fun a c a' c' => D_comm hd σ _ _)
  have O' := congrArg (fun L => (L B).1 (aS σ Y x)) O
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at O'
  have hE : ∀ a c (b : SmoothFunctionSubmodule k (n * n)), pM a c ((fun w (x : Mx n 𝕜) => w (aS σ Y x)) b.1)
      = (fun w (x : Mx n 𝕜) => w (aS σ Y x)) ((fun a c => ∑ r, y r a • d r c) a c b).1 := by
    intro a c b
    rw [h1 b.1 (sm b) a c]
    funext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rfl
  have L : ∀ τ : Equiv.Perm (Fin n), (List.finRange n).foldr (fun c h => pM (τ c) c h) (fun x : Mx n 𝕜 => b (aS σ Y x))
      = fun x => (((List.finRange n).map fun c => ∑ r, y r (τ c) • d r c).prod B).1 (aS σ Y x) :=
    fun τ => fold_p (fun w (x : Mx n 𝕜) => w (aS σ Y x)) pM (fun a c => ∑ r, y r a • d r c) hE τ _ B
  have R : ∀ τ : Equiv.Perm (Fin n), (List.finRange n).foldr (fun c h => dS σ (finProdFinEquiv (τ c, c)) h) b
      = (((List.finRange n).map fun c => d (τ c) c).prod B).1 :=
    fun τ => fold_d hd σ (fun c => finProdFinEquiv (τ c, c)) _ B
  simp only [Dsg, L, R]
  rw [← det_map_placeProjection hs]
  exact O'

theorem main : DeterminantOperators.EmbeddingRingMapSection → DeterminantOperators.PartialDerivativeSmoothCommute → St_ch1 → DetCommutingOperatorsMul → CayleyOperatorChainRule := by
  intro hs hd h1 hO k _ _ n σ Y b hb
  exact ⟨fun hr x => core hs hd hO n σ Y (fun b hb => (h1 k n σ Y b hb).1 hr) b hb x,
    fun hr x => core hs hd hO n σ Y (fun b hb => (h1 k n σ Y b hb).2 hr) b hb x⟩

end GeneralLinearForms.Proofs₂.DeterminantChainRule
