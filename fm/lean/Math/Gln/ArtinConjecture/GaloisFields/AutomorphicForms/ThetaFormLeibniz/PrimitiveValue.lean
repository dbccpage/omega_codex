import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.SecondProjectionPullback
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex
open ArtinGalois.ThetaKernelLeibniz

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def cN : ℕ := (Fintype.card X.ι).factorial * X.q.factorial

lemma zero_lt_cN : 0 < cN X := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

def V2 (v : Fin (X.q + 1) → X.H) : Fin (X.q + 1) → X.H × X.H := fun i => (v i, 0)

def PrimitiveArgumentVectors {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (w : Fin n → X.H) :
    Fin (Fintype.card X.ι + X.q) → X.H × X.H :=
  fun k => Fin.append (fun j => ((0 : X.H), w j)) (V2 X v) (Fin.cast h k)

def Wof {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (w : Fin n → X.H) :
    X.ι ⊕ Fin X.q → X.H × X.H := fun s => PrimitiveArgumentVectors X h v w (finSumFinEquiv (eι X s))

def cst : ℝ := -((-1 : ℝ) ^ Fintype.card X.ι / (cN X : ℝ))

def βL {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ) :
    ((X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ)) →L[ℝ] (X.H [⋀^Fin n]→L[ℝ] ℂ) :=
  cst X • ((alternatingPullbackCLM n (ContinuousLinearMap.inr ℝ X.H X.H)).comp
    ((alternatingPostcompCLM n (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.δ => ℂ) k)).comp (fillLastSlotsCLM h (V2 X v))))

lemma βL_apply {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ)
    (f : (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ)) (w : Fin n → X.H) :
    βL X h v k f w = cst X • f (PrimitiveArgumentVectors X h v w) k := rfl

lemma wof_comp_eq_primitiveArgumentVectors {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (w : Fin n → X.H) :
    (fun k => Wof X h v w ((eι X).symm (finSumFinEquiv.symm k))) = PrimitiveArgumentVectors X h v w := by
  funext k; simp [Wof]

lemma prod_Wof {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (w : Fin n → X.H) :
    ∏ s, ‖Wof X h v w s‖ = (∏ j, ‖w j‖) * ∏ i, ‖V2 X v i‖ := by
  rw [Fintype.prod_equiv ((eι X).trans finSumFinEquiv) (fun s => ‖Wof X h v w s‖) (fun k => ‖PrimitiveArgumentVectors X h v w k‖)
    (fun s => rfl)]
  unfold PrimitiveArgumentVectors
  rw [prod_fill h]
  congr 1; refine Finset.prod_congr rfl fun j _ => ?_
  simp [Prod.norm_def]

lemma act_zero' (g : GL (Fin N) K) : X.act g 0 = 0 := by
  have h0 : (Matrix.of fun (_ : Fin N) (_ : Fin N) => (0 : ℂ)) = 0 := rfl
  funext σ a b; simp [Setup.act, hm, un, h0]

lemma Wof_act_right {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (w : Fin n → X.H)
    (g : GL (Fin N) K) : Wof X h v (fun j => X.act g (w j)) = fun s => ((Wof X h v w s).1, X.act g (Wof X h v w s).2) := by
  funext s
  simp only [Wof, PrimitiveArgumentVectors]
  rw [append_val, append_val]
  split_ifs <;> simp [V2, act_zero']

section
variable (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H)
  (Ω : FiniteAdelicGeneralLinear₂ K N → X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ))

lemma β_val (hΩw : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W, ((cN X : ℕ) : ℂ) • omW X φ η a a' p W =
      Ω a' p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))))
    (hx : x ∈ X.cone) {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ)
    (a' : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) (w : Fin n → X.H) :
    βL X h v k (Ω a' (x, y)) w = cst X • (((cN X : ℕ) : ℂ) • omW X φ η a a' (x, y) (Wof X h v w)) k := by
  rw [βL_apply, hΩw a' (x, y) ⟨hx, hy⟩, wof_comp_eq_primitiveArgumentVectors]

end
end ArtinGaloisProofs.OmegaLeibnizReindex
