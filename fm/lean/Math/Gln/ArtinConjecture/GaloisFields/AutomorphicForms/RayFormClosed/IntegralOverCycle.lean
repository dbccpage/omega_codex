import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.FaceIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

section core2
variable {q' n : ℕ} (Ωf : FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ)
  (hs : ∀ a v', ContDiffOn ℝ ∞ (Ωf a v') (O2 X))
  (hadd : ∀ a v₁ v₂ p W, p ∈ O2 X → Ωf a (v₁ + v₂) p W = Ωf a v₁ p W + Ωf a v₂ p W)
  (hsmul : ∀ a (c : ℂ) v₁ p W, p ∈ O2 X → Ωf a (c • v₁) p W = c * Ωf a v₁ p W)
  (hmv : ∀ a (g : GL (Fin N) K) u0, u0 ∈ X.U → ∀ x0 x, x0 ∈ X.cone → x ∈ X.cone →
    ∀ v' (W : Fin (n + 1 + q') → HermitianPairSpace X),
      Ωf (iK K N g * a * u0) v' (X.act g x0, x) (fun k => (X.act g (W k).1, (W k).2)) =
        Ωf a ((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') (x0, x) W)
  {x : X.H} (hx : x ∈ X.cone) (U : Fin (q' + 1) → X.H)

include hs hadd hsmul hmv hx in
lemma Fv_act₂ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) :
    FaceIntegralVector X Ωf (x := x) U (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ FaceIntegralVector X Ωf (x := x) U a y := by
  have hT : ∀ v', FaceInt X Ωf (x := x) U (iK K N g * a * u) v' (fun i => X.act g (y i)) =
      FaceInt X Ωf (x := x) U a ((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') y := by
    intro v'
    unfold FaceInt
    refine setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => ?_
    have hW : ConcatenatedVectors U (fun i => (X.act g (y i.succ) - X.act g (y 0), (0 : X.H))) =
        fun k => (X.act g (ConcatenatedVectors U (fun i => (y i.succ - y 0, (0 : X.H))) k).1,
          (ConcatenatedVectors U (fun i => (y i.succ - y 0, (0 : X.H))) k).2) := by
      funext k
      simp only [ConcatenatedVectors]
      split_ifs
      · simp [← congruenceActionLinear_apply, map_sub]
      · simp [act_zero']
    simp only [pt_act, hW]
    exact hmv a g u hu _ x (pt_mem X y hy t ht) hx _ _
  funext s
  simp only [FaceIntegralVector]
  rw [hT, face_lin X Ωf hs hadd hsmul hx U a _ y hy]
  simp only [Setup.ρ, Bool.false_eq_true, if_false]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct_single]

end core2

theorem core (hS : StS) {q q' : ℕ} (Ωf : FiniteAdelicGeneralLinear₂ K N → (X.δ → ℂ) → HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (q + q')]→L[ℝ] ℂ)
    (hs : ∀ a v', ContDiffOn ℝ ∞ (Ωf a v') (O2 X))
    (hcl : ∀ a v' p, p ∈ O2 X → extDeriv (Ωf a v') p = 0)
    (hadd : ∀ a v₁ v₂ p W, p ∈ O2 X → Ωf a (v₁ + v₂) p W = Ωf a v₁ p W + Ωf a v₂ p W)
    (hsmul : ∀ a (c : ℂ) v₁ p W, p ∈ O2 X → Ωf a (c • v₁) p W = c * Ωf a v₁ p W)
    (hmv : ∀ a (g : GL (Fin N) K) u0, u0 ∈ X.U → ∀ x0 x, x0 ∈ X.cone → x ∈ X.cone →
      ∀ v' (W : Fin (q + q') → HermitianPairSpace X),
        Ωf (iK K N g * a * u0) v' (X.act g x0, x) (fun k => (X.act g (W k).1, (W k).2)) =
          Ωf a ((X.tensorRepMatrix fun σ => g.val.map σ)ᵀ *ᵥ v') (x0, x) W)
    (z : FiniteAdelicGeneralLinear₂ K N × (Fin (q + 1) → X.H) →₀ (X.δ → ℂ)) (hz : ∀ c ∈ z.support, ∀ i, c.2 i ∈ X.cone)
    (hcyc : ∀ F : FiniteAdelicGeneralLinear₂ K N → (Fin q → X.H) → X.δ → ℂ, 0 < q →
      (∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        F (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ (!true) g *ᵥ F a y) →
      (z.sum fun c v => ∑ i : Fin (q + 1), (-1) ^ i.val * (F c.1 (c.2 ∘ i.succAbove) ⬝ᵥ v)) = 0)
    {x : X.H} (hx : x ∈ X.cone) (U : Fin (q' + 1) → X.H) :
    (z.sum fun c v' => ∫ t in Setup.simp q, ∑ k : Fin (q' + 1), (-1 : ℂ) ^ k.val *
      fderiv ℝ (fun p => Ωf c.1 v' p (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x)
        ((0 : X.H), U k)) = 0 := by
  have hO := isOpen_pairDomain X
  have hpt : ∀ c ∈ z.support, ∀ v', (∫ t in Setup.simp q, ∑ k : Fin (q' + 1), (-1 : ℂ) ^ k.val *
      fderiv ℝ (fun p => Ωf c.1 v' p (SplitVectorFamily (fun j => c.2 j.succ - c.2 0) (Fin.removeNth k U))) (X.pt c.2 t, x)
        ((0 : X.H), U k)) =
      -(-1 : ℂ) ^ q * ∫ t in Setup.simp q, ∑ i : Fin q, (-1 : ℂ) ^ i.val *
        fderiv ℝ (fun p => Ωf c.1 v' p (Fin.removeNth (⟨i.val, by omega⟩ : Fin (q + q' + 1))
          (SplitVectorFamilySucc (fun j => c.2 j.succ - c.2 0) U))) (X.pt c.2 t, x) (c.2 i.succ - c.2 0, (0 : X.H)) := by
    intro c hc v'
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (simp_compact _).measurableSet fun t ht => ?_
    have hp : (X.pt c.2 t, x) ∈ O2 X := ⟨pt_mem X c.2 (hz c hc) t ht, hx⟩
    exact split_pt X (Ωf c.1 v') (((hs _ _).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      (hcl _ _ _ hp) (fun j => c.2 j.succ - c.2 0) U
  rw [Finsupp.sum, Finset.sum_congr rfl fun c hc => hpt c hc (z c)]
  cases q with
  | zero => simp
  | succ n =>
    rw [Finset.sum_congr rfl fun c hc => by
      rw [stokes_step X hS (Ωf c.1 (z c)) (hs _ _) c.2 (hz c hc) hx U]]
    have hF : ∀ c ∈ z.support, ∀ j : Fin (n + 2), (∫ t in Setup.simp n, Ωf c.1 (z c) (X.pt (c.2 ∘ j.succAbove) t, x)
        (ConcatenatedVectors U (fun i => ((c.2 ∘ j.succAbove) i.succ - (c.2 ∘ j.succAbove) 0, (0 : X.H))))) =
        FaceIntegralVector X Ωf (x := x) U c.1 (c.2 ∘ j.succAbove) ⬝ᵥ z c := fun c hc j =>
      face_lin X Ωf hs hadd hsmul hx U c.1 (z c) _ (fun i => hz c hc _)
    have hcy := hcyc (FaceIntegralVector X Ωf (x := x) U) (Nat.succ_pos n)
      (fun g a u hu y hy => Fv_act₂ X Ωf hs hadd hsmul hmv hx U g a u hu y hy)
    rw [Finsupp.sum] at hcy
    rw [Finset.sum_congr rfl fun c hc => by
      rw [Finset.sum_congr rfl fun j _ => by rw [hF c hc j]], ← Finset.mul_sum, hcy, mul_zero]

end ArtinGaloisProofs.RayFormClosedness
