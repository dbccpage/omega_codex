import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.KernelBound
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

lemma ofReal_sum_sum_sum_norm {T I J' : Type} [Fintype T] [Fintype I] [Fintype J'] (f : T → I → J' → ℂ) :
    ENNReal.ofReal (∑ τ, ∑ i, ∑ j, ‖f τ i j‖) = ∑ τ, ∑ i, ∑ j, ‖f τ i j‖ₑ := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact Finset.sum_congr rfl fun j _ => ofReal_norm _

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma emb_ne (X : Setup K N) (l : GL (Fin N) K) : ArtinGaloisProofs.z6pull.emb X l.val ≠ 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  intro h
  have h0 : ArtinGaloisProofs.z6pull.emb X (0 : Matrix (Fin N) (Fin N) K) = 0 := by
    funext i; simp [ArtinGaloisProofs.z6pull.emb]
  have := ArtinGaloisProofs.z6pull.emb_inj X (h.trans h0.symm)
  exact l.ne_zero this

lemma pt_sum (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x0 : X.H) (hx : x ∈ X.cone)
    (hx0 : x0 ∈ X.cone) (t : ℝ) (ht : 0 < t) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (BL Bα Bβ G0 : ℝ) (h0 : 0 ≤ BL) (h1 : 0 ≤ Bα) (h2 : 0 ≤ Bβ)
    (hG0 : 0 ≤ G0)
    (hBL : ∀ y : X.ι ⊕ X.ι, ‖X.dlog x (vv X y).1‖ ≤ BL)
    (hBα : ∀ vs : Fin X.q' → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖α vs‖ ≤ Bα)
    (hBβ : ∀ vs : Fin X.q → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖β vs‖ ≤ Bβ)
    (hG : ∀ τ i j, ∑' y : X.ι → ℂ, (if y = 0 then 0 else ‖gT (X.frac P φ a a' (Pi.single i 1) (Pi.single j 1))
        (t • (X.form x x0 : X.ι → X.ι → ℂ)) (fun k => X.formDerivative x (t • x0) (wT X τ k)) y‖ₑ) ≤ ENNReal.ofReal G0) :
    ∑' l : GL (Fin N) K, ‖φ (a⁻¹ * iK K N l * a').val * X.ker x (t • x0) l α β‖ₑ ≤
      ENNReal.ofReal (‖c0 X‖ * BL * Bα * Bβ *
        ∑ _τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q), ∑ _i : X.δ, ∑ _j : X.δ, G0) := by
  have hx' : t • x0 ∈ X.cone := cone_smul X hx0 ht
  have hGt : ∀ τ i j y, ArtinGaloisProofs.z6pull.ThetaSummandAt X P φ a a' (Pi.single i 1) (Pi.single j 1) x (t • x0) (wT X τ) y =
      gT (X.frac P φ a a' (Pi.single i 1) (Pi.single j 1)) (t • (X.form x x0 : X.ι → X.ι → ℂ))
        (fun k => X.formDerivative x (t • x0) (wT X τ k)) y := by
    intro τ i j y; unfold ArtinGaloisProofs.z6pull.ThetaSummandAt gT; rw [form_smul]
  have hinj : Function.Injective (fun l : GL (Fin N) K => ArtinGaloisProofs.z6pull.emb X l.val) :=
    (ArtinGaloisProofs.z6pull.emb_inj X).comp (fun _ _ h => Units.ext h)
  have hK0 : 0 ≤ ‖c0 X‖ * BL * Bα * Bβ := by positivity
  calc ∑' l : GL (Fin N) K, ‖φ (a⁻¹ * iK K N l * a').val * X.ker x (t • x0) l α β‖ₑ
      ≤ ∑' l : GL (Fin N) K, ENNReal.ofReal (‖c0 X‖ * BL * Bα * Bβ) * ∑ τ, ∑ i, ∑ j,
          ‖ArtinGaloisProofs.z6pull.ThetaSummandAt X P φ a a' (Pi.single i 1) (Pi.single j 1) x (t • x0) (wT X τ)
            (ArtinGaloisProofs.z6pull.emb X l.val)‖ₑ := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← ofReal_norm, ← ofReal_sum_sum_sum_norm, ← ENNReal.ofReal_mul hK0]
        exact ENNReal.ofReal_le_ofReal (ker_bound X P hP φ a a' x (t • x0) hx hx' l α β BL Bα Bβ h0 h1 h2
          hBL hBα hBβ)
    _ = ENNReal.ofReal (‖c0 X‖ * BL * Bα * Bβ) * ∑ τ, ∑ i, ∑ j, ∑' l : GL (Fin N) K,
          ‖ArtinGaloisProofs.z6pull.ThetaSummandAt X P φ a a' (Pi.single i 1) (Pi.single j 1) x (t • x0) (wT X τ)
            (ArtinGaloisProofs.z6pull.emb X l.val)‖ₑ := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ENNReal.ofReal (‖c0 X‖ * BL * Bα * Bβ) * ∑ _τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q),
          ∑ _i : X.δ, ∑ _j : X.δ, ENNReal.ofReal G0 := by
        gcongr with τ _ i _ j _
        refine le_trans ?_ (hG τ i j)
        refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
        refine tsum_congr fun l => ?_
        simp only [if_neg (emb_ne X l), hGt]
    _ = ENNReal.ofReal (‖c0 X‖ * BL * Bα * Bβ *
          ∑ _τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q), ∑ _i : X.δ, ∑ _j : X.δ, G0) := by
        rw [ENNReal.ofReal_mul hK0]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hG0)]

end ArtinGaloisProofs.ThetaIntegralUnfolding
