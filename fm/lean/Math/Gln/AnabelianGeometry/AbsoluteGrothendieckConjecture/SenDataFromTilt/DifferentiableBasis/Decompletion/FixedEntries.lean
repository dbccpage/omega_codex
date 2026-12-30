import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.GeneratorMatrix

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem czeroMatrixGaloisHom_czeroMatrixGaloisHom {I : Type} [Nonempty I] (σ τ : baseGaloisGroup p) (X : nullColMatrix ℂ_[p] I) :
    czeroMatrixGaloisHom σ (czeroMatrixGaloisHom τ X) = czeroMatrixGaloisHom (σ * τ) X :=
  Subtype.ext (funext fun i => funext fun j => baseGaloisGroup_smul_smul σ τ (X.1 i j))

theorem smul_twisted_conj_entry_eq {I : Type} [Nonempty I] {H H' : Subgroup (baseGaloisGroup p)}
    {V : baseGaloisGroup p → I → I → ℂ_[p]} {g0 : baseGaloisGroup p} {F0 F0' : I → I → ℂ_[p]}
    (hV : isIntegralContinuousCocycle p H V) (hH'H : H' ≤ H) (hg0 : g0 ∈ H') (hF0 : isNullColMatrix F0)
    (hF0' : isNullColMatrix F0') (hFF' : tsumMatrixMul F0 F0' = infiniteIdentityMatrix)
    (hF'F : tsumMatrixMul F0' F0 = infiniteIdentityMatrix)
    (hfix : ∀ τ ∈ H' ⊓ cyclotomicCharKer p, tsumMatrixMul (V τ) (fun i k => τ • F0 i k) = F0)
    (τ : baseGaloisGroup p) (hτ : τ ∈ H' ⊓ cyclotomicCharKer p) (k' k : I) :
    τ • tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) k' k =
      tsumMatrixMul F0' (tsumMatrixMul (V g0) (fun i k => g0 • F0 i k)) k' k := by
  have hVm : ∀ σ ∈ H, isNullColMatrix (V σ) := fun σ hσ => (hV.1 σ hσ).1
  let mV : ∀ σ, σ ∈ H → nullColMatrix ℂ_[p] I := fun σ hσ => ⟨V σ, hVm σ hσ⟩
  have hcoc : ∀ σ (hσ : σ ∈ H) τ (hτ : τ ∈ H),
      mV (σ * τ) (H.mul_mem hσ hτ) = mV σ hσ * czeroMatrixGaloisHom σ (mV τ hτ) :=
    fun σ hσ τ hτ => Subtype.ext (hV.2.1 σ hσ τ hτ)
  let mF0 : nullColMatrix ℂ_[p] I := ⟨F0, hF0⟩
  let mF0' : nullColMatrix ℂ_[p] I := ⟨F0', hF0'⟩
  have hinv1 : mF0 * mF0' = 1 := Subtype.ext hFF'
  have hinv2 : mF0' * mF0 = 1 := Subtype.ext hF'F
  have hg0H : g0 ∈ H := hH'H hg0
  have hτH' : τ ∈ H' := (Subgroup.mem_inf.mp hτ).1
  have hτH : τ ∈ H := hH'H hτH'
  set τ' := g0⁻¹ * τ * g0 with hτ'
  have hτ'm : τ' ∈ H' ⊓ cyclotomicCharKer p := Subgroup.mem_inf.mpr
    ⟨H'.mul_mem (H'.mul_mem (H'.inv_mem hg0) hτH') hg0,
      HH0_conj g0 τ (Subgroup.mem_inf.mp hτ).2⟩
  have hτ'H : τ' ∈ H := hH'H (Subgroup.mem_inf.mp hτ'm).1
  have hfixm : ∀ σ (hσ : σ ∈ H' ⊓ cyclotomicCharKer p),
      mV σ (hH'H (Subgroup.mem_inf.mp hσ).1) * czeroMatrixGaloisHom σ mF0 = mF0 :=
    fun σ hσ => Subtype.ext (hfix σ hσ)
  set mW := mV g0 hg0H * czeroMatrixGaloisHom g0 mF0 with hmW
  set mD := mF0' * mW with hmD
  have hWfix : mV τ hτH * czeroMatrixGaloisHom τ mW = mW := by
    have e1 : τ * g0 = g0 * τ' := by rw [hτ']; group
    have hc1 := hcoc τ hτH g0 hg0H
    have hc2 := hcoc g0 hg0H τ' hτ'H
    calc mV τ hτH * czeroMatrixGaloisHom τ mW
        = (mV τ hτH * czeroMatrixGaloisHom τ (mV g0 hg0H)) * czeroMatrixGaloisHom (τ * g0) mF0 := by
          rw [hmW, map_mul, czeroMatrixGaloisHom_czeroMatrixGaloisHom, mul_assoc]
      _ = mV (τ * g0) (H.mul_mem hτH hg0H) * czeroMatrixGaloisHom (τ * g0) mF0 := by rw [hc1]
      _ = mV (g0 * τ') (H.mul_mem hg0H hτ'H) * czeroMatrixGaloisHom (g0 * τ') mF0 := by
          congr 1
          · exact Subtype.ext (show V (τ * g0) = V (g0 * τ') by rw [e1])
          · rw [e1]
      _ = mV g0 hg0H * czeroMatrixGaloisHom g0 (mV τ' hτ'H * czeroMatrixGaloisHom τ' mF0) := by
          rw [hc2, map_mul, czeroMatrixGaloisHom_czeroMatrixGaloisHom, mul_assoc]
      _ = mW := by rw [hfixm τ' hτ'm, hmW]
  have hFD : mF0 * mD = mW := by rw [hmD, ← mul_assoc, hinv1, one_mul]
  have hDfix : czeroMatrixGaloisHom τ mD = mD := by
    have h1 : mF0 * czeroMatrixGaloisHom τ mD = mF0 * mD := by
      calc mF0 * czeroMatrixGaloisHom τ mD = (mV τ hτH * czeroMatrixGaloisHom τ mF0) * czeroMatrixGaloisHom τ mD := by
            rw [hfixm τ hτ]
        _ = mV τ hτH * czeroMatrixGaloisHom τ (mF0 * mD) := by
            rw [(czeroMatrixGaloisHom τ).map_mul mF0 mD, mul_assoc]
        _ = mF0 * mD := by rw [hFD, hWfix]
    have h2 := congrArg (fun X => mF0' * X) h1
    simpa only [← mul_assoc, hinv2, one_mul] using h2
  have := congrFun (congrFun (congrArg Subtype.val hDfix) k') k
  exact this

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
