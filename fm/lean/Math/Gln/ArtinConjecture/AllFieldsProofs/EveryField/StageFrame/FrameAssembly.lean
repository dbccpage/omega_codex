import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrameMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction Ch ArtinAllFields.Cx CategoryTheory
open scoped ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.EF.BlockStep₂ (BoundarySequence Maps)
attribute [local instance] Setup1.ring₂ Setup1.alg₂

variable {p n q r : ℕ} [Fact p.Prime] [NeZero q] {K R R₂ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R₂] [Algebra ℤ_[p] R₂] {X : Side p K} {T : Set (Pl K)}

theorem core_of_inputs (κ : X.KroneckerData R) {H : Hyp n R X T} {H₂ : Hyp n R₂ X T} {φ₂ : R →+* R₂} {w₂ : H.W →ₛₗ[φ₂] H₂.W} {κ₂ : X.KroneckerData R₂}
    (ker₂ : RingHom.ker φ₂ = Ideal.span {(p : R)}) (surj : Function.Surjective φ₂) (k₂ : IsKroneckerKernelImage φ₂ κ κ₂) (qu : Quo H H₂ 1 1 w₂)
    {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (modp : Modp H₂ u 0 τ ψ)
    (control : ∃ B, ExactAbove (H₂.high 1 {true}).Ch B) {χ : (Af K)ˣ →* Rˣ}
    {E : CyclicPatchedModules.Cx R} {oE : Ops K E} {a : Red H.low.Ch ⊥ (.id R) E} (tE : Twisted T κ (χ / eps p .univ R) oE a)
    {Y : CyclicPatchedModules.Cx R} {oY : Ops K Y} {aY : Red (H.high 1 {true}).Ch ⊥ (.id R) Y} (tY : Twisted T κ χ oY aY) :
    ∃ (B' W Y' : CyclicPatchedModules.Cx R) (i : B' ⟶ W) (π : W ⟶ Y') (Φ : Maps r ⟨E, B', W, Y', i, π⟩) (op : {la : (Af K)ˣ → R // IsClassFn T la} → BoundarySequence.SequenceOperator _),
      CoreM Φ p (.span {(p : R)}) (deg K * n : ℕ) (oE.Z T fun x => (χ x⁻¹ : R)) (fun b => oE.Z T fun x => ((ψ b x).toAdd.val : R) * χ x⁻¹)
        op .univ ∧ ∀ ν, (op ν).E = oE.Z T (bdLetter κ T χ ν.1) := by
  let P : Setup1 κ H 1 τ ψ true := ⟨R₂, φ₂, H₂, w₂, κ₂, u, 0, ker₂, surj, k₂, qu, modp, control⟩
  let G : Given K R := ⟨E, Y, oE, oY, χ, true⟩
  obtain ⟨D, -, -⟩ := exists_frameMapLifts (G := G) P tE tY
  obtain ⟨Φ, hΦ⟩ := D.core rfl
  exact ⟨_, _, _, _, _, Φ, D.classFunctionSequenceOperator, hΦ, fun ν => rfl⟩

end ArtinAllFieldsProofs.StepFrameModP
