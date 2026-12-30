import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.UnipotentCoordinates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {k : ℕ}

def CompanionCharacterIntegral {n : ℕ} (D : Ms x) (Φ : Fn x n) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  ∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx

theorem shear_int (D : Ms x) (q : Fin (k + 1)) (h : (Fin (k + 1) → x.K) → x.K) (hm : Measurable h)
    (hind : ∀ c c' : Fin (k + 1) → x.K, (∀ s, s ≠ q → c s = c' s) → h c = h c') (G : (Fin (k + 1) → x.K) → ℂ) :
    ∫ c, G (c + Pi.single q (h c)) ∂(Measure.pi fun _ => D.dx) = ∫ c, G c ∂(Measure.pi fun _ => D.dx) := by
  have := D.haar
  have hF : Measurable fun c : Fin (k + 1) → x.K => (Pi.single q (h c) : Fin (k + 1) → x.K) :=
    CompatibilityTheory.measurable_pi_lambda _ fun s => by
      by_cases hs : s = q
      · subst hs; simpa using hm
      · simp only [Pi.single_apply, hs, if_false]; exact measurable_const
  have hmp := ArtinGaloisProofs.HessenbergFourierIdentity.shear_mp D.dx (fun s => s = q) (fun c => Pi.single q (h c)) hF
    (fun v s hs => by simp [Pi.single_apply, hs]) (fun v v' hv => by rw [hind v v' fun s hs => hv s hs])
  have hinv : ∀ c, h (c + Pi.single q (h c)) = h c := fun c => hind _ _ fun s hs => by simp [Pi.single_apply, hs]
  have hinv' : ∀ c, h (c - Pi.single q (h c)) = h c := fun c => hind _ _ fun s hs => by simp [Pi.single_apply, hs]
  let e : (Fin (k + 1) → x.K) ≃ᵐ (Fin (k + 1) → x.K) :=
    { toFun := fun c => c + Pi.single q (h c)
      invFun := fun c => c - Pi.single q (h c)
      left_inv := fun c => by
        show c + Pi.single q (h c) - Pi.single q (h (c + Pi.single q (h c))) = c
        rw [hinv]; abel
      right_inv := fun c => by
        show c - Pi.single q (h c) + Pi.single q (h (c - Pi.single q (h c))) = c
        rw [hinv']; abel
      measurable_toFun := measurable_id.add hF
      measurable_invFun := measurable_id.sub hF }
  have hmp' : MeasurePreserving e (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx) := hmp
  exact hmp'.integral_comp' G

theorem psiL_add_single (D : Ms x) (c : Fin (k + 1) → x.K) (q : Fin (k + 1)) (y : x.K) :
    psiL D (c + Pi.single q y) = psiL D c * (D.ψ (if q.val + 1 = k + 1 then y else 0) : ℂ) := by
  unfold psiL
  rw [← ArtinGaloisProofs.HessenbergFourierIdentity.psi_add]
  congr 2
  have e : ∀ r : Fin (k + 1), (if r.val + 1 = k + 1 then (c + Pi.single q y : Fin (k + 1) → x.K) r else 0) =
      (if r.val + 1 = k + 1 then c r else 0) + (if r = q then (if q.val + 1 = k + 1 then y else 0) else 0) := by
    intro r
    by_cases h : r = q
    · subst h; by_cases h2 : r.val = k <;> simp [h2]
    · simp [Pi.single_apply, h]
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem unip_single_inv {n : ℕ} (p : UnipotentIndex n) (a : x.K) :
    unip (Pi.single p (-a)) * unip (Pi.single p a) = (1 : Matrix (Fin n) (Fin n) x.K) := by
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  ext r b
  rw [unip_single_mul, unip_single, unip_single, Matrix.one_apply]
  by_cases h1 : r = b
  · subst h1
    by_cases h2 : r = p.1.1
    · subst h2; simp [hp, Ne.symm hp]
    · simp [h2]
  · by_cases h2 : r = p.1.1
    · by_cases h3 : b = p.1.2
      · subst h2; subst h3; simp [hp]
      · simp [h1, h2, h3, Ne.symm h3]
    · simp [h1, h2]

theorem phi_left {n : ℕ} {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hE : IsElementaryFunction D f m Φ)
    (w w' : UnipotentIndex n → x.K) (hw : unip w' * unip w = 1) (Y : Matrix (Fin n) (Fin n) x.K) (hY : Y.det ≠ 0) :
    Φ (unip w * Y) = (psiN D w)⁻¹ * Φ Y := by
  have key : ∀ (w : UnipotentIndex n → x.K) (Y : Matrix (Fin n) (Fin n) x.K), Y.det ≠ 0 → Φ Y ≠ 0 →
      Φ (unip w * Y) = (psiN D w)⁻¹ * Φ Y := by
    intro w Y hY hne
    obtain ⟨v, t, j, ht, hj, e⟩ := hE.2.2.2.2 (GeneralLinearGroup.mkOfDetNeZero Y hY) hne
    have eY : Y = unip v * dg t * j := e
    have e2 : unip w * Y = unip (ArtinGaloisProofs.z6dec.pm w v) * dg t * j := by
      rw [eY, ArtinGaloisProofs.z6dec.unip_mulCoords]; simp only [Matrix.mul_assoc]
    rw [e2, eY, hE.2.2.2.1 _ t j ht hj, hE.2.2.2.1 v t j ht hj, ArtinGaloisProofs.z6dec.unipotentCharacter_mulCoords, mul_inv]
    ring
  by_cases h1 : Φ Y ≠ 0
  · exact key w Y hY h1
  · rw [not_ne_iff] at h1
    by_cases h2 : Φ (unip w * Y) = 0
    · rw [h1, h2, mul_zero]
    · exfalso
      have hdet : (unip w * Y).det ≠ 0 := by rw [det_mul, det_unip, one_mul]; exact hY
      have := key w' _ hdet h2
      rw [← Matrix.mul_assoc, hw, Matrix.one_mul, h1] at this
      exact h2 (by
        have hne : (psiN D w')⁻¹ ≠ 0 := inv_ne_zero (ArtinGaloisProofs.z6dec.unipotentCharacter_ne_zero₃ D w')
        exact (mul_eq_zero.1 this.symm).resolve_left hne)

end ArtinGaloisProofs.UnipotentIntegralEq
