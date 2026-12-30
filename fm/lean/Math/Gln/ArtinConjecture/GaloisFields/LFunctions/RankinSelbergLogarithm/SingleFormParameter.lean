import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.UnramifiedLocalIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
set_option autoImplicit false
noncomputable section
open Matrix Module LocalCorrespondence LocalCorrespondence.LF

namespace ArtinGaloisProofs.i2

theorem iso_refl' {x : LocalCorrespondence.LF} {n : ℕ} (U : WD x n) : U.Iso U := ⟨1, by simp, fun w => by simp⟩

theorem iso_trans' {x : LocalCorrespondence.LF} {n : ℕ} {U V W : WD x n} (h : U.Iso V) (g : V.Iso W) : U.Iso W := by
  obtain ⟨X, hXN, hXρ⟩ := h
  obtain ⟨Y, hYN, hYρ⟩ := g
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYN, Matrix.mul_assoc, hXN, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYρ, Matrix.mul_assoc, hXρ, Matrix.mul_assoc]

theorem exists_cast {x : LocalCorrespondence.LF} {n n' : ℕ} (h : n = n') (U : WD x n') :
    ∃ V : WD x n, (h ▸ V : WD x n').Iso U := by
  subst h; exact ⟨U, iso_refl' U⟩

theorem roots_restrict {x : LocalCorrespondence.LF} {n n' : ℕ} (h : n = n') (V : WD x n) (U : WD x n') (hI : (h ▸ V : WD x n').Iso U)
    (hU : U.Unr) (Φ Φ' : x.W) (hΦ : deg Φ = -1) (hΦ' : deg Φ' = -1)
    (hs : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ').mulVecLin a ∈ V.inertiaInvariantsKerMonodromy) :
    (LinearMap.charpoly ((V.ρ Φ').mulVecLin.restrict hs)).roots = (U.ρ Φ).charpoly.roots := by
  subst h
  obtain ⟨X, hXN, hXρ⟩ := hI
  have hV' : V.Unr := by
    refine ⟨?_, (inv_top_iff V).2 fun w hw => ?_⟩
    · have h1 := hXN
      rw [hU.1, Matrix.zero_mul] at h1
      have h2 := congrArg ((X⁻¹ : GL (Fin n) ℂ).val * ·) h1.symm
      simpa [← Matrix.mul_assoc] using h2
    · have h1 := hXρ w
      rw [(inv_top_iff U).1 hU.2 w hw, Matrix.one_mul] at h1
      have h2 := congrArg ((X⁻¹ : GL (Fin n) ℂ).val * ·) h1.symm
      simpa [← Matrix.mul_assoc] using h2
  have htop : V.inertiaInvariantsKerMonodromy = ⊤ := by simp [WD.inertiaInvariantsKerMonodromy, hV'.1, hV'.2]
  rw [charpoly_restrict_top _ _ htop]
  have hUΦ : U.ρ Φ' = U.ρ Φ := by
    have hd : deg (Φ⁻¹ * Φ') = 0 := by
      rw [ArtinGaloisProofs.WeilDeligneUnramifiedTwist.deg_mul, ArtinGaloisProofs.WeilDeligneUnramifiedTwist.deg_inv, hΦ, hΦ']; norm_num
    have h1 := (inv_top_iff U).1 hU.2 _ hd
    calc U.ρ Φ' = U.ρ (Φ * (Φ⁻¹ * Φ')) := by rw [mul_inv_cancel_left]
      _ = U.ρ Φ := by rw [map_mul, h1, Matrix.mul_one]
  have e : V.ρ Φ' = (X⁻¹ : GL (Fin n) ℂ).val * U.ρ Φ * X.val := by
    rw [← hUΦ, Matrix.mul_assoc, hXρ Φ', ← Matrix.mul_assoc]; simp
  have hc := Matrix.charpoly_units_conj (X⁻¹) (U.ρ Φ)
  rw [e]
  convert congrArg Polynomial.roots hc using 4
  simp

theorem ofSum_single {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : ArtinGalois.Par.Fam F}
    (h : ArtinGalois.Par.OfForm r f φ) : ArtinGalois.Par.OfSum r (ArtinGalois.Par.single f) φ := by
  refine ⟨fun _ => φ, fun _ => h, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨?_, fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
    · show φ.n = ∑ _i : Fin 1, φ.n
      simp
    · refine eq_top_iff.2 (le_iSup_of_le (⟨0, Nat.zero_lt_one⟩ : Fin 1) ?_)
      rw [Matrix.mulVecLin_one, LinearMap.range_id]
    · simp [ArtinGalois.Par.single, nrm]
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp

end ArtinGaloisProofs.i2
