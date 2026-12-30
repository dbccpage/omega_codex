import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.TranslationIsometry
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical ENNReal
noncomputable section

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def PoincareMeasurableAdditive : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ h₁ h₂ : RamanujanSelberg.G k r → ℂ, Continuous h₁ → HasCompactSupport h₁ →
  Continuous h₂ → HasCompactSupport h₂ → AEStronglyMeasurable (Z.P h₁) Z.μ ∧ Z.P (h₁ + h₂) = Z.P h₁ + Z.P h₂
def TranslationStronglyContinuous : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r), Continuous F →
  (∀ (γ : RationalGeneralLinear k r) g, F (γ.1 * g) = F g) → MemLp F 2 (Z.μ.restrict Z.D) →
  Tendsto (fun t : ℝ => eLpNorm (fun g => F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) - F g) 2
    (Z.μ.restrict Z.D)) (𝓝 0) (𝓝 0)
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.DerivativeStability
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey

theorem comm_Pt {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (a : LieAlgebraBasisIndex k r) (t : ℝ)
    (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) : RamanujanSelberg.finitePlaceEmbedding v x * Pt a t = Pt a t * RamanujanSelberg.finitePlaceEmbedding v x :=
  (ArtinGaloisProofs.EigenfunctionModule₂.comm_of (Pt a t) (RamanujanSelberg.finitePlaceEmbedding v x) (ArtinGaloisProofs.EigenfunctionModule₂.complexPlaceEmbedding_finite_entry _ _) (ArtinGaloisProofs.EigenfunctionModule₂.jFin_fst v x)).symm

theorem oneStep (hP : ArtinGalois.AutomorphicHeckeAnalysis.PoincareMeasurableAdditive) (hS : ArtinGalois.AutomorphicHeckeAnalysis.TranslationStronglyContinuous) {k : Type} [Field k] [NumberField k] [IsCMField k]
    {r : ℕ} (Z : Fix k r) (hr : 0 < r) (Sg : Finset (RamanujanSelberg.Pl k)) (f : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (hf : Z.InPoincareClosure Sg f)
    (hGc : Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f)) (hGm : MemLp (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) 2 (Z.μ.restrict Z.D))
    (hdiff : ∀ g, DifferentiableAt ℝ (fun t : ℝ => f (g * Pt a t)) 0) : Z.InPoincareClosure Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) := by
  set G := RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f with hGdef
  obtain ⟨hfc, hfl, hfs, hfm, hfa⟩ := hf
  have hIntegrand_simpleReflection_value : ∀ g, deriv (fun t : ℝ => f (g * Pt a t)) 0 = G g := fun g => rfl
  have hd : ∀ g s, HasDerivAt (fun t => f (g * Pt a t)) (G (g * Pt a s)) s := by
    intro g s
    have h0 := (hdiff (g * Pt a s)).hasDerivAt
    rw [hIntegrand_simpleReflection_value] at h0
    have h1 := HasDerivAt.comp_sub_const s s
      (by rwa [sub_self] : HasDerivAt (fun t => f (g * Pt a s * Pt a t)) (G (g * Pt a s)) (s - s))
    have e : (fun x => f (g * Pt a s * Pt a (x - s))) = fun t => f (g * Pt a t) := by
      funext t; rw [mul_assoc, ← Pt_add, add_sub_cancel]
    rw [e] at h1; exact h1
  have hGl : ∀ (γ : RationalGeneralLinear k r) g, G (γ.1 * g) = G g := by
    intro γ g
    show deriv (fun t : ℝ => f (γ.1 * g * Pt a t)) 0 = deriv (fun t : ℝ => f (g * Pt a t)) 0
    simp only [mul_assoc, hfl]
  have hGs : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, G (g * RamanujanSelberg.finitePlaceEmbedding v x) = G g := by
    intro v hv x hx g
    show deriv (fun t : ℝ => f (g * RamanujanSelberg.finitePlaceEmbedding v x * Pt a t)) 0 = deriv (fun t : ℝ => f (g * Pt a t)) 0
    congr 1; funext t
    rw [mul_assoc, comm_Pt, ← mul_assoc, hfs v hv x hx]
  refine ⟨hGc, hGl, hGs, hGm, fun e he => ?_⟩
  have hT := hS k r Z hr G a hGc hGl hGm
  obtain ⟨t, ht, hq⟩ := dq Z f G a hGc hd hT (e / 2) (by positivity)
  obtain ⟨h, hc, hcs, hsph, hPh⟩ := hfa (e * t / 4) (by positivity)
  set x := Pt a t with hx
  have h₁c : Continuous (fun y => h (y * x)) := hc.comp (continuous_id.mul continuous_const)
  have h₁s : HasCompactSupport (fun y => h (y * x)) := hcs.comp_homeomorph (Homeomorph.mulRight x)
  obtain ⟨hm1, hadd⟩ := hP k r Z hr (fun y => h (y * x)) (-h) h₁c h₁s hc.neg hcs.neg
  obtain ⟨hm0, -⟩ := hP k r Z hr h h hc hcs hc hcs
  have hPh' : Z.P ((t : ℂ)⁻¹ • ((fun y => h (y * x)) + -h)) = fun g => (t : ℂ)⁻¹ * (Z.P h (g * x) - Z.P h g) := by
    rw [P_smul, hadd, P_right, show (-h) = (-1 : ℂ) • h from by funext y; simp, P_smul]
    funext g; simp [sub_eq_add_neg]
  refine ⟨(t : ℂ)⁻¹ • ((fun y => h (y * x)) + -h), (h₁c.add hc.neg).const_smul _, ?_, ?_, ?_⟩
  · exact (h₁s.add hcs.neg).smul_left (f := fun _ => (t : ℂ)⁻¹)
  · intro v hv y hy
    have hc1 := comm_Pt a t v y
    refine fun g => ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply]
      rw [mul_assoc, hc1, ← mul_assoc, (hsph v hv y hy (g * x)).1, (hsph v hv y hy g).1]
    · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply]
      rw [mul_assoc, (hsph v hv y hy (g * x)).2, (hsph v hv y hy g).2]
  · set Φ := f - Z.P h with hΦ
    have hΦl : ∀ (γ : RationalGeneralLinear k r) g, Φ (γ.1 * g) = Φ g := fun γ g => by
      simp only [hΦ, Pi.sub_apply, hfl, P_left]
    have hmΦ : AEStronglyMeasurable Φ (Z.μ.restrict Z.D) := hfc.aestronglyMeasurable.sub hm0.restrict
    have hRe : (fun g => Φ (g * x)) = (fun g => f (g * x)) - Z.P (fun y => h (y * x)) := by
      rw [P_right]; rfl
    have hmR : AEStronglyMeasurable (fun g => Φ (g * x)) (Z.μ.restrict Z.D) := by
      rw [hRe]; exact (hfc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.sub hm1.restrict
    set A : RamanujanSelberg.G k r → ℂ := fun g => (t : ℂ)⁻¹ * (f (g * x) - f g) - G g with hA
    have hmA : AEStronglyMeasurable (-A) (Z.μ.restrict Z.D) :=
      ((continuous_const.mul ((hfc.comp (continuous_id.mul continuous_const)).sub hfc)).sub hGc).neg.aestronglyMeasurable
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hsplit : G - Z.P ((t : ℂ)⁻¹ • ((fun y => h (y * x)) + -h)) =
        -A + (t : ℂ)⁻¹ • ((fun g => Φ (g * x)) - Φ) := by
      rw [hPh']; funext g; simp only [hA, hΦ, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hnt : ‖(t : ℂ)⁻¹‖ₑ = ENNReal.ofReal t⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    rw [hsplit]
    calc eLpNorm (-A + (t : ℂ)⁻¹ • ((fun g => Φ (g * x)) - Φ)) 2 (Z.μ.restrict Z.D)
        ≤ eLpNorm (-A) 2 (Z.μ.restrict Z.D) + eLpNorm ((t : ℂ)⁻¹ • ((fun g => Φ (g * x)) - Φ)) 2 (Z.μ.restrict Z.D) :=
          eLpNorm_add_le (by norm_num)
      _ = eLpNorm A 2 (Z.μ.restrict Z.D) + ‖(t : ℂ)⁻¹‖ₑ * eLpNorm ((fun g => Φ (g * x)) - Φ) 2 (Z.μ.restrict Z.D) := by
          rw [eLpNorm_neg, eLpNorm_const_smul]
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal t⁻¹ * (eLpNorm (fun g => Φ (g * x)) 2 (Z.μ.restrict Z.D) +
            eLpNorm Φ 2 (Z.μ.restrict Z.D)) := by
          rw [hnt]; gcongr
          exact eLpNorm_sub_le (by norm_num)
      _ = ENNReal.ofReal (e / 2) + ENNReal.ofReal t⁻¹ * (eLpNorm Φ 2 (Z.μ.restrict Z.D) +
            eLpNorm Φ 2 (Z.μ.restrict Z.D)) := by rw [iso Z Φ hΦl x] <;> assumption
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (e * t / 4) + ENNReal.ofReal (e * t / 4)) := by
          gcongr
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring

theorem stableUnderDerivatives_of_measurable_of_continuous (hP : ArtinGalois.AutomorphicHeckeAnalysis.PoincareMeasurableAdditive) (hS : ArtinGalois.AutomorphicHeckeAnalysis.TranslationStronglyContinuous) : ArtinGalois.BaseChangeLemmaOfInputs.StableUnderDerivativesClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.StableUnderDerivativesClaim SpaceStableUnderDerivatives
  intro k _ _ _ r Z hr Sg w l B hw hSob
  suffices H : ∀ l' : List (LieAlgebraBasisIndex k r), l'.length ≤ l.length → Z.InPoincareClosure Sg (der l' w) from H l le_rfl
  intro l'
  induction l' with
  | nil => intro _; exact hw
  | cons a l' ih =>
    intro hlen
    have hlen' : l'.length < l.length := by simp only [List.length_cons] at hlen; omega
    have hf := ih hlen'.le
    obtain ⟨hc, hm, -⟩ := hSob (a :: l') hlen
    have hdiff := (hSob l' hlen'.le).2.2 hlen' a
    exact oneStep hP hS Z hr Sg (der l' w) a hf hc (memLp_iff.2 (lt_of_le_of_lt hm ENNReal.ofReal_lt_top)) hdiff

end ArtinGaloisProofs.DerivativeStability
