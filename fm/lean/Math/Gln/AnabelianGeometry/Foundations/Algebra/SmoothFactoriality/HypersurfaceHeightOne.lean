import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HomogeneousElement
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.VariableIdeal
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.PrincipalPrime
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.LinearChange
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Flatness
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.GenericDirection

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.LineRestrictionCoeff

variable {k : Type} [Field k] {d : ℕ}

theorem top_ne_zero {F : MvPolynomial (Fin (d + 1)) k} (hF : F ≠ 0) :
    homogeneousComponent F.totalDegree F ≠ 0 := by
  obtain ⟨β, hβ, hdeg⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF)
    (fun s => s.sum fun _ e => e)
  intro h
  have := congrArg (coeff β) h
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos, CompatibilityTheory.MvPolynomial.coeff_zero] at this
  · exact (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hβ) this
  · rw [totalDegree, hdeg]; rfl

theorem lin_ne_zero {F : MvPolynomial (Fin (d + 1)) k} (hF : coeff (Finsupp.single 0 1) F ≠ 0) :
    homogeneousComponent 1 F ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single 0 1)) h
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos (by simp), CompatibilityTheory.MvPolynomial.coeff_zero] at this
  exact hF this

theorem line_coeff (u : Fin (d + 1) → k) (p : MvPolynomial (Fin (d + 1)) k) (j : ℕ) :
    (aeval (fun i => Polynomial.C (u i) * Polynomial.X) p).coeff j =
      eval u (homogeneousComponent j p) := by
  rw [PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.coeff_aeval_C_mul_X_eq_homogeneousComponent₂]
  rfl

theorem hypersurface_height_one_prime_principal [Infinite k] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T]
    (π : MvPolynomial (Fin (d + 1)) k →+* T)
    (hunit : ∀ a, eval 0 a ≠ 0 → IsUnit (π a))
    (hsurj : ∀ t, ∃ a s, eval 0 s ≠ 0 ∧ π a = t * π s)
    (F : MvPolynomial (Fin (d + 1)) k)
    (hker : ∀ a, π a = 0 → ∃ s, eval 0 s ≠ 0 ∧ s * a ∈ Ideal.span {F})
    (hF : π F = 0) (hmon : (finSuccEquiv k d F).Monic)
    (hd0 : coeff (Finsupp.single 0 1) F ≠ 0)
    (P : Ideal T) [hP : P.IsPrime] (hht : P.height = 1) : ∃ b, P = Ideal.span {b} := by
  have hF0 : F ≠ 0 := fun h => hmon.ne_zero (by rw [h, map_zero])
  have hev0 : eval 0 F = 0 := by
    by_contra h
    have := hunit F h
    rw [hF] at this
    exact not_isUnit_zero this
  obtain ⟨h, hh0, hhP⟩ : ∃ h : MvPolynomial (Fin d) k, h ≠ 0 ∧ rename Fin.succ h ∈ P.comap π := by
    letI : Algebra (MvPolynomial (Fin d) k) T := (π.comp (rename Fin.succ).toRingHom).toAlgebra
    exact PadicSections.G.FunctionFieldLanglands.GenericDirectionExistence.exists_h T π (fun b => rfl) F hmon hF
      (fun t => by
        obtain ⟨a, s, hs, ha⟩ := hsurj t
        exact ⟨a, s, (hunit s hs).ne_zero, ha⟩) P (Ideal.ne_bot_of_height_eq_one hht)
  haveI : (P.comap π).IsPrime := Ideal.comap_isPrime π P
  obtain ⟨G, e, hG0, hGh, hGP⟩ := PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.exists_homog (P.comap π) F
    (by rw [Ideal.mem_comap, hF]; exact P.zero_mem) hmon h hh0 hhP
  set D := F.totalDegree
  obtain ⟨u, hu0, huG, huT, huL⟩ := PadicSections.G.FunctionFieldLanglands.GenericDirectionExistence.exists_u G (homogeneousComponent D F)
    (homogeneousComponent 1 F) hG0 (top_ne_zero hF0) (lin_ne_zero hd0)
  set c := eval u (homogeneousComponent D F)
  let σ' := PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.σ u hu0
  let π' : MvPolynomial (Fin (d + 1)) k →+* T := π.comp σ'.symm.toRingHom
  have hπ' : ∀ a, π' (σ' a) = π a := fun a => by simp [π']
  let F' := C c⁻¹ * σ' F
  have hmon' : (finSuccEquiv k d F').Monic := PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.monic_scaled u hu0 F D le_rfl huT
  have hF' : π' F' = 0 := by simp only [F', map_mul, hπ', hF, mul_zero]
  have hev : ∀ a, eval 0 (σ'.symm a) = eval 0 a := by
    intro a
    have := PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.eval0_σ u hu0 (σ'.symm a)
    rw [show PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.σ u hu0 (σ'.symm a) = a from σ'.apply_symm_apply a] at this
    exact this.symm
  have hunit' : ∀ a, eval 0 a ≠ 0 → IsUnit (π' a) := fun a ha =>
    hunit _ (show eval 0 (σ'.symm a) ≠ 0 by rw [hev]; exact ha)
  have hsurj' : ∀ t, ∃ a s, eval 0 s ≠ 0 ∧ π' a = t * π' s := by
    intro t
    obtain ⟨a, s, hs, ha⟩ := hsurj t
    refine ⟨σ' a, σ' s, ?_, by rw [hπ', hπ', ha]⟩
    rw [PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.eval0_σ]; exact hs
  have hker' : ∀ a, π' a = 0 → ∃ s, eval 0 s ≠ 0 ∧ s * a ∈ Ideal.span {F'} := by
    intro a ha
    obtain ⟨s, hs, hsI⟩ := hker (σ'.symm a) ha
    refine ⟨σ' s, by rw [PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.eval0_σ]; exact hs, ?_⟩
    rw [Ideal.mem_span_singleton] at hsI ⊢
    obtain ⟨w, hw⟩ := hsI
    refine ⟨C c * σ' w, ?_⟩
    have h2 := congrArg σ' hw
    rw [map_mul, map_mul, σ'.apply_symm_apply] at h2
    rw [h2]
    have hcc : C c⁻¹ * C c = (1 : MvPolynomial (Fin (d + 1)) k) := by
      rw [← C_mul, inv_mul_cancel₀ huT, C_1]
    simp only [F']
    linear_combination (-(σ' F * σ' w)) * hcc
  letI : Algebra (MvPolynomial (Fin d) k) T := (π'.comp (rename Fin.succ).toRingHom).toAlgebra
  have halg' : ∀ b, algebraMap (MvPolynomial (Fin d) k) T b = π' (rename Fin.succ b) := fun b => rfl
  haveI : Module.Flat (MvPolynomial (Fin d) k) T :=
    PadicSections.G.FunctionFieldLanglands.FinSuccEquivFlatness.flat T π' halg' F' hmon' hF' hunit' hsurj' hker'
  set L := aeval (fun i => Polynomial.C (u i) * Polynomial.X) F
  have hmapF : (finSuccEquiv k d F').map (eval (0 : Fin d → k)) = Polynomial.C c⁻¹ * L := by
    rw [show F' = C c⁻¹ * σ' F from rfl, map_mul, PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.finSuccEquiv_C_eq_C_C, Polynomial.map_mul,
      Polynomial.map_C, PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.line, eval_C]
  have hL0 : L.coeff 0 = 0 := by
    rw [line_coeff, CompatibilityTheory.MvPolynomial.homogeneousComponent_zero, eval_C, ← CompatibilityTheory.MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact hev0
  set H0 := Polynomial.C c⁻¹ * L.divX
  have hlineF : (finSuccEquiv k d F').map (eval (0 : Fin d → k)) = Polynomial.X * H0 := by
    rw [hmapF]
    have := Polynomial.divX_mul_X_add L
    rw [hL0, map_zero, add_zero] at this
    simp only [H0]
    conv_lhs => rw [← this]
    ring
  have hH0 : H0.eval 0 ≠ 0 := by
    simp only [H0, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_divX, zero_add]
    rw [show L.coeff 1 = eval u (homogeneousComponent 1 F) from line_coeff u F 1]
    exact mul_ne_zero (inv_ne_zero huT) huL
  have hlineG : (finSuccEquiv k d (σ' G)).map (eval (0 : Fin d → k)) =
      Polynomial.C (eval u G) * Polynomial.X ^ e := by
    rw [PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.line]
    ext j
    rw [line_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · subst hj; rw [PadicSections.G.FunctionFieldLanglands.MonicLinearCoordinateChange.hc_self hGh]
    · have : homogeneousComponent j G = 0 := by
        ext β
        rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, CompatibilityTheory.MvPolynomial.coeff_zero]
        split_ifs with h1
        · exact hGh.coeff_eq_zero (fun h => hj (h1.symm.trans h))
        · rfl
      rw [this, map_zero]
  have hX := PadicSections.G.FunctionFieldLanglands.AugmentationIdealMembership.X_zero_mem_sup (P.comap π') F' (σ' G)
    (by rw [Ideal.mem_comap, hF']; exact P.zero_mem)
    (by rw [Ideal.mem_comap, hπ']; exact hGP) H0 hH0 hlineF (eval u G) huG e hlineG
  have hF1 : ((finSuccEquiv k d F').map (eval (0 : Fin d → k))).coeff 1 ≠ 0 := by
    rw [hlineF, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]; exact hH0
  exact PadicSections.G.FunctionFieldLanglands.HomogeneousEvaluation.core T π' halg' hunit' hsurj' F' hF' hmon' hF1 P hht hX

end PadicSections.G.FunctionFieldLanglands.LineRestrictionCoeff
