import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.TriangularExponents

open Complex Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem dgT_injective : Function.Injective (dgT : Fin n → Tri n) := fun _ _ h =>
  congrArg (fun x : Tri n => x.1.1) h

theorem not_range {x : Tri n} (h : x ∉ Set.range (dgT : Fin n → Tri n)) : x.1.1 ≠ x.1.2 := fun h2 =>
  h ⟨x.1.1, Subtype.ext (Prod.ext rfl h2)⟩

theorem borelZeta_eq_gaussian_moment_integral (c : ℕ → ℕ × ℂ) (k : GL (Fin n) ℝ) (horth : k.valᵀ * k.val = 1) (Q : Pol n)
    (Rp : MvPolynomial (Tri n) ℂ) (hR : ∀ b : Tri n → ℝ, MvPolynomial.eval (fun x => (b x : ℂ)) Rp = evM Q (k.val * tri b))
    (Ψ : Mx n ℝ → ℂ) (hΨ : ∀ x, Ψ x = MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) Q *
      Real.exp (-Real.pi * ∑ a, ∑ b, x a b ^ 2))
    (s : ℂ) (u : Tri n → ℂ) (hu1 : ∀ i : Fin n, u (dgT i) = s + (c i).2) (hu2 : ∀ x : Tri n, x.1.1 ≠ x.1.2 → u x = 1) :
    ZB volume (fun i => realQuasiCharacter₂ (c i)) (lt k Ψ) s = ∫ b : Tri n → ℝ, MvPolynomial.eval (fun x => (b x : ℂ)) Rp *
      ∏ x, ((SignType.sign (b x) : ℝ) : ℂ) ^ ep c x *
        exp ((u x - 1) * Real.log |b x|) * Real.exp (-Real.pi * b x ^ 2) := by
  unfold ZB
  refine integral_congr_ae ?_
  have hae : ∀ᵐ b : Tri n → ℝ ∂(Measure.pi fun _ => volume), ∀ i : Fin n, b (dgT i) ≠ 0 :=
    ae_all_iff.2 fun i => compl_mem_ae_iff.2 (Measure.pi_hyperplane _ (dgT i) 0)
  filter_upwards [hae] with b hb
  have h1 : lt k Ψ (tri b) = evM Q (k.val * tri b) * (∏ x, Real.exp (-Real.pi * b x ^ 2) : ℝ) := by
    rw [← gauss k.val horth b]
    exact hΨ _
  conv_rhs => rw [Finset.prod_mul_distrib]
  rw [h1, hR, ofReal_prod, mul_assoc, mul_comm (∏ x, ((Real.exp (-Real.pi * b x ^ 2) : ℝ) : ℂ))]
  congr 2
  refine Fintype.prod_of_injective (M := ℂ) dgT dgT_injective _ _ (fun x hx => ?_) (fun i => ?_)
  · have h2 := not_range hx
    rw [ep, if_neg h2, hu2 x h2]
    simp
  · rw [dif_neg (hb i), hu1 i]
    have h3 : ep c (dgT i) = (c i).1 := if_pos rfl
    rw [h3, realQuasiCharacter₂, Units.val_mk0, Real.norm_eq_abs, mul_assoc, ← exp_add]
    congr 2
    ring

theorem prod_lt (p : ℕ) (S : Finset (Tri n)) (hS : ∀ x, x ∈ S ↔ x.1.1 = x.1.2 ∧ x.1.1.val < p) (f : Tri n → ℂ) :
    ∏ x ∈ S, f x = ∏ i : Fin n with i.val < p, f (dgT i) := by
  symm
  refine Finset.prod_bij (fun i _ => dgT i) (fun i hi => ?_) (fun i _ j _ h => dgT_injective h) (fun x hx => ?_) (fun _ _ => rfl)
  · exact (hS _).2 ⟨rfl, (Finset.mem_filter.1 hi).2⟩
  · exact ⟨x.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hS x).1 hx).2⟩, Subtype.ext (Prod.ext rfl ((hS x).1 hx).1)⟩

theorem card_J (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (S : Finset (Tri n))
    (hS : ∀ x, x ∈ S ↔ x.1.1 = x.1.2 ∧ n - m ≤ x.1.1.val) : S.card = m := by
  have h1 : S = (Finset.Ici (⟨n - m, by omega⟩ : Fin n)).image dgT := by
    ext x
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨x.1.1, Finset.mem_Ici.2 (Fin.le_def.2 h3), Subtype.ext (Prod.ext rfl h2)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨rfl, Fin.le_def.1 (Finset.mem_Ici.1 hi)⟩
  rw [h1, Finset.card_image_of_injective _ dgT_injective, Fin.card_Ici]
  simp only
  omega

end GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
