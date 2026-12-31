import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.DerivationCommutes
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.ResidueReductionFibre

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ReductionDerivationResidue PadicSections.G.FunctionReductionAdditive PadicSections.G.ReductionLinearCombination PadicSections.G.ReductionOfDerivation

def Fib : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (y : C.CurvePlace₂) (t : C.F), t ∈ C.F₀ → t ∈ y.1 → B.IsUnif y (t - algebraMap Ω C.F (C.vl y t)) →
    ∀ x, rp x = y → ∃ h : C.vl x t ∈ s.w, s.ρ ⟨_, h⟩ = C.vl y t ∧ t ∈ x.1 ∧
      B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧ ∀ x', rp x' = y → C.vl x' t = C.vl x t → x' = x

def Emp : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ y : C.CurvePlace₂, (∀ x, rp x ≠ y) → ∀ φ : u, Δ.rs y (rd φ) = 0

def Core : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver (k0 K k Ω) →
    C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (y : C.CurvePlace₂) (t : C.F), t ∈ C.F₀ → t ∈ y.1 → B.IsUnif y (t - algebraMap Ω C.F (C.vl y t)) →
    (∃ x, rp x = y) → ∀ ψ : u,
      s.SpecializesTo₂ (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), C.cf x (t - algebraMap Ω C.F (C.vl x t)) 1 ψ)
        (C.cf y (t - algebraMap Ω C.F (C.vl y t)) 1 (rd ψ))

theorem rs2_sk (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hF : Fib) (hE : Emp) (hC0 : Core) : ResidueSpecialization := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR φ y
  obtain ⟨t, ht0, hty, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 y
  by_cases hne : ∃ x, rp x = y
  · have hR' := hR
    obtain ⟨-, hloc, -, hfix, -⟩ := hR'
    have : IsLocalHom rd := hloc
    have hdK : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), Δ.dr f ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
      ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2
    have htK : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
      unfold Cv.FunctionSubfieldOver; exact Subfield.subset_closure (Or.inl ht0)
    have hdr : ∀ a : Ω, Δ.dr (t - algebraMap Ω C.F a) = Δ.dr t := fun a => by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    have hdt0 : Δ.dr t ≠ 0 := by
      rw [← hdr (C.vl y t)]
      intro h0
      have h1 := Δ.hK y _ htu
      rw [h0, map_zero] at h1
      exact zpow_ne_zero _ (B.Voc_unif_ne_zero y htu) h1.symm
    have hred : Red rd (Δ.dr t)⁻¹ (Δ.dr t)⁻¹ := red_inv (hfix _ (hdK _ htK)) hdt0
    obtain ⟨hψ, hψv⟩ := red_mul (⟨φ.2, rfl⟩ : Red rd (φ : C.F) (rd φ)) hred
    have hcore := hC0 p K k Ω hp hU C hC s u rd rp hs hR y t ht0 hty htu hne ⟨_, hψ⟩
    have hrs := fun V => ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V (φ : C.F)).2
    have hrsy := ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 y (rd φ)).2 _ htu
    rw [hdr] at hrsy
    have hsum : (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), Δ.rs x (φ : C.F)) =
        ∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), C.cf x (t - algebraMap Ω C.F (C.vl x t)) 1
          ((φ : C.F) * (Δ.dr t)⁻¹) := by
      refine finsum_congr fun x => finsum_congr fun hx => ?_
      obtain ⟨-, -, -, hux, -⟩ := hF p K k Ω hp hU C hC s u rd rp hs hR y t ht0 hty htu x hx
      rw [hrs x _ hux, hdr, div_eq_mul_inv]
    rw [hsum, hrsy, div_eq_mul_inv, ← hψv]
    exact hcore
  · push Not at hne
    have h0 : (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), Δ.rs x (φ : C.F)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
      have : IsEmpty (rp x = y) := ⟨hne x⟩
      exact finsum_of_isEmpty _
    rw [h0, hE p K k Ω hp hU C hC Δ s u rd rp hs hR y hne φ]
    exact ⟨s.w.zero_mem, map_zero _⟩

end PadicSections.G.ResidueReductionFibre
