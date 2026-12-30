import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.TranslationOfPowers
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Evenness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.SectionPowerEigenspace

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem pow_sec (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {ν : ℕ} {A : T.M} {f : T.M → Ω} (hν : 2 ≤ ν)
    (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L ν A) :
    ∀ r : ℕ, 1 ≤ r → (fun Y => f Y ^ r) ∈ T.Sec L (r * ν) (r • A) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simpa using hf
    · have hr' := ih h0
      have e1 : (fun Y => f Y ^ (r + 1)) = (fun Y => f Y ^ r) * f := by
        funext Y; simp [pow_succ]
      have e2 : (r + 1) * ν = r * ν + ν := by ring
      have e3 : (r + 1) • A = r • A + A := succ_nsmul A r
      rw [e1, e2, e3]
      have h2 : 2 ≤ r * ν := le_trans hν (Nat.le_mul_of_pos_left ν h0)
      exact (hS0a p K k Ω hp hU h T hT L hL).2.1 (r * ν) ν (r • A) A _ f h2 hν
        (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hA r) hA hr' hf

theorem pow_sq_mem_eigenSections (hS0a : S0a) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l ν W β f)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) (hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω))
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hkL : k0 K k Ω ≤ L) {e : ℕ} (he : 1 ≤ e) :
    (fun Y => f Y ^ (e ^ 2)) ∈ EigenSectionsOfSquareLevel T ν W β f L e := by
  obtain ⟨hβ, -, hfS, -, -, -⟩ := hSy
  have hfL : f ∈ T.Sec L ν (ν • β) :=
    ((hS0b p K k Ω hp hU h T hT _ hk0 ν (ν • β) f hν (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ ν) hfS).2.1) L hL hkL
  have hβL : T.IsFixedOverSubfield L (ν • β) := fun σ hσ =>
    PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ ν σ fun c hc => hσ c (hkL hc)
  refine ⟨?_, fun w hw a ha => ?_⟩
  · have := pow_sec hS0a hp hU hT hL hν hβL hfL (e ^ 2) (Nat.one_le_pow _ _ he)
    rwa [mul_smul] 
  · have hwT : w ∈ T.TorsionPreimageSubgroup ν := ((hMi.1 w).1 hw).1
    exact PadicSections.G.TranslationOfPowers.tr_pow T hwT ha

end PadicSections.G.SectionPowerEigenspace
