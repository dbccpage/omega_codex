import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReducedBasisSpans
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem mapDomain_reduction_eq_of_specializations_agree {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (E : IntermediateField K Ω) (X : C.Dv) (hXG : X ∈ RationallySpannedDivisors C E)
    (hX0 : X ∈ B.DegreeZeroDivisors Ω C.F) (s₁ : Sp Ω) (u₁ : ValuationSubring C.F) (rd₁ : u₁ →+* C.F)
    (rp₁ : C.CurvePlace₂ → C.CurvePlace₂) (s₂ : Sp Ω) (u₂ : ValuationSubring C.F) (rd₂ : u₂ →+* C.F)
    (rp₂ : C.CurvePlace₂ → C.CurvePlace₂) (hO₁ : s₁.IsSpecializationOver (k0 K k Ω)) (hR₁ : C.IsCurveReductionAlong (k0 K k Ω) s₁ u₁ rd₁ rp₁)
    (hO₂ : s₂.IsSpecializationOver (k0 K k Ω)) (hR₂ : C.IsCurveReductionAlong (k0 K k Ω) s₂ u₂ rd₂ rp₂)
    (hTo : ∀ a ∈ E, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b)
    (hrho : ∀ a ∈ E, ∀ ha : a ∈ s₁.w, (s₁.ρ ⟨a, ha⟩ : Ω) ∈ E) :
    Finsupp.mapDomain rp₁ X = Finsupp.mapDomain rp₂ X := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hd : ∀ rp : C.CurvePlace₂ → C.CurvePlace₂, B.HDiv.deg (Finsupp.mapDomain rp X) = 0 := fun rp =>
    (deg_mapDomain_places hC.1 rp X).trans ((AddMonoidHom.mem_ker).1 hX0)
  refine divisor_eq_of_LSp_eq hU hC (hd rp₁) (hd rp₂) (2 * C.g) fun N hN => ?_
  obtain ⟨n, φ, hφu, hφW, hφE, hli, hn⟩ :=
    exists_basis_linearIndependent_reductions hp hU C hC s₁ u₁ rd₁ rp₁ hR₁ E hrho (B.LSp (X + C.nInf N)) (hXG N)
  have hag := fun j => reductions_agree_on_functionsOver hp hU hC E hR₁ hR₂ hTo (hφE j)
  have hφu₂ : ∀ j, φ j ∈ u₂ := fun j => (hag j).1.mp (hφu j)
  have heq : (fun j => rd₂ ⟨φ j, hφu₂ j⟩) = (fun j => rd₁ ⟨φ j, hφu j⟩) :=
    funext fun j => ((hag j).2 _ _).symm
  have hli₂ : LinearIndependent Ω (fun j => rd₂ ⟨φ j, hφu₂ j⟩) := by rw [heq]; exact hli
  have hn' : n = C.ℓ (X + C.nInf N) := hn
  rw [← span_reduced_basis_eq_LSp hp hU C hC s₁ u₁ rd₁ rp₁ hO₁ hR₁ X hX0 N hN φ hφu hφW hli hn',
    ← span_reduced_basis_eq_LSp hp hU C hC s₂ u₂ rd₂ rp₂ hO₂ hR₂ X hX0 N hN φ hφu₂ hφW hli₂ hn', heq]

theorem reductionsAgreeOnDivisors_of_reducedBasis (hJ8L : J8L) (hPv : PlaceDivisorSecondStatement) : ReductionsAgreeOnDivisors := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC C' hC' P hP X hXG hX0 s₁ u₁ rd₁ rp₁ u₁' rd₁' rp₁'
    s₂ u₂ rd₂ rp₂ u₂' rd₂' rp₂' hO₁ hR₁ hR₁' hP₁ hO₂ hR₂ hR₂' hP₂
  have : IsAlgClosed Ω := hU.2.2.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hTo := specializationsAgreeOnPointField_of hJ8L p K k Ω hp hU C' hC' P hP s₁ u₁' rd₁' rp₁' s₂ u₂' rd₂' rp₂'
    hO₁ hR₁' hP₁ hO₂ hR₂' hP₂
  have hinf : C'.IsRationalPointOver (k0 K k Ω) C'.inf :=
    pointOver_mono hPv p K k Ω hp hU C' hC' bot_le _ hC'.2.2.2.2.2.2.2.1
  have hrho : ∀ a ∈ C'.ptF (k0 K k Ω) P, ∀ ha : a ∈ s₁.w, (s₁.ρ ⟨a, ha⟩ : Ω) ∈ C'.ptF (k0 K k Ω) P := by
    intro a haE ha
    obtain ⟨f, hf, hfP, rfl⟩ := exists_value_eq_of_mem_pointField hC'.1 _ P haE
    have hL := (hJ8L p K k Ω hp hU C' hC' s₁ u₁' rd₁' rp₁' hO₁ hR₁').2.2 _ hCl hO₁ f hf P
    rw [hP₁] at hL
    have hfi : f ∈ C'.inf.1 := hL.1.mpr ⟨hfP, ha⟩
    obtain ⟨hw, e⟩ := hL.2 hfi
    rw [show (⟨C'.vl P f, ha⟩ : s₁.w) = ⟨C'.vl P f, hw⟩ from rfl, e]
    exact PointFieldComparison.le_pointField₃ C' _ P (PlaceValueBasics.vl_mem_of_pt_of_mem_FL hinf hf hfi)
  rw [mapDomain_reduction_eq_of_specializations_agree hp hU C hC _ X hXG hX0 s₁ u₁ rd₁ rp₁ s₂ u₂ rd₂ rp₂ hO₁ hR₁ hO₂ hR₂ hTo hrho,
    sub_self]
  exact zero_mem _

end PadicSections.G.Mv
