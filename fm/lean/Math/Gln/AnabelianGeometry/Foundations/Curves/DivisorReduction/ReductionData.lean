import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.NonconstantElement

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def IsReductionSetting {K : Type} (k : Type) {Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (p : ℕ) (C : Cv K Ω) (s : Sp Ω)
    (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) : Prop :=
  p.Prime ∧ IsUniversalDomain p K k Ω ∧ C.IsCurveModel ∧ s.IsSpecializationOver (k0 K k Ω) ∧ C.IsGaussReductionRing (k0 K k Ω) s u rd ∧
    ∀ x, C.IsReductionOfPlace (k0 K k Ω) s x (rp x)

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem placeValue_sum_algebraMap_mul (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {n : ℕ}
    (c : Fin n → Ω) (f : Fin n → C.F) (hf : ∀ i, f i ∈ V.1) :
    (∑ i, algebraMap Ω C.F (c i) * f i) ∈ V.1 ∧
      C.vl V (∑ i, algebraMap Ω C.F (c i) * f i) = ∑ i, c i * C.vl V (f i) := by
  induction n with
  | zero => simp [C.placeValue_zero hF hΩ V]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => c i.succ) (fun i => f i.succ) (fun i => hf i.succ)
    have hm : algebraMap Ω C.F (c 0) * f 0 ∈ V.1 := mul_mem (V.2.1 _) (hf 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine ⟨add_mem hm h1, ?_⟩
    rw [C.placeValue_add₂ hF hΩ V hm h1, h2, C.placeValue_mul₃ hF hΩ V (V.2.1 _) (hf 0),
      C.placeValue_algebraMap₂ hF hΩ V]

end Cv

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem algebraMap_mem_iff_of_reductionSetting (H : IsReductionSetting k p C s u rd rp) (a : Ω) :
    algebraMap Ω C.F a ∈ u ↔ a ∈ s.w := by
  rw [← H.2.2.2.2.1.1]; rfl

theorem reduction_algebraMap_const (H : IsReductionSetting k p C s u rd rp) (a : Ω) (ha : a ∈ s.w) :
    rd ⟨_, (algebraMap_mem_iff_of_reductionSetting H a).2 ha⟩ = algebraMap Ω C.F (s.ρ ⟨a, ha⟩) := by
  obtain ⟨_, e⟩ := H.2.2.2.2.1.2.2.1 a ha
  exact e

theorem exists_mem_reduction_eq_self_of_rational (H : IsReductionSetting k p C s u rd rp) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    ∃ h : f ∈ u, rd ⟨f, h⟩ = f :=
  H.2.2.2.2.1.2.2.2.1 f hf

theorem coe_sum_valuationSubring (u : ValuationSubring C.F) {n : ℕ} (x : Fin n → u) :
    ((∑ i, x i : u) : C.F) = ∑ i, (x i : C.F) :=
  map_sum u.subtype x Finset.univ

theorem gauss_reduction_sum_algebraMap_mul_of_coeff_mem (H : IsReductionSetting k p C s u rd rp) {n : ℕ} (e : Fin n → C.F)
    (he : ∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (c : Fin n → Ω) (hc : ∀ i, c i ∈ s.w) :
    ∃ h : (∑ i, algebraMap Ω C.F (c i) * e i) ∈ u,
      rd ⟨_, h⟩ = ∑ i, algebraMap Ω C.F (s.ρ ⟨c i, hc i⟩) * e i := by
  choose hu hr using fun i => exists_mem_reduction_eq_self_of_rational H (he i)
  let x : Fin n → u := fun i => ⟨_, (algebraMap_mem_iff_of_reductionSetting H _).2 (hc i)⟩ * ⟨e i, hu i⟩
  have hx : ((∑ i, x i : u) : C.F) = ∑ i, algebraMap Ω C.F (c i) * e i := by
    rw [coe_sum_valuationSubring]; rfl
  refine ⟨hx ▸ (∑ i, x i).2, ?_⟩
  have e1 : (⟨_, hx ▸ (∑ i, x i).2⟩ : u) = ∑ i, x i := Subtype.ext hx.symm
  rw [e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [x, map_mul, reduction_algebraMap_const H _ (hc i), hr i]

end

end PadicSections.G.ThetaVarieties
