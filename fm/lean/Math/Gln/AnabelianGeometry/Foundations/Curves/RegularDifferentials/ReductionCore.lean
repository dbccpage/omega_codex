import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DivisorReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv.DivisorPairTransport

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.ValueDivisorTransport

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem map_D2 (rp : C.CurvePlace₂ → C.CurvePlace₂) {n : ℕ} (E : Fin n → C.CurvePlace₂) (hE : ∀ i, rp (E i) = E i)
    (hI : rp C.inf = C.inf) (N : ℤ) (P₁ P₂ : C.CurvePlace₂) (h12 : rp P₁ = rp P₂) :
    Finsupp.mapDomain rp (C.nInf N - C.pnt P₁ + C.pnt P₂ - ∑ i, C.pnt (E i)) =
      C.nInf N - ∑ i, C.pnt (E i) := by
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_sub, map_nInf rp hI,
    mapDomain_sum_pnt_of_fixed rp E hE]
  unfold Cv.pnt
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, h12]
  abel

theorem map_D1 (rp : C.CurvePlace₂ → C.CurvePlace₂) {n : ℕ} (E : Fin n → C.CurvePlace₂) (hE : ∀ i, rp (E i) = E i)
    (P₁ P₂ : C.CurvePlace₂) (h12 : rp P₁ = rp P₂) :
    Finsupp.mapDomain rp (C.pnt P₁ - C.pnt P₂ + ∑ i, C.pnt (E i)) = ∑ i, C.pnt (E i) := by
  rw [Finsupp.mapDomain_add, mapDomain_sum_pnt_of_fixed rp E hE, PadicSections.G.mapDomain_point_sub_point, h12, sub_self, zero_add]

theorem core (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {L0 : IntermediateField K Ω} {s : Sp Ω}
    {ur : ValuationSubring C.F} {rd : ur →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s ur rd rp)
    (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D)
    (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    {n : ℕ} {E : Fin n → C.CurvePlace₂} (hEi : Function.Injective E) (hEp : ∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf)
    (hrE : ∀ i, rp (E i) = E i) (hI : rp C.inf = C.inf) (N : ℤ)
    {v : C.F} (hvF : v ∈ C.FunctionSubfieldOver L0) (hvL : v ∈ LSp (C.nInf N - ∑ i, C.pnt (E i)))
    {w : Fin n → C.F} (hwF : ∀ j, w j ∈ C.FunctionSubfieldOver L0) (hwL : ∀ j, w j ∈ LSp (C.nInf N))
    (hwv : ∀ i j, C.vl (E i) (w j) = if i = j then 1 else 0)
    {P₁ P₂ : C.CurvePlace₂} (h12 : rp P₁ = rp P₂) (g : ur) (hg : IsUnit g) (c : Ω)
    (hc : rd g = algebraMap Ω C.F c) (μ : Ω) (hμ : μ ∈ s.w) (b : Fin n → Ω) (hb : ∀ j, b j ∈ s.w)
    (hz : (algebraMap Ω C.F μ * v - ∑ j, algebraMap Ω C.F (b j) * w j) / (g : C.F) ∈
      LSp (C.nInf N - C.pnt P₁ + C.pnt P₂ - ∑ i, C.pnt (E i))) :
    ∀ i, s.ρ ⟨b i, hb i⟩ = 0 := by
  obtain ⟨-, -, r3, r4, -⟩ := id hR
  choose hwu hwrd using fun j => r4 (w j) (hwF j)
  obtain ⟨hvu, hvrd⟩ := r4 v hvF
  obtain ⟨hμu, hμrd⟩ := r3 μ hμ
  choose hbu hbrd using fun j => r3 (b j) (hb j)
  set yU : ur := ⟨algebraMap Ω C.F μ, hμu⟩ * ⟨v, hvu⟩ - ∑ j, ⟨algebraMap Ω C.F (b j), hbu j⟩ * ⟨w j, hwu j⟩
    with hyU
  have hy : (yU : C.F) = algebraMap Ω C.F μ * v - ∑ j, algebraMap Ω C.F (b j) * w j := by
    rw [hyU]; push_cast; rfl
  have hrdy : rd yU = algebraMap Ω C.F (s.ρ ⟨μ, hμ⟩) * v -
      ∑ j, algebraMap Ω C.F (s.ρ ⟨b j, hb j⟩) * w j := by
    rw [hyU, map_sub, map_mul, map_sum, hμrd, hvrd]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, hbrd j, hwrd j]
  set zU : ur := yU * ↑(hg.unit⁻¹) with hzU
  have hyz : yU = g * zU := by
    rw [hzU, mul_comm yU, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hg0 : (g : C.F) ≠ 0 := by
    intro h0; apply hg.ne_zero; exact Subtype.ext h0
  have hzc : (zU : C.F) = (yU : C.F) / g := by
    rw [eq_div_iff hg0, hyz]; push_cast; ring
  have hzL : (zU : C.F) ∈ LSp (C.nInf N - C.pnt P₁ + C.pnt P₂ - ∑ i, C.pnt (E i)) := by
    rw [hzc, hy]; exact hz
  have hrdz := Cv.reduction_mem_riemannRochSpace_mapDomain hdiv hunif hR zU hzL
  rw [map_D2 rp E hrE hI N P₁ P₂ h12] at hrdz
  intro i
  obtain ⟨t, ht⟩ := hunif (E i)
  have hDi : (C.nInf N - ∑ i, C.pnt (E i)) (E i) = -1 := by
    rw [Finsupp.sub_apply, sum_pnt_apply_eq_one hEi, nInf_apply_ne (hEp i).2, zero_sub]
  obtain ⟨hzi, hz0⟩ := value_eq_zero_of_divisor_eq_neg_one hDi hrdz t ht
  obtain ⟨hvi, hv0⟩ := value_eq_zero_of_divisor_eq_neg_one hDi hvL t ht
  have hwi : ∀ j, w j ∈ (E i).1 := fun j => PadicSections.G.Mv.RegularEvaluationKernel.reg (hEp i).1 (hEp i).2 N (hwL j)
  have e1 : C.vl (E i) (rd yU) = 0 := by
    rw [hyz, map_mul, hc, (value_algebraMap_mul hF hΩ (E i) c hzi).2, hz0, mul_zero]
  have hs1 := value_algebraMap_mul hF hΩ (E i) (s.ρ ⟨μ, hμ⟩) hvi
  have hs2 := C.placeValue_sum_algebraMap_mul hF hΩ (E i) (fun j => s.ρ ⟨b j, hb j⟩) w hwi
  rw [hrdy, value_sub_of_mem hF hΩ (E i) hs1.1 hs2.1, hs1.2, hs2.2, hv0, mul_zero, zero_sub] at e1
  simp only [hwv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e1
  exact neg_eq_zero.1 e1

end

end PadicSections.G.Mv.DivisorPairTransport
