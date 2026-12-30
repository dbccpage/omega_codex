import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.MultisetFinsupp

open AddMonoidAlgebra
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultisetMonoidAlgebra
open GeneralLinearForms.ConverseTheoremPreliminaries

variable {A : Type} [AddCommGroup A]

def fp (ρ : A) : ℤ × A →+ A where
  toFun x := x.2 + x.1 • ρ
  map_zero' := by simp
  map_add' x y := by simp only [Prod.snd_add, Prod.fst_add, add_smul]; abel
def fm (ρ : A) : ℤ × A →+ A where
  toFun x := x.2 - x.1 • ρ
  map_zero' := by simp
  map_add' x y := by simp only [Prod.snd_add, Prod.fst_add, add_smul]; abel

theorem kp (ρ : A) (x : ℤ × A) (h : fp ρ x = 0) : ∃ j : ℤ, x = j • ((1, -ρ) : ℤ × A) := by
  refine ⟨x.1, Prod.ext (by simp) ?_⟩
  have : x.2 + x.1 • ρ = 0 := h
  simp only [Prod.smul_snd, smul_neg]
  exact eq_neg_of_add_eq_zero_left this
theorem km (ρ : A) (x : ℤ × A) (h : fm ρ x = 0) : ∃ j : ℤ, x = j • ((1, ρ) : ℤ × A) := by
  refine ⟨x.1, Prod.ext (by simp) ?_⟩
  have : x.2 - x.1 • ρ = 0 := h
  simp only [Prod.smul_snd]
  exact sub_eq_zero.1 this

theorem main : ShiftedImagesDivisorLemma := by
  intro A _ ρ a b hρ hp hm
  set D : AddMonoidAlgebra ℤ (ℤ × A) := toF a - toF b with hD
  have hDp : mapDomain (fp ρ) D = 0 := by
    have : mapDomainRingHom ℤ (fp ρ) D = 0 := by
      rw [hD, map_sub]
      show mapDomain (fp ρ) (toF a) - mapDomain (fp ρ) (toF b) = 0
      rw [mapDomain_toFinsupp, mapDomain_toFinsupp]
      exact sub_eq_zero.2 (congrArg toF hp)
    exact this
  have hDm : mapDomainRingHom ℤ (fm ρ) D = 0 := by
    rw [hD, map_sub]
    show mapDomain (fm ρ) (toF a) - mapDomain (fm ρ) (toF b) = 0
    rw [mapDomain_toFinsupp, mapDomain_toFinsupp]
    exact sub_eq_zero.2 (congrArg toF hm)
  obtain ⟨E, hE⟩ := ker_dvd (fp ρ) (1, -ρ) (kp ρ) D hDp
  have hEm : mapDomain (fm ρ) E = 0 := by
    rw [hE, map_mul] at hDm
    have h1 : mapDomainRingHom ℤ (fm ρ) (dl ((1, -ρ) : ℤ × A)) = dl (fm ρ (1, -ρ)) := by
      unfold dl; rw [map_sub, map_one]
      show mapDomain (fm ρ) (single _ _) - 1 = _
      rw [mapDomain_single]
    rw [h1] at hDm
    refine nzd _ ?_ _ hDm
    intro j hj
    have h2 : fm ρ (1, -ρ) = (-2 : ℤ) • ρ := by
      show -ρ - (1 : ℤ) • ρ = _
      rw [one_smul, neg_smul, two_smul]; abel
    rw [h2, smul_smul] at hj
    have := hρ _ hj
    omega
  obtain ⟨F, hF⟩ := ker_dvd (fm ρ) (1, ρ) (km ρ) E hEm
  refine ⟨(-(single ((1, 0) : ℤ × A) (1 : ℤ) * F)).coeff, fun x => ?_⟩
  have h0 : (a.count x : ℤ) - b.count x = D.coeff x := by
    rw [hD, coeff_sub, Finsupp.sub_apply, coeff_toFinsupp_eq_count, coeff_toFinsupp_eq_count]
  have h1 : D = single ((1, -ρ) : ℤ × A) 1 * (single ((1, ρ) : ℤ × A) 1 * F) - single ((1, -ρ) : ℤ × A) 1 * F
      - single ((1, ρ) : ℤ × A) 1 * F + F := by
    rw [hE, hF]; unfold dl; ring
  rw [h0, h1]
  unfold bx
  simp only [coeff_add, coeff_sub, coeff_neg, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
    coeff_single_mul_apply, one_mul]
  have e1 : -((1, ρ) : ℤ × A) + (-((1, -ρ) : ℤ × A) + x) = -((1, 0) : ℤ × A) + (x.1 - 1, x.2) := by
    ext <;> simp <;> abel
  have e2 : -((1, -ρ) : ℤ × A) + x = -((1, 0) : ℤ × A) + (x.1, x.2 + ρ) := by
    ext <;> simp <;> abel
  have e3 : -((1, ρ) : ℤ × A) + x = -((1, 0) : ℤ × A) + (x.1, x.2 - ρ) := by
    ext <;> simp <;> abel
  have e4 : x = -((1, 0) : ℤ × A) + (x.1 + 1, x.2) := by
    ext <;> simp
  have e5 : F.coeff x = F.coeff (-((1, 0) : ℤ × A) + (x.1 + 1, x.2)) := congrArg _ e4
  rw [e1, e2, e3, e5]
  ring

end GeneralLinearForms.Proofs₂.MultisetMonoidAlgebra
