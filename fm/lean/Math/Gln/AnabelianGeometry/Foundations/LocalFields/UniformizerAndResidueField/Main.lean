import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.FinitelyManyNorms
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Uniformizer
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.TeichmullerRepresentative
noncomputable section
open Classical
namespace PadicSections.G.LocalFieldUniformizerData
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

def rk {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (n : ℕ) : Subgroup (rootsOfUnity n ℂ_[l]) where
  carrier := {u | (((u : ℂ_[l]ˣ)) : ℂ_[l]) ∈ k.1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Units.val_mul] at *
    exact k.1.mul_mem ha hb
  one_mem' := by simp only [Set.mem_setOf_eq, OneMemClass.coe_one, Units.val_one]; exact k.1.one_mem
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, InvMemClass.coe_inv, Units.val_inv_eq_inv_val] at *
    exact k.1.inv_mem ha

theorem U0_of : U0 := by
  intro l _ k
  refine ⟨PadicSections.G.FixedCoefficientsMem.closed_k k, PadicSections.G.LocalFieldCompactness.cpt k 1, ?_⟩
  obtain ⟨ϖ, hϖ0, hϖ1, hϖu, hϖd⟩ := PadicSections.G.LocalFieldUniformizer.unif k
  obtain ⟨f, hf, hqu, hqa⟩ := PadicSections.G.ResidueFieldPower.exists_norm_pow_primePow_sub_lt_one k
  set q := l ^ f with hqdef
  have hq2 : 2 ≤ q := by
    calc 2 ≤ l := (Fact.out : l.Prime).two_le
      _ = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ f := Nat.pow_le_pow_right (Fact.out : l.Prime).pos hf
  have hϖne : ϖ ≠ 0 := by
    intro h; rw [h] at hϖ0; simp at hϖ0
  refine ⟨ϖ, q, ⟨hϖne, hϖ1, ⟨f, hf, rfl⟩, fun a ha => ⟨hϖu a ha, hqa a ha⟩⟩, hϖd, ?_⟩
  haveI : NeZero (q - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := rk k (q - 1))
  set ζ : ℂ_[l] := (((g : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ) : ℂ_[l]) with hζ
  have hζk : ζ ∈ k.1 := g.2
  have hζ1 : ζ ^ (q - 1) = 1 := by
    have h := (mem_rootsOfUnity (q - 1) ((g : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ)).1 (g : rootsOfUnity (q - 1) ℂ_[l]).2
    have := congrArg Units.val h
    simpa [hζ] using this
  have hqs : ∀ x : ℂ_[l], x ^ q = x ^ (q - 1) * x := by
    intro x; rw [← pow_succ]; congr 1; omega
  refine ⟨ζ, hζk, by rw [hqs, hζ1, one_mul], ?_⟩
  intro a ha h1
  have hρ : ‖a ^ q - a‖ < 1 := hqa a ha h1.le
  obtain ⟨z, hzk, hzq, hza⟩ := PadicSections.G.TeichmullerRepresentative.teich k f hf a ha h1 hρ
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [sub_zero, h1] at hza; exact lt_irrefl _ hza
  have hz1 : z ^ (q - 1) = 1 := by
    have : z ^ (q - 1) * z = 1 * z := by rw [← hqs, hzq, one_mul]
    exact mul_right_cancel₀ hz0 this
  let u : ℂ_[l]ˣ := Units.mk0 z hz0
  have hu : u ∈ rootsOfUnity (q - 1) ℂ_[l] := by
    rw [mem_rootsOfUnity]; ext; simp [u, hz1]
  let y : rk k (q - 1) := ⟨⟨u, hu⟩, by show z ∈ k.1; exact hzk⟩
  obtain ⟨i, hi⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg y)
  refine ⟨i, ?_⟩
  have hzi : z = ζ ^ i := by
    have := congrArg (fun w : rk k (q - 1) => (((w : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ) : ℂ_[l])) hi
    simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] at this
    rw [← hζ] at this
    rw [this]; rfl
  rw [← hzi]; exact hza
end PadicSections.G.LocalFieldUniformizerData
