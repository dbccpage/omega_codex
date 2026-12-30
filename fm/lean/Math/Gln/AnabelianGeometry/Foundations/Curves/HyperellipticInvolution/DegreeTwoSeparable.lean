import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DegreeOfSquare
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.InseparableQuadratic

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace SquaringSeparability

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def sqHom (h2 : (2 : F) = 0) : F →+* F where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := by simp
  map_add' x y := by linear_combination (x * y) * h2

theorem sub_top (A : IntermediateField k F) (n : ℕ) (h : Module.finrank A F = n) :
    A.toSubfield.relfinrank ⊤ = n := by
  have := IntermediateField.relfinrank_top_right A
  rw [h] at this
  simpa [IntermediateField.relfinrank] using this

theorem sep (hM : MCa) [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g)
    (h1 : 1 ≤ g) {φ : F} (hφ : Transcendental k φ)
    [FiniteDimensional (IntermediateField.adjoin k {φ}) F]
    (h2 : Module.finrank (IntermediateField.adjoin k {φ}) F = 2) :
    Algebra.IsSeparable (IntermediateField.adjoin k {φ}) F := by
  by_contra hns
  obtain ⟨h2F, hsq⟩ := SquareMembership.sq_mem h2 hns
  set K := IntermediateField.adjoin k {φ} with hKdef
  set A := IntermediateField.adjoin k {φ ^ 2} with hAdef
  let q := sqHom h2F
  set S := q.fieldRange with hSdef
  have hSK : S ≤ K.toSubfield := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨a, ha⟩ := hsq f
    change f ^ 2 ∈ K
    rw [← ha]
    exact a.2
  have e1 : K.toSubfield.map q = A.toSubfield := by
    apply le_antisymm
    · rw [Subfield.map_le_iff_le_comap, hKdef, IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.2
      rintro x (⟨c, rfl⟩ | hx)
      · change (algebraMap k F c) ^ 2 ∈ A
        rw [← map_pow]
        exact A.algebraMap_mem _
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        change φ ^ 2 ∈ A
        exact IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
    · rw [hAdef, IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.2
      rintro x (⟨c, rfl⟩ | hx)
      · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
        refine ⟨algebraMap k F d, K.algebraMap_mem d, ?_⟩
        change (algebraMap k F d) ^ 2 = algebraMap k F c
        rw [← map_pow, hd]
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ⟨φ, IntermediateField.subset_adjoin k _ (Set.mem_singleton _), rfl⟩
  have e2 : (⊤ : Subfield F).map q = S := (RingHom.fieldRange_eq_map q).symm
  have hK2 : K.toSubfield.relfinrank ⊤ = 2 := sub_top K 2 h2
  obtain ⟨hfdA, hA⟩ := SquareFunctionDegree.finrank_sq hF hφ
  have hA4 : A.toSubfield.relfinrank ⊤ = 4 := sub_top A 4 (by rw [hA, h2])
  have m1 : A.toSubfield.relfinrank S = 2 := by
    rw [← e1, ← e2, Subfield.relfinrank_map_map, hK2]
  have hAS : A.toSubfield ≤ S := by rw [← e1, ← e2]; rintro x ⟨y, -, rfl⟩; exact ⟨y, trivial, rfl⟩
  have m2 : A.toSubfield.relfinrank K.toSubfield = 2 := by
    have := Subfield.relfinrank_mul_relfinrank (hAS.trans hSK) (le_top : K.toSubfield ≤ ⊤)
    rw [hK2, hA4] at this
    omega
  have m3 : S.relfinrank K.toSubfield = 1 := by
    have := Subfield.relfinrank_mul_relfinrank hAS hSK
    rw [m1, m2] at this
    omega
  have hKS : K.toSubfield ≤ S := (Subfield.relfinrank_eq_one_iff).1 m3
  obtain ⟨ψ, hψ⟩ := hKS (IntermediateField.subset_adjoin k {φ} (Set.mem_singleton φ))
  change ψ ^ 2 = φ at hψ
  have hψt : Transcendental k ψ := by
    intro h
    exact hφ (hψ ▸ h.pow 2)
  obtain ⟨-, hψ2⟩ := SquareFunctionDegree.finrank_sq hF hψt
  obtain ⟨-, hle⟩ := PoleDegreeBound.two_le hM hF hg h1 hψt
  rw [hψ, h2] at hψ2
  omega

end SquaringSeparability

end PadicSections.G.Mv
