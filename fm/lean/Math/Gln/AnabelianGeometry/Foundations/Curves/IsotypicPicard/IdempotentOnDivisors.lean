import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PushedThetaDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem sum_smul_push_sub_card_smul_mem_prin {C : Cv k Ω} {G : Type} [Group G] [Fintype G] (ρ' : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)
    (hε2 : ∀ g, ε g⁻¹ = ε g) (hε3 : ∀ g : G, ∑ g' : G, ε g' * ε (g'⁻¹ * g) = Fintype.card G * ε g)
    (D D₀ : C.Dv) (hD : D - ∑ x, ε x • B.HDiv.push (ka (ρ' x⁻¹)) D₀ ∈ B.Prin Ω C.F) :
    (∑ y, ε y • B.HDiv.push (ka (ρ' y)) D) - Fintype.card G • D ∈ B.Prin Ω C.F := by
  set E := ∑ x, ε x • B.HDiv.push (ka (ρ' x)) D₀ with hE
  have hE' : ∑ x, ε x • B.HDiv.push (ka (ρ' x⁻¹)) D₀ = E := by
    rw [hE]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun x => by simp [hε2])
  rw [hE'] at hD
  have hpm : ∀ y x, B.HDiv.push (ka (ρ' y)) (B.HDiv.push (ka (ρ' x)) D₀) = B.HDiv.push (ka (ρ' (y * x))) D₀ :=
    fun y x => by rw [divisor_push_push, map_mul]
  have hεE : ∑ y, ε y • B.HDiv.push (ka (ρ' y)) E = Fintype.card G • E := by
    simp only [hE, map_sum, map_zsmul, Finset.smul_sum, smul_smul, hpm]
    have : ∀ y : G, ∑ x, (ε y * ε x) • B.HDiv.push (ka (ρ' (y * x))) D₀ =
        ∑ z, (ε y * ε (y⁻¹ * z)) • B.HDiv.push (ka (ρ' z)) D₀ := fun y =>
      Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun x => by simp)
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.sum_smul, hε3 z, mul_smul, natCast_zsmul]
  have h1 : (∑ y, ε y • B.HDiv.push (ka (ρ' y)) (D - E)) ∈ B.Prin Ω C.F :=
    AddSubgroup.sum_mem _ (fun y _ => AddSubgroup.zsmul_mem _ (B.push_mem_Prin _ hD) _)
  have h2 : Fintype.card G • (E - D) ∈ B.Prin Ω C.F := by
    have := AddSubgroup.nsmul_mem _ (AddSubgroup.neg_mem _ hD) (Fintype.card G)
    simpa using this
  have e : (∑ y, ε y • B.HDiv.push (ka (ρ' y)) D) - Fintype.card G • D =
      (∑ y, ε y • B.HDiv.push (ka (ρ' y)) (D - E)) + Fintype.card G • (E - D) := by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [hεE]
    abel
  rw [e]
  exact AddSubgroup.add_mem _ h1 h2

end A

end PadicSections.G.Mv
