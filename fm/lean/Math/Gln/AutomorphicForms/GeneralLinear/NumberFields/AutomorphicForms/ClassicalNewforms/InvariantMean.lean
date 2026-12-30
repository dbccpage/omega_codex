import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.FundamentalDomain

open Filter Complex CongruenceSubgroup MeasureTheory ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ENNReal

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Mean
variable {Γ Γ' : Subgroup SL(2, ℤ)} {Φ : ℍ → ℂ}

theorem avg_le [Γ'.FiniteIndex] (le : Γ' ≤ Γ) (i : ∀ γ ∈ Γ, ∀ z, Φ (γ • z) = Φ z) : avg Γ' Φ = avg Γ Φ := by
  have := Subgroup.finiteIndex_of_le le
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ')
  have := Fintype.ofFinite (Γ ⧸ Γ'.subgroupOf Γ)
  have n : (Γ'.relIndex Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := Γ'.subgroupOf Γ))
  rw [avg, avg, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Subgroup.relIndex_mul_index le, Nat.cast_mul, ← mul_div_mul_left _ (Γ.index : ℂ) n,
    Fintype.sum_equiv (Subgroup.quotientEquivProdOfLE le) _ (fun x => ∫ z in fd, Φ (x.1.out⁻¹ • z)) fun q => ?_, Fintype.sum_prod_type_right]
  · simp [Subgroup.relIndex, Subgroup.index, -sl_moeb]
  · obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul Γ q.out
    have : (Subgroup.quotientEquivProdOfLE le q).1 = (q.out : SL(2, ℤ) ⧸ Γ) := by
      conv_lhs => rw [← q.out_eq']
      rfl
    simp only [this, ha, mul_inv_rev, mul_smul, i _ (Γ.inv_mem a.2)]

theorem avg_eq [Γ.FiniteIndex] (g : G) (c : Continuous Φ) {C : ℝ} (b : ∀ z, ‖Φ z‖ ≤ C) : avg Γ (fun z => Φ (g • z)) = (∫ z, Φ z ∂ν Γ g) / Γ.index := by
  rw [integral_ν Γ g c b, avg]

theorem avg_one [Γ.FiniteIndex] (c : Continuous Φ) {C : ℝ} (b : ∀ z, ‖Φ z‖ ≤ C) : avg Γ Φ = (∫ z, Φ z ∂ν Γ 1) / Γ.index := by
  simpa using avg_eq 1 c b

theorem mass [Γ.FiniteIndex] (g : G) : ∫ _, (1 : ℂ) ∂ν Γ g = Γ.index * volume.real fd := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  rw [integral_ν Γ g continuous_const fun _ => le_rfl, finsum_eq_sum_of_fintype]
  simp [Subgroup.index]

theorem avg_smul_eq_avg_of_conj [Γ.FiniteIndex] [Γ'.FiniteIndex] {g : G} (h : cj Γ 1 = cj Γ' g) (c : Continuous Φ) {C : ℝ} (b : ∀ z, ‖Φ z‖ ≤ C)
    (i : ∀ γ ∈ Γ, ∀ z, Φ (γ • z) = Φ z) : avg Γ' (fun z => Φ (g • z)) = avg Γ Φ := by
  have e := integral_eq h (Φ := fun _ => 1) continuous_const fun _ _ _ => rfl
  rw [mass, mass, mul_left_inj' (by simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using ⟨vol_ne, vol_lt.ne⟩)] at e
  rw [avg_eq g c b, avg_one c b, e, integral_eq h c]
  rintro _ ⟨γ, hγ, rfl⟩ z
  simpa using i γ hγ z

end Mean

open Mean in
theorem s_mean : St_mean := ⟨vol_lt, fun Γ Γ' Φ x ⟨h, c, ⟨C, b⟩, i⟩ ⟨h', _, _, i'⟩ => by
  obtain ⟨y, hy⟩ : ∃ y : GL (Fin 2) ℚ, y.map (Rat.castHom ℝ) = gl x := by
    unfold gl; split_ifs
    exacts [⟨_, rfl⟩, ⟨1, map_one _⟩]
  have f := (h.conjGL y).finiteIndex
  have f' := (h'.conjGL y⁻¹).finiteIndex
  rw [map_inv] at f'
  rw [hy] at f f'
  have := h.finiteIndex
  have := h'.finiteIndex
  rw [← avg_le (inf_le_left (b := conjGL Γ (gl x))) i', ← avg_le (inf_le_left (b := conjGL Γ' (gl x)⁻¹)) i]
  refine avg_smul_eq_avg_of_conj (Set.ext fun σ => ⟨?_, ?_⟩) c b fun γ hγ => i γ hγ.1
  · rintro ⟨γ, ⟨h1, h2⟩, rfl⟩
    obtain ⟨δ, h3, h4⟩ := mem_conjGL.1 h2
    have : (γ : G) = gl x * δ * (gl x)⁻¹ := by rw [h4]; group
    exact ⟨δ, ⟨h3, mem_conjGL.2 ⟨γ, h1, this⟩⟩, by simp only [← this]; group⟩
  · rintro ⟨δ, ⟨h1, h2⟩, rfl⟩
    obtain ⟨γ, h3, h4⟩ := mem_conjGL.1 h2
    exact ⟨γ, ⟨h3, mem_conjGL.2 ⟨δ, h1, by rw [h4]; group⟩⟩, by simp only [h4]; group⟩⟩

end GeneralLinearForms.ClassicalNewforms
