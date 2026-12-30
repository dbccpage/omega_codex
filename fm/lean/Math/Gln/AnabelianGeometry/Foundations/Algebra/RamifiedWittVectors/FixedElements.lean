import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.ClosedRange
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Injectivity

namespace PadicSections.G.RamifiedWittVectors.WittFixedClosed

noncomputable section

open TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) {k₀ k : Type} [CommRing k₀] [CommRing k]

theorem ramifiedWittMap_uniformizer (f : k₀ →+* k) : wm p E f (pw p E k₀) = pw p E k := by
  simp [wm, pw]

theorem natCast_mul (hE : E.Monic) (x : RamifiedWittVector p E k) (i : Fin E.natDegree) :
    (WittTeichmullerReduction.bas p E k hE).repr ((p : RamifiedWittVector p E k) * x) i =
      (WittTeichmullerReduction.bas p E k hE).repr x i * (p : WittVector p k) := by
  rw [WittTeichmullerReduction.natCast_eq, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

variable [CharP k₀ p] [PerfectRing k₀ p] [CharP k p] [PerfectRing k p]

theorem p_sat (hE : E.Monic) (f : k₀ →+* k) (x : RamifiedWittVector p E k)
    (h : (p : RamifiedWittVector p E k) * x ∈ (wm p E f).range) : x ∈ (wm p E f).range := by
  rw [WittMapRange.mem_range_iff p E hE] at h ⊢
  intro i
  apply WittRangeSaturated.p_sat f
  rw [← natCast_mul p E hE]
  exact h i

theorem mem_range_of_uniformizer_mul_mem_range (hE : Eis p E) (hW1 : W1) (f : k₀ →+* k) (x : RamifiedWittVector p E k)
    (h : pw p E k * x ∈ (wm p E f).range) : x ∈ (wm p E f).range := by
  obtain ⟨u, hu⟩ := (hW1 p E k₀ hE).2.2.2.2
  obtain ⟨n, hn⟩ : ∃ n, E.natDegree = n + 1 := ⟨E.natDegree - 1, by have := hE.2.1; omega⟩
  have hpw : pw p E k ∈ (wm p E f).range := ⟨_, ramifiedWittMap_uniformizer p E f⟩
  have h1 : pw p E k ^ E.natDegree * x ∈ (wm p E f).range := by
    rw [hn, pow_succ, mul_assoc]
    exact Subring.mul_mem _ (Subring.pow_mem _ hpw n) h
  have hk : (p : RamifiedWittVector p E k) = wm p E f u * pw p E k ^ E.natDegree := by
    have := congrArg (wm p E f) hu
    rwa [map_natCast, map_mul, map_pow, ramifiedWittMap_uniformizer] at this
  apply p_sat p E hE.1 f
  rw [hk, mul_assoc]
  exact Subring.mul_mem _ ⟨_, rfl⟩ h1

theorem closed (hE : Eis p E) (hW1 : W1) (f : k₀ →+* k) (x : RamifiedWittVector p E k)
    (h : ∀ n : ℕ, ∃ z, pw p E k ^ n ∣ x - wm p E f z) : x ∈ (wm p E f).range := by
  obtain ⟨u, hu⟩ := (hW1 p E k hE).2.2.2.2
  rw [WittMapRange.mem_range_iff p E hE.1]
  intro i
  apply WittRangeSaturated.closed f
  intro m
  obtain ⟨z, hz⟩ := h (E.natDegree * m)
  have hd : (p : RamifiedWittVector p E k) ^ m ∣ pw p E k ^ (E.natDegree * m) := by
    refine ⟨(↑u⁻¹ : RamifiedWittVector p E k) ^ m, ?_⟩
    rw [hu, pow_mul, mul_pow, mul_comm, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have := (WittTeichmullerReduction.dvd_iff p E k hE.1 _ m).1 (dvd_trans hd hz) i
  refine ⟨(WittTeichmullerReduction.bas p E k₀ hE.1).repr z i, ?_⟩
  rwa [map_sub, Finsupp.sub_apply, WittMapRange.repr_basis_ramifiedWittMap] at this

theorem fixed (hE : E.Monic) (f : k₀ →+* k) (T : Set (k →+* k))
    (hT : ∀ c, (∀ s ∈ T, s c = c) → c ∈ f.range) (x : RamifiedWittVector p E k)
    (hx : ∀ s ∈ T, wm p E s x = x) : x ∈ (wm p E f).range := by
  rw [WittMapRange.mem_range_iff p E hE]
  intro i
  rw [WittRangeSaturated.range_iff]
  intro n
  apply hT
  intro s hs
  have h := WittMapRange.repr_basis_ramifiedWittMap p E hE s x i
  rw [hx s hs] at h
  rw [← WittVector.map_coeff, ← h]

end

end PadicSections.G.RamifiedWittVectors.WittFixedClosed

namespace PadicSections.G.RamifiedWittVectors

theorem wittDigitFirstReduction_holds : WittDigitFirstReduction := by
  intro hW1 p _ E k _ _ _ hE k₀ _ _ _ f hf
  exact ⟨WittMapRange.inj p E hE.1 f hf, WittFixedClosed.mem_range_of_uniformizer_mul_mem_range p E hE hW1 f, WittFixedClosed.closed p E hE hW1 f,
    fun T hT x hx => WittFixedClosed.fixed p E hE.1 f T hT x hx⟩

end PadicSections.G.RamifiedWittVectors
