import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.RelationsInclusion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.SpecializationExistence

noncomputable section

open Classical

namespace PadicSections.G.LocusZeroBackward

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusZeroForward PadicSections.G.SpecializationKernel PadicSections.G.SpecializationExists₂

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem m_exists (hp : p.Prime) : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
  by_cases h2 : p ∣ 2
  · refine ⟨3, by simp, fun h3 => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right h2).mp (by simpa using h3)
    exact hp.ne_one (Nat.dvd_one.mp h1)
  · exact ⟨2, by simp, h2⟩

theorem mem_locus_of_section_eq_zero (hS0a : S0a) (hS0b : S0b) (hS0d : S0d) (hPs : ThetaFunctionFourthStatement) (hSp0 : RingHomExtendsToSpecialization) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {x y : T.M}
    (hall : ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A → f ∈ T.Sec (k0 K k Ω) n A →
      f x = 0 → f y = 0) : ZarhinThetaJacobians.cl T y ∈ Lc k T x := by
  have hL := closed_constants₂ hU
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  obtain ⟨m, hm, hpm⟩ := m_exists hp
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨N, ψ, hψ, hcov, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  obtain ⟨j, hjy⟩ := hcov y
  have hjx : ψ j x ≠ 0 := fun h' => hjy (hall _ 0 _ (by nlinarith) h0 (hψ j) h')
  obtain ⟨s, hs, hto⟩ := spec_exists hSp0 hU (fun i => ψ i x / ψ j x) (fun i => ψ i y / ψ j y)
    (ker_le hS0a hS0d hp hU hT hm2 hψ j hjx hjy hall)
  obtain ⟨i0, hi0⟩ := hcov (T.red s x)
  have hb := fun i => hS0b p K k Ω hp hU h T hT _ hL (m ^ 2) 0 (ψ i) (by nlinarith) h0 (hψ i)
  have hi0x : ψ i0 x ≠ 0 := fun h' => hi0 ((hb i0).2.2.1 s x hs h')
  have hR1 := ((hb j).2.2.2 (ψ i0) (hψ i0)).2 s x hs hi0
  simp only [Pi.div_apply] at hR1
  have hw : ψ i0 x / ψ j x ∈ s.w := (hto i0).1
  have hjr : ψ j (T.red s x) ≠ 0 := by
    have := to_ne_zero hw (div_ne_zero hi0x hjx) (by rwa [inv_div])
    exact fun h' => this (by rw [h', zero_div])
  have hrat : ∀ i, ψ i y / ψ j y = ψ i (T.red s x) / ψ j (T.red s x) := by
    intro i
    have hR := ((hb i).2.2.2 (ψ j) (hψ j)).2 s x hs hjr
    simp only [Pi.div_apply] at hR
    exact to_unique (hto i) hR
  have hsub := hsep y (T.red s x) (ψ j (T.red s x) / ψ j y) (fun i => by
    have e := hrat i
    rw [div_eq_div_iff hjy hjr] at e
    rw [div_mul_eq_mul_div, eq_div_iff hjy]
    linear_combination -e)
  refine ⟨s, hs, ?_⟩
  exact QuotientAddGroup.eq.mpr (by rw [neg_add_eq_sub]; exact hsub)

theorem lcZ (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hPs : ThetaFunctionFourthStatement) (hSp0 : RingHomExtendsToSpecialization) :
    PadicSections.G.LocusZeroCriterion.LcZ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT x y
  exact ⟨fun hy n A f hn hA hf hfx => section_eq_zero_of_mem_locus hS0b hS0c hp hU hT hy hn hA hf hfx,
    mem_locus_of_section_eq_zero hS0a hS0b hS0d hPs hSp0 hp hU hT⟩

end PadicSections.G.LocusZeroBackward
