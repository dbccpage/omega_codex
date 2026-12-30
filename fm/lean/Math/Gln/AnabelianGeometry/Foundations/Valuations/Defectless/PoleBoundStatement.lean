import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def MemResiduePoleSpace (M : GaussModel b F) (i : Fin M.n) (k : ℕ) (h : M.Fb i) : Prop :=
  (∀ P : HPlace κ (M.Fb i), M.red i M.t ∈ P.1 → h ∈ P.1) ∧
  ∀ P : HPlace κ (M.Fb i), M.red i M.t ∉ P.1 → h / M.red i M.t ^ k ∈ P.1

end

def MonomialSpanResiduePoleBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P →
  ∃ c₀ : ℕ, ∀ (m : ℕ) (f : F), f ∈ MonomialSpan₂ M x m → (∀ i, f ∈ M.V i) →
    ∀ i, MemResiduePoleSpace M i (m + c₀) (M.red i f)

def ResidueRiemannRochBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (i : Fin M.n), ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    FiniteDimensional κ (Submodule.span κ {h | MemResiduePoleSpace M i k h}) ∧
    Module.finrank κ (Submodule.span κ {h | MemResiduePoleSpace M i k h}) ≤
      k * Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + 1

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem memResiduePoleSpace_mono (M : GaussModel b F) (i : Fin M.n) {k k' : ℕ} (hk : k ≤ k') {h : M.Fb i}
    (hh : MemResiduePoleSpace M i k h) : MemResiduePoleSpace M i k' h := by
  refine ⟨hh.1, fun P hP => ?_⟩
  have hinv : (M.red i M.t)⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem _).resolve_left hP
  have : h / M.red i M.t ^ k' = h / M.red i M.t ^ k * ((M.red i M.t)⁻¹) ^ (k' - k) := by
    have ht0 : M.red i M.t ≠ 0 := by rintro h0; rw [h0] at hP; exact hP P.1.zero_mem
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← inv_pow, ← inv_pow, ← pow_add,
      Nat.add_sub_cancel' hk]
  rw [this]
  exact P.1.mul_mem _ _ (hh.2 P hP) (P.1.pow_mem hinv _)

theorem one_le_residueDegree (M : GaussModel b F) (i : Fin M.n) :
    1 ≤ Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) := by
  have := (PadicSections.G.HR.of_transc (M.rd i).1 (transcendental_reduction_coordinate₂ M i)).2
  exact Module.finrank_pos

theorem residues_independent_of_orthonormal (M : GaussModel b F) {N : ℕ} (lam : Fin N → F) (hV : ∀ k i, lam k ∈ M.V i)
    (hU : ∀ c : Fin N → Ω, (∀ k, ‖b.j (c k)‖ ≤ 1) → (∃ k, ‖b.j (c k)‖ = 1) →
      ∃ i, (M.V i).valuation (∑ k, algebraMap Ω F (c k) * lam k) = 1)
    (a : Fin N → κ) (ha : ∀ i, ∑ k, a k • M.red i (lam k) = 0) : a = 0 := by
  by_contra hne
  obtain ⟨k0, hk0⟩ := Function.ne_iff.1 hne
  choose c hc using fun k => b.ok.2.1 (a k)
  have hc1 : ∀ k, ‖b.j (c k : Ω)‖ ≤ 1 := fun k => (b.ok.2.2.1 _).1 (c k).2
  have hcu : ‖b.j (c k0 : Ω)‖ = 1 := by
    refine le_antisymm (hc1 k0) ?_
    have hu : IsUnit (c k0) := by
      by_contra hnu
      have : c k0 ∈ IsLocalRing.maximalIdeal b.O := hnu
      rw [mem_maximalIdeal_iff_residue_eq_zero, hc] at this; exact hk0 this
    obtain ⟨u, hu⟩ := hu
    have h1 := (b.ok.2.2.1 _).1 ((↑u⁻¹ : b.O)).2
    have h2 : (c k0 : Ω) * ((↑u⁻¹ : b.O) : Ω) = 1 := by
      rw [← hu, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have h3 : ‖b.j (c k0 : Ω)‖ * ‖b.j ((↑u⁻¹ : b.O) : Ω)‖ = 1 := by
      rw [← norm_mul, ← map_mul, h2, map_one, norm_one]
    nlinarith [norm_nonneg (b.j ((↑u⁻¹ : b.O) : Ω)), norm_nonneg (b.j (c k0 : Ω))]
  obtain ⟨i, hi⟩ := hU (fun k => (c k : Ω)) hc1 ⟨k0, hcu⟩
  have hs : (∑ k, algebraMap Ω F (c k) * lam k) =
      ((∑ k, ConstToValuationRing M i (c k) * ⟨lam k, hV k i⟩ : M.V i) : F) := by
    simp [constToValuationRing_coe]
  have hR : M.R i (∑ k, ConstToValuationRing M i (c k) * ⟨lam k, hV k i⟩) = 0 := by
    rw [map_sum]
    simp only [map_mul, residueMap_const, hc]
    rw [← ha i]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def, reduction_eq_residueMap M i (hV k i)]
  exact (residueMap_ne_zero_iff₂ M i _).2 (by rw [← hs]; exact hi) hR

end

theorem monomialSpan_dimensionBound_of_riemannRoch (h0 : M0) (h2 : MonomialSpanResiduePoleBound) (h3 : ResidueRiemannRochBound) : RiemannRochSpaceCountBound := by
  intro l _ Ω κ F _ _ _ _ b M x P hX
  obtain ⟨c₀, hc₀⟩ := h2 l Ω κ F b M x P hX
  choose k₀ hk₀ using h3 l Ω κ F b M
  refine ⟨c₀ + ∑ i, k₀ i, fun m lam hG => ?_⟩
  have hkC : ∀ i, k₀ i ≤ m + (c₀ + ∑ i, k₀ i) := fun i =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (by omega)
  set U : ∀ i, Submodule κ (M.Fb i) :=
    fun i => Submodule.span κ {h | MemResiduePoleSpace M i (m + (c₀ + ∑ i, k₀ i)) h} with hUdef
  haveI : ∀ i, FiniteDimensional κ (U i) := fun i => (hk₀ i _ (hkC i)).1
  have hmemU : ∀ k i, M.red i (lam k) ∈ U i := fun k i => Submodule.subset_span
    (memResiduePoleSpace_mono M i (by omega) (hc₀ m (lam k) (hG.1 k) (fun i => hG.2.1 k i) i))
  let w : Fin ((m + 1) * Module.finrank Ω⟮M.t⟯ F) → (∀ i, U i) := fun k i => ⟨M.red i (lam k), hmemU k i⟩
  have hli : LinearIndependent κ w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have := residues_independent_of_orthonormal M lam hG.2.1 hG.2.2 a (fun i => by
      have := congrArg (fun v => ((v i : U i) : M.Fb i)) ha
      simpa [w] using this)
    intro k; rw [this]; rfl
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype] at h1
  have h2' : ∑ i, Module.finrank κ (U i) ≤ ∑ i, ((m + (c₀ + ∑ i, k₀ i)) *
      Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + 1) :=
    Finset.sum_le_sum (fun i _ => (hk₀ i _ (hkC i)).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2'
  have hS := residueDegreeSumInequality_holds h0 l Ω κ F b M
  have hnS : ∑ _i : Fin M.n, 1 ≤ ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) :=
    Finset.sum_le_sum (fun i _ => one_le_residueDegree M i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2' hnS
  linarith

end PadicSections.G.LocalCurveModels
