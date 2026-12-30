import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.BoundedOrder
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem exists_finite_coeff_determine_relations {L I : Type} [Field L] [Fintype I] (c : I → ℤ → L) :
    ∃ N : ℤ, ∀ a : I → L, (∀ i < N, ∑ p, a p * c p i = 0) → ∀ i, ∑ p, a p * c p i = 0 := by
  let φ : ℤ → Module.Dual L (I → L) := fun i =>
    { toFun := fun a => ∑ p, a p * c p i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨B, hBs, hspan, hli⟩ := exists_linearIndependent L (Set.range φ)
  have hBf : B.Finite := hli.setFinite
  have hpre : ∀ x ∈ B, ∃ i, φ i = x := fun x hx => hBs hx
  choose! ix hix using hpre
  obtain ⟨M, hM⟩ := (hBf.image ix).bddAbove
  refine ⟨M + 1, fun a ha i => ?_⟩
  have hle : Submodule.span L B ≤ LinearMap.ker (LinearMap.applyₗ (R := L) a) := by
    rw [Submodule.span_le]
    intro x hx
    have h1 : ix x ≤ M := hM ⟨x, hx, rfl⟩
    have h2 := ha (ix x) (by omega)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.applyₗ_apply_apply]
    rw [← hix x hx]
    exact h2
  have h3 : φ i ∈ Submodule.span L B := by
    rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  have h4 := hle h3
  simpa [LinearMap.mem_ker, φ] using h4

section W
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'}
  (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem exists_coeff_ne_zero_of_ne_zero {x : F'} (hx : x ≠ 0) (j : Fin (r' + 1)) : ∃ i, S'.C.co (X'.ex x) j i ≠ 0 := by
  by_contra h0
  push Not at h0
  have h1 := S'.C.mu (X'.ex x) (X'.ex x⁻¹) j 0
  simp only [h0, zero_mul] at h1
  have h2 := h1.unique hasSum_zero
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, co_one_apply_eq_ite] at h2
  simp at h2

end W

theorem LtL_SyR_fin_holds : SectionDiscOrderBounded := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W T d t u ν hT hLd n q
  obtain ⟨_, v0, y, hh, _, huv, _⟩ := hLd
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℕ, ∀ p ∈ S'.D.Γ, p.2 < G0 :=
    ⟨S'.D.Γ.sup (fun p => p.2) + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := fun p : PolarIndex r' => p.2) hp)⟩
  have hv0 : ∀ i : ℤ, i < -(G0 : ℤ) → W.C.co v0 0 i = 0 := by
    intro i hi
    have hft := ((W.C.ft (v0 - 1)).2.2.2).1 hh
    have hp : ((0 : Fin (r' + 1)), (-i - 1).toNat) ∉ S'.D.Γ := fun hm => by
      have := hG0 _ hm
      simp only at this
      omega
    have h1 := hft.2 _ hp
    simp only [po] at h1
    have hidx : (-(((-i - 1).toNat : ℤ) + 1)) = i := by omega
    rw [hidx, map_sub, Pi.sub_apply, Pi.sub_apply, co_one_apply_eq_ite] at h1
    have hi0 : i ≠ 0 := by omega
    simpa [hi0] using h1
  obtain ⟨N, hN⟩ := exists_finite_coeff_determine_relations (fun p i => S'.C.co (X'.ex (PoleGenerator X' q p)) 0 i)
  refine ⟨N + G0 + ν 0, fun v hv _ hvan => ?_⟩
  have hs : ∀ i < N, W.C.co (SeriesGeneratorCombination X' W q v) 0 i = 0 := by
    intro i hi
    have h1 : W.C.co (SeriesGeneratorCombination X' W q v * mo W.C ν) 0 (i + ν 0) = 0 := by
      rw [← huv, ← mul_assoc]
      have h := W.C.mu (SeriesGeneratorCombination X' W q v * u) v0 0 (i + ν 0)
      have hz : ∀ i', W.C.co (SeriesGeneratorCombination X' W q v * u) 0 i' * W.C.co v0 0 (i + ν 0 - i') = 0 := by
        intro i'
        by_cases hi' : i' < N + G0 + ν 0
        · rw [hvan i' hi', zero_mul]
        · rw [hv0 _ (by omega), mul_zero]
      simp only [hz] at h
      exact h.unique hasSum_zero
    rw [coeff_mul_monomial_eq_coeff_sub₂] at h1
    simpa using h1
  funext p
  apply laurent_ext_coeff S.C.toLr
  intro j'' n''
  obtain ⟨w, hw⟩ := exists_lift_coeff_of_mem_discSeriesRing (b := b) (S' := S') v hv j'' n''
  have hall := hN (fun p => b.j (w p)) (fun i hi => by
    have h := coeff_coeff_seriesCombination X' W q v j'' n'' w hw 0 i
    rw [hs i hi, coeff_ex_sv_eq_sum] at h
    simpa using h.symm)
  have hsv : GeneratorCombination X' q w = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := exists_coeff_ne_zero_of_ne_zero X' hne 0
    exact hi (by rw [coeff_ex_sv_eq_sum]; exact hall i)
  have hw0 : w = 0 := generatorCombination_inj X' (hsv.trans (by simp [GeneratorCombination]))
  rw [← hw p, hw0]
  simp
