import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.PairingShift
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.BandIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnnihilationStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (continuous_adelicBlockEmbed adelicBlockEmbed_rational commute_adelicBlockEmbed_localEmbed comm_ne logDet_mul₄)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def IsBoundedAndFixed (g : G k (m + 1)) (U : Set (Pl k)) (F : G k (m + 1) → ℂ) : Prop := IsAutomorphicBoundedAlongSubgroup g F ∧ ∀ u ∈ U, IsSmallerCompactInvariant u F

theorem cg (K : AdelicBasicFacts) {g : G k (m + 1)} {u : Pl k} (hg : gv u g = 1) (x : GL (Fin m) (u.adicCompletion k)) (h : G k m) :
    uh h * g * uh (finitePlaceEmbedding u x) = uh (h * finitePlaceEmbedding u x) * g := by
  rw [map_mul, mul_assoc, mul_assoc, commute_adelicBlockEmbed_localEmbed K.cmp (S := {u}) (fun u' hu' => by rw [Finset.mem_singleton.1 hu']; exact hg) (Finset.mem_singleton_self u) x]

theorem cl_cont {g : G k (m + 1)} {F : G k (m + 1) → ℂ} (h : IsAutomorphicBoundedAlongSubgroup g F) : Continuous fun x : G k m => F (uh x * g) :=
  h.1.comp (continuous_adelicBlockEmbed.mul continuous_const)

theorem bounded_on_slab {g : G k (m + 1)} {F : G k (m + 1) → ℂ} (h : IsAutomorphicBoundedAlongSubgroup g F) (a b : ℝ) : ∃ C, ∀ x : G k m, lnd x ∈ Set.Icc a b → ‖F (uh x * g)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2.2 b
  exact ⟨C, fun x hx => hC x hx.2⟩

theorem lin [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hm : 0 < m) (g : G k (m + 1)) {φ : G k m → ℂ} (hφ : IsCuspForm φ) {σ : Type} (s : Finset σ) (c : σ → ℂ)
    (Gs : σ → G k (m + 1) → ℂ) (hG : ∀ n ∈ s, IsAutomorphicBoundedAlongSubgroup g (Gs n)) (a b : ℝ) :
    bd (fun h => (∑ n ∈ s, c n * Gs n (uh h * g)) * φ h) a b = ∑ n ∈ s, c n * bd (fun h => Gs n (uh h * g) * φ h) a b := by
  unfold bd
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  · intro n hn
    have := GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint.integrableOn_translate_mul_logDetBand K.band (K.ln k) hm a b (fun x : G k m => Gs n (uh x * g)) φ (cl_cont (hG n hn)) hφ.cont (bounded_on_slab (hG n hn))
      (fun _ _ => by obtain ⟨C, hC⟩ := hφ.bdd; exact ⟨C, fun h _ => hC h⟩) 1
    simp only [mul_one] at this
    exact this.const_mul _

theorem step [AdeleTopologyProperties k] (K : AdelicBasicFacts) (epR : HeckeSumsFiniteRepresentatives) (pairE : HeckeSumPairingEigenvalue) (hm : 0 < m) (g : G k (m + 1)) (U : Set (Pl k)) (hgU : ∀ u ∈ U, gv u g = 1)
    {u : Pl k} (hu : u ∈ U) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ m) {φ : G k m → ℂ} (hφ : IsCuspForm φ) {β : Multiset ℂ}
    (hS : Sat u φ β) (h0 : (0 : ℂ) ∉ β) (F : G k (m + 1) → ℂ) (hF : IsBoundedAndFixed g U F) :
    IsBoundedAndFixed g U (ep u ϖ i F) ∧ ∀ a b, bd (fun h => ep u ϖ i F (uh h * g) * φ h) a b =
      (√(q u) ^ i : ℂ)⁻¹ * β.esymm i * bd (fun h => F (uh h * g) * φ h) (a + i * Real.log (q u)) (b + i * Real.log (q u)) := by
  obtain ⟨s, s', hs, -, hR⟩ := epR k m u ϖ i hϖ hi
  have R := hR F (hF.2 u hu)
  have eq : ∀ y, ep u ϖ i F y = ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * ∑ x ∈ s, F (y * uh (finitePlaceEmbedding u x)) := fun y => by
    unfold ep; rw [(R.2.2 y).1]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [show ep u ϖ i F = _ from funext eq]
    exact continuous_const.mul (continuous_finsetSum _ fun x _ => hF.1.1.comp (continuous_mul_const _))
  · intro γ y hγ
    rw [eq, eq]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hF.1.2.1 γ _ hγ]
  · intro b
    choose Cf hCf using hF.1.2.2
    refine ⟨‖((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹‖ * ∑ x ∈ s, Cf (b + lnd (finitePlaceEmbedding u x : G k m)), fun h hh => ?_⟩
    rw [eq, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) (norm_nonneg _)
    rw [cg K (hgU u hu)]
    exact hCf _ _ (by rw [logDet_mul₄ K.ln]; linarith)
  · intro u' hu'
    by_cases e : u' = u
    · subst e; exact R.1
    · intro κ hκ y
      rw [eq, eq]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, ← map_mul, comm_ne K.cmp e, map_mul, ← mul_assoc, hF.2 u' hu' κ hκ]
  · intro a b
    have e1 : ∀ h : G k m, ep u ϖ i F (uh h * g) = ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * hecke u (blockScalarDiagonal i ϖ)⁻¹ (fun x : G k m => F (uh x * g)) h := fun h => by
      unfold ep hecke
      congr 1
      refine finsum_congr fun y => finsum_congr fun _ => ?_
      rw [one_mul]
      show F (uh h * g * uh (finitePlaceEmbedding u y.out)) = F (uh (h * finitePlaceEmbedding u y.out) * g)
      rw [cg K (hgU u hu)]
    have P := (pairE k m u ϖ i (fun x : G k m => F (uh x * g)) φ β hm hϖ hi (cl_cont hF.1) hφ.cont
      (fun γ x _ => by
        show F (uh (rat γ * x) * g) = F (uh x * g)
        rw [map_mul, adelicBlockEmbed_rational, mul_assoc]
        exact hF.1.2.1 _ _ (fun a _ ha => absurd a.isLt (by omega)))
      (fun γ x _ => hφ.inv γ x) (bounded_on_slab hF.1) hφ.bdd
      (fun x hx y => by
        show F (uh (y * finitePlaceEmbedding u x) * g) = F (uh y * g)
        rw [← cg K (hgU u hu), hF.2 u hu x hx]) hS h0 a b).1
    have e2 : bd (fun h => ep u ϖ i F (uh h * g) * φ h) a b = ((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ *
        bd (fun h => hecke u (blockScalarDiagonal i ϖ)⁻¹ (fun x : G k m => F (uh x * g)) h * φ h) a b := by
      unfold bd
      simp only [e1, mul_assoc]
      exact integral_const_mul _ _
    rw [e2, P]
    have hq : (√(q u) : ℂ) ≠ 0 := by
      have := (K.q1 k).1 u
      exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    push_cast
    rw [pow_add]
    field_simp

end GeneralLinearForms.Proofs₂.AnnihilationStep
