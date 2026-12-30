import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FormToCuspidalRepresentation
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem complex_multiset_eq_of_esymm_eq {a b : Multiset ℂ} (ha : Multiset.card a = n) (hb : Multiset.card b = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  rw [← roots_multiset_prod_X_sub_C a, ← roots_multiset_prod_X_sub_C b,
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

theorem sat_uniq {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨-, -, ⟨ϖ, hϖ⟩, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext h)
  have hq0 : (0 : ℝ) < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hq : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hq0).ne'
  refine complex_multiset_eq_of_esymm_eq ha.1 hb.1 fun i hi => ?_
  have h1 := ha.2.2 ϖ hϖ i hi g
  have h2 := hb.2.2 ϖ hϖ i hi g
  rw [h1] at h2
  exact mul_left_cancel₀ (pow_ne_zero _ hq) (mul_right_cancel₀ hg h2)

theorem sat_fin (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    {ψ : RamanujanSelberg.GK K n → ℂ} (hψ : ψ ∈ π.fin) :
    ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (RamanujanSelberg.satR π v) := by
  obtain ⟨S, α, hS⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  have hB := RamanujanSelberg.isoB K n e he
  filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π hψ, S.finite_toSet.eventually_cofinite_notMem] with v hf hv
  have hα : AutomorphicRepresentationsGL.HeckeM (π.loc v) (α v) := hS v hv
  obtain ⟨hKO, -, -, -⟩ := RamanujanSelberg.hkL K n v
  have hs := (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.2 (α v) hα
  have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ := hf
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    simp [AutomorphicRepresentationsGL.ms]
  · intro k hk g
    rw [hKO] at hk
    show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
    rw [map_mul, hB.2.1 v k]
    exact congrFun (hfix k hk) (e g)
  · intro ϖ hϖ i hi g
    have := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v (α v) hα ψ hψ hfix ϖ hϖ i hi (e g)
    rw [hs, ← this]
    unfold RamanujanSelberg.hecke
    simp only [map_mul, hB.2.1]
