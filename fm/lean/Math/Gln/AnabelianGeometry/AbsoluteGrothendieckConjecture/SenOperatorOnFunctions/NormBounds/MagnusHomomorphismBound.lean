import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntegralEntries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem norm_padicIntToComplexPadic (z : ℤ_[p]) : ‖padicIntToComplexPadic p z‖ = ‖z‖ := by
  rw [padicIntToComplexPadic_eq_algebraMap, padicComplex_norm_algebraMap]; rfl

theorem padicIntToComplexPadic_add (a c : ℤ_[p]) : padicIntToComplexPadic p (a + c) = padicIntToComplexPadic p a + padicIntToComplexPadic p c := by
  rw [padicIntToComplexPadic_eq_algebraMap, padicIntToComplexPadic_eq_algebraMap, padicIntToComplexPadic_eq_algebraMap, PadicInt.coe_add, map_add]

theorem nrm_mu_add {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (u v : V) (r : Fin R) :
    μ (u * v) [r] = μ u [r] + μ v [r] := by
  rw [hμ.2.2.1 u v]
  simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1]
  ring

open Classical in
def nrm_ext {F : Type} [Group F] (V : Subgroup F) {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (r : Fin R) :
    F → ℤ_[p] := fun x => if h : x ∈ V then μ ⟨x, h⟩ [r] else 0

theorem nrm_ext_val {F : Type} [Group F] (V : Subgroup F) {R : ℕ} (μ : V → List (Fin R) → ℤ_[p])
    (r : Fin R) (v : V) : nrm_ext p V μ r v = μ v [r] := by
  simp [nrm_ext]

theorem nrm_ext_hom {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) {R : ℕ}
    {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (r : Fin R) :
    IsHom p V (nrm_ext p V μ r) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hμ.1 [r]).congr fun x => (nrm_ext_val p V μ r x).symm
  · rw [nrm_ext_val p V μ r ⟨x * y, V.mul_mem hx hy⟩, nrm_ext_val p V μ r ⟨x, hx⟩,
      nrm_ext_val p V μ r ⟨y, hy⟩]
    exact nrm_mu_add p hμ ⟨x, hx⟩ ⟨y, hy⟩ r

theorem nrm_zero_of_add {V A : Type} [Group V] [AddCommGroup A] (g : V → A)
    (hg : ∀ u v, g (u * v) = g u + g v) : g 1 = 0 := by
  have h := hg 1 1
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

theorem dif_eq_zero_of_additive {V : Type} [Group V] [TopologicalSpace V] (g : V → ℂ_[p])
    (hg : ∀ u v, g (u * v) = g u + g v) (l : List V) (hl : l.length = 1 + 1) : dif l g = 0 := by
  obtain ⟨a, c, rfl⟩ := List.length_eq_two.1 hl
  simp only [dif, mul_one, hg, nrm_zero_of_add g hg]
  ring

theorem norm_additive_le_mul_of_generators (hMAG : MagnusExpansion p) {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hP : ProP p V) (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ)
    (g : V → ℂ_[p]) (hgc : Continuous g) (hg : ∀ u v, g (u * v) = g u + g v) {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hgb : ∀ r, ‖g (b r : V)‖ ≤ K) (v : V) (hv : ∀ r, ‖μ v [r]‖ ≤ ε) :
    ‖g v‖ ≤ K * ε := by
  have h1 := nrm_zero_of_add g hg
  rw [((hMAG V R b hP hb).2.2 μ hμ 1).1 g hgc (dif_eq_zero_of_additive p g hg) v]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hK hε)
  rintro ⟨s, hs⟩ -
  rcases s with _ | ⟨r, _ | ⟨r', s⟩⟩
  · simp only [List.map_nil, dif, h1, zero_mul, norm_zero]
    exact mul_nonneg hK hε
  · simp only [List.map_cons, List.map_nil, dif, mul_one, h1, sub_zero, norm_mul]
    exact mul_le_mul (hgb r) ((AbsoluteGrothendieck.SenOperatorTraceBound.Ba.norm_padicIntToComplexPadic_le p _).trans (hv r)) (norm_nonneg _) hK
  · simp at hs

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
