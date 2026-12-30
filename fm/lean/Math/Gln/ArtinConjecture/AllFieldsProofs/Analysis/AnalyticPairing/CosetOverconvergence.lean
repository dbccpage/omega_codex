import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetCongruence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem shift_over (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ r, StdOver F S s 𝔉 j r → CosOver F S s 𝔉 j r := by
  filter_upwards [ShiftOverAux.std_cong 𝔉] with j ⟨h, hh⟩ r std g hg a ha b hb m D Ω hΩ α β
  have hbg : b * g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N := (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem hb hg
  let Ω' : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K := fun k => Ω (a * k.1, g⁻¹ * k.2 * b * g)
  have e' : algebraMap _ ℂ_[p] ∘ Ω' = (𝔉.U j).indicator (fun k => monom m D (a * (k.1 * k.2) * (b * g))) := by
    funext k
    refine (congrFun hΩ (a * k.1, g⁻¹ * k.2 * b * g)).trans ?_
    have i : (a * k.1, g⁻¹ * k.2 * b * g) ∈ coset F 𝔉 j g a b ↔ k ∈ 𝔉.U j := by
      show (a⁻¹ * (a * k.1), g * (g⁻¹ * k.2 * b * g) * g⁻¹ * b⁻¹) ∈ 𝔉.U j ↔ _
      rw [show a⁻¹ * (a * k.1) = k.1 by group, show g * (g⁻¹ * k.2 * b * g) * g⁻¹ * b⁻¹ = k.2 by group]
    classical
    by_cases w : k ∈ 𝔉.U j
    · rw [Set.indicator_of_mem (i.2 w), Set.indicator_of_mem w]
      exact congrArg (monom m D) (by group)
    · rw [Set.indicator_of_notMem fun v => w (i.1 v), Set.indicator_of_notMem w]
  obtain ⟨z, c⟩ := hh a ha _ hbg m D Ω' e'
  have := ShiftOverAux.over_translate (F := F) (S := S) (s := s) (Ω := algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω') (h := h) (r := r)
    (fun k n => by rw [Function.comp_apply, z k n, map_zero])
    (fun e k u hu v hv => by simpa using map_dvd (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))) (c e k u hu v hv))
    (fun α β => std a ha _ hbg m D Ω' e' α β)
    (a := a⁻¹) (c := g) (d := g⁻¹ * b⁻¹) (inv_mem (show a ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from ha)) hg
    ((Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem (inv_mem (show g ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from hg)) (inv_mem (show b ∈ Vec.OverconvergentVectorExistence.compactSubgroupGL K N from hb))) α β
  convert this using 3 with k
  simp [Ω', mul_assoc]

end ArtinAllFieldsProofs.AnalyticPairing
