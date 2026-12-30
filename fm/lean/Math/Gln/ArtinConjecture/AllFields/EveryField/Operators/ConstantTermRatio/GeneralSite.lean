import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.OneFunction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.WittSchwartz
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open IsLocalRing
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open scoped Weak
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

open OneFunction in
variable (a b) in
theorem exists_kappa [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) : ∃ κ, IsKappa F s a b S Λ κ := by
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := exists_isUniv K
  obtain ⟨φ, hφ, e⟩ := hS.exists_hom S
  obtain ⟨κ₀, u₀, w⟩ := exists_witt F s a b Q hS
  obtain ⟨κ, u, junk, q⟩ := exists_smooth F s a b S₀ (Witt p) u₀
  refine ⟨_, u.map (Edge.map hφ (algebraMap (Witt p) Λ)), fun U n => by rw [junk U n, map_zero], fun β D row _ =>
    holds_map F s S₀ (Witt p) β S hφ _ e (WittRing.alg_alg Λ) u.dist fun f c r => ?_⟩
  obtain ⟨I, _, f₁, f₂, c₁, c₂, eq⟩ := OneFunction.exists_prod (OneFunction.isSch_parabolicConstantTerm c)
  rw [OneFunction.Holds, q β f I f₁ f₂ c.2 c₁ c₂ eq]
  simpa only [OneFunction.mv_eq F s S₀ _ 0 f, cycDet_zero, one_mul] using w β D row f I f₁ f₂ ⟨c.1, c.2⟩ r (fun i => ⟨(c₁ i).1, (c₁ i).2⟩) (fun i => ⟨(c₂ i).1, (c₂ i).2⟩) eq

end ArtinAllFields.EF.Op.ConstantTermRatio
