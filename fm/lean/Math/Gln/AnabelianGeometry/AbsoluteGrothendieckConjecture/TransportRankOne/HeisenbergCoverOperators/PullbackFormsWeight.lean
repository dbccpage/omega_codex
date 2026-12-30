import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem restrict_mem_weightOneHom {X : Ctx p} {V W : Subgroup X.F} (hle : W ≤ V) (f : X.F → ℂ_[p])
    (hf : (fun v : V => f v) ∈ HomsOfWeight₂ p X.ρ V 1) : (fun w : W => f w) ∈ HomsOfWeight₂ p X.ρ W 1 := by
  obtain ⟨H, hH, hH0, ⟨hc, hadd⟩, he⟩ := hf
  refine ⟨H, hH, hH0, ⟨?_, fun u v => hadd ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => he σ hσ ⟨u, hle u.2⟩ (hle h)⟩
  exact hc.comp (continuous_subtype_val.subtype_mk (fun x : W => hle x.2))

def pullbackFormCoords {h h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (c : Fin h → ℂ_[p]) : Fin h' → ℂ_[p] :=
  fun i => form c (π (Pi.single i 1))

theorem form_add_lattice {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a + b) = form c a + form c b := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem form_smul_lattice {h : ℕ} (c : Fin h → ℂ_[p]) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    form c (t • a) = GaussFieldAbelConverse.zc p t * form c a := by
  simp only [form, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_sum_lattice {h : ℕ} (c : Fin h → ℂ_[p]) {ι : Type} (s : Finset ι) (b : ι → Fin h → ℤ_[p]) :
    form c (∑ i ∈ s, b i) = ∑ i ∈ s, form c (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_lattice, ih]

theorem form_pullbackFormCoords {h h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (c : Fin h → ℂ_[p])
    (a : Fin h' → ℤ_[p]) : form (pullbackFormCoords π c) a = form c (π a) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin h' → ℤ_[p]) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha]
  rw [map_sum, form_sum_lattice]
  simp only [map_smul, form_smul_lattice]
  rfl

theorem form_single_one₂ {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  classical
  simp [form, Pi.single_apply]

theorem pullbackFormCoords_wt {X : Ctx p} {M M' : Mod X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (c : Fin M.h → ℂ_[p]) (hc : M.FormHasWeight 1 c) : M'.FormHasWeight 1 (pullbackFormCoords π c) := by
  have h1 := restrict_mem_weightOneHom hle (fun y => form c (M.ab y)) hc
  have h2 : (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) = fun w : M'.V => form c (M.ab w) := by
    funext w
    rw [form_pullbackFormCoords, hπ w w.2]
  show (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) ∈ HomsOfWeight₂ p X.ρ M'.V 1
  rw [h2]
  exact h1

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
