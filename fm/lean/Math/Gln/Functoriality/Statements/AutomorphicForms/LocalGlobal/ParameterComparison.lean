import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Parameters
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.LocalComponentTwists
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary
namespace ModelCompletionParameter
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem exists_c (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) (E : Ext' σ M) :
    ∃ c, AutomorphicRepComparison.ExtendsToCompletion σ v c := by
  obtain ⟨pt, c, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  exact ⟨c, tp, E⟩
theorem par_c (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n : ℕ} (a ε r) (hM : LocalCorrespondence.MOD) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (c) (hc : AutomorphicRepComparison.ExtendsToCompletion σ v c)
    (τ : Irr (lf v) n) (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) (E : Ext' σ M) :
    (h ▸ M.par (r _ _ τ) : WeilDeligneTheory.Par (ptOf σ v)) = AutomorphicRepresentationsGL.rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ.rp) := by
  have R := (hM a ε r hL (lf v) M).2.2 n τ
  obtain ⟨pt, c0, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  obtain rfl : c = c0 := LocalComponentParameter.c_eq hc.1.cont tp.cont fun b => (hc.2 b b rfl).trans (E b b rfl).symm
  exact R
theorem ess_par (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n : ℕ} (hS : LocalCorrespondence.PSp) (V : WD (lf v) n) (t : ℝ) (e : V.IsEssentiallyDiscreteParameter t)
    (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) : ∃ a, (h ▸ M.par V : WeilDeligneTheory.Par (ptOf σ v)) = {(a, t)} := by
  have R := ((hS (lf v) M).2.2 n V t).1 e
  obtain ⟨pt, c0, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  exact R
theorem of_good (x : LF) (n : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (g : ρ.Good) : ∃ τ : Irr x n, τ.rp = ρ := by
  obtain ⟨s, ⟨⟨y, z, hy⟩⟩, i⟩ := g
  exact ⟨⟨ρ.Y, ρ.π, s, (LiftingRingComputation.irr_iff ρ.π).2 ⟨⟨_, sub_ne_zero.2 hy⟩, i⟩⟩, rfl⟩
end ModelCompletionParameter
theorem gMore : LocalModelExistence → LocalCorrespondence.MOD → LocalCorrespondence.PSp → AutomorphicRepComparison.CompletionExtensionClauses := fun G hM hS => by
  refine ⟨fun a ε r hL k _ K _ _ σ v => ?_, fun k _ K _ _ σ v n V φ t F e => ?_, fun x n => ?_⟩
  · obtain ⟨M, h, E⟩ := G k K σ v
    exact ⟨ModelCompletionParameter.exists_c σ v M h E, fun c n τ hc M h E => ModelCompletionParameter.par_c σ v a ε r hM hL c hc τ M h E⟩
  · obtain ⟨M, h, E⟩ := G k K σ v
    obtain ⟨a, ha⟩ := ModelCompletionParameter.ess_par σ v hS V t e M h
    exact ⟨a, (F M h E).symm.trans ha⟩
  · exact ⟨ModelCompletionParameter.of_good x n, LocalComponentParameter.irr_rp_good⟩
end WeilDeligneDictionary
end
