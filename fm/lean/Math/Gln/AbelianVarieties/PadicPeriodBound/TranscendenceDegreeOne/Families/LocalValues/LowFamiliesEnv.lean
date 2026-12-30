import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {e e' r : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b}
theorem family_copy_and_op (G : c.cov.Good e) (ι : ExponentialSizeIndexSets c.b) : (∀ x : c.S.X ι, Fam e (c.S.cp 1 (c.S.cp 1 x))) ∧
    ∀ κ r (t : Mat (fun _ => K) κ ι) u, c.S.AsymptoticMatrixCondition t → Fam (ι := ι) e u → Fam e (o₂ c.S e t (c.S.ren r u)) := by
  obtain ⟨Ψ, F⟩ := full_ex' G
  refine ⟨fun x => (c.bk.into Ψ _ _ (c.bk.const Ψ x G)).1, fun κ r t u q f => ?_⟩
  obtain ⟨x, v⟩ := F.ex f
  obtain ⟨θ, a, b⟩ := rep_cst (e := e) q
  exact b ▸ ((a.val G F).2 _).1.2 (c.bk.into Ψ _ _ (c.bk.ren Ψ _ _ r 1 v).1).1
theorem low_up {H : ℕ → ℕ} {u : c.S.X (ι.mul e.ix)} (m : u ∈ c.BoundedElements₂ H _) (q : c.S.AsymptoticMatrixCondition (upM ι e' e (blk (fun _ => K) e r))) :
    c.S.op (upM ι e' e (blk (fun _ => K) e r)) (c.S.cp 1 u) ∈ c.BoundedElements₂ H _ := by
  have p : upM ι e' e (blk (fun _ => K) e r) = fun j => PeriodBoundConeSystems.up (upM ι e' e (blk (fun _ => 𝓞 K) e r) j) := by
    funext j y x; change _ = algebraMap (𝓞 K) K (upM ι e' e (blk (fun _ => 𝓞 K) e r) j y x); rw [upMatrix_block_apply, upMatrix_block_apply]; split_ifs <;> simp
  rw [p] at q ⊢
  exact (c.g.hK.int_mem _ _ _ _ 0 (c.heightBound_admissible H) q (.of_forall fun j y x σ => by rw [upMatrix_block_apply]; split_ifs <;> simp) _).2 (c.g.hK.cp_mem _ _ _ 1 (c.heightBound_admissible H) u m)
theorem Cx.Up.low {H : ℕ → ℕ} {u : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} (h : Cx.Up u u') (G : c.cov.Good e') (m : u ∈ c.BoundedElements₂ H _) :
    Fam e' u' ∧ u' ∈ c.BoundedElements₂ H _ := ⟨up_fam h G, let ⟨_, q, a'⟩ := h.2; a' ▸ low_up m q⟩

end TranscendenceDegreeOne.E
