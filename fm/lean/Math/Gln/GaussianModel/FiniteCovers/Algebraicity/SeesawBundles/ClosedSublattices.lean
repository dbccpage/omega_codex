import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open FiniteCoverTheory.Flags MeasureTheory Set
variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

def ofClosed (S : Set L) (bot : ⊥ ∈ S) (top : ⊤ ∈ S) (sup : ∀ X Y, X ∈ S → Y ∈ S → X ⊔ Y ∈ S)
    (inf : ∀ X Y, X ∈ S → Y ∈ S → X ⊓ Y ∈ S) (c : IsClosed S) : CompleteSublattice L :=
  have h : GaussianFoundations.Flag.IsLat (· ∈ S) := ⟨bot, top, inf _ _, sup _ _⟩
  .mk' S
    (fun s l => by
      rw [(sSup_le fun X m => GaussianFoundations.Flag.le_lub (fun X : s => X.1) ⟨X, m⟩).antisymm (GaussianFoundations.Flag.lub_le fun X => le_sSup X.2)]
      exact h.lub c fun X => l X.2)
    fun s l => by
      rw [(le_sInf fun X m => GaussianFoundations.Flag.glb_le (fun X : s => X.1) ⟨X, m⟩).antisymm' (GaussianFoundations.Flag.le_glb fun X => sInf_le X.2)]
      exact h.glb c fun X => l X.2

theorem gap_finsetInf_le {ι : Type*} (s : Finset ι) (X : L) (Y : ι → L) : GaussianFoundations.exc X (s.inf Y) ≤ ∑ i ∈ s, GaussianFoundations.exc X (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simp [FiniteCoverTheory.Flags.exc_eq_zero_of_le]
  | cons i s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; exact (GaussianFoundations.excess_inf_le₂ ..).trans (add_le_add_right ih _)

theorem integrable_calls (y z : GaussianFoundations.Flag L) (a : ℝ := 0) : IntegrableOn (fun s => GaussianFoundations.Flag.excess z y s + GaussianFoundations.Flag.excess y z s) (Ioi a) :=
  (integrableOn_call y z a).add (integrableOn_call z y a)

theorem dist_clamp_le {x y : GaussianFoundations.Flag L} {s : ℝ} (s0 : 0 ≤ s) (lo : GaussianFoundations.Flag.shift y (-s) ≤ x) (hi : x ≤ GaussianFoundations.Flag.shift y s) (z : GaussianFoundations.Flag L) :
    dist z (clamp y z s) ≤ dist x z := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have m := measurePreserving_add_left (volume : Measure ℝ) s
  have e := measurableEmbedding_addLeft s
  have i := (m.integrableOn_comp_preimage e).2 (integrable_calls y z s)
  rw [dist_sq_clamp _ _ s0, dist_sq_eq_calls, ← m.setIntegral_preimage_emb e]
  rw [preimage_const_add_Ioi, sub_self] at i ⊢
  refine mul_le_mul_of_nonneg_left (integral_mono i (integrable_calls x z) fun t => ?_) zero_le_two
  have a : GaussianFoundations.Flag.excess x y s = 0 := (excess_eq_shift ..).trans (gap_of_le hi)
  have b : GaussianFoundations.Flag.excess y x s = 0 := (excess_eq_shift ..).trans (gap_of_le (le_shift_iff.2 lo))
  have := call_triangle z x y t s
  rw [add_comm t] at this
  dsimp only
  linarith [call_triangle y x z s t]

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
