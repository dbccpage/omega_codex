import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.MarkedSystem
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.SurfaceToSystem
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors Constants)
open Entropy (Gauss Model)
open Shtuka₂ FiniteCoverTheory.Flags FiniteCoverTheory.DivisibilityMarkings DivisibilityMarkings.Av DivisibilityMarkings.Completion Filter Topology

variable {W : Lin} [World W] [Sheaves W] [Places W] {C : Constants W} (Γ : Gauss C) {G : Type} {𝒟 : PrimeDivisors W Nat.Primes}
  (K : Cells 𝒟 G) [Terms W K]

theorem slice_mem [Finite G] {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] {S : Set (GaussianFoundations.Flag (W.Sub Unit))} (cl : IsClosed S)
    (convex : ∀ x ∈ S, ∀ z ∈ S, ∀ t, chord x z t ∈ S) {y : (marked Γ K).Flag (Ω × A)} (h : ∀ N, member N y ∈ S) (M : Model Γ Ω) :
    member M (slice y) ∈ S := by
  have e {Ω A : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] (M : Model Γ Ω) (l : Lens A Ω) (y : (marked Γ K).Flag A) :
    member M (l.flag y) = member (M.restrict ⟨l.get, l.put, l.get_put, l.put_get, l.put_put⟩) y := (Frame.generic W).member_flag M l y
  have k (n) : ∀ N, member N (mean y n) ∈ S := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro (N : Model Γ (Ω × Power A n × A))
      change member N (mix _ (mean y n) y) ∈ S
      rw [mix, chord, member, (embed_subAt N).map_add, GaussianFoundations.Flag.map_smul, GaussianFoundations.Flag.map_smul]
      exact convex _ (Set.mem_of_eq_of_mem (e ..) (ih _)) _ (Set.mem_of_eq_of_mem (e ..) (h _)) _
  choose N r using fun n => M.exists_extend (.fst : Entropy.Lens (Ω × Power A n) Ω)
  refine cl.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 <| Tendsto.congr (fun n => ?_)
    (isSlice (S := (marked Γ K).toSystem) ((Frame.generic W).complete Γ) y).tends) (.of_forall fun n => k n (N n))
  exact ((embed_subAt (K := K) (N n)).dist_map ..).symm.trans (congrArg _ ((e ..).trans (congrArg (member · _) (r n))))

def ground [Finite G] : Ground G where
  toMarked := marked Γ K
  slices := (Frame.generic W).slices Γ
  height_slice y := (height_member (fresh Γ _ 0) _).ge.trans <| slice_mem Γ K (S := {x | height x ≤ height y})
    (lowerSemicontinuous_height.isClosed_preimage _) (fun x (a : height x ≤ height y) z (b : height z ≤ height y) t => by
      change height (_ + _ : GaussianFoundations.Flag _) ≤ _
      grw [height_add_le₂, height_dil _ (sub_nonneg.2 t.2.2), height_dil _ t.2.1, a, b, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 t.2.2) t.2.1]
      simp) (fun N => (height_member N y).le) _
  neutral_slice h := (neutral_member (fresh Γ _ 0) _).1 <| slice_mem Γ K isClosed_neutral
    (fun _ a _ b t => neutral_flag_add (neutral_dil (sub_nonneg.2 t.2.2) a) (neutral_dil t.2.1 b)) (fun N => (neutral_member N _).2 h) _

theorem split_ground [Finite G] : (ground Γ K).Split = K.Split := rfl

variable {K} in
def laws [Group G] [Fintype G] (Q : Surface K) (sc : Q.Scaling) (see : Q.Seesaw) (fans : Fan.HasFans (marked Γ K)) : Laws (ground Γ K) where
  toRules := (link Γ K).rules Q sc see fans
  slices v := (Frame.fibre (Q.place v)).slices Γ
  J_le_slices y _ _ good n p := let ⟨ω, h⟩ := (link Γ K).J_le y (Q.prime good) n p
    ⟨_, (link Γ K).exact ω, (Frame.fibre ω).slices Γ, (link Γ K).hom ω, h⟩

end FiniteCoverTheory.Systems
