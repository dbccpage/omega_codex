import Gln.GaussianModel.AllRanks.Descent.GenericSolutionCount
import Gln.GaussianModel.AllRanks.Descent.Frames
import Gln.GaussianModel.AllRanks.Descent.FrameTransfer
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Configurations

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Descent

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] [IsRich Ω] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]
  {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n} {ε : ℝ}

def _root_.Maass.Curve.labels (C : Maass.Curve Ω (FarGroup n) (Fin n → 𝔸)) (U : Frame Ω (FarGroup n) (Fin n → 𝔸)) (l : Cond n) : Ω.Sub Unit :=
  U.K l.1.div ⊓ C.KernelAtInfinity U (U.width - l.2)

namespace Descent
variable {C : Maass.Curve Ω (FarGroup n) (Fin n → 𝔸)} [C.IsLine] {U U' : Frame Ω (FarGroup n) (Fin n → 𝔸)}

omit [Complete Ω] [IsRich Ω] [NeZero n] in
theorem top_of_unit {w : Pos} (e : U.width = w) (u : U.unit = w.1⁻¹) : U.K 0 = ⊤ := rk_eq_card.1 (by simp [U.rk_K, e, u, w.2.le, w.2.ne'])

theorem exists_turn_labels (m : U ∈ C.frames) (m' : U' ∈ C.frames) (w : U'.width = U.width) (t : U.K 0 = ⊤) (t' : U'.K 0 = ⊤) (s : Finset (Cond n)) (p : 0 < ε) :
    ∃ Θ, IsPacking Θ ∧ ∀ l ∈ s, dist (turn Θ (C.labels U l)) (C.labels U' l) ≤ ε := by
  have := (C.ground 0).nearIso_kernelAtInfty ⟨m, fun _ => trivial⟩ ⟨m', fun _ => trivial⟩ w (fun l : s => l.1.1.div) (U.width - ·.1.2) p
  rw [t, t'] at this
  exact (SteinbergRankThree.Turning.exists_turn rich_top this).imp fun _ h => ⟨h.2.1, fun l i => by simpa [Curve.labels, w] using h.2.2 ⟨l, i⟩⟩

theorem alike_of_turn {Λ : Type} {K K' : Λ → Ω.Sub Unit} (h : ∀ s : Finset Λ, ∀ ε > 0, ∃ Θ, IsPacking Θ ∧ ∀ l ∈ s, dist (turn Θ (K l)) (K' l) ≤ ε) : Alike K K' :=
  .of_near fun s ε p => let ⟨_, a, b⟩ := h s ε p; ⟨_, _, .turn a _, .refl _, fun l => b l l.2⟩

end Descent

variable [IsRich L]

namespace IsGeneric
variable (h : IsGeneric W j T)

theorem labels_frame (w : Pos) : h.line.labels (h.frame w) = T w := funext fun l => by rw [h.model_eq w l.1 l.2, Curve.labels, h.frame_width]

theorem frame_K_zero (w : Pos) : (h.frame w).K 0 = ⊤ := top_of_unit (h.frame_width w) (h.frame_unit w)

theorem isModel : IsModel h.line T.kernels := fun w => ⟨_, h.frame_mem w, by simp, h.frame_K_zero w, funext (h.frame_K w)⟩

theorem exists_model_in {F : SubField Ω} (r : F.Rich) (o : ∀ w > 0, ∃ U ∈ h.line.frames, U.width = w ∧ U.Over F 0) :
    ∃ T' : FarModel Ω n, (∀ w l, F (T' w l)) ∧ ∀ w, Alike (T w) (T' w) := by
  let N : h.line.Ground := ⟨F, 0, r, fun w => let ⟨U, m, e, o⟩ := o (max w 1) (by simp); ⟨U, m, by simp [e], o⟩⟩
  choose U m e u _ using fun w : Pos => N.exists_frame_unit h.isFull_line w.2 (inv_pos.2 w.2) (inv_mul_cancel₀ w.2.ne').le Set.countable_empty
  refine ⟨fun w => h.line.labels (U w), fun w l => F.inf (Curve.Ground.const_K (m w) fun y _ => by simpa [N] using N.rational_base.smul (shift y))
    (Curve.Ground.const_kernelAtInfty (m w) _), fun w => h.labels_frame w ▸ alike_of_turn fun s _ =>
      exists_turn_labels (h.frame_mem w) (m w).1 (by simp [e]) (h.frame_K_zero w) (top_of_unit (e w) (u w)) s⟩

theorem range_emb_le {F : SubField Ω} (r : F.Rich) (c : j.range ≤ F) (o : ∀ w > 0, ∃ U ∈ h.line.frames, U.width = w ∧ U.Over F 0) : h.emb.range ≤ F := by
  obtain ⟨T', m, a⟩ := h.exists_model_in r o
  rw [h.range_emb, invariants_eq_of_alike j a]
  exact invariants_le (fun _ => c (j.range_self _)) m

variable [HasCopies L] [Motives.HasReadings L]

theorem exists_frame_over {w : ℝ} (p : 0 < w) : ∃ U ∈ h.line.frames, U.width = w ∧ U.Over h.emb.range 0 := by
  obtain ⟨U, m, e, o⟩ := h.isModel.exists_frame_over h.isFull_line h.sameCounts_kernels (fun _ p => (exists_hasMany W n p).imp fun _ m => m h) hasSlabs_unitBox
    (fun K c ne => (ne (K.eq_bot_iff.2 fun _ m => eq_zero_of_bounded c (K.smul_mem · m))).elim) p
  exact ⟨U, m, e, fun ψ => h.range_emb ▸ invariants_relabel_le id (fun (w : Pos) (E : Divisor (FarGroup n) _) => (E.divisorProfile, w.1)) (o ψ)⟩

end IsGeneric

variable [HasCopies L] [Motives.HasReadings L]

namespace Sht
variable (W n)

theorem exists_model : ∃ (T : FarModel (Sht W n) n) (h : IsGeneric W (const W n) T), h.emb = .id _ := by
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  have h := x.isGeneric
  obtain ⟨T', m, a⟩ := h.exists_model_in h.emb.rich_range fun _ => h.exists_frame_over
  choose T e using fun w l => h.emb.range_apply.1 (m w l)
  obtain rfl : (fun w l => h.emb (T w l)) = T' := by simp [e]
  have c : h.emb.comp (const W n) = x.const := SitedFieldEmbedding.ext (by simp)
  have g : IsGeneric W (const W n) T := (h.of_alike a).of_sameCounts (by simpa only [c] using (SameCounts.of_emb (const W n) T h.emb).symm)
  refine ⟨T, g, SitedFieldEmbedding.ext fun _ _ X => h.emb.eq_iff.1 ?_⟩
  rw [← g.emb_map, SitedFieldEmbedding.id_apply, h.emb_alike X (h.of_alike a) a]; simp only [c]

@[irreducible] def model : FarModel (Sht W n) n := (exists_model W n).choose

theorem isGeneric : IsGeneric W (const W n) (model W n) := by rw [model]; exact (exists_model W n).choose_spec.1

@[simp] theorem emb_model : (isGeneric W n).emb = .id _ := by have := (exists_model W n).choose_spec.2; unfold model; exact this

abbrev line : Maass.Curve (Sht W n) (FarGroup n) (Fin n → 𝔸) := (isGeneric W n).line

end Sht

namespace IsGeneric
variable (h : IsGeneric W j T) {U : Frame (Sht W n) (FarGroup n) (Fin n → 𝔸)}

theorem sameCounts_model : SameCounts (.id _) (Sht.model W n) h.emb T := Sht.emb_model W n ▸ (Sht.isGeneric W n).sameCounts_over h

theorem map_mem (m : U ∈ (Sht.line W n).frames) : U.map h.emb ∈ h.line.frames := by
  obtain ⟨_, a, b⟩ := ((Sht.isGeneric W n).isModel.rescales_one h.isModel h.sameCounts_model.kernels).mem_full m
  exact h.isFull_line _ a _ b

@[simps emb pt frame] def lineExt : (Sht.line W n).Ext h.line := { Curve.Ext.ofMap (Sht.line W n) h.emb with mem := h.map_mem }

theorem labels_map (m : U ∈ (Sht.line W n).frames) (l) : h.line.labels (U.map h.emb) l = h.emb ((Sht.line W n).labels U l) := by
  simpa [Curve.labels] using congrArg (h.emb (U.K l.1.div) ⊓ ·) (h.lineExt.kernelAtInfinity_frame_eq_emb m (U.width - l.2))

theorem exists_turn_model (w : Pos) (s : Finset (Cond n)) (p : 0 < ε) : ∃ Θ, IsPacking Θ ∧ ∀ l ∈ s, dist (turn Θ (T w l)) (h.emb (Sht.model W n w l)) ≤ ε := by
  have m := (Sht.isGeneric W n).frame_mem w
  simpa only [h.labels_map m, labels_frame] using exists_turn_labels (h.frame_mem w) (h.map_mem m) (by simp) (h.frame_K_zero w) (by simp [frame_K_zero]) s p

theorem alike_model (w : Pos) : Alike (T w) fun l => h.emb (Sht.model W n w l) := alike_of_turn fun s _ => h.exists_turn_model w s

end IsGeneric
end Grand
