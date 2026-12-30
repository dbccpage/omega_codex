import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Heights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.PartitionOfUnity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Flag

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers.Heights

open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od norm_hom)
open Submodule (subset_span)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {W : Measured S} {I : Type*} {l : Filter I} {T : I → Heights W}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "Δ" => UltraPower.diag late

def HasFlag (T : Heights W) (A : Set (Label n)) (ε H : ℝ) (s : Finset 𝔽) (k : ℕ) (h : ℕ → Label n) : Prop := ∀ t > 0, ∀ δ > 0,
  ∃ (g : ℕ → Set S.R) (q : ℕ → s → S.R), g 0 = 1 ∧ (T.contacts A).IsFlag (range <| q ·) H δ t (.ofReal ε) k g id ∧
    ∃ H' σ, W.room.IsDen σ ∧ ∀ i a, q i a ∈ T.tot H' ∧ ‖Δ (letter S.toPair (h i) a.1) * σ - q i a‖ ≤ δ

theorem norm_halves {R : Type} [OpField R] (a b c d : R) : ‖ev a * od b - ev c * od d‖ ≤ ‖a - c‖ + ‖b - d‖ := le_of_eq_of_le (by simp [sub_mul, mul_sub])
  (norm_add_le_of_le ((rank_mul_le_left _ (od b)).trans (norm_hom ev _).le) ((rank_mul_le_right (ev c) _).trans (norm_hom od _).le))

theorem exists_sum_eq {R J : Type} [OpField R] [Fintype J] {p : Option J → R} {A : AddSubgroup R} {ρ η} (sum : ∑ j, p j = 1) (k : ρ ∈ A) (pos : 0 < η)
    (h : ∀ j, ∃ u ∈ A, ‖p j * ρ - u‖ ≤ η) : ∃ u : Option J → R, ∑ j, u j = ρ ∧ ∀ j, u j ∈ A ∧ ‖p j * ρ - u j‖ ≤ (1 + Fintype.card J) * η := by
  choose u m near using h
  refine ⟨(·.elim (ρ - ∑ j, u (some j)) (u <| some ·)), by simp [Fintype.sum_option], Option.forall.2 ⟨⟨sub_mem k (sum_mem fun _ _ => m _), ?_⟩,
    fun j => ⟨m _, (near _).trans (le_mul_of_one_le_left pos.le (by simp))⟩⟩⟩
  dsimp only [Option.elim]
  rw [eq_sub_of_add_eq ((Fintype.sum_option _).symm.trans sum), one_sub_mul, sub_sub_sub_cancel_left, norm_sub_rev, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun j _ => near _).trans (by simp [pos])

theorem Ratios.hasFlag [CountableInterFilter l] (r : Ratios l T) (mono : S.HasMonomials) : ∀ᶠ A in (𝓝 (1 : Label n)).smallSets, IsCompact A → A.Nonempty →
    ∀ ⦃𝔻⦄ ⦃F₀ : Set 𝔽⦄, A ⊆ closure 𝔻 → F₀.Countable →
      ∀ᶠ i in l, ∀ ε > 0, ∃ H, ∀ s : Finset 𝔽, ↑s ⊆ F₀ → ∃ k h, (∀ j, h j ∈ 𝔻) ∧ (T i).HasFlag A ε H s k h := by
  filter_upwards [r.eventually_monomialsGenerate mono, eventually_partition S.toPair] with A trades part compact ne 𝔻 F₀ dense count
  choose J _ h p θ pθ sum mem low using fun s (e : {e : ℚ // 0 < (e : ℝ)}) => part compact ne dense s e e.2
  filter_upwards [trades, (eventually_countable_ball ((countable_ofPred_finite_subset count).preimage Finset.coe_injective)).2 fun s _ =>
    eventually_countable_forall.2 fun e => (r (mem s e · |>.2)).and (r fun j : Option (J s e) × s => letter_plain S.toPair (h s e j.1) j.2)] with i trades ratio ε pos
  generalize T i = T at trades ratio
  obtain ⟨H, ε', p', flag⟩ := Room.Contacts.exists_isFlag W.rules (Room.Contacts.MonomialsGenerate.finite W.rules trades) pos
  refine ⟨H, fun s sub => ?_⟩
  obtain ⟨e, le⟩ : ∃ e : {e : ℚ // 0 < (e : ℝ)}, e < ε' := let ⟨e, x, y⟩ := exists_rat_btwn p'; ⟨⟨e, x⟩, y⟩
  obtain ⟨parts, letters⟩ := ratio s ⟨s.finite_toSet, sub⟩ e
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (sub_pos.2 le) (Fintype.card (Option (J s e) × s) * (2 + Fintype.card (J s e)))
  obtain ⟨D, ρ, mρ, ⟨τ, poly, inv⟩, all⟩ := parts η pη
  obtain ⟨u, total, near⟩ := exists_sum_eq (p := fun j => Δ (p s e j)) (by rw [← map_sum, sum, map_one]) mρ pη (all · |>.2)
  obtain ⟨m, z, big⟩ := ((eventually_ne_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D)).exists
  have down {f} (k : f ∈ T.tot D) : W.room.root m f ∈ T.tot 1 := (T.tot.flow z).2 (T.tot.mono (by simpa) k)
  obtain ⟨k, j, flag⟩ := flag (Option (J s e)) _ (div_pos (mul_pos (Real.exp_pos (-Real.log m)) (pθ s e)) four_pos)
  refine ⟨k, h s e ∘ j, fun _ => (mem ..).1, fun t pt δ pδ => ?_⟩
  obtain ⟨H', σ, mσ, den, all⟩ := letters _ (lt_min pη pδ)
  choose _ q mq close using all
  have faint := T.faint_of_near (A := A) (η := η + (1 + Fintype.card (J s e)) * η) (f := fun j : Option (J s e) × s => ev (letter S.toPair (h s e j.1) j.2) * od (S.root m (p s e j.1)))
    ((low s e (S.lifts_root z) (neg_nonpos.2 (Real.log_natCast_nonneg m))).mono le_rfl le_rfl
      (range_subset_iff.2 fun j => mem_iUnion.2 ⟨j.1, Variety.mul_mem_tens (mem_range_self j.2) (mem_singleton _)⟩))
    (T.tot.mul mσ (down mρ)) (fun j => T.tot.mul (mq j) (down (near j.1).1)) fun j => by
      rw [map_mul, Variety.map_ev, Variety.map_oddEmbedding, halves_mul, show Δ (S.root m _) = W.room.root m (Δ _) from (UltraPower.map_mk ..).symm]
      refine (norm_halves ..).trans (add_le_add ((close j).trans inf_le_left) ?_)
      rw [← map_mul, ← map_sub, OpHom.rank_map]; exact (near _).2
  have one : 1 ∈ W.room.span (range fun j => W.room.root m (u j)) := by
    rw [← map_one (W.room.root m), ← mul_eq_one_comm.1 inv, map_mul, ← total, map_sum]
    exact W.room.mul_mem (sum_mem fun j _ => subset_span (mem_range_self j)) ((W.room.root_poly z).2 poly)
  have row : ⋃ j, Variety.tens (range fun a => q (j, a)) {W.room.root m (u j)} ⊆ range fun j => ev (q j) * od (W.room.root m (u j.1)) := by
    refine iUnion_subset fun j => Variety.tens_subset.2 ?_
    rintro _ ⟨a, rfl⟩ _ rfl; exact ⟨(j, a), rfl⟩
  obtain ⟨g, first, flag⟩ := flag (B := fun j => range fun a => q (j, a)) (fun _ => finite_range _) (fun _ => range_subset_iff.2 fun _ => mq _) (fun j => down (near j).1)
    one (faint.mono le_rfl (by linarith) row) pt pδ
  exact ⟨g, fun i a => q (j i, a), first, ⟨flag.1, flag.2, flag.3, by simpa only [id] using flag.4⟩, H', σ, den, fun i a => ⟨mq _, (close (j i, a)).trans inf_le_right⟩⟩

end FormsAsCovers.Summit.Diagonal.Layers.Heights
