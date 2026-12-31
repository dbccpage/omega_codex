import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.UltrafilterSheets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.UniformGenerators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Grand.Variety (late ev od emb)
open Diagonal.Seeds (twice)
open Set (Icc)
open Compare (IsSuited)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n r k N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Data X c} {H : (convex P).Convex}

theorem Tames.isFit {U} {L : I → Compare.Level D.slow D.footed.pull U} {z : Budget r} {s 𝕋 A} (h : Tames L z (s := s) 𝕋 A) (N) :
    Ranks.IsFit levels (L := fun q => Values.stage (𝕋 q) (L (s q)).ample (Values.kind _ _ ∅)) N fun q => (A q).G.sp (A q).N := by
  obtain ⟨m, le⟩ := ((Finset.Icc 1 N).eventually_all.2 fun j _ => eventually_ge_atTop (z.bound j)).exists
  refine ⟨m, (Finset.eventually_all _).2 fun j i => (h.bounded j).mono fun q l => ⟨?_, nofun⟩⟩
  rw [Nat.cast_smul_eq_nsmul] at l
  exact (h.finite q).1.len_sp_obj_eq_toReal.trans_le ((ENNReal.toReal_le_coe_of_le_coe ((QuaternionForms.Rk.anti_right bot_le).trans l)).trans (le j i))

set_option maxHeartbeats 400000 in
variable (D) in
theorem exists_letters : ∃ k : ℕ, ∀ᶠ R : ℕ in atTop, ∃ C : ℝ, ∀ N : ℕ, ∀ᶠ r : ℕ in atTop, ∀ {I : Type} {U Y γ} {L : I → Compare.Level D.slow D.footed.pull U} {l t cell} {ε : ℝ} (z : Budget r)
    (F : Join.Frame D.footed.map L), F.B = D.exact → F.F = D.outline.shape.rest D.o → z.k = k → z.R = R → IsCompact cell → D.slow.IsBig U → D.HasMargin U Y z.κ → 0 < γ →
    (∀ N : ℝ, ∀ᶠ i in l, U + N • D.footed.size ≤ (L i).p) → (∀ᶠ i in l, Summit.Transport.AreSmall D.slow.self (L i).D ((k + 1 : ℝ)⁻¹ • (L i).p)) →
    Compare.HasNearQuotientTests D.footed.map l L t (lag d) 1 ε → ε ∈ Icc 0 1 → 0 ≤ z.s → ε * z.s ≤ z.η → ∃ 𝓐, ∀ K : Case L l z Y γ cell 𝓐,
      (∀ᶠ q : Whole.Level in levels, ∀ j ∈ Finset.Icc 1 N, Ranks.koszulHomologyLength₃ (L (K.s q)).ample.axes ((K.A q).G.sp (K.A q).N) (j • (L (K.s q)).p) ≤ C * z.η) ∧
      ∀ ⦃σ N⦄, Join.Reads levels (L <| K.s ·) K.𝕋 (fun q => t (K.s q)) σ → ∀ b, Ranks.IsRank levels (L := fun q => Values.stage (K.𝕋 q) (L (K.s q)).ample (Values.kind _ _ ∅)) N (σ b) →
        |σ b (fun q => (K.A q).G.sp (K.A q).N) - σ b fun q => (K.B q).G.sp (K.B q).N| ≤ C * z.η := by
  refine (exists_compares d).imp fun k h => h.mono fun R ⟨C, h⟩ => ⟨max (Compare.Alike.cost d * 100) (|C| * 301), fun N => ?_⟩
  filter_upwards [h, eventually_ge_atTop (N + Compare.beyond d (Compare.beyond d 0))] with r main long
  intro I U Y γ L l t cell ε z F exact letters ek eR compact big margin γ0 deep small settles mem s0 cheap
  subst ek eR
  refine exists_of_all fun K => ?_
  obtain ⟨𝒰, all, ⟨alike⟩⟩ := exists_alike F exact letters compact big margin γ0 deep K
  have lim : Tendsto (fun i : _ × _ => (K i.1).s i.2) 𝒰 l := fun S m => all fun 𝓐 => Whole.eventually_levels.2 (.of_forall ((K 𝓐).deep · m))
  have suited := all (p := fun i => IsSuited z.k z.R r (100 * z.η) (z.b + z.b) z.s (((K i.1).A i.2).top ((K i.1).B i.2)) (((K i.1).A i.2).ker ((K i.1).B i.2))) fun 𝓐 => by
    filter_upwards [(K 𝓐).left.tame, (K 𝓐).right.tame, (K 𝓐).regular, (Whole.tendsto_levels (K 𝓐).deep).eventually small] with q using Side.isSuited
  replace main := main (f := D.footed.map) (𝒰 := 𝒰) (L := fun i => L ((K i.1).s i.2)) (𝕋 := fun i => (K i.1).𝕋 i.2) (V := fun i => ((K i.1).A i.2).V × ((K i.1).B i.2).V)
    (G := fun i => ((K i.1).A i.2).top ((K i.1).B i.2)) (N := fun i => ((K i.1).A i.2).ker ((K i.1).B i.2)) (η := 100 * z.η) (B := z.b + z.b) (t := fun i => t ((K i.1).s i.2))
    alike s0 zero_le_one mem.1
  replace main := main (settles_comp settles lim)
  obtain ⟨S, m, near⟩ := main suited
  obtain ⟨𝓐, good⟩ := exists_slice all ((alike.regular long (suited.mono fun _ => (·.regular))).and m)
  have fin (q) := Side.finite_top ((K 𝓐).left.finite q).1 ((K 𝓐).right.finite q).1
  have left (q) := Side.exists_fst (fin q) ((K 𝓐).left.finite q).2
  refine ⟨𝓐, good.mono fun q h j i => ?_, fun σ N reads b rank => ?_⟩
  · rw [← (koszulHomologyLength_eq_of_isoError_eq_zero _ (left q) _).1, ← Nat.cast_smul_eq_nsmul ℝ]
    refine (h.1 j ⟨one_half_lt_one.le.trans (mod_cast (Finset.mem_Icc.1 i).1), mod_cast (Finset.mem_Icc.1 i).2⟩ _ (.inr ⟨true, rfl⟩)).trans ?_
    grw [← le_max_left]; simp [mul_assoc]
  rw [← (rank_same rank (fun _ => rfl) ((K 𝓐).left.isFit N) left).2, ← (rank_same rank (fun _ => rfl) ((K 𝓐).right.isFit N) fun q => Side.exists_snd (fin q) ((K 𝓐).right.finite q).2).2]
  have ε0 := mem.1
  refine (near (v := (𝓐, ·)) (good.mono fun _ => And.right) reads b).trans ?_
  grw [← le_max_right, mul_assoc]
  exact mul_le_mul (le_abs_self C) (by push_cast; nlinarith only [cheap, mem.2, z.η.coe_nonneg]) (by positivity) (abs_nonneg C)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
