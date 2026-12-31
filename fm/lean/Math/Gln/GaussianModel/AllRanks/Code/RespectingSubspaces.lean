import Gln.GaussianModel.AllRanks.Code.SubspaceInequality
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace Grand.Code
open GaussianFoundations RamanujanBound RamanujanBound.Pigeon Lin.Sub Finset Function

variable {L : Lin} [Tensor L] {ι κ μ ν c J : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] [Fintype c] [Nonempty c] [Fintype J]

theorem keeps_of_indep {f : L.Map κ μ} {X : L.Sub ι} (i : Indep f.graph X) (x : κ → ι → L.M) (m : ∀ k, x k ∈ X) (k) : (fun a => f (x · a) k) ∈ X := by
  obtain ⟨y, h, e⟩ := mem_map.1 ((map_tens i .fst).le (x := uncurry x) (by simpa using m))
  convert (mem_tens.1 h).2 (.inr k) using 2 with a
  refine .trans ?_ (congrFun (Lin.Map.mem_graph.1 ((mem_tens.1 h).1 a)) k)
  congr! 2 with j; simpa using (congrFun e (j, a)).symm

theorem comm_of_indep {f : L.Map κ μ} {g : L.Map ι ν} (i : Indep f.graph g.graph) (x : κ → ι → L.M) (a b) :
    f (fun k => g (x k) b) a = g (fun i => f (x · i) a) b :=
  (congrFun (Lin.Map.mem_graph.1 (keeps_of_indep i (fun k => Sum.elim (x k) (g (x k))) (fun _ => Lin.Map.mem_graph.2 rfl) a)) b).symm

variable [Complete L] {K : ℝ} {n : ℕ} {H : HardFlag L K n} {T V : Set Site} {S : H.σ → Set Site}

theorem Layout.exists_split (h : Layout H T V S) (two : ∀ x : L.M, x + x = 0 → x = 0) {P Q : J → H.σ → L.Sub c} (compl : ∀ l j, IsCompl (P l j) (Q l j))
    (oP : ∀ l j, On (S j) (P l j)) (oQ : ∀ l j, On (S j) (Q l j)) :
    ∃ (z : GaussianFoundations.Flag (L.Sub (Big c H))) (m : H.σ → ℝ), z.In (On V ·) ∧ z.mean = (rep (H.σ → c) H.ν).mean ∧ (∀ i, 0 ≤ m i) ∧
      (rep _ H.ν).d2 z ≤ 2 * Fintype.card J * (√(Fintype.card (Big c H)) * (2 * K / √n)) ∧
      ∑ i, m i ≤ 2 * Fintype.card J ^ 2 * (√(Fintype.card (Big c H)) * (2 * K / √n)) * √(Fintype.card H.σ) ∧
      ∀ l i, z.mean ≤ z.meanOn (inSlot H i (P l)) + z.meanOn (inSlot H i (Q l)) + √(Fintype.card (Big c H)) * m i := by
  have ex (l j) : ∃ R : L.Map c c, On (S j) R.graph ∧ ∀ x, R (R x) = x ∧ x + R x ∈ P l j ∧ x - R x ∈ Q l j := by
    have o := Maass.hasMap_projAlong (compl l j) (oP l j) (oQ l j)
    refine ⟨_, (o.add o).sub .one, fun x => ⟨?_, by simpa using add_mem (Maass.projAlong_mem ..) (Maass.projAlong_mem ..), ?_⟩⟩
    · simp [(Maass.projAlong_eq_self (compl l j)).2 (Maass.projAlong_mem ..)]
    · convert add_mem (Maass.sub_projAlong_mem (compl l j) x) (Maass.sub_projAlong_mem (compl l j) x) using 1; simp; abel
  choose R o hR using ex
  let f (l j) (x : (H.σ → c) → L.M) (v : H.σ → c) := R l j (fun w => x (update v j w)) (v j)
  have law (l j) : Lawful (On V) (f l j) :=
    .pi (fun v : H.σ → c => .comp (g := R l j) ⟨_, On.mono (o l j) (h.tags j), fun _ _ => Lin.Map.rel_graph⟩ (.pull (update v j))) fun v => v j
  have inv (l j) : Involutive (f l j) := fun x => by ext; simp [f, hR]
  let g (l i) := (H.lawful_inSlot (law l) i).toMap (H.involutive_inSlot (inv l) i).bijective
  have emb (l i) : (g l i).IsEmb := Lawful.isEmb ..
  have comm (l l' i j) (n : i ≠ j) (x) : f l i (f l' j x) = f l' j (f l i x) := by
    ext v; simp only [f, update_of_ne n, update_of_ne n.symm, update_comm n]
    exact comm_of_indep (On.indep (o ..) (o ..) (h.pairwise n)) ..
  obtain ⟨z, m, like, pos, near, sum, mv⟩ := share (p := fun z => z.In (On V ·) ∧ z.mean = (rep (H.σ → c) H.ν).mean) (y := rep (H.σ → c) H.ν)
    (δ := √(Fintype.card (Big c H)) * (2 * K / √n)) emb (fun l i X => by ext; simp [g, H.involutive_inSlot (inv l) i _])
    (fun l l' i j n X => by
      ext x; simp only [g, Lawful.toMap_apply, Lawful.mem_pre]; congr! 1
      exact funext fun p => congrFun (comm l' l _ _ ((H.π p.2).injective.ne n) fun k => x (k, p.2)) p.1)
    (fun l i y k => ⟨k.1.mid (fun t => Lawful.pre_mem _ le_rfl (k.1 t)) (Flag.isLat_class _) (On.closed _ _), by simp [(emb l i).mean, k.2]⟩)
    (fun l => by
      obtain ⟨x, d, fix⟩ := H.exists_fixed (law l) (inv l) (fun i j => by by_cases h : i = j; exacts [by simp [h], comm l l i j h])
        fun j t x m v => keeps_of_indep (On.indep (h.lies t) (o l j) (h.disjoint j)).symm _ (fun _ => m _) _
      exact ⟨x, by rw [d2_eq_normalisedDist, Nat.card_eq_fintype_card]; gcongr, fix⟩)
    ⟨fun t => (On V).right (On.mono (h.lies t) h.flag), rfl⟩ univ
  refine ⟨z, m, like.1, like.2, pos, near, sum, fun l i => ?_⟩
  have d := z.dist_le_d2 (z.map (g l i))
  rw [rk_top, Nat.card_eq_fintype_card] at d
  grw [← mv l (mem_univ _) i, moves, ← d]
  refine z.integrates_mean.le (((z.integrates_meanOn _).add (z.integrates_meanOn _)).add (z.integrates_dist _)) fun t => ?_
  have top : rk (inSlot H i (P l)) + rk (inSlot H i (Q l)) = rk (⊤ : L.Sub (Big c H)) := by
    simp [rk_inSlot, ← sum_add_distrib, ← add_div, Maass.rk_add_of_isCompl (compl ..)]
  have : z t ⊓ g l i (z t) ≤ z t ⊓ inSlot H i (P l) ⊔ z t ⊓ inSlot H i (Q l) := fun x ⟨a, b⟩ => by
    replace b : H.inSlot (f l) i x ∈ z t := (Lawful.mem_pre _).1 b
    refine Maass.HardSubspace₂.SeparatingFlags₂.Mixing.mem_of_pow two (n := 1) (Lin.Sub.mem_sup.2 ⟨_, ⟨add_mem (s := z t) a b, mem_inSlot.2 fun p => ?_⟩,
      _, ⟨sub_mem (H := z t) a b, mem_inSlot.2 fun p => ?_⟩, by simp [two_zsmul]⟩)
    · simpa [HardFlag.inSlot, f] using! (hR l (H.π p.2 i) fun v => x (setCell H i p v)).2.1
    · simpa [HardFlag.inSlot, f] using! (hR l (H.π p.2 i) fun v => x (setCell H i p v)).2.2
  rw [Flag.map_apply]
  split <;> linarith [(rk_mono this).trans (rk_sup_le ..), excess_eq_rank_sub_rank_inf₂ (z t) (g l i (z t)), excess_le_dist₂ (z t) (g l i (z t))]

end Grand.Code
