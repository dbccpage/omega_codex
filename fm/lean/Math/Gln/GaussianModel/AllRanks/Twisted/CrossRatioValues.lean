import Gln.GaussianModel.AllRanks.Twisted.Swap

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {E Ω : Lin} [Tensor E] [Tensor Ω] {ι I : Type} [Finite ι] [Fintype I] {S : Set Site}

theorem dist_val_sup (y : Point E Ω) (X Y : E.Sub ι) (X' Y') :
    dist (X' ⊔ Y') (y (X ⊔ Y)) ≤ 2 * (dist X' (y X) + dist Y' (y Y)) + rk (X ⊔ Y) - rk (X' ⊔ Y') := by
  rw [dist_eq_two_mul_excess, y.rk_eq]
  linarith [excess_mono₃ (le_refl (X' ⊔ Y')) (sup_le (y.mono le_sup_left) (y.mono le_sup_right) : y X ⊔ y Y ≤ y (X ⊔ Y)), excess_le_dist₂ (X' ⊔ Y') (y X ⊔ y Y),
    dist_sup_sup X' Y' (y X) (y Y)]

theorem dist_val_inf (y : Point E Ω) (X : I → E.Sub ι) (X' : I → Ω.Sub ι) :
    dist (Finset.univ.inf X') (y (Finset.univ.inf X)) ≤ 2 * ∑ i, dist (X' i) (y (X i)) + rk (Finset.univ.inf X') - rk (Finset.univ.inf X) := by
  have : exc (y (Finset.univ.inf X)) (Finset.univ.inf X') ≤ ∑ i, dist (X' i) (y (X i)) := by
    grw [excess_finsetInf_le₂]; exact Finset.sum_le_sum fun i m => by grw [y.mono (Finset.inf_le m), excess_le_dist₂, dist_comm]
  rw [dist_comm, dist_eq_two_mul_excess, y.rk_eq]; linarith

variable (X P B B' : Ω.Sub Unit)

def triple : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit) := (P.prod P).prod X ⊓ B'.comap (Mat.fst.comp .fst - .snd) ⊓ B.comap (.snd - Mat.snd.comp .fst)

theorem cross_eq : cross X P B B' = (triple X P B B').map .fst := by
  unfold cross relComp; congr 1; ext; simp [congruenceRel, triple, relSymm]; tauto

def generalPositionDefect : ℝ := 2 - (rk X + rk P + rk B + rk B') + 2 * (rk (X ⊓ B') + rk (P ⊓ B))

theorem le_rk_triple : rk X + 2 * rk P + rk B + rk B' - 2 ≤ rk (triple X P B B') := by
  have h (N : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit)) (B : Ω.Sub Unit) (f) : rk N + rk B - 1 ≤ rk (N ⊓ B.comap f) := by
    have := (excess_mono₃ (le_top.trans (comap_top f).ge : N ≤ _) le_rfl).trans (excess_comap_le₄ f ⊤ B)
    rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_top] at this; simp at this; linarith
  grw [triple, ← h, ← h]; simp only [rk_prod]; linarith

theorem rk_triple_le : rk (triple X P B B') ≤ rk ((cross X P B B').map .fst) + (rk (X ⊓ B') + rk (P ⊓ B)) := by
  rw [cross_eq, Lin.Sub.map_map, ← rk_exact (Mat.fst.comp .fst) (triple ..), ← rk_exact .snd (_ ⊓ ker _), add_comm, add_comm (rk (_ ⊓ ker _))]
  refine add_le_add le_rfl (add_le_add (rk_mono (map_le_iff.2 fun x h => ?_)) ((rk_mono (b := ((⊥ : Ω.Sub Unit).prod (P ⊓ B)).prod ⊥) fun x h => ?_).trans (by simp)))
  all_goals simp [triple] at h ⊢
  · exact ⟨h.1.1.1.2, by simpa [h.2] using h.1.1.2⟩
  · exact ⟨⟨h.1.2, h.1.1.1.1.1.2, by simpa [h.2] using h.1.1.2⟩, h.2⟩

theorem le_rk_cross : rk P ≤ rk (cross X P B B') + generalPositionDefect X P B B' := by
  unfold generalPositionDefect; linarith [le_rk_triple X P B B', rk_triple_le X P B B', rk_map_le .fst (cross X P B B'), rk_nonneg (X ⊓ B'), rk_nonneg (P ⊓ B)]

theorem dist_val_cross (y : Point E Ω) (X₀ P₀ B₀ B₀' : E.Sub Unit) : dist (cross X P B B') (y (cross X₀ P₀ B₀ B₀')) ≤
    3 * (dist X (y X₀) + 2 * dist P (y P₀) + dist B (y B₀) + dist B' (y B₀')) + generalPositionDefect X P B B' := by
  have a : exc (y (triple X₀ P₀ B₀ B₀')) (triple X P B B') ≤ dist X (y X₀) + 2 * dist P (y P₀) + dist B (y B₀) + dist B' (y B₀') := by
    have : y (triple X₀ P₀ B₀ B₀') ≤ triple (y X₀) (y P₀) (y B₀) (y B₀') := by
      have i (X Y : E.Sub ((Unit ⊕ Unit) ⊕ Unit)) : y (X ⊓ Y) ≤ y X ⊓ y Y := le_inf (y.mono inf_le_left) (y.mono inf_le_right)
      unfold triple; grw [i, i, y.comap_le, y.comap_le, y.map_prod, y.map_prod]
    grw [this, excess_le_dist₂, dist_comm, triple, triple, dist_inf_inf, dist_inf_inf, dist_comap_le, dist_comap_le, GaussianFoundations.dist_prod, GaussianFoundations.dist_prod]; linarith
  have b : exc (cross X P B B') (y (cross X₀ P₀ B₀ B₀')) ≤ exc (triple X P B B') (y (triple X₀ P₀ B₀ B₀')) := by grw [cross_eq, cross_eq, ← y.map_le, excess_map_le₃]
  have c := rk_map_le .fst (triple X₀ P₀ B₀ B₀'); rw [← cross_eq] at c
  have r (A : Ω.Sub Unit) (A₀) : rk A - rk A₀ ≤ dist A (y A₀) := y.rk_eq A₀ ▸ (abs_le.1 (abs_rk_sub_le ..)).2
  rw [excess_swap₂ _ (triple ..), y.rk_eq] at b; rw [dist_eq_two_mul_excess, y.rk_eq, generalPositionDefect]
  linarith [le_rk_triple X₀ P₀ B₀ B₀', rk_triple_le X P B B', rk_map_le .fst (cross X P B B'), r X X₀, r P P₀, r B B₀, r B' B₀',
    rk_mono (map_le_iff.2 (cross_le.trans (pow_eq_prod P ▸ inf_le_left)) : (cross X P B B').map .fst ≤ P)]

@[simp] theorem generalPositionDefect_smul (a : Auto Ω) : generalPositionDefect (a • X) (a • P) (a • B) (a • B') = generalPositionDefect X P B B' := by simp only [generalPositionDefect, ← Auto.smul_inf, Auto.rk_smul]

variable (Q : Partition Ω I) {X P B B' : I → Ω.Sub Unit} (x : ∀ i, Q.Off (X i)) (p : ∀ i, Q.Off (P i)) (b : ∀ i, Q.Off (B i)) (b' : ∀ i, Q.Off (B' i))

variable {Q} in
theorem smul_mix (o : Q.In (On S)) {a : Auto Ω} (h : On Sᶜ a.1.graph) (X : I → Ω.Sub ι) : a • Q.mix X = Q.mix (a • X ·) := by
  simp only [Partition.mix, Auto.smul_finsetSup, Auto.smul_inf, Auto.smul_pow, Auto.smul_of_off h (o _)]

include x p b b'

theorem mix_cross : (Q.mix fun i => cross (X i) (P i) (B i) (B' i)) = cross (Q.mix X) (Q.mix P) (Q.mix B) (Q.mix B') := by
  simp only [cross_eq]
  rw [Q.mix_map _ fun i => by have := x i; have := p i; have := b i; have := b' i; unfold triple; in_class]
  simp only [triple, Q.mix_inf, Q.mix_comap, Q.mix_prod]

theorem flaw_mix_eq_sum : generalPositionDefect (Q.mix X) (Q.mix P) (Q.mix B) (Q.mix B') = ∑ i, rk (Q i) * generalPositionDefect (X i) (P i) (B i) (B' i) := by
  simp only [generalPositionDefect, Q.rk_mix x, Q.rk_mix p, Q.rk_mix b, Q.rk_mix b', Q.rk_mix_inf_mix x b', Q.rk_mix_inf_mix p b, two_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Q.mean_const]

end Grand.Twisted
