import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Index

namespace FormsAsCovers.Close.Hermite
open Filter Topology Finset

variable (A : Type*) [CStarAlgebra A] {e : ℕ}

theorem exists_expands (l : 2 ≤ e) : ∃ r > 0, ∀ a b : A, ‖a - 1‖ < r → ‖b - 1‖ < r → ‖a - b‖ ≤ ‖a ^ e - b ^ e‖ := by
  obtain ⟨r, p, h⟩ := Metric.eventually_nhds_iff.1 ((hasStrictFDerivAt_pow' (𝕜 := ℂ) e (x := (1 : A))).isLittleO.def one_pos)
  refine ⟨r, p, fun a b x y => ?_⟩
  have : ‖a ^ e - b ^ e - e • (a - b)‖ ≤ ‖a - b‖ := by simpa [-nsmul_eq_mul, smul_sub] using @h (a, b) (by simp [dist_eq_norm, x, y])
  have t := norm_le_insert (a ^ e - b ^ e) (e • (a - b))
  rw [RCLike.norm_nsmul ℂ, nsmul_eq_mul] at t
  nlinarith [norm_nonneg (a - b), show (2 : ℝ) ≤ e from mod_cast l]

variable [FiniteDimensional ℂ A]

theorem exists_colours {r : ℝ} (p : 0 < r) :
    ∃ (t : Finset A) (c : unitary A → A), (∀ a, c a ∈ t) ∧ ∀ a b, c a = c b → ‖a.1 - b.1‖ < r := by
  have := FiniteDimensional.proper ℂ A
  obtain ⟨t, -, h⟩ := (isCompact_closedBall (0 : A) ‖(1 : A)‖).elim_nhds_subcover _ fun x _ => Metric.ball_mem_nhds x (half_pos p)
  choose c m k using fun a : unitary A => Set.mem_iUnion₂.1 (@h a (by simpa using (CStarRing.norm_coe_unitary_mul a 1).le))
  refine ⟨t, c, m, fun a b e => ?_⟩
  rw [← dist_eq_norm]
  linarith [dist_triangle_right a.1 b.1 (c a), Metric.mem_ball.1 (k a), e ▸ Metric.mem_ball.1 (k b)]

theorem exists_packing {G : Type} (ρ : G → unitary A) (K : Set G) {s : ℝ} (p : 0 < s) :
    ∃ Y : Finset G, ↑Y ⊆ K ∧ (Y : Set G).Pairwise (fun a b => s ≤ ‖(ρ a).1 - (ρ b).1‖) ∧ ∀ {α : Type} (I : Finset α) (y : α → G),
      (∀ i, y i ∈ K) → (I : Set α).Pairwise (fun a b => s ≤ ‖(ρ (y a)).1 - (ρ (y b)).1‖) → #I ≤ #Y := by
  classical
  obtain ⟨t, c, m, k⟩ := exists_colours A p
  let P := card '' {Y : Finset G | ↑Y ⊆ K ∧ (Y : Set G).Pairwise fun a b => s ≤ ‖(ρ a).1 - (ρ b).1‖}
  have b : BddAbove P := ⟨#t, Set.forall_mem_image.2 fun Y h =>
    card_le_card_of_injOn (c ∘ ρ) (fun _ _ => m _) fun a x b y e => by_contra fun n => (h.2 x y n).not_gt (k _ _ e)⟩
  obtain ⟨Y, h, e⟩ := Nat.sSup_mem (s := P) ⟨_, ∅, by simp, rfl⟩ b
  refine ⟨Y, h.1, h.2, fun I y m w => e ▸ le_csSup b ⟨I.image y, ⟨?_, ?_⟩, card_image_of_injOn fun a x b y e => by_contra fun n => ?_⟩⟩
  · simp [Set.subset_def, m]
  · rw [coe_image]; exact w.image
  · simpa [e, p.not_ge] using w x y n

theorem exists_index (l : 2 ≤ e) : ∃ n ≠ 0, ∀ {G : Type} [Group G] (ρ : G →* unitary A) (K : Subgroup G),
    ρ.ker ≤ K → IsClosed (ρ '' K) → (∀ g : G, g ^ e ∈ K) → K.index ∣ n := by
  classical
  obtain ⟨r, p, expands⟩ := exists_expands A l
  obtain ⟨t, c, mem, near⟩ := exists_colours A p
  refine ⟨(#t).factorial, Nat.factorial_ne_zero _, fun {G} _ ρ K le closed pow => ?_⟩
  have left (g a b) : ‖(ρ (g * a)).1 - (ρ (g * b)).1‖ = ‖(ρ a).1 - (ρ b).1‖ := by simp [← mul_sub]
  have right (g a b) : ‖(ρ (a * g)).1 - (ρ (b * g)).1‖ = ‖(ρ a).1 - (ρ b).1‖ := by simp [← sub_mul]
  suffices h : ∀ X : Finset (G ⧸ K), #X ≤ #t by
    have := fintypeOfFinsetCardLe _ h
    rw [Subgroup.index, Nat.card_eq_fintype_card]
    exact Nat.dvd_factorial Fintype.card_pos (h _)
  intro X
  have far (x x' : G ⧸ K) : ∀ᶠ s in 𝓝 0, x ≠ x' → ∀ y ∈ K, ∀ y' ∈ K, s ≤ ‖(ρ (x.out * y)).1 - (ρ (x'.out * y')).1‖ := by
    refine eventually_imp_distrib_left.2 fun ne => ?_
    obtain ⟨s, p, h⟩ := Metric.isOpen_iff.1 closed.isOpen_compl (ρ (x.out⁻¹ * x'.out)) fun m =>
      ne (by simpa using QuotientGroup.eq.2 ((Subgroup.comap_map_eq_self le).le m))
    filter_upwards [eventually_le_nhds p] with _ l y m y' m'
    rw [← left x.out⁻¹, ← right y'⁻¹]
    refine l.trans (not_lt.1 fun lt => h ?_ ⟨_, mul_mem m (inv_mem m'), rfl⟩)
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, inv_mul_cancel_left, mul_assoc, mul_inv_cancel, mul_one] using lt
  obtain ⟨s, p, far⟩ := (X.eventually_all.2 fun x _ => X.eventually_all.2 fun x' _ => far x x').exists_gt
  obtain ⟨Y, sub, sep, top⟩ := exists_packing A ρ K p
  refine Nat.le_of_mul_le_mul_left ?_ (top {()} 1 (by simp) (by simp))
  rw [mul_comm, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun x => c (ρ (x.1.out * x.2))) (fun _ _ => mem _) _ fun a _ => ?_
  by_cases! h : ∀ g, c (ρ g) ≠ a
  · simp only [h, filter_false, card_empty, zero_le]
  obtain ⟨g, rfl⟩ := h
  have small {u} (h : c (ρ u) = c (ρ g)) : ‖(ρ (g⁻¹ * u)).1 - 1‖ < r := by
    simpa only [inv_mul_cancel, map_one, OneMemClass.coe_one] using (left g⁻¹ u g).trans_lt (near _ _ h)
  refine top _ (fun x => (g⁻¹ * (x.1.out * x.2)) ^ e) (fun _ => pow _) fun x m y n ne => ?_
  simp only [coe_filter, mem_product, Set.mem_ofPred] at m n
  simp only [map_pow, SubmonoidClass.coe_pow]
  refine le_trans ?_ (expands _ _ (small m.2) (small n.2))
  rw [left]
  by_cases e : x.1 = y.1
  · rw [e, left]; exact sep m.1.2 n.1.2 fun k => ne (Prod.ext e k)
  · exact far _ m.1.1 _ n.1.1 e _ (sub m.1.2) _ (sub n.1.2)

end FormsAsCovers.Close.Hermite
