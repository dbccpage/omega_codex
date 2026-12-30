import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SingleVector
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Inclusions

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set
open Submodule (span subset_span span_le)

variable {k K F R : Type} [OpField k] [OpField K] [OpField F] [OpField R] [Consts k F] [Consts K R] {ε δ Λ : ℝ} {A B C D : Set F}

variable (k) in
def Under (ε : ℝ) (A B : Set F) : Prop := ∃ d w : F, IsUnit d ∧ ‖w‖ ≤ ε ∧ ∀ a ∈ A, ∃ b ∈ span kᵐᵒᵖ B, w ∣ d * a - b

theorem mem_sup_ideal {Z : Submodule kᵐᵒᵖ F} {a w : F} : a ∈ Z ⊔ ideal k w ↔ ∃ b ∈ Z, w ∣ a - b := by simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']

theorem under_of_span (h : A ⊆ span kᵐᵒᵖ B) : Under k 0 A B := ⟨1, 0, isUnit_one, by simp, fun a m => ⟨a, h m, by simp⟩⟩

theorem under_copy [Serves k F] (c : A.Countable) (g : 𝔖) (h : ∀ a ∈ A, g • a ∈ B) : Under k 0 A B := by
  obtain ⟨f, sub⟩ := countable_iff_exists_subset_range.1 c
  obtain ⟨θ, u, -, e⟩ := Serves.out (K := k) g ∅ f countable_empty nofun
  refine ⟨_, 0, u.map (emb k F), by simp, fun a m => ⟨_, Submodule.smul_mem _ (.op θ) (subset_span (h a m)), ?_⟩⟩
  obtain ⟨i, rfl⟩ := sub m
  exact zero_dvd_iff.2 (sub_eq_zero.2 (e i))

theorem under_smul_image [Serves k F] (c : A.Countable) (g : 𝔖) : Under k 0 ((g • ·) '' A) A := under_copy (c.image _) g⁻¹ (forall_mem_image.2 (by simp))

theorem under_move [Serves k F] (c : A.Countable) (J) : Under k 0 A (move J '' A) ∧ Under k 0 (move J '' A) A :=
  let ⟨g, e⟩ := exists_move_on J c; image_congr e ▸ ⟨under_copy c g fun _ => mem_image_of_mem _, under_smul_image c g⟩

namespace Under

theorem mono (l : ε ≤ δ) : Under k ε A B → Under k δ A B | ⟨d, w, u, n, h⟩ => ⟨d, w, u, n.trans l, h⟩

theorem subset (l : C ⊆ A) : Under k ε A B → Under k ε C B | ⟨d, w, u, n, h⟩ => ⟨d, w, u, n, fun a m => h a (l m)⟩

theorem trans : Under k ε A B → Under k δ B C → Under k (ε + δ) A C := fun ⟨d, w, u, n, h⟩ ⟨e, y, v, m, l⟩ => by
  obtain ⟨z, p, q, r⟩ := exists_gcd (e * w) y
  refine ⟨e * d, z, v.mul u, by grw [r, rank_mul_le_right, n, m], fun a i => ?_⟩
  obtain ⟨b, i, h⟩ := h a i
  refine (mem_sup_ideal.1 ((span_le (p := (span kᵐᵒᵖ C ⊔ ideal k y).comap (lmul k e))).2 (fun b i => mem_sup_ideal.2 (l b i)) i)).imp fun c => .imp_right fun l => ?_
  simpa [mul_sub, mul_assoc] using ((Dvd.intro _ p).trans (mul_dvd_mul_left e h)).add ((Dvd.intro _ q).trans l)

theorem left (h : Under k 0 A B) (l : Under k ε B C) : Under k ε A C := zero_add ε ▸ h.trans l

theorem right (h : Under k ε A B) (l : Under k 0 B C) : Under k ε A C := add_zero ε ▸ h.trans l

theorem map (φ : F →+* R) (e : ∀ a, φ (emb k F a) ∈ range (emb K R)) : Under k ε A B → Under K ε (φ '' A) (φ '' B)
  | ⟨d, w, u, n, h⟩ => ⟨φ d, φ w, u.map φ, by simpa, forall_mem_image.2 fun a m => let ⟨b, i, h⟩ := h a m
    ⟨φ b, Submodule.span_induction (fun _ i => subset_span (mem_image_of_mem _ i)) (by simp) (fun _ _ _ _ x y => map_add φ .. ▸ add_mem x y)
      (fun c _ _ x => let ⟨t, e⟩ := e c.unop; by simpa [e] using Submodule.smul_mem _ (MulOpposite.op t) x) i, by simpa using map_dvd φ h⟩⟩

theorem tens : Under k ε A B → Under k δ C D → Under k (ε + δ) (tens A C) (tens B D) := fun ⟨d, w, u, n, h⟩ ⟨e, y, v, m, l⟩ =>
  trans (B := Variety.tens B C) ⟨ev d, ev w, u.map ev, by simpa, tens_subset.2 fun a i c j => let ⟨b, i, h⟩ := h a i
    ⟨_, tens_subset_span le_rfl subset_span (mul_mem_tens i j), by simpa [sub_mul, mul_assoc] using (map_dvd ev h).mul_right (od c)⟩⟩
    ⟨od e, od y, v.map od, by simpa, tens_subset.2 fun a i c j => let ⟨b, j, z, h⟩ := l c j
      ⟨_, tens_subset_span subset_span le_rfl (mul_mem_tens i j), ev a * od z, by
        rw [← (commute_evenEmbedding_oddEmbedding a e).left_comm, ← (commute_evenEmbedding_oddEmbedding a y).left_comm, ← mul_sub, ← map_mul, ← map_mul, ← map_sub, h]⟩⟩

theorem excess_le : Under k ε A B → excess k Λ A ∅ ≤ ε + excess k Λ B ∅ := fun ⟨d, w, u, n, h⟩ => by
  grw [← n, ← excess_le_norm (K := k) (Λ := Λ) (S := (d * ·) '' A) (forall_mem_image.2 fun a m => mem_sup_ideal.2 (h a m)), ← excess_triangle]
  simpa [image_image, ← mul_assoc] using excess_lmul (K := k) (Λ := Λ) u.unit⁻¹.1 ((d * ·) '' A) ∅

end Under

variable [Serves k F]

theorem under_comm (a : A.Finite) (b : B.Finite) : Under k 0 (tens A B) (tens B A) := by
  have := a.to_subtype; have := b.to_subtype
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_on TestsBoundedBy.even (a.union b).countable) (exists_move_on TestsBoundedBy.odd (a.union b).countable)
  have one (s : A) : (v * u⁻¹) • ev s.1 = od s.1 := by rw [show ev s.1 = _ from e s (.inl s.2), mul_smul, inv_smul_smul]; exact (o s (.inl s.2)).symm
  have two (s : B) : (u * v⁻¹) • od s.1 = ev s.1 := by rw [show od s.1 = _ from o s (.inr s.2), mul_smul, inv_smul_smul]; exact (e s (.inr s.2)).symm
  obtain ⟨g, x, y⟩ := Apart.exists_glue (x := fun s : A => ev s.1) (y := fun t : B => od t.1) (g := v * u⁻¹) (h := u * v⁻¹)
    (pi_apart.2 fun _ => (pi_apart.2 fun _ => (evenEmbedding_apart_oddEmbedding ..).symm).symm)
    (pi_apart.2 fun s => (pi_apart.2 fun t : B => by simpa only [Pi.smul_apply, one, two] using evenEmbedding_apart_oddEmbedding t.1 s.1).symm)
  refine under_copy (finite_tens a b).countable g fun _ m => ?_
  obtain ⟨s, i, t, j, rfl⟩ := mem_tens.1 m
  rw [smul_mul', show g • ev s = _ from (congrFun x ⟨s, i⟩).trans (one _), show g • od t = _ from (congrFun y ⟨t, j⟩).trans (two _), ← (commute_evenEmbedding_oddEmbedding ..).eq]
  exact mul_mem_tens j i

theorem under_assoc (a : A.Finite) (b : B.Finite) (c : C.Finite) : Under k 0 (tens (tens A B) C) (tens A (tens B C)) := by
  obtain ⟨g, e⟩ := exists_assoc
  refine under_copy (finite_tens (finite_tens a b) c).countable g fun _ m => ?_
  obtain ⟨_, n, u, k, rfl⟩ := mem_tens.1 m
  obtain ⟨s, i, t, j, rfl⟩ := mem_tens.1 n
  simpa only [map_mul, smul_mul', e, mul_assoc] using mul_mem_tens i (mul_mem_tens j k)

theorem under_of_frac {N M : Finset F} : Powers.Frac k ε N M → Under k ε (N : Set F) M := fun ⟨g, σ, y, _, n, h⟩ =>
  .right ⟨σ, y, h.unit, n, fun s m => by simpa [(h.sep s m σ (by simp)).commute.eq, Volume.sp] using! h.mem s m⟩ (under_smul_image M.countable_toSet g)

variable (k F) in
theorem exists_under (q : 0 < ε) : ∃ θ > 0, ∀ {N A B : Set F} {Λ}, N.Finite → A.Finite → B.Finite → 0 < Λ → 1 - θ ≤ excess k Λ A ∅ →
    excess k Λ (tens N A) (od '' B) ≤ θ → Under k ε N B := by
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (half_pos q)
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt (half_pos q) (2 * m + 5)
  refine ⟨θ, z, fun n a b p many h => ?_⟩
  obtain ⟨σ, -, u, g, y, o, h⟩ := exists_unit_denominator n a b p (h.trans_lt (lt_two_mul_self z)) m.succ_pos
  exact (under_move n.countable TestsBoundedBy.even).1.left (.right ⟨od σ, y, u.map od, by rw [one_div] at l; push_cast at o; linarith,
    forall_mem_image.2 fun s i => mem_sup_ideal.1 (mem_of_eq_of_mem (commute_evenEmbedding_oddEmbedding s σ).symm (h s i))⟩ (under_smul_image b.countable g))

end FormsAsCovers.Summit.Diagonal.True
