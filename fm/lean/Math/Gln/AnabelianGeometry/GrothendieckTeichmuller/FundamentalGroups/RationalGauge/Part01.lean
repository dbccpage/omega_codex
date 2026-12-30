import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R

private theorem class_eq_of_subsingleton_compl (nf : ContinuousNormalForm) (I : Type) (h : ∀ i : I, Subsingleton {j // j ≠ i})
    (a b : M I) : a = b := by
  rcases subsingleton_or_nontrivial I with hI | hI
  · obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    apply Quotient.sound
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · exact ⟨1, 0, one_ne_zero, fun i => (he.false i).elim⟩
    · refine ⟨1, b.1 i - a.1 i, one_ne_zero, fun j => ?_⟩
      rw [Subsingleton.elim j i]; ring
  · obtain ⟨i, k, hik⟩ := exists_pair_ne I
    obtain ⟨ν, hν⟩ := nf I i k hik
    rw [← (hν a).1, ← (hν b).1]
    congr 1
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · rw [hj, (hν a).2.1, (hν b).2.1]
    · have e : j = k := congrArg Subtype.val ((h i).elim ⟨j, hj⟩ ⟨k, hik.symm⟩)
      rw [e, (hν a).2.2, (hν b).2.2]

private theorem exists_rat_affine_of_pt_eq {I : Type} (u v : I) (huv : u ≠ v) (b b' : I ↪ ℚ)
    (h : pt q0 b = pt q0 b') : ∃ D y : ℚ, D ≠ 0 ∧ ∀ i, b' i = D * b i + y := by
  obtain ⟨c, d, hc, e⟩ := Quotient.exact h
  have e' : ∀ i, ((b' i : ℚ) : ℂ) = c * (b i : ℚ) + d := e
  have h0 : b u - b v ≠ 0 := sub_ne_zero.2 (b.injective.ne huv)
  have h1 : ((b u : ℚ) : ℂ) - (b v : ℚ) ≠ 0 := by exact_mod_cast h0
  have hD : (((b' u - b' v) / (b u - b v) : ℚ) : ℂ) = c := by
    push_cast
    rw [e' u, e' v, div_eq_iff h1]; ring
  refine ⟨(b' u - b' v) / (b u - b v), b' u - (b' u - b' v) / (b u - b v) * b u, ?_, fun i => ?_⟩
  · intro h2
    rw [h2] at hD
    exact hc (by rw [← hD]; simp)
  · apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_mul, hD, e' i, e' u]; ring

private theorem gauge_eq_of_pt_eq_of_pos (hb : Base) (ke : GaugePermutesFibreGroup) (ln : LinearTupleGauge) {m B s} (hS : Sys m B) (hL : IsGaugeAtNonzeroTuples B s)
    (I : Type) [Finite I] [Nontrivial I] (b b' : Option I ↪ ℚ) (p : ∀ i, 0 < b i)
    (p' : ∀ i, 0 < b' i) (h : pt q0 b = pt q0 b') : s _ b = s _ b' := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  obtain ⟨D, y, hD, e⟩ := exists_rat_affine_of_pt_eq none (some i0) (by simp) b b' h
  obtain ⟨N1, n1, H1⟩ := ln B s hL I (Option I) b (fun o => o.elim 1 fun _ => 0)
    (fun o => o.elim 0 fun i => b (some i)) b (fun i => (p i).ne') p
    (by rintro (_ | j) <;> simp)
  obtain ⟨N2, n2, H2⟩ := ln B s hL I (Option I) b (fun o => o.elim D fun _ => 0)
    (fun o => o.elim y fun i => b' (some i)) b' (fun i => (p i).ne') p'
    (by rintro (_ | j) <;> simp [e none])
  have hN : ((N1 * N2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos n1 n2).ne'
  let a' : Option I ↪ ℚ := ⟨fun i => ((N1 * N2 : ℕ) : ℚ) * b i,
    fun _ _ k => b.injective (mul_left_cancel₀ hN k)⟩
  have K1 := H1 (N1 * N2) a' (Nat.mul_pos n1 n2) (dvd_mul_right _ _) fun _ => rfl
  have K2 := H2 (N1 * N2) a' (Nat.mul_pos n1 n2) (dvd_mul_left _ _) fun _ => rfl
  let S : PlaneConfiguration I := cf q0 (Function.Embedding.some.trans b)
  let x : PuncturedLine S := ⟨q0 (b none), fun ⟨i, k⟩ =>
    Option.some_ne_none i (b.injective (q0.injective k))⟩
  have hx : inc S x = pt q0 b := by
    refine congrArg mk (Subtype.ext (funext ?_))
    rintro (_ | i) <;> rfl
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have L1 := K1 (inc S) x (fun z => ⟨lineToConf S z, by
    funext o
    rcases o with _ | i
    · change z.1 = ((1 : ℚ) : ℂ) * z.1 + ((0 : ℚ) : ℂ)
      simp
    · change ((b (some i) : ℚ) : ℂ) = ((0 : ℚ) : ℂ) * z.1 + ((b (some i) : ℚ) : ℂ)
      simp, rfl⟩) rfl
  have L2 := K2 (inc S) x (fun z => ⟨⟨fun o => (D : ℂ) * (lineToConf S z).1 o + y,
      fun _ _ k => (lineToConf S z).2 (mul_left_cancel₀ hDc (add_right_cancel k))⟩, by
    funext o
    rcases o with _ | i
    · rfl
    · change (D : ℂ) * ((b (some i) : ℚ) : ℂ) + y =
        ((0 : ℚ) : ℂ) * z.1 + ((b' (some i) : ℚ) : ℂ)
      rw [e (some i)]; push_cast; ring, Quotient.sound ⟨D, y, hDc, fun _ => rfl⟩⟩) rfl
  have m1 : s _ b ∈ ProfiniteFundamentalGroup (inc S x) := hx ▸ hL.mem _ b fun i => (p i).ne'
  have m2 : s _ b' ∈ ProfiniteFundamentalGroup (inc S x) := by
    rw [hx, h]; exact hL.mem _ b' fun i => (p' i).ne'
  have key := hb.as I S x (s _ b' * (s _ b)⁻¹) (mul_mem m2 (inv_mem m1)) (by
    intro g hg
    obtain ⟨_, ⟨r, hr, rfl⟩, hr2⟩ := (ke m B hS I S x _ m1).surjOn ⟨g, hg, rfl⟩
    obtain ⟨r1, -, a1, b1⟩ := L1 r hr
    obtain ⟨r2, -, a2, b2⟩ := L2 r hr
    have t : tr B (s _ b') (s _ b') (profinitePathMap (inc S) r) = profinitePathMap (inc S) g := by
      rw [← hr2, b1, b2, ← a1, ← a2]
    have u1 : s _ b * B _ (profinitePathMap (inc S) r) * (s _ b)⁻¹ = profinitePathMap (inc S) g := hr2
    have u2 : s _ b' * B _ (profinitePathMap (inc S) r) * (s _ b')⁻¹ = profinitePathMap (inc S) g := t
    conv_lhs => rw [← u1]
    conv_rhs => rw [← u2]
    group)
  exact (mul_inv_eq_one.1 key).symm

theorem rationalGaugeClauseFour_holds : rationalGaugeClauseFour := by
  intro hb pu ke ln m B s hS hL I _ b b' p p' h
  classical
  by_cases hI : ∃ i : I, Nontrivial {j // j ≠ i}
  · obtain ⟨i, hi⟩ := hI
    let e : Option {j // j ≠ i} ≃ I := Equiv.optionSubtypeNe i
    let j : I ↪ Option {j // j ≠ i} := e.symm.toEmbedding
    have hj : ∀ c : I ↪ ℚ, j.trans (e.toEmbedding.trans c) = c := fun c => by
      ext k; simp [j]
    have h' : pt q0 (e.toEmbedding.trans b) = pt q0 (e.toEmbedding.trans b') := by
      rw [← fg_pt, ← fg_pt, h]
    have E := gauge_eq_of_pt_eq_of_pos hb ke ln hS hL _ (e.toEmbedding.trans b) (e.toEmbedding.trans b')
      (fun _ => p _) (fun _ => p' _) h'
    have o1 := hL.gaugeLiesOverOfNeZero _ _ j (e.toEmbedding.trans b) fun _ => (p _).ne'
    have o2 := hL.gaugeLiesOverOfNeZero _ _ j (e.toEmbedding.trans b') fun _ => (p' _).ne'
    rw [hj] at o1 o2
    rw [← h', ← E] at o2
    have f : fg j (pt q0 (e.toEmbedding.trans b)) = pt q0 b := by rw [fg_pt, hj]
    have U := (pu m B hS _ _ j _ _ (pt q0 (e.toEmbedding.trans b))
      (pt q0 (e.toEmbedding.trans b))).1 _
      (mem_Pi.1 (hL.mem _ (e.toEmbedding.trans b) fun _ => (p _).ne'))
    rw [f] at U
    exact U.unique ⟨mem_Pi.1 (hL.mem _ b fun _ => (p _).ne'), o1⟩
      ⟨mem_Pi.1 (h ▸ hL.mem _ b' fun _ => (p' _).ne'), o2⟩
  · have hs := class_eq_of_subsingleton_compl hb.nf I fun i => not_nontrivial_iff_subsingleton.1 fun k => hI ⟨i, k⟩
    have one : ∀ g : G (M I), g = 1 := fun g => by
      rw [← gmap_id_apply g]; exact gmap_eq_one_of_const _ (pt q0 b) (fun _ => hs _ _) g
    rw [one (s I b), one (s I b')]

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
