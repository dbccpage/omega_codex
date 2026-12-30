import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.FittingIdeal
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.IdealsAndMinors
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
namespace ArtinSoluble.R.Divides
open Bundle Matrix Charts Finsupp

section
variable {R P G : Type} [CommRing R] [Group G] {u : R}
  {W : Bundle u P G} {B N N' : Subgroup G} {Q : Finset P} {T : Submonoid R}

theorem linearCombination_comp_eq {Δ E : Type} [Fintype Δ] [AddCommGroup E] [Module R E] (π : G → Δ) (f : Δ → E)
    (x : G →₀ R) : linearCombination R (fun g => f (π g)) x = ∑ a, mapDomain π x a • f a := by
  rw [← Function.comp_def, ← linearCombination_mapDomain, linearCombination_apply, sum_fintype]
  simp

theorem exists_lift_row [Fintype (G ⧸ N)] [N.Normal] (h : W.SplitOn B N' Q T) (hN : N' ≤ N) (hB : N ≤ B) (m : ℕ) :
    ∃ t ∈ T, ∀ x, Annihilates W N Q m x → ∃ x' : Q ⊕ Q → G →₀ R,
      (∀ w ∈ W.lat Q m, IsFn N' (Q.disjSum Q) w → u ^ m ∣ ∑ i, linearCombination R (w (Sum.map (↑) (↑) i)) (x' i)) ∧
      ∀ i g, u ^ m ∣ mapDomain ((↑) : G → G ⧸ N) (x' i) g - t * x i g := by
  classical
  have := h.finiteIndex
  let _ := Fintype.ofFinite (G ⧸ N')
  obtain ⟨t, ht, E, hE⟩ := h.out m
  let e : Q ⊕ Q → Q.disjSum Q := fun i => ⟨i.map (↑) (↑), by cases i <;> simp⟩
  have hi : (Sum.map ((↑) : Q → P) ((↑) : Q → P)).Injective := Subtype.val_injective.sumMap Subtype.val_injective
  have he : e.Bijective := ⟨fun a b h => hi congr($h.1), by
    rintro ⟨a | a, ha⟩
    exacts [⟨.inl ⟨a, by simpa using ha⟩, rfl⟩, ⟨.inr ⟨a, by simpa using ha⟩, rfl⟩]⟩
  have rep : ∀ l : (P ⊕ P → G → R) →ₗ[R] R, ∃ x' : Q ⊕ Q → G →₀ R, ∀ w, IsFn N' (Q.disjSum Q) w →
      ∑ i : Q ⊕ Q, linearCombination R (w (Sum.map (↑) (↑) i)) (x' i) = l w := fun l =>
    ⟨fun i => ∑ g : G ⧸ N', Finsupp.single g.out (l (delta R (e i, g))), fun w hw => by
      conv_rhs => rw [← hw.sum_delta (R := R), map_sum, Fintype.sum_prod_type]
      exact Fintype.sum_bijective e he _ _ fun i => by simp [tens_eq_smul, mul_comm, e]⟩
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : (P ⊕ P → G → R) →ₗ[R] R, ∀ w, l w = ∑ i, ∑ g, x i g * w (i.map (↑) (↑)) g.out :=
    ⟨∑ i, ∑ g, x i g • (LinearMap.proj (φ := fun _ => R) g.out).comp
      (LinearMap.proj (φ := fun _ : P ⊕ P => G → R) (i.map (↑) (↑))), fun w => by simp⟩
  obtain ⟨x', hx'⟩ := rep (t • l - l ∘ₗ E)
  refine ⟨x', fun w hw hf => ?_, fun i g => ?_⟩
  · rw [hx' w hf, show (t • l - l ∘ₗ E) w = -l (E w - t • w) by simp, dvd_neg, hl]
    exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun g _ => (hE.fix m le_rfl w hw hf _ _).mul_left _
  · have h0 := isFn_delta (R := R) (e i, g)
    have h1 := hx' _ (h0.mono hN le_rfl)
    have h2 := hx _ (hE.mem (delta R (e i, g))) ((hE.isFn _).of_act_eq fun n hn => by
      rw [← hE.equiv _ (h0.mono hN le_rfl) n (hB hn), h0.act_eq hn])
    have h3 : l (delta R (e i, g)) = x i g := by
      simp [hl, delta, e, hi.eq_iff, ite_and, -Fintype.sum_sum_type]
    have h4 : ∀ j : Q ⊕ Q, linearCombination R (delta R (e i, g) (Sum.map (↑) (↑) j)) (x' j) =
        ∑ a, mapDomain ((↑) : G → G ⧸ N) (x' j) a • (if i = j ∧ g = a then (1 : R) else 0) := fun j => by
      rw [← linearCombination_comp_eq]
      congr 2
      funext a
      simp [delta, e, hi.eq_iff]
    simp [h4, h3, ite_and, -Fintype.sum_sum_type] at h1
    rwa [h1, sub_sub_cancel_left, dvd_neg, hl]
end

variable {ι κ Δ A O : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing O]

theorem mul_frame (X : Matrix κ (ι ⊕ ι) A) (J : Finset ι) (C : Matrix ι ι A) :
    X * frame J C = X.submatrix id (sel J) + X.submatrix id (complementCoordinate J) * C := by
  rw [← Matrix.mul_one (X.submatrix id (sel J))]
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ J <;> simp [frame, sel, complementCoordinate, hk, add_comm]

theorem exists_lift_chart {π : A →+* O} (hπ : Function.Surjective π) {J : Finset ι} {C : Matrix ι ι A}
    {X : Matrix κ (ι ⊕ ι) O} (h : X * frame J (C.map π) = 0) :
    ∃ Y : Matrix κ (ι ⊕ ι) A, Y * frame J C = 0 ∧ Y.map π = X := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix κ (ι ⊕ ι) A, Y.map π = X :=
    ⟨X.map (Function.surjInv hπ), by ext; simp [Function.surjInv_eq]⟩
  have h1 : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix (sel J) id * frame J C = 1 := by
    ext i j; simp [Matrix.mul_apply, one_apply, -Fintype.sum_sum_type]
  refine ⟨Y - Y * frame J C * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix (sel J) id, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, sub_self]
  · rw [Matrix.map_sub _ (map_sub π), Matrix.map_mul, Matrix.map_mul, frame_map, h, Matrix.zero_mul, sub_zero]

variable [Fintype Δ]

def rowBlock (j : A →+* O) (η : Δ → O) (X : Matrix ι (ι × Δ ⊕ ι × Δ) A) : Matrix ι (ι ⊕ ι) O :=
  .of fun i k => ∑ g, j (X i (k.map (·, g) (·, g))) * η g

theorem complementaryMinor_rowBlock [Group Δ] [DecidableEq Δ] (j : A →+* O) (η : Δ →* O)
    {X : Matrix ι (ι × Δ ⊕ ι × Δ) A} {G C : Matrix (ι × Δ) (ι × Δ) A} {J} (hC : graph ∅ G = graph J C)
    (hX : X * frame J C = 0) (hG : ∀ q q' h g, G (q, h) (q', h * g) = G (q, 1) (q', g)) (I : Finset ι) :
    complementaryMinor (rowBlock j η X) (sel I) =
      complementaryMinor (rowBlock j η X) (sel ∅) * pminor (.of fun q q' => ∑ g, j (G (q, 1) (q', g)) * η g) I := by
  obtain ⟨P, hP⟩ := colSpan_le_iff.1 (show colSpan (frame ∅ G) ≤ colSpan (frame J C) by
    rw [colSpan_frame, colSpan_frame, hC])
  have h1 : X * frame ∅ G = 0 := by rw [hP, ← Matrix.mul_assoc, hX, Matrix.zero_mul]
  obtain ⟨c, hc⟩ := complementaryMinor_eq (X := rowBlock j η X) (J := ∅)
    (C := .of fun q q' => ∑ g, j (G (q, 1) (q', g)) * η g) (by
    ext i k
    refine Eq.trans (b := ∑ g : Δ, j ((X * frame ∅ G) i (k, g)) * η g) ?_ ?_
    · rw [mul_frame, mul_frame]
      simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib, chartCoordinate_empty, complementCoordinate_empty,
        Matrix.mul_apply, map_sum, Finset.sum_mul, submatrix_apply, rowBlock, of_apply]
      refine congrArg₂ (fun a b : O => a + b) rfl ?_
      conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [hG]; ring
    · simp [h1])
  rw [hc, hc, pluckerVector₂_frame_self, mul_one, pluckerVector₂_frame_empty]

end ArtinSoluble.R.Divides
