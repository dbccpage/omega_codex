import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {A B C E E' : D} {θ a b δ : ℝ}

theorem rank_loι (f : A ⟶ B) (l : θ + π / 2 ≤ a := by angles) : (σ.rankFn θ).r (σ.loι a A ≫ f) = (σ.rankFn θ).r f :=
  (σ.rankFn θ).onto_comp ((σ.rankFn θ).onto (σ.isTri a A) (by simpa using σ.rk_of_above (σ.above_hi a A))) f

theorem rank_hiπ (f : A ⟶ B) (l : a + π / 2 ≤ θ := by angles) : (σ.rankFn θ).r (f ≫ σ.hiπ a B) = (σ.rankFn θ).r f :=
  (σ.rankFn θ).comp_inj f ((σ.rankFn θ).inj (σ.isTri a B) (by simpa using σ.rk_of_below (σ.below_lo a B)))

theorem exists_middle (θ) (f : A ⟶ B) (h : σ.below b A) (k : σ.above a B) (l : θ - π / 2 ≤ a := by angles) (m : a ≤ b := by angles)
    (n : b ≤ θ + π / 2 := by angles) : ∃ (I : D) (p : A ⟶ I) (i : I ⟶ B), p ≫ i = f ∧ σ.Between a b I ∧ σ.rk θ I = (σ.rankFn θ).r f ∧
      (∃ (C : D) (q : I ⟶ C), IsTri p q ∧ σ.below (θ - π / 2) C) ∧ ∃ (K : D) (j : K ⟶ I), IsTri j i ∧ σ.above (θ + π / 2) K := by
  obtain ⟨C, g, t⟩ := IsTri.cone f
  obtain ⟨I, p, i, rfl, -, s, q, t⟩ := exists_image (σ := σ) (θ := θ - π / 2) t h.mono k.mono
  obtain ⟨j, s'⟩ := s.inv
  refine ⟨I, p, i, rfl, ⟨s.isExt.above₁ k (σ.above_hi ..), t.isExt.below₂ h (σ.below_lo ..).mono⟩, ?_, ⟨_, q, t, σ.below_lo ..⟩, _, j, s', (σ.above_hi ..).shift _⟩
  rw [(σ.rankFn θ).onto_comp (rank_of_below t (σ.below_lo ..)), rank_of_above s (σ.above_hi ..), dim_rankFn]

theorem mass_le_rk {w} (h : σ.Between (θ - w) (θ + w) E) (l : 0 ≤ w := by angles) (m : w < π / 2 := by angles) : σ.mass E * cos w ≤ σ.rk θ E :=
  σ.rk_eq_proj (θ := θ) h.mono ▸ σ.mass_mul_cos_le' h l m

theorem mass_le_six (h : σ.Between (θ - 5 * π / 12) (θ + 5 * π / 12) E) : σ.mass E ≤ 6 * σ.rk θ E := by
  have k := mul_le_sin (x := π / 12) (by positivity) (by angles)
  rw [← cos_pi_div_two_sub, show 2 / π * (π / 12) = 1 / 6 by field_simp; norm_num, show π / 2 - π / 12 = 5 * π / 12 by ring] at k
  nlinarith [mass_le_rk h, σ.mass_nonneg E]

theorem slope_quotient (h : σ.below (π / 12) E) (f : E ⟶ B) : (σ.rankFn (π / 3)).r f ≤ 6 * (σ.rankFn (-(π / 3))).r f := by
  obtain ⟨I, p, i, e, m, w, -⟩ := exists_middle (-(π / 3)) (f ≫ σ.hiπ (-(π / 6)) B) h (σ.above_hi ..)
  grw [← rank_hiπ (a := -(π / 6)) f, ← e, (σ.rankFn _).left, (σ.rankFn _).le_tgt p, dim_rankFn, σ.rk_le_mass, mass_le_six (θ := -(π / 3)) m.mono, w, (σ.rankFn _).left]

theorem slope_sub (h : σ.above (-(π / 12)) E) (f : A ⟶ E) : (σ.rankFn (-(π / 3))).r f ≤ 6 * (σ.rankFn (π / 3)).r f := by
  obtain ⟨I, p, i, e, m, w, -⟩ := exists_middle (π / 3) (σ.loι (π / 6) A ≫ f) (σ.below_lo ..) h
  grw [← rank_loι (a := π / 6) f, ← e, (σ.rankFn _).left, (σ.rankFn _).le_tgt p, dim_rankFn, σ.rk_le_mass, mass_le_six (θ := π / 3) m.mono, w, (σ.rankFn _).right]

variable (σ) in
structure Mild (M : ℝ) (U : D → D) : Prop where
  nonneg : 0 ≤ M
  exact {A B C : D} : IsExt A B C → IsExt (U A) (U B) (U C)
  turns : σ.Turns σ U (π / 6)
  mass (A : D) : σ.mass (U A) ≤ M * σ.mass A

variable {M : ℝ} {U : D → D}

theorem Mild.rk_below (h : Mild σ M U) (k : σ.below (0 - π / 2) C) : σ.rk 0 (U C) ≤ M * (2 * σ.rk (-(π / 3)) C) := by
  have m := mass_le_rk (θ := -(π / 3)) (w := π / 3) (k.between_hi (-(2 * π / 3))).mono
  have := h.nonneg
  grw [σ.rk_le₂ (h.exact (σ.isExt (-(2 * π / 3)) C)), σ.rk_of_below (θ := 0) (h.turns.below (σ.below_lo ..)), zero_add, σ.rk_le_mass 0, h.mass]
  gcongr
  rw [cos_pi_div_three] at m
  linarith [σ.rk_hi_le (-(π / 3)) (-(2 * π / 3)) C]

theorem Mild.rk_above (h : Mild σ M U) (k : σ.above (0 + π / 2) C) : σ.rk 0 (U C) ≤ M * (2 * σ.rk (π / 3) C) := by
  have m := mass_le_rk (θ := π / 3) (w := π / 3) (k.between_lo (2 * π / 3)).mono
  have := h.nonneg
  grw [σ.rk_le₂ (h.exact (σ.isExt (2 * π / 3) C)), σ.rk_of_above (θ := 0) (h.turns.above (σ.above_hi ..)), add_zero, σ.rk_le_mass 0, h.mass]
  gcongr
  rw [cos_pi_div_three] at m
  linarith [σ.rk_lo_le (π / 3) (2 * π / 3) C]

theorem exists_core (t : E ⟶ E') (h : (σ.rankFn (π / 3)).r t ≤ (σ.rankFn (π / 3)).r (σ.loι (π / 6) E ≫ t) + δ)
    (k : (σ.rankFn (-(π / 3))).r t ≤ (σ.rankFn (-(π / 3))).r (t ≫ σ.hiπ (-(π / 6)) E') + δ)
    (l : (σ.rankFn 0).r t ≤ (σ.rankFn (π / 3)).r t + (σ.rankFn (-(π / 3))).r t + δ) :
    ∃ (I P Q : D) (p : _ ⟶ I) (i : I ⟶ _) (q : I ⟶ P) (j : Q ⟶ I), p ≫ i = σ.loι (π / 6) E ≫ t ≫ σ.hiπ (-(π / 6)) E' ∧ IsTri p q ∧ IsTri j i ∧
      σ.Between (-(π / 6)) (π / 6) I ∧ (σ.rankFn 0).r t ≤ σ.rk 0 I + 3 * δ ∧ ∀ M U, Mild σ M U → σ.rk 0 (U P) ≤ M * (6 * δ) ∧ σ.rk 0 (U Q) ≤ M * (6 * δ) := by
  obtain ⟨I, p, i, e, m, w, ⟨P, q, s, low⟩, Q, j, s', high⟩ := exists_middle 0 (σ.loι (π / 6) E ≫ t ≫ σ.hiπ (-(π / 6)) E') (σ.below_lo ..) (σ.above_hi ..)
  have sum : σ.rk (π / 3) I + σ.rk (-(π / 3)) I = σ.rk 0 I := by
    rw [σ.rk_eq_proj m.mono, σ.rk_eq_proj m.mono, σ.rk_eq_proj m.mono]
    simp [Stability.proj]; ring
  replace w := w.le.trans (((σ.rankFn 0).right ..).trans ((σ.rankFn 0).left ..))
  rw [← rank_hiπ (a := -(π / 6)) (σ.loι _ E ≫ t), Category.assoc, ← e] at h
  rw [← rank_loι (a := π / 6) (t ≫ _), ← e] at k
  have a (θ) := ((σ.rankFn θ).left p i).trans (((σ.rankFn θ).le_tgt p).trans (dim_rankFn ..).le)
  refine ⟨I, P, Q, p, i, q, j, e, s, s', m, by linarith [a (π / 3), a (-(π / 3))], fun M U u =>
    ⟨(u.rk_below low).trans (mul_le_mul_of_nonneg_left ?_ u.nonneg), (u.rk_above high).trans (mul_le_mul_of_nonneg_left ?_ u.nonneg)⟩⟩
  · have x := (σ.rankFn (-(π / 3))).exact s
    rw [rank_of_below' s (σ.below_lo ..), dim_rankFn, dim_rankFn] at x
    linarith [a (π / 3), (σ.rankFn (-(π / 3))).left p i]
  · have x := (σ.rankFn (π / 3)).exact s'
    rw [rank_of_above s' (σ.above_hi ..), dim_rankFn, dim_rankFn] at x
    linarith [a (-(π / 3)), (σ.rankFn (π / 3)).right p i]

end GaussianCohomology.Angles
