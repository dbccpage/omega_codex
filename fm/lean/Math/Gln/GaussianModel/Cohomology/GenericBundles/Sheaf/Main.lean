import Gln.GaussianModel.Cohomology.GenericBundles.Defs
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.ResolutionImages
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.FormsAsWords

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Real Formula GaussianCohomology.Angles.Sheaf

variable {k R : Type} [Field k] [Ring R] [Norm R] [Neumann R] [Algebra k R] {r L : ℕ} [NeZero r] {s : Scale r} (start : s.b₀ = 0)
  (j : R →ₐ[k] R) (κ : Ends r L r →ₙ+* R) {poly : MvPolynomial (Fin (r + 1)) k →ₐ[k] R} (coord : ∀ i, poly (.X i) = κ (arrow r L r i)) (P : Resolution k r L)
  {c : ℝ} (pos : 0 < c) {x y : R}

include start coord

theorem Resolution.exists_complex : ∃ (Y : ∀ n, P.ι n → (lines r).Mod R) (ρ : ∀ n a, Retract (Y n a) _) (g : ∀ n a b, Y (n + 1) a ⟶ Y n b) (w : ∀ n, Matrix (P.ι (n + 1)) (P.ι n) _),
    Splices ((s.lines R).Between (-(π / 12)) (π / 12)) (⨁ Y ·) (biproduct.matrix <| g ·) ∧
    (∀ n a, (small r L R).words.act (.of (.inr (vertex r L r (P.twist a)))) = (ρ n a).r ≫ (ρ n a).i) ∧
    (∀ n a b, (small r L R).words.act (w n a b) = (ρ _ a).r ≫ g n a b ≫ (ρ n b).i) ∧
    ∀ n, P.value (κ <| vertex r L r ·) poly n = (w n).map (FreeRing.lift (Sum.elim j κ)) := by
  obtain ⟨ρ, v, h⟩ := exists_words j coord
  let t {n} (a : P.ι n) : Fin (L + 1) := ⟨P.twist a, Nat.lt_succ_of_le (P.twist_le a)⟩
  choose w f act m e using fun n a b => h (t a) (t b) _ (P.homogeneous n a b)
  have res : Resolves (fun n => ⨁ fun a : P.ι n => line R _ (-1 - (t a).1 : ℤ)) fun n => biproduct.matrix (f n) :=
    ⟨P.finite.imp fun _ z n l => (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ (z n l).elim), fun n => matrix_comp (m (n + 1)) (m n) (P.sq n),
      fun n i => matrix_exact (m (n + 1)) (m n) (P.exact n · · i)⟩
  have := splices start (α := fun n (a : P.ι n) => -1 - (t a).1) (by omega) (W := unit R) (f := by exact f) (by exact res)
  exact ⟨_, fun _ a => ρ (t a), fun n a b => lifted _ _ (f n a b), w, by exact this, fun _ a => v (t a), act, fun n => (Matrix.ext (e n)).symm⟩

include pos

theorem Resolution.rank_add {F : FormsAsCovers.Hall.Angles.RankFn ((lines r).Mod R)} (h : Realises (small r L R).words F c (FreeRing.lift (Sum.elim j κ)) x)
    (narrow : ∀ E, (s.lines R).Between (-(π / 12)) (π / 12) E → F.dim (E⟦(1 : ℤ)⟧) = 0 ∧ F.dim (E⟦(-1 : ℤ)⟧) = 0) (n : ℕ) :
    mrank ((P.value (κ <| vertex r L r ·) poly (n + 1)).map (· * x)) + mrank ((P.value (κ <| vertex r L r ·) poly n).map (· * x)) =
      ∑ a : P.ι (n + 1), ‖κ (vertex r L r (P.twist a)) * x‖ := by
  obtain ⟨Y, ρ, g, w, l, v, act, e⟩ := P.exists_complex start j κ coord
  have := l.rank_add narrow n
  rw [Sheaf.rank_eq _ _ (act _) h, Sheaf.rank_eq _ _ (act _) h, F.dim_biproduct, Finset.sum_congr rfl fun a _ => Sheaf.dim_eq h _ (v _ a), ← mul_add, ← Finset.mul_sum] at this
  simpa [e, Function.comp_def] using mul_left_cancel₀ pos.ne' this

theorem Resolution.moderate (hx : Realises (small r L R).words ((s.lines R).rankFn (π / 3)) c (FreeRing.lift (Sum.elim j κ)) x)
    (hy : Realises (small r L R).words ((s.lines R).rankFn (-(π / 3))) c (FreeRing.lift (Sum.elim j κ)) y) (b : P.ι 0) (one : ∀ a, a = b) :
    Moderate (FreeRing.lift (Sum.elim j κ)).range x y 6 0 (R ∙ κ (vertex r L r (P.twist b))) (⨆ a, R ∙ P.value (κ <| vertex r L r ·) poly 0 a b) := by
  obtain ⟨Y, ρ, g, w, ⟨M, p, i, t, d, l⟩, v, act, e⟩ := P.exists_complex start j κ coord
  have idem (t) : vertex r L r t * vertex r L r t = vertex r L r t := Subtype.ext ((rel_mul (by omega)).trans (rel_congr (by simp) (mul_one _)))
  simpa [e] using Sheaf.moderate _ _ (act 0) pos hx hy one (by simp [← map_mul κ, idem]) (v 0 b) ((t 0).isExt.below₂ (l 1).2 (l 0).2) (l 0).1 (p := p 0) fun θ _ => by
    rw [← show _ = biproduct.matrix (g 0) from d 0]
    exact ⟨by rw [Category.assoc, (t 0).zero, comp_zero], (congrArg (· + _) (FormsAsCovers.Hall.Angles.RankFn.onto_comp _ (FormsAsCovers.Hall.Angles.rank_of_below' (t 1) (l 2).2) _)).trans
      (FormsAsCovers.Hall.Angles.RankFn.exact _ (t 0))⟩

end GaussianCohomology.Angles
