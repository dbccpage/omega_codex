import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.FinitePoints
import Gln.GaussianModel.FormsAsCovers.Period.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main NumberField

variable {G : Given} {X : Scene G} {k N o : ℕ} [NeZero N] {ε η : ℝ} {A : Exact.TubeFamily N (X.T.moved k) ε} {κ : Exact.TheoryConstantsCost} {S} (K : Classes X A o η κ S)

include K in
theorem exists_goodPrime : ∃ g : Tests.Hecke.Good G.n N, g.v ∉ G.bad ∧ ∀ m ∈ [2, N, A.d], ↑m ∉ g.v.asIdeal := by
  have := RamanujanBound.Cusp.infinite_places (Grand.Fld G.n)
  obtain ⟨v, out⟩ := (S.finite_toSet.union (Ideal.finite_factors (I := .span {(2 : 𝓞 (Grand.Fld G.n))}) (by simp))).infinite_compl.nonempty
  have good := K.good v (out <| .inl ·)
  obtain ⟨g, rfl⟩ := Period.exists_good good.1
  exact ⟨g, (out <| .inl <| K.bad ·), by simpa [good] using fun m => out (.inr (Ideal.dvd_span_singleton.2 m))⟩

def goodPrime : Tests.Hecke.Good G.n N := (exists_goodPrime K).choose

theorem goodPrime_spec : (goodPrime K).v ∉ G.bad ∧ ∀ m ∈ [2, N, A.d], ↑m ∉ (goodPrime K).v.asIdeal := (exists_goodPrime K).choose_spec

structure Lenses where
  g : Grand.Test (Fin (Graph.base G.n)) ℝ
  j : ℕ
  balls (l : ℕ) : Scales.Balls (X.T.moved k · |>.chain.z) K.V (fun p => max ((X.T.moved k p).det.G g) 0) (fun p => Exact.graphOf X.T.bases.K' (X.T.moved k p).det)
    (.range fun g p => (X.T.moved k p).det.G g) (Real.exp (-l / 4)) l (l + j)
  lens (l i) : ∃ L : ((balls l).ball i).Lens (X.T.moved k · |>.det.zFin (goodPrime K).v) (X.T.moved k · |>.det.fieldMirror.zFin (goodPrime K).v), L.IsTrue (X.T.moved k · |>.det)

theorem zp_eq_zero_of_not_mem_asIdeal {n m : ℕ} [NeZero n] [Grand.HasField n] {c : Grand.Chain n} {v} (fixed : c.IsFixed) (pos : 0 < c.zFin v) (out : ↑m ∉ v.asIdeal) : c.zp m = 0 := by
  obtain ⟨z, rfl⟩ := FormsAsCovers.Blur.Hodge.of_zFin_pos pos
  rw [FormsAsCovers.Graph.Horoball.primeOrder_eq_neg_mul_log fixed z (by rintro rfl; simp at out), show FinitePlace.mk c.prime (m : Grand.Fld n) = 1 by
    simpa using! (FinitePlace.norm_eq_one_iff_notMem (Grand.Fld n) c.prime _).2 out]; simp

def lenses : Lenses K := Nonempty.some <| by
  obtain ⟨_, -, ⟨g, rfl⟩, j, all⟩ := Scales.exists_lenses X.T.bases.hi X.T.bases.two X.T.bases.rot' K.outer (K.bell.smooth.of_le (by simp))
    (fun _ ne => (K.bell.near ne).trans (by linarith [K.small.2])) K.bell.nonneg K.bell.le fun p pos m i => zp_eq_zero_of_not_mem_asIdeal (X.T.moved k p).det_fixed pos ((goodPrime_spec K).2 m i)
  choose B lens using all
  exact ⟨g, j, B, lens⟩

structure Site where
  m : ℕ
  v : IsDedekindDomain.HeightOneSpectrum (𝓞 (Grand.Fld (Graph.base G.n)))
  ε : ℚ
  ne : m ≠ 0
  divides (e) : FinitePlace.mk (cond e v (goodPrime K).v) (m : Grand.Fld (Graph.base G.n)) < 1
  pos : 0 < ε

instance : Countable (Site K) := by
  have : Countable (Ideal (𝓞 (Grand.Fld (Graph.base G.n)))) := Set.countable_univ_iff.1 <|
    (Set.countable_iUnion fun n => (Ideal.finite_setOfPred_absNorm_eq n).countable).mono fun I _ => Set.mem_iUnion.2 ⟨I.absNorm, rfl⟩
  refine Function.Injective.countable (f := fun x : Site K => (x.m, x.v.asIdeal, x.ε)) ?_
  rintro ⟨_, ⟨⟩, _⟩ ⟨_, ⟨⟩, _⟩ e; simpa using e

variable {K} in
abbrev Site.core (x : Site K) : Exact.Positions X.T.P k → ℝ := Boxes.primePoint x.m K.V x.ε (X.T.moved k · |>.det) x.v

end FormsAsCovers.Summit.Far.Short
