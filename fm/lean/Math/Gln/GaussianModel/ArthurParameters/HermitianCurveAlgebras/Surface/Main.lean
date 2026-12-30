import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.LocalPieces
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.MapsToHermitianCurve
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.SurfaceProductBall

namespace ArthurParameters.Spectator.Surface

open Function Ideal.Quotient Lines Cover

variable {k : Type} [Field k] [IsAlgClosed k]

theorem Cover.Dual.exists_divisor {L : Lines k} {Y : Cover L} [Nonempty Y.G] (D : Y.Dual) (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ∃ (I : Ideal Y.O) (σ : k ≃+* k) (X : Divisor k Y.O (Y.O ⧸ I) (Y.Cut σ)) (Q : ℕ), 0 < Q ∧
      (∀ b, HasNet X.FS X.π X.φ X.a Y.G (L.Z × L.Λ) (Jet k ((L.κ + 1) * (b + 1))) b ((L.exists_size (b + 1) b).choose * Q)) ∧
      (∀ q ≥ 3, ∀ j, Fintype.card Y.G * Q * j ≤ Module.finrank k (X.FN (j + q))) ∧ X.FC = Y.cutFilt σ ∧ X.w' = Y.toCut σ Y.w := by
  obtain ⟨c, steady⟩ := D.steady
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (c + 3 * D.c) hp.1.one_lt
  let π := mkₐ k (.span {Y.a ^ p ^ e})
  let F := (Y.filt.map π).veronese (p ^ e)
  have w : π (Y.w ^ p ^ e) ∈ F 1 := ⟨_, Y.filt.pow Y.w_F _, rfl⟩
  replace steady : Steady F (π (Y.w ^ p ^ e)) 3 := ((steady.modulo_pow Y.w_F Y.a_F (fun _ _ => of_a_mul) (p ^ e)).quotient (F' := Y.filt.map π) π.toRingHom
    (eq_zero_iff_dvd _) fun _ _ => .rfl).veronese (m := 2) ⟨_, Y.w_F, rfl⟩ (by omega)
  have eq (j) := steady.saturate_eq (j := j) w (mk_surjective.forall.2 fun f => (Y.exists_F f).imp fun j h => ⟨f, F_mono h (Nat.le_mul_of_pos_right _ (by omega)), rfl⟩)
  have net (b) : HasNet (Y.filt.veronese (p ^ e)) π (Y.frob p e) (Y.a ^ p ^ e) Y.G (L.Z × L.Λ) (Jet k ((L.κ + 1) * (b + 1))) b
      ((L.exists_size (b + 1) b).choose * (p ^ e) ^ 2) :=
    have large : 3 * D.c < p ^ e := by omega
    have a := D.steady_net p e large b
    ⟨_, a.1, a.2.1, fun _ => a.2.2 _, D.dim_net p e large b⟩
  have large (q) (l : q ≥ 3) (j) : Fintype.card Y.G * (p ^ e) ^ 2 * j ≤ Module.finrank k (F.saturate w (j + q)) := by
    obtain ⟨n, hn⟩ : ∃ n, j + q = n + 1 := Nat.exists_eq_add_of_le' (by omega)
    have E : F.saturate w (j + q) = Y.filt.map π (n * p ^ e + p ^ e) := by rw [eq _ (by omega), hn, ← add_one_mul]; rfl
    rw [E]
    exact le_trans (le_of_eq (by ring)) (D.le_finrank (m := j * p ^ e) (by nlinarith) (p ^ e))
  exact ⟨_, _, {
      FS := Y.filt.veronese (p ^ e), FN := F.saturate w, FC := Y.cutFilt _, π, φ := Y.frob p e
      w := Y.w ^ p ^ e, a := Y.a ^ p ^ e, w' := Y.toCut _ Y.w
      w_mem := Y.filt.pow Y.w_F _
      a_mem := Y.filt.pow Y.a_F _
      w'_mem := Filt.mem_saturate _ ⟨_, Y.w_F, rfl⟩
      φ_w := rfl
      ker := eq_zero_iff_dvd _
      regular := IsLeftRegular.pow _ Y.a_regular
      cancel j _ h := of_a_pow_mul (F_mono h (add_one_mul ..).le)
      π_mem _ f h := F.mem_saturate ⟨f, h, rfl⟩
      φ_mem j f := fun ⟨n, x, h, E⟩ => ⟨n, _, Y.filt.pow h (p ^ e), (congrArg (Y.frob p e) E).trans (by rw [map_mul, map_pow, frob_toCut])⟩
      surj j l := (eq j l).le
      finite _ := D.finite _
      steady := by constructor <;> intro j l <;> rw [eq j l, eq _ (by omega)]; exacts [steady.1 j l, steady.2 j l] },
    (p ^ e) ^ 2, pow_pos (by omega) 2, net, large, rfl, rfl⟩

theorem Power.exists_of_claim (P : Power k) (h : Round.Claim k P.p P.q (P.q + 1)) : Exists k := by
  have := P.char
  have : NeZero P.q := ⟨P.ne_zero⟩
  have hq : 3 ≤ P.q := by have := P.large; have := P.prime.1.pos; omega
  have (M : ℕ) : Module.Finite k (Jet k M) := by
    have := (Dim.of_coords (W := ⊤) (mkₐ k (.span {(.X : PowerSeries k) ^ M})).toLinearMap (fun i : Fin M => PowerSeries.coeff i) fun f _ h =>
      (eq_zero_iff_dvd ..).2 (PowerSeries.X_pow_dvd_iff.2 fun i l => h ⟨i, l⟩)).1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 mk_surjective] at this
    exact .equiv Submodule.topEquiv
  obtain ⟨c, h⟩ := h
  obtain ⟨c', l, m, s, H⟩ := Divisor.ball (k := k) (ι := P.lines.Z × P.lines.Λ) hq (fun b => Jet k ((P.lines.κ + 1) * (b + 1)))
    (fun b => (P.lines.exists_size (b + 1) b).choose) c
  refine ⟨5, c', l, m, s, fun n => ?_⟩
  obtain ⟨m, h⟩ := h n
  obtain ⟨I, σ, X, Q, pos, net, large, F, w⟩ := (P.dual m).exists_divisor P.p
  let R (O : Type) [CommRing O] [Algebra k O] (F) (w : O) := ∀ ℜ, Rees ℜ (segre P.q F) (segreCoord k P.q w 0) → Bounded ℜ c ∧ HasBall ℜ c n
  exact H X _ Q n pos net (large _ hq) (by rw [F, w]; exact P.exists_curve σ m R h)

end ArthurParameters.Spectator.Surface
