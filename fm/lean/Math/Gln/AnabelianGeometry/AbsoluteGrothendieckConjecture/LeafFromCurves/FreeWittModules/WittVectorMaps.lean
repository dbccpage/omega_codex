import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mem_closedUnitBallSubring_iff_norm_le_one {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] (x : F) :
    x ∈ ultrametricClosedUnitBallSubring F ↔ ‖x‖ ≤ 1 := Iff.rfl

section E

variable {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

theorem inc_coeff (y : WittVectorUnitBall p E) (n : ℕ) :
    (inc p E y).coeff n = ((y.coeff n : ultrametricClosedUnitBallSubring E) : E) := by
  simp [inc, WittVector.map_coeff]

theorem wittInclusion_injective : Function.Injective (inc p E) := by
  intro a b hab
  ext n
  have h := congrArg (fun x : WittVector p E => x.coeff n) hab
  simp only [inc_coeff] at h
  exact h

theorem norm_coeff_le_one_iff_mem_range_inc (x : WittVector p E) :
    (∀ n : ℕ, ‖x.coeff n‖ ≤ 1) ↔ ∃ y : WittVectorUnitBall p E, x = inc p E y := by
  constructor
  · intro hx
    refine ⟨WittVector.mk p (fun n : ℕ => ⟨x.coeff n, hx n⟩), ?_⟩
    ext n
    rw [inc_coeff]
    rfl
  · rintro ⟨y, rfl⟩ n
    rw [inc_coeff]
    exact (y.coeff n).2

variable [CharP E p]

instance instPerfectRingClosedUnitBall [IsAlgClosed E] : PerfectRing (ultrametricClosedUnitBallSubring E) p :=
  PerfectRing.ofSurjective (ultrametricClosedUnitBallSubring E) p (fun x => by
    obtain ⟨y, hy⟩ := surjective_frobenius E p (x : E)
    have hy' : y ^ p = (x : E) := by simpa [frobenius_def] using hy
    have hn : ‖y‖ ≤ 1 := by
      have h1 : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy']; exact x.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg y) (Fact.out : p.Prime).ne_zero).1 h1
    refine ⟨⟨y, hn⟩, Subtype.ext ?_⟩
    simp [frobenius_def, hy'])

theorem frobenius_bijective_integral_witt [IsAlgClosed E] :
    Function.Bijective (WittVector.frobenius : WittVectorUnitBall p E →+* WittVectorUnitBall p E) :=
  WittVector.frobenius_bijective p (ultrametricClosedUnitBallSubring E)

theorem wittVector_isUnit_of_isUnit_coeff_zero {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]
    (x : WittVector p R) (hx : IsUnit (x.coeff 0)) : IsUnit x := by
  obtain ⟨c, hc⟩ := hx.exists_right_inv
  have h1 : x * WittVector.teichmuller p c - 1 ∈ Ideal.span {(p : WittVector p R)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    have h2 : WittVector.constantCoeff (x * WittVector.teichmuller p c - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      show x.coeff 0 * (WittVector.teichmuller p c).coeff 0 - 1 = 0
      rw [WittVector.teichmuller_coeff_zero, hc, sub_self]
    exact h2
  have hj := IsAdicComplete.le_jacobson_bot (I := Ideal.span {(p : WittVector p R)}) h1
  rw [Ideal.mem_jacobson_bot] at hj
  have hu := hj 1
  rw [mul_one, sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem isUnit_of_frob1 {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]
    (x : WittVector p R) (hx : IsUnit (WittVector.frobenius x)) : IsUnit x := by
  apply wittVector_isUnit_of_isUnit_coeff_zero
  have h0 := (WittVector.constantCoeff : WittVector p R →+* R).isUnit_map hx
  have h3 : WittVector.constantCoeff (WittVector.frobenius x) = x.coeff 0 ^ p :=
    WittVector.coeff_frobenius_charP (p := p) x 0
  rw [h3] at h0
  exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).1 h0

theorem isUnit_of_frob {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]
    (x : WittVector p R) (n : ℕ) (hx : IsUnit ((WittVector.frobenius : WittVector p R →+* _)^[n] x)) :
    IsUnit x := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    exact isUnit_of_frob1 x (ih _ hx)

end E

end

end AbsoluteGrothendieck.TiltCurvesLeaf
