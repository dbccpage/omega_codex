import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.PicardDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.PolynomialNewtonIdentities
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.ReciprocalMatrix
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Main

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroInPic

open B Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem tr_dual (hW1 : HR.WeilSchmidtFrobenius) (p : ℕ) (hp : p.Prime) [IsAlgClosed k] [CharP k p]
    (hfb : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F g) (d : ℕ) (hd1 : 1 ≤ d) (s : ConstantPreservingAut₃ k F)
    (hc : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ d)))
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) (hd : PlaceDegreeAutInvariant.{0})
    (l c : ℕ) (hl : l.Prime) (hlp : l ≠ p) (hc1 : 1 ≤ c)
    [Module (ZMod (l ^ c)) (Pic0Tors k F (l ^ c))]
    (eb : Pic0Tors k F (l ^ c) ≃ₗ[ZMod (l ^ c)] (Fin (2 * g) → ZMod (l ^ c)))
    (T : Pic0Tors k F (l ^ c) →ₗ[ZMod (l ^ c)] Pic0Tors k F (l ^ c))
    (hT : ∀ x, Pic0Tors.push hd s (l ^ c) (T x) = (p ^ d) • x) :
    LinearMap.trace (ZMod (l ^ c)) _ T =
      LinearMap.trace (ZMod (l ^ c)) _ ((Pic0Tors.push hd s (l ^ c)).toZModLinearMap (l ^ c)) := by
  classical
  obtain ⟨P, hPm, hPdeg, hroots, -, htl⟩ := hW1 p hp k F hfb hF g hg d hd1 s hc horb
  haveI : Fact (1 < l ^ c) := ⟨Nat.one_lt_pow (by omega) hl.one_lt⟩
  set R := ZMod (l ^ c)
  let b : Module.Basis (Fin (2 * g)) R (Pic0Tors k F (l ^ c)) := Module.Basis.ofEquivFun eb
  let φ := (Pic0Tors.push hd s (l ^ c)).toZModLinearMap (l ^ c)
  let N := LinearMap.toMatrix b b φ
  let Mt := LinearMap.toMatrix b b T
  let x : Fin (2 * g) → Pic k F := fun i => iota k F ((b i : Pic0Tors k F (l ^ c)) : PicardZero k F)
  let Mi : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := fun i j => ((N i j).val : ℤ)
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hMi : Mi.map (Int.cast : ℤ → R) = N := by
    ext i j
    change (((N i j).val : ℤ) : R) = N i j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsum : ∀ a : Fin (2 * g) → ℤ,
      iota k F (((∑ i, (a i : R) • b i : Pic0Tors k F (l ^ c))) : PicardZero k F) = ∑ i, a i • x i := by
    intro a
    rw [← AddSubgroup.subtype_apply, map_sum, map_sum]
    congr 1; funext i
    rw [Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul]
    rfl
  have h1 : ∀ i, x i ∈ HR.pic0Set k F ∧ (l ^ c : ℕ) • x i = 0 := fun i =>
    ⟨(iota_range _).2 ⟨_, rfl⟩, by rw [← map_nsmul, (b i).2, map_zero]⟩
  have h2 : ∀ a : Fin (2 * g) → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i := by
    intro a ha i
    rw [← hsum, ← (iota k F).map_zero] at ha
    have h0 : (∑ i, (a i : R) • b i : Pic0Tors k F (l ^ c)) = 0 := Subtype.ext (iota_inj ha)
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ h0 i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have h3 : ∀ y ∈ HR.pic0Set k F, (l ^ c : ℕ) • y = 0 → ∃ a : Fin (2 * g) → ℤ, y = ∑ i, a i • x i := by
    intro y hy hyl
    obtain ⟨z, rfl⟩ := (iota_range y).1 hy
    have hz : z ∈ Pic0Tors k F (l ^ c) := by
      show (l ^ c) • z = 0
      apply iota_inj; rw [map_nsmul, hyl, map_zero]
    refine ⟨fun i => ((b.repr ⟨z, hz⟩ i).val : ℤ), ?_⟩
    rw [← hsum]
    have e : (∑ i, ((((b.repr ⟨z, hz⟩ i).val : ℕ) : ℤ) : R) • b i) = ⟨z, hz⟩ := by
      conv_rhs => rw [← b.sum_repr ⟨z, hz⟩]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [e]
  have h4 : ∀ j, Pic.push s (x j) = ∑ i, Mi i j • x i := by
    intro j
    rw [← iota_push hd, ← hsum]
    congr 1
    change ((φ (b j) : Pic0Tors k F (l ^ c)) : PicardZero k F) = _
    conv_lhs => rw [← b.sum_repr (φ (b j))]
    congr 2; funext i
    change _ = ((((N i j).val : ℤ)) : R) • b i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [N, LinearMap.toMatrix_apply]
  have hN : N.charpoly = P.map (Int.castRingHom R) := by
    rw [← hMi]; exact htl l c hl hlp hc1 x Mi h1 h2 h3 h4
  have hrec := weil_polynomial_reciprocity_holds P (p ^ d) (Nat.one_le_pow _ _ hp.pos) hPm (fun α hα => by
    have := hroots α hα; exact_mod_cast this)
  have hrecR : (P.map (Int.castRingHom R)).comp (C ((p ^ d : ℕ) : R) * X) =
      C ((P.map (Int.castRingHom R)).coeff 0) * (P.map (Int.castRingHom R)).reverse := by
    have := congrArg (Polynomial.map (Int.castRingHom R)) hrec
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, ← reverse_map_of_monic _ hPm] at this
    have e1 : (Int.castRingHom R) ((p ^ d : ℕ) : ℤ) = ((p ^ d : ℕ) : R) := map_natCast _ _
    rw [e1] at this
    rw [Polynomial.coeff_map]
    exact this
  have hunit : IsUnit ((p ^ d : ℕ) : R) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).2 hlp.symm))
  have hφT : φ * T = ((p ^ d : ℕ) : R) • LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply]
    change Pic0Tors.push hd s (l ^ c) (T y) = _
    rw [hT, Nat.cast_smul_eq_nsmul]
  have hNM : N * Mt = ((p ^ d : ℕ) : R) • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) R) := by
    rw [← LinearMap.toMatrix_mul, hφT, map_smul, LinearMap.toMatrix_id]
  have hMt := CharpolyReciprocalMatrix.charpolyOfReciprocalMatrix_holds R (2 * g) Mt N _ (P.map (Int.castRingHom R)) (even_two_mul g)
    hunit hNM hN hrecR
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace R b]
  change Mt.trace = N.trace
  rcases isEmpty_or_nonempty (Fin (2 * g)) with h0 | h0
  · simp [Matrix.trace]
  · rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hMt, hN]

end PicZeroInPic
end G
end PadicSections
