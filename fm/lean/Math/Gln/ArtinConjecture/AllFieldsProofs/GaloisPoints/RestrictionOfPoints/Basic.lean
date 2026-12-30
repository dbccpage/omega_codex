import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem padic_eq_one (odd : p ≠ 2) : ∀ (m : ℕ) {x : ℤ_[p]}, 0 < m → (p : ℤ_[p]) ∣ x - 1 → x ^ m = 1 → x = 1 := by
  intro m
  induction m using induction_on_primes with
  | zero => intro x h; omega
  | one => intro x _ _ e; simpa using e
  | prime_mul q m hq ih =>
    intro x h0 d e
    refine ih (Nat.pos_of_mul_pos_left h0) d (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (x ^ m) q).trans (by rw [← pow_mul', e, sub_self]))).resolve_left fun z => ?_))
    replace d := d.trans (sub_one_dvd_pow_sub_one x m)
    have nu : ¬ IsUnit (p : ℤ_[p]) := PadicInt.irreducible_p.not_isUnit
    by_cases ne : p = q
    · subst ne
      obtain ⟨b, e⟩ := d
      have := odd_sq_dvd_geom_sum₂_sub 1 b ((Fact.out : p.Prime).odd_of_ne_two odd)
      exact nu (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).1 (by simpa [← e, z, sq] using this)))
    · exact nu (((Nat.coprime_primes (Fact.out : p.Prime) hq).2 ne).cast.isUnit_of_dvd (by
        simpa [z] using Finset.dvd_sum (s := .range q) fun i _ => d.trans (sub_one_dvd_pow_sub_one _ i)))

variable {E : ImagQuad p} {F F' : Fld E} {w : Place p}

theorem deep_of_le (le : F' ≤ F) (h : w.IsDeep F'.G) : w.IsDeep F.G := by
  refine ⟨h.1, fun g hg => ?_⟩
  obtain ⟨m, h0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := F'.G) Subgroup.FiniteIndex.index_ne_zero g
  have e : eps p g ^ m = 1 := by
    rw [← map_pow]; exact mem_epsKer.1 (h.2 ⟨pow_mem hg.1 m, hm⟩)
  refine mem_epsKer.2 (Units.ext (padic_eq_one F.odd m (Nat.pos_of_ne_zero (by omega)) (F.mu g hg.2) ?_))
  simpa using congrArg Units.val e

theorem isFrob_of_resDeg {L K : Subgroup (𝔾 p)} {φ : 𝔾 p} (hL : L ≤ K) (e : w.resDeg L = w.resDeg K)
    (h : w.IsFrob L φ) : w.IsFrob K φ := ⟨hL h.1, by rw [← e]; exact h.2⟩

variable {n : ℕ} {R : Type} [CommRing R] [IsCNL R] {b : Frame F} {S : F.Lev} {P : GPt F n R}

theorem p_mem (h : IsLocPt b S P) : (p : R) ∈ maximalIdeal R := h.p_mem
theorem t_mem (h : IsLocPt b S P) (j : Fin n) : P.t j ∈ maximalIdeal R := by
  simpa [GPt.coord, Frame.o] using h.mem (.t j)
theorem η_mem (h : IsLocPt b S P) (v : F.Prime) (i : Fin (n + 1)) : P.η v i ∈ maximalIdeal R := by
  simpa [GPt.coord, Frame.o] using h.mem (.η v i)
theorem x_res (h : IsLocPt b S P) (g : F.G) : (P.x g).y.map (residue R) = 1 := by
  ext i k
  have a := (residue_eq_zero_iff _).2 (h.mem (.y g i k))
  simp only [GPt.coord, Frame.o, map_sub, sub_eq_zero] at a
  rw [Matrix.map_apply, a]
  by_cases e : i = k <;> simp [e, Matrix.one_apply]
theorem charpoly_res (h : IsLocPt b S P) (g : F.G) :
    (P.mat g).charpoly.map (residue R) = (X - 1) ^ (n + 1) := by
  rw [← Matrix.charpoly_map, GPt.mat, map_toMat, x_res h, toMat_one]
  simp [Matrix.charpoly_one]

end ArtinAllFieldsProofs.YRes2
end
