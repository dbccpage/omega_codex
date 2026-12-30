import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealNorm
import Gln.ForMathlib.NumberTheory.NumberField.Approximation
import Gln.ForMathlib.NumberTheory.NumberField.InfinitePlaces
import Gln.ForMathlib.NumberTheory.NumberField.NormCongruence

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

variable (K L) in
abbrev RamifiedPlace : Type := {v : InfinitePlace K // ¬ v.IsUnramifiedIn L}

variable (K L) in
def nrRamifiedPlaces : ℕ := Nat.card (RamifiedPlace K L)

theorem RamifiedPlace.exists_isComplex (v : RamifiedPlace K L) : ∃ w : InfinitePlace L,
    w.comap (algebraMap K L) = v.1 ∧ w.IsComplex ∧ v.1.IsReal := by
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v.1
  have h := v.2
  rw [← hw, InfinitePlace.isUnramifiedIn_comap, InfinitePlace.not_isUnramified_iff] at h
  exact ⟨w, hw, h.1, hw ▸ h.2⟩

theorem RamifiedPlace.isReal (v : RamifiedPlace K L) : v.1.IsReal := by obtain ⟨w, -, -, h⟩ := RamifiedPlace.exists_isComplex v; exact h

def RamifiedPlace.realEmbedding (v : RamifiedPlace K L) : K →+* ℝ := InfinitePlace.embedding_of_isReal (RamifiedPlace.isReal v)

theorem RamifiedPlace.realEmbedding_norm_pos (v : RamifiedPlace K L) (x : Lˣ) : 0 < RamifiedPlace.realEmbedding v (Algebra.norm K (x : L)) := by
  refine map_norm_pos _ _ x.ne_zero fun ψ hψ => absurd ?_ v.2
  have hw : (InfinitePlace.mk (Complex.ofRealHom.comp ψ)).comap (algebraMap K L) = v.1 := by
    rw [InfinitePlace.comap_mk, RingHom.comp_assoc, hψ, ← v.1.mk_embedding]
    exact congrArg _ (RingHom.ext (InfinitePlace.embedding_of_isReal_apply _))
  rw [← hw, InfinitePlace.isUnramifiedIn_comap]
  exact (InfinitePlace.isReal_mk_iff.2 (RingHom.ext fun _ => Complex.conj_ofReal _)).isUnramified K

def ramifiedSigns (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Kˣ →* (RamifiedPlace K L → ℤˣ) :=
  MonoidHom.mk' (fun z v => if 0 < RamifiedPlace.realEmbedding v (z : K) then 1 else -1) fun x y => funext fun v => by
    have hx : RamifiedPlace.realEmbedding v (x : K) ≠ 0 := (map_ne_zero _).2 x.ne_zero
    have hy : RamifiedPlace.realEmbedding v (y : K) ≠ 0 := (map_ne_zero _).2 y.ne_zero
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
    · simp [mul_pos_of_neg_of_neg h1 h2, h1.not_gt, h2.not_gt]
    · simp [(mul_neg_of_neg_of_pos h1 h2).not_gt, h1.not_gt, h2]
    · simp [(mul_neg_of_pos_of_neg h1 h2).not_gt, h1, h2.not_gt]
    · simp [mul_pos h1 h2, h1, h2]

theorem ramifiedSigns_normUnits (x : Lˣ) : ramifiedSigns K L (normUnits K L x) = 1 := funext fun v => if_pos (RamifiedPlace.realEmbedding_norm_pos v x)

theorem rayElements_le_ker_ramifiedSigns (m : Ideal (𝓞 K)) : rayElements m ≤ (ramifiedSigns K L).ker := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x ⟨-, hx⟩
  exact funext fun v => if_pos (hx _)

theorem exists_congOneMod_ramifiedSigns_eq (c : ℕ) (hc : 0 < c) (t : RamifiedPlace K L → ℤˣ) :
    ∃ z : Kˣ, CongOneMod (Ideal.span {(c : 𝓞 K) ^ 3}) (z : K) ∧ ramifiedSigns K L z = t := by
  have hK : (c : 𝓞 K) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hc.ne')
  have hm : Ideal.span {(c : 𝓞 K) ^ 3} ≠ ⊥ := by simpa using hK
  let T := (Ideal.finite_factors hm).toFinset
  obtain ⟨a, ha0, haT, hs⟩ := exists_valuation_sub_le_and_signs T (fun _ => 1)
    (T.sup fun v => multiplicity v.asIdeal (Ideal.span {(c : 𝓞 K) ^ 3}))
    (fun φ => if ∃ r : RamifiedPlace K L, RamifiedPlace.realEmbedding r = φ ∧ t r = -1 then false else true)
  refine ⟨Units.mk0 a ha0, fun v hv => (haT v ((Ideal.finite_factors hm).mem_toFinset.2 hv)).trans
    (WithZero.exp_le_exp.2 ?_), funext fun r => ?_⟩
  · rw [neg_le_neg_iff, Nat.cast_le, untopD_emultiplicity_eq_multiplicity v hm]
    exact Finset.le_sup (f := fun v : NonzeroPrime K => multiplicity v.asIdeal (Ideal.span {(c : 𝓞 K) ^ 3}))
      ((Ideal.finite_factors hm).mem_toFinset.2 hv)
  · have h := hs (RamifiedPlace.realEmbedding r)
    change (if 0 < RamifiedPlace.realEmbedding r a then (1 : ℤˣ) else -1) = t r
    rcases Int.units_eq_one_or (t r) with ht | ht
    · have : ¬ ∃ r' : RamifiedPlace K L, RamifiedPlace.realEmbedding r' = RamifiedPlace.realEmbedding r ∧ t r' = -1 := by
        rintro ⟨r', e, e'⟩
        rw [show r' = r from Subtype.ext (eq_of_embedding_of_isReal_eq _ _ e), ht] at e'
        exact absurd e' (by decide)
      rw [if_neg this] at h
      simp only [ite_true] at h
      rw [if_pos h, ht]
    · have : ∃ r' : RamifiedPlace K L, RamifiedPlace.realEmbedding r' = RamifiedPlace.realEmbedding r ∧ t r' = -1 := ⟨r, rfl, ht⟩
      rw [if_pos this] at h
      simp only [Bool.false_eq_true, ite_false] at h
      rw [if_neg h.not_gt, ht]

theorem card_ramifiedPlace_fun_units_int : Nat.card (RamifiedPlace K L → ℤˣ) = 2 ^ nrRamifiedPlaces K L := by
  rw [Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

end ClassFieldTheory
