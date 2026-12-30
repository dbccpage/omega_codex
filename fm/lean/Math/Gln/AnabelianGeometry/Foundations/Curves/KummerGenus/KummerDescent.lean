import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem minpoly_eq_X_pow_sub_C_of_finrank_eq₂ {K M : Type} [Field K] [Field M] [Algebra K M] {l : ℕ} (hl : l.Prime)
    {y : M} {b : K} (hy : y ^ l = algebraMap K M b) (hdeg : Module.finrank K K⟮y⟯ = l) :
    minpoly K y = X ^ l - C b := by
  have hmon : (X ^ l - C b : K[X]).Monic := monic_X_pow_sub_C b hl.ne_zero
  have hint : IsIntegral K y := ⟨X ^ l - C b, hmon, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy, sub_self]⟩
  have hd : (minpoly K y).natDegree = l := by rw [← adjoin.finrank hint, hdeg]
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd K y (by rw [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self])) ?_).symm
  rw [natDegree_X_pow_sub_C, hd]

theorem exists_eq_mul_pow_of_pow_eq_algebraMap {K M : Type} [Field K] [Field M] [Algebra K M] {l : ℕ} (hl : l.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ l) {y : M} {b : K} (hy : y ^ l = algebraMap K M b)
    (hdeg : Module.finrank K K⟮y⟯ = l) {u : M} (hu : u ∈ K⟮y⟯) (hu0 : u ≠ 0) {a : K}
    (ha : u ^ l = algebraMap K M a) : ∃ k < l, ∃ c : K, u = algebraMap K M c * y ^ k := by
  classical
  have hmon : (X ^ l - C b : K[X]).Monic := monic_X_pow_sub_C b hl.ne_zero
  have hint : IsIntegral K y := ⟨X ^ l - C b, hmon, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy, sub_self]⟩
  have hmin := minpoly_eq_X_pow_sub_C_of_finrank_eq₂ hl hy hdeg
  let pb := adjoin.powerBasis hint
  have hdim : pb.dim = l := by
    rw [adjoin.powerBasis_dim, hmin, natDegree_X_pow_sub_C]
  have hgen : (pb.gen : M) = y := by rw [adjoin.powerBasis_gen]; rfl
  have hζy : ζ • y ∈ K⟮y⟯ := K⟮y⟯.smul_mem (mem_adjoin_simple_self K y)
  let x : K⟮y⟯ := ⟨ζ • y, hζy⟩
  have hx : aeval x (minpoly K pb.gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, hmin]
    have hxl : x ^ l = algebraMap K K⟮y⟯ b := by
      apply Subtype.ext
      change (ζ • y) ^ l = algebraMap K M b
      rw [_root_.smul_pow, hζ.pow_eq_one, one_smul, hy]
    rw [map_sub, map_pow, aeval_X, aeval_C, hxl, sub_self]
  let φ := pb.lift x hx
  have hφg : φ pb.gen = x := pb.lift_gen x hx
  let u' : K⟮y⟯ := ⟨u, hu⟩
  have hu'0 : u' ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hpow : (φ u') ^ l = u' ^ l := by
    have : u' ^ l = algebraMap K K⟮y⟯ a := Subtype.ext (by simpa using ha)
    rw [← map_pow, this, AlgHom.commutes]
  have h1 : (φ u' / u') ^ l = 1 := by rw [div_pow, hpow, div_self (pow_ne_zero _ hu'0)]
  have hζE : IsPrimitiveRoot (algebraMap K K⟮y⟯ ζ) l :=
    hζ.map_of_injective (algebraMap K K⟮y⟯).injective
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨k, hk, hkk⟩ := hζE.eq_pow_of_pow_eq_one h1
  have hφu : φ u' = algebraMap K K⟮y⟯ ζ ^ k * u' := by
    rw [hkk, div_mul_cancel₀ _ hu'0]
  let r := pb.basis.repr u'
  have hxg : x = ζ • pb.gen := Subtype.ext (by
    change ζ • y = ζ • (pb.gen : M)
    rw [hgen])
  have hL : pb.basis.repr (φ u') = fun j => r j * ζ ^ (j : ℕ) := by
    have : φ u' = ∑ j, (r j * ζ ^ (j : ℕ)) • pb.basis j := by
      conv_lhs => rw [← pb.basis.sum_repr u']
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, pb.coe_basis, map_pow, hφg, hxg, _root_.smul_pow, smul_smul]
    rw [this, pb.basis.repr_sum_self]
  have hR : pb.basis.repr (φ u') = fun j => ζ ^ k * r j := by
    have : φ u' = ∑ j, (ζ ^ k * r j) • pb.basis j := by
      rw [hφu]
      conv_lhs => rw [← pb.basis.sum_repr u']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_smul, Algebra.smul_def (ζ ^ k), map_pow, Algebra.mul_smul_comm]
    rw [this, pb.basis.repr_sum_self]
  have hkd : k < pb.dim := hdim ▸ hk
  let kk : Fin pb.dim := ⟨k, hkd⟩
  have hzero : ∀ j : Fin pb.dim, j ≠ kk → r j = 0 := by
    intro j hj
    have h := congrFun (hL.symm.trans hR) j
    have hne : ζ ^ (j : ℕ) ≠ ζ ^ k := by
      intro he
      apply hj
      exact Fin.ext (hζ.pow_inj (hdim ▸ j.2) hk he)
    have : r j * (ζ ^ (j : ℕ) - ζ ^ k) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hne
  have hu1 : u' = r kk • pb.basis kk := by
    conv_lhs => rw [← pb.basis.sum_repr u']
    exact Finset.sum_eq_single kk (fun j _ hj => by rw [hzero j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ kk) h)
  refine ⟨k, hk, r kk, ?_⟩
  have := congrArg Subtype.val hu1
  rw [pb.coe_basis] at this
  change u = _ at this
  rw [this, IntermediateField.coe_smul, SubmonoidClass.coe_pow, hgen, Algebra.smul_def]

end G
end PadicSections
