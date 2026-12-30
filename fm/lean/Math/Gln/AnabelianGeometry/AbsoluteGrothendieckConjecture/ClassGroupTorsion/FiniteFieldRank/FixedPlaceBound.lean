import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.EffectiveDivisorCount

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section

theorem perfectness_main (hZ : PRankBoundOfDivisorCount) (p : ℕ) [Fact p.Prime] (l : ℕ) [Fact l.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (Fb l)) F] [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F]
    [IsScalarTower (Fb l) (RatFunc (Fb l)) F] (n : ℕ) (hn : 1 ≤ n) (σ : F ≃+* F)
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    (hper : ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y) (τ : Equiv.Perm (Place (Fb l) F))
    (hτ : ∀ (V : Place (Fb l) F) (y : F), ord (τ V) (σ y) = ord V y) (P0 : Place (Fb l) F) (h0 : τ P0 = P0)
    (hfix : ∀ m : ℕ, 1 ≤ m → {V : Place (Fb l) F | (τ ^ m) V = V}.Finite)
    (g r : ℕ) (f : Fin r → F) (hg : IsRiemannGenus (Fb l) F g) (hf : Ind p f) (hσf : ∀ i : Fin r, σ (f i) = f i)
    (hd : ∀ (i : Fin r) (V : Place (Fb l) F), (p : ℤ) ∣ ord V (f i)) : r ≤ 2 * g := by
  let D : Fin r → Dv (Fb l) F := fun i => (C.dv (Fb l) (f i)).mapRange (fun a => a / (p : ℤ)) (Int.zero_ediv _)
  have hD : ∀ (i : Fin r) (V : Place (Fb l) F), (p : ℤ) * D i V = ord V (f i) := fun i V =>
    Int.mul_ediv_cancel' (hd i V)
  refine hZ p _ τ P0 (principalDivisorSubgroup (Fb l) F) (l ^ n) g r D (Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt) h0
    ?_ ?_ hfix (fun s hs => ?_) (fun i => ⟨fun V => ?_, f i, hf.1 i, ?_⟩) ?_
  · rintro _ ⟨y, -, rfl⟩
    exact C.deg_principal_divisor_eq_zero₃ y
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨σ y, (map_ne_zero σ).2 hy, Finsupp.ext fun V => ?_⟩
    rw [Finsupp.equivMapDomain_apply, C.principalDivisor_apply₂, C.principalDivisor_apply₂, ← hτ, Equiv.apply_symm_apply]
  · rw [← pow_mul]
    refine pt_cnt l (n * s) (Nat.mul_pos hn hs) (σ ^ s) (fun c => by rw [pow_apply_algebraMap_const hσ, pow_mul]) (fun y => ?_)
      (τ ^ s) (ord_pow_apply_pow_apply_eq hτ s) g hg _ fun _ => Iff.rfl
    obtain ⟨m, hm, e⟩ := hper y
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul]; exact ringEquiv_pow_apply_of_fixed₂ e s⟩
  · change ord (τ V) (f i) / (p : ℤ) = ord V (f i) / (p : ℤ)
    rw [← hτ V (f i), hσf]
  · ext V
    rw [Finsupp.smul_apply, nsmul_eq_mul, hD, C.principalDivisor_apply₂]
  · rintro a ⟨y, hy, e⟩
    refine hf.2 a ?_
    have hyp : y ^ p ≠ 0 := pow_ne_zero _ hy
    obtain ⟨c, hc⟩ := C.const_of_regular (k := Fb l) (f := (∏ i : Fin r, f i ^ a i) / y ^ p) fun V => by
      have h1 := DFunLike.congr_fun e V
      rw [C.principalDivisor_apply₂, Finsupp.finsetSum_apply] at h1
      rw [C.ord_div V (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hf.1 j)) hyp, ord_prod_pow_fin f hf.1,
        C.ord_pow, ← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Finsupp.smul_apply, nsmul_eq_mul, ← hD]
      exact le_of_eq (by ring)
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    exact ⟨algebraMap (Fb l) F d * y, by rw [mul_pow, ← map_pow, ← hc, div_mul_cancel₀ _ hyp]⟩

end
end AbsoluteGrothendieck.ClassGroupPTorsion
