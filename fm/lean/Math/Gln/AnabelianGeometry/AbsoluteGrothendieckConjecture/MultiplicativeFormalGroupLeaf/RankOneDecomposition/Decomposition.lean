import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.TateAlgebraImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem inv_prime_lt_expConvergenceRadius (hp3 : 3 ≤ p) : (p : ℝ)⁻¹ < expConvergenceRadius p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [← Real.rpow_neg_one]
  unfold expConvergenceRadius
  apply Real.rpow_lt_rpow_of_exponent_lt hp1
  rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]
  linarith

theorem mem_T_of_norm_le_inv_prime (hp3 : 3 ≤ p) (t : padicRationalSpace p (rankOneBase P).h) (ht : ‖t ⟨0, Nat.zero_lt_one⟩‖ ≤ (p : ℝ)⁻¹) :
    t ∈ (rankOneBase P).T := by
  show (rankOneBase P).gnorm t < expConvergenceRadius p
  calc (rankOneBase P).gnorm t = ‖t ⟨0, Nat.zero_lt_one⟩‖ := rankOneBase_gnorm P t
    _ < expConvergenceRadius p := ht.trans_lt (inv_prime_lt_expConvergenceRadius hp3)

theorem expLin_mem_OP_of_norm_le_inv_prime (hp3 : 3 ≤ p) (t : padicRationalSpace p (rankOneBase P).h) (ht : ‖t ⟨0, Nat.zero_lt_one⟩‖ ≤ (p : ℝ)⁻¹) :
    (rankOneBase P).expLin ((rankOneBase P).lin t) ∈ (rankOneBase P).PolydiscTateAlgebra ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.expLin_mem (rankOneBase P) (mem_T_of_norm_le_inv_prime P hp3 t ht)

theorem rankOneBase_mono_mul_mono (a b : padicRationalSpace p (rankOneBase P).h) (f g : (rankOneBase P).PS) :
    (rankOneBase P).mono a f * (rankOneBase P).mono b g = (rankOneBase P).mono (a + b) (f * g) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem rankOneBase_mono_add (a : padicRationalSpace p (rankOneBase P).h) (f g : (rankOneBase P).PS) :
    (rankOneBase P).mono a (f + g) = (rankOneBase P).mono a f + (rankOneBase P).mono a g := by
  unfold W4Base.mono
  rw [← map_add, AddMonoidAlgebra.single_add]

theorem rankOneBase_mono_zero (a : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).mono a (0 : (rankOneBase P).PS) = 0 := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_zero, map_zero]

theorem rankOneBase_mono_add_of_mem_T (a t : padicRationalSpace p (rankOneBase P).h) (ht : t ∈ (rankOneBase P).T)
    (f : (rankOneBase P).PS) :
    (rankOneBase P).mono (a + t) f =
      (rankOneBase P).mono a (f * (rankOneBase P).expLin ((rankOneBase P).lin t)) := by
  have h1 : (rankOneBase P).mono t 1 =
      (rankOneBase P).mono 0 ((rankOneBase P).expLin ((rankOneBase P).lin t)) := by
    unfold W4Base.mono
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨t, ht, rfl⟩
  calc (rankOneBase P).mono (a + t) f = (rankOneBase P).mono a f * (rankOneBase P).mono t 1 := by
        rw [rankOneBase_mono_mul_mono, mul_one]
    _ = _ := by rw [h1, rankOneBase_mono_mul_mono, add_zero]

def scaledLatticePoint (n i : ℕ) : padicRationalSpace p (rankOneBase P).h := fun _ => ((p : ℚ_[p]) ^ n)⁻¹ * (i : ℚ_[p])

theorem exists_eq_scaledLatticePoint_add (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (ha : a ∈ (rankOneBase P).lat n) :
    ∃ i : Fin (p ^ (n + 1)), ∃ t : padicRationalSpace p (rankOneBase P).h,
      ‖t ⟨0, Nat.zero_lt_one⟩‖ ≤ (p : ℝ)⁻¹ ∧ a = scaledLatticePoint P n i + t := by
  have hp : p.Prime := Fact.out
  have hP : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.pos) n
  have h0 : ‖a ⟨0, Nat.zero_lt_one⟩‖ ≤ (p : ℝ) ^ n := (show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n from ha) ⟨0, Nat.zero_lt_one⟩
  have hb : ‖(p : ℚ_[p]) ^ n * a ⟨0, Nat.zero_lt_one⟩‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    calc ((p : ℝ) ^ n)⁻¹ * ‖a ⟨0, Nat.zero_lt_one⟩‖ ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hP.le)
      _ = 1 := inv_mul_cancel₀ hP.ne'
  set b : ℤ_[p] := ⟨_, hb⟩ with hbdef
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set x := PadicInt.toZModPow (n + 1) b with hx
  refine ⟨⟨x.val, ZMod.val_lt x⟩, a - scaledLatticePoint P n x.val, ?_, by abel⟩
  have hker : b - (x.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      ← hx, sub_self]
  have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hker
  have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have heq : (a - scaledLatticePoint P n x.val) ⟨0, Nat.zero_lt_one⟩ =
      ((p : ℚ_[p]) ^ n)⁻¹ * ((b - (x.val : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    show a ⟨0, Nat.zero_lt_one⟩ - ((p : ℚ_[p]) ^ n)⁻¹ * (x.val : ℚ_[p]) = _
    rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    show _ = ((p : ℚ_[p]) ^ n)⁻¹ * ((p : ℚ_[p]) ^ n * a ⟨0, Nat.zero_lt_one⟩ - (x.val : ℚ_[p]))
    field_simp
  rw [heq, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv, PadicInt.padic_norm_e_of_padicInt]
  calc (p : ℝ) ^ n * ‖b - (x.val : ℤ_[p])‖ ≤ (p : ℝ) ^ n * (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left hnorm hP.le
    _ = (p : ℝ)⁻¹ := by
        rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]

theorem exists_mono_eq_mono_scaledLatticePoint (hp3 : 3 ≤ p) (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h)
    (ha : a ∈ (rankOneBase P).lat n) (f : (rankOneBase P).PS) (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    ∃ i : Fin (p ^ (n + 1)), ∃ g ∈ (rankOneBase P).PolydiscTateAlgebra ⊤,
      (rankOneBase P).mono a f = (rankOneBase P).mono (scaledLatticePoint P n i) g := by
  obtain ⟨i, t, ht, rfl⟩ := exists_eq_scaledLatticePoint_add P n a ha
  exact ⟨i, _, mul_mem hf (expLin_mem_OP_of_norm_le_inv_prime P hp3 t ht), rankOneBase_mono_add_of_mem_T P _ t (mem_T_of_norm_le_inv_prime P hp3 t ht) f⟩

theorem exists_eq_sum_mono_scaledLatticePoint (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    ∃ f : Fin (p ^ (n + 1)) → (rankOneBase P).PS, (∀ i, f i ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) ∧
      x = ∑ i : Fin (p ^ (n + 1)), (rankOneBase P).mono (scaledLatticePoint P n i) (f i) := by
  classical
  obtain ⟨y, hy, hs, rfl⟩ := rankOneBase_exists_representative_lat P n x hx
  have hy' : y = ∑ a ∈ y.coeff.support, AddMonoidAlgebra.single a (y.coeff a) :=
    (AddMonoidAlgebra.sum_coeff_single y).symm
  have hk : (Ideal.Quotient.mk _ y : (rankOneBase P).Ainf) =
      ∑ a ∈ y.coeff.support, (rankOneBase P).mono a (y.coeff a) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    rfl
  rw [hk]
  refine Finset.sum_induction _ (fun z => ∃ f : Fin (p ^ (n + 1)) → (rankOneBase P).PS,
      (∀ i, f i ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) ∧ z = ∑ i : Fin (p ^ (n + 1)), (rankOneBase P).mono (scaledLatticePoint P n i) (f i))
    ?_ ?_ ?_
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, fun i => add_mem (hf i) (hg i), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, rankOneBase_mono_add]
  · refine ⟨0, fun i => zero_mem _, ?_⟩
    simp only [Pi.zero_apply, rankOneBase_mono_zero, Finset.sum_const_zero]
  · intro a ha
    obtain ⟨i, g, hg, he⟩ := exists_mono_eq_mono_scaledLatticePoint P hp3 n a (hs a ha) _ (hy a)
    refine ⟨fun j => if j = i then g else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hg
      · exact zero_mem _
    · rw [he, Finset.sum_eq_single i]
      · dsimp only
        rw [if_pos rfl]
      · intro j _ hj
        dsimp only
        rw [if_neg hj, rankOneBase_mono_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec
