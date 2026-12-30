import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisorSums
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.TrivialClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mul_add_mul_toNat_neg (z : ℤ) (n : ℕ) : (n : ℤ) * z + (n : ℤ) * ((-z).toNat : ℤ) = ((n * z.toNat : ℕ) : ℤ) := by
  have h1 := Int.toNat_sub_toNat_neg z
  push_cast
  linear_combination (-(n : ℤ)) * h1

theorem norm_constant_eq {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (t : S) : ‖C.c t‖ = ‖t‖ := by
  refine le_antisymm ((C.nr _ ‖t‖ (norm_nonneg _)).2 fun j i => ?_) ?_
  · rw [C.cs]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · have h := (C.nr (C.c t) ‖C.c t‖ (norm_nonneg _)).1 le_rfl 0 0
    rwa [C.cs, if_pos rfl] at h

theorem prod_pow_mul_eq_prod_pow_pow {K ι : Type} [CommMonoid K] [Fintype ι] (p : ι → K) (e : ι → ℕ) (n : ℕ) :
    ∏ s, p s ^ (n * e s) = (∏ s, p s ^ e s) ^ n := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun s _ => by rw [mul_comm, pow_mul]

theorem abelFactorisation_of_effectiveProductOnDiscs (hN : N1) (hL3 : L3) (hF : PositiveComplementSeries) (hA : EffectiveProductOnDiscs) (hLo : DiscDivisorFactorisation) (hSa : DiscSeriesAlgebra) (hNm : ScalingNearUnitConstant) : AbelFactorisation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U
  obtain ⟨c, hc⟩ := hA l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  obtain ⟨hS1, hSm, hSu⟩ := hSa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  have hL := hL3 _ _ _ _ _ U.C
  set Cc := U.C.toCe with hCc
  have hu : ∀ w : U.K, U1 w → IsUnit w := fun w hw => isUnit_of_principalUnit₄ hN Cc hw
  refine ⟨c, fun N jj yy nn h hy hv hd => ?_⟩
  set n := l ^ c with hn
  set p : Fin N → U.K := fun s => U.C.pt (jj s) (yy s) with hp
  have hp1 : ∀ s, U1 (p s) := fun s => principalUnit_pt U.C (jj s) (hy s)
  have pass : ∀ (g : ∀ i, U.L i) (e : Fin N → ℤ),
      (∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → Val W' (g i) 1) →
      (∀ i, IsPrincipalDivisorOf (g i) (DiscPointDivisor₃ U jj yy e i)) →
      ∃ x1 ∈ Cc.A, ∃ x0 v0 : U.K, ∃ f0 : ∀ i, U.L i, ∃ be ∈ Cc.B, v0 ∈ Cc.A ∧ x0 * v0 = 1 ∧
        IsDiscSeriesOf U x1 (fun i => g i ^ n * f0 i ^ n) ∧ IsDiscSeriesOf U x0 f0 ∧
        x1 * v0 ^ n * ∏ s, p s ^ (n * (-e s).toNat) = (∏ s, p s ^ (n * (e s).toNat)) * be := by
    intro g e hg hdg
    obtain ⟨N', jj', yy', m', hy', f0, x0, hx0A, y0, hy0B, hx01, hy01, heq0, hSr0, hdf0⟩ :=
      hF l f r k ρ R Ω κ F B P b a ε E Y M τ S X U (Fin N) jj yy (fun s => (-e s).toNat) hy
    have hyS : ∀ s, ‖Sum.elim yy yy' s‖ < 1 := by rintro (s | s) <;> simp [hy, hy']
    have hdf0' : ∀ i, IsPrincipalDivisorOf (f0 i) (DiscPointDivisor₃ U (Sum.elim jj jj') (Sum.elim yy yy')
        (Sum.elim (fun s => ((-e s).toNat : ℤ)) (fun s => (m' s : ℤ))) i) := by
      intro i; rw [discPointDivisor_sum_elim]; exact hdf0 i
    have hdiv : DiscPointDivisor₃ U (Sum.elim jj jj') (Sum.elim yy yy')
        (fun s => ((Sum.elim (fun s => n * (e s).toNat) (fun s => n * m' s) s : ℕ) : ℤ)) =
        (n : ℤ) • DiscPointDivisor₃ U jj yy e + (n : ℤ) • (DiscPointDivisor₃ U jj yy (fun s => ((-e s).toNat : ℤ)) + DiscPointDivisor₃ U jj' yy' (fun s => (m' s : ℤ))) := by
      rw [smul_add, discPointDivisor_smul, discPointDivisor_smul, discPointDivisor_smul, ← add_assoc, discPointDivisor_add,
        ← discPointDivisor_sum_elim]
      congr 1
      funext s
      rcases s with s | s
      · simp only [Sum.elim_inl]; exact (mul_add_mul_toNat_neg (e s) n).symm
      · simp only [Sum.elim_inr]; push_cast; ring
    have hdp : ∀ i, IsPrincipalDivisorOf (g i ^ n * f0 i ^ n) (DiscPointDivisor₃ U (Sum.elim jj jj') (Sum.elim yy yy')
        (fun s => ((Sum.elim (fun s => n * (e s).toNat) (fun s => n * m' s) s : ℕ) : ℤ)) i) := by
      intro i
      rw [hdiv, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, natCast_zsmul, natCast_zsmul]
      exact divisor_mul₂ (divisor_pow₂ (hdg i) n) (divisor_pow₂ (hdf0 i) n)
    obtain ⟨x1, hx1A, hSr1⟩ := hc (Fin N ⊕ Fin N') (Fin N ⊕ Fin N') (Sum.elim jj jj') (Sum.elim yy yy')
      (Sum.elim (fun s => n * (e s).toNat) (fun s => n * m' s)) (Sum.elim jj jj') (Sum.elim yy yy')
      (Sum.elim (fun s => ((-e s).toNat : ℤ)) (fun s => (m' s : ℤ))) g f0 x0 hyS hyS hg hx0A hSr0 hdf0' hdp
    obtain ⟨be1, hbe1B, hyp519⟩ := hLo l f r k ρ R Ω κ F B P b a ε E Y M τ S X U (Fin N ⊕ Fin N') (Sum.elim jj jj') (Sum.elim yy yy')
      (Sum.elim (fun s => n * (e s).toNat) (fun s => n * m' s)) _ x1 hyS hSr1 hdp
    rw [Fintype.prod_sum_type] at hyp519
    simp only [Sum.elim_inl, Sum.elim_inr] at hyp519
    obtain ⟨v0, -, hxv, hv0A, -⟩ := (hN U.K Cc).1 x0 hx01
    set Q := ∏ s, U.C.pt (jj' s) (yy' s) ^ m' s with hQ
    have hQ1 : U1 Q := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (principalUnit_pt U.C (jj' s) (hy' s)) _
    have hQn : ∏ s, U.C.pt (jj' s) (yy' s) ^ (n * m' s) = Q ^ n := prod_pow_mul_eq_prod_pow_pow _ _ n
    have hPn : ∏ s, p s ^ (n * (-e s).toNat) = (∏ s, p s ^ (-e s).toNat) ^ n := prod_pow_mul_eq_prod_pow_pow _ _ n
    refine ⟨x1, hx1A, x0, v0, f0, be1 * y0 ^ n, Cc.B.mul_mem hbe1B (Cc.B.pow_mem hy0B n), hv0A hx0A, hxv, hSr1, hSr0, ?_⟩
    have key : (x1 * v0 ^ n * ∏ s, p s ^ (n * (-e s).toNat)) * Q ^ n = ((∏ s, p s ^ (n * (e s).toNat)) * (be1 * y0 ^ n)) * Q ^ n := by
      rw [hPn, mul_assoc, ← mul_pow, show (∏ s, p s ^ (-e s).toNat) * Q = x0 * y0 from heq0, hyp519, hQn]
      calc (∏ s, p s ^ (n * (e s).toNat)) * Q ^ n * be1 * v0 ^ n * (x0 * y0) ^ n
          = (∏ s, p s ^ (n * (e s).toNat)) * Q ^ n * be1 * (x0 * v0) ^ n * y0 ^ n := by ring
        _ = _ := by rw [hxv, one_pow]; ring
    exact ((hu _ hQ1).pow n).mul_right_cancel key
  obtain ⟨x1, hx1A, x0, v0, f0, be, hbeB, hv0A, hxv, hSr1, hSr0, heq1⟩ := pass h nn hv hd
  have hDneg : DiscPointDivisor₃ U jj yy (fun s => -nn s) = -DiscPointDivisor₃ U jj yy nn := by
    rw [← neg_one_smul ℤ (DiscPointDivisor₃ U jj yy nn), discPointDivisor_smul]
    congr 1; funext s; ring
  obtain ⟨x1', hx1A', x0', v0', f0', be', hbeB', hv0A', hxv', hSr1', hSr0', heq2⟩ := pass (fun i => (h i)⁻¹) (fun s => -nn s)
    (fun i W' W hgd hcm => val_inv_one (hv i W' W hgd hcm))
    (fun i => by rw [hDneg, Pi.neg_apply]; exact divisor_inv₂ (hd i))
  simp only [neg_neg] at heq2
  have hSp : ∀ (x : U.K) (g : ∀ i, U.L i) (m : ℕ), IsDiscSeriesOf U x g → IsDiscSeriesOf U (x ^ m) (g ^ m) := by
    intro x g m hs
    induction m with
    | zero => simpa only [pow_zero] using hS1
    | succ m ih => rw [pow_succ, pow_succ]; exact hSm _ _ _ _ ih hs
  have hfun : ((fun i => h i ^ n * f0 i ^ n) * (fun i => (h i)⁻¹ ^ n * f0' i ^ n) : ∀ i, U.L i) = f0 ^ n * f0' ^ n := by
    funext i
    have h0 := (hd i).1
    simp only [Pi.mul_apply, Pi.pow_apply, inv_pow]
    field_simp
  have hA1 := hSm _ _ _ _ hSr1 hSr1'
  rw [hfun] at hA1
  have hx11 : x1 * x1' = x0 ^ n * x0' ^ n := hSu _ _ _ hA1 (hSm _ _ _ _ (hSp _ _ n hSr0) (hSp _ _ n hSr0'))
  set Pp := ∏ s, p s ^ (n * (nn s).toNat) with hPp
  set Pm := ∏ s, p s ^ (n * (-nn s).toNat) with hPm
  have hPp1 : U1 Pp := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (hp1 s) _
  have hPm1 : U1 Pm := principalUnit_prod₄ Cc _ _ fun s => principalUnit_pow₃ Cc (hp1 s) _
  set x := x1 * v0 ^ n with hx
  set x' := x1' * v0' ^ n with hx'
  have hxx : x * x' = 1 := by
    calc x * x' = (x1 * x1') * (v0 * v0') ^ n := by rw [hx, hx']; ring
      _ = ((x0 * v0) * (x0' * v0')) ^ n := by rw [hx11]; ring
      _ = 1 := by rw [hxv, hxv', one_mul, one_pow]
  have hbb : be * be' = 1 := by
    have e3 : (be * be') * (Pp * Pm) = 1 * (Pp * Pm) := by
      calc (be * be') * (Pp * Pm) = (Pp * be) * (Pm * be') := by ring
        _ = (x * Pm) * (x' * Pp) := by rw [← heq1, ← heq2]
        _ = (x * x') * (Pp * Pm) := by ring
        _ = 1 * (Pp * Pm) := by rw [hxx]
    exact ((hu _ hPp1).mul (hu _ hPm1)).mul_right_cancel e3
  obtain ⟨w, hwn, hPw, -⟩ := (hN U.K Cc).1 Pm hPm1
  have hw1 : U1 w := lt_of_le_of_lt hwn hPm1
  have hxA : x ∈ Cc.A := Cc.A.mul_mem hx1A (Cc.A.pow_mem hv0A n)
  have hxu : x = (Pp * w) * be := by
    calc x = x * (Pm * w) := by rw [hPw, mul_one]
      _ = (x * Pm) * w := by ring
      _ = (Pp * w) * be := by rw [heq1]; ring
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  obtain ⟨la, t, ht1, hlt⟩ := hNm r _ B U.K S.D U.C x (Pp * w) be be' hB hxA (principalUnit_mul₆ Cc hPp1 hw1) hbeB hbeB' hbb hxu
  have hla : la ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, zero_sub, norm_neg, norm_constant_eq, ht1] at hlt
    exact lt_irrefl _ hlt
  have hcc : U.C.c la * U.C.c la⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hla, map_one]
  refine ⟨U.C.c la * x, Cc.A.mul_mem (hL.2.1 la 0).1 hxA, U.C.c la⁻¹ * be', Cc.B.mul_mem (hL.2.1 la⁻¹ 0).2.1 hbeB', t, ht1, hlt, ?_⟩
  show Pp = U.C.c la * x * (U.C.c la⁻¹ * be') * Pm
  calc Pp = Pp * (be * be') := by rw [hbb, mul_one]
    _ = (x * Pm) * be' := by rw [heq1]; ring
    _ = (U.C.c la * U.C.c la⁻¹) * x * be' * Pm := by rw [hcc]; ring
    _ = _ := by ring
end PadicSections.G.LocalCurveModels
