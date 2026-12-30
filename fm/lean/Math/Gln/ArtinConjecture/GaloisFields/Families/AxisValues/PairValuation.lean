import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerValuation
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGalois.Fam.BlockValuations ArtinGalois.Fam.FrobeniusPowerValuation
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

section vals
variable {F : Type} [Field F] (L : Subfield F) (v : F → ℤ)
  (hv : ∀ a ∈ L, ∀ b ∈ L, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
include hv

theorem v_one : v 1 = 0 := by
  have := hv 1 L.one_mem 1 L.one_mem one_ne_zero one_ne_zero
  rw [mul_one] at this; omega

theorem v_pow {a : F} (ha : a ∈ L) (h0 : a ≠ 0) (n : ℕ) : v (a ^ n) = n * v a := by
  induction n with
  | zero => simp [v_one L v hv]
  | succ n ih =>
    rw [pow_succ, hv _ (L.pow_mem ha n) _ ha (pow_ne_zero n h0) h0, ih]; push_cast; ring

theorem v_inv {a : F} (ha : a ∈ L) (h0 : a ≠ 0) : v a⁻¹ = - v a := by
  have := hv a ha a⁻¹ (L.inv_mem ha) h0 (inv_ne_zero h0)
  rw [mul_inv_cancel₀ h0, v_one L v hv] at this; omega

theorem v_zpow {a : F} (ha : a ∈ L) (h0 : a ≠ 0) (z : ℤ) : v (a ^ z) = z * v a := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, v_pow L v hv ha h0]
  · rw [zpow_neg, zpow_natCast, v_inv L v hv (L.pow_mem ha n) (pow_ne_zero n h0), v_pow L v hv ha h0]; ring

theorem v_fin {a : F} (ha : a ∈ L) (hf : ∃ n : ℕ, 0 < n ∧ a ^ n = 1) : v a = 0 := by
  obtain ⟨n, hn, he⟩ := hf
  have h0 : a ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at he; exact zero_ne_one he
  have := v_pow L v hv ha h0 n
  rw [he, v_one L v hv] at this
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h hn'
  · exact h

theorem step {x y ζ a b : F} {h d : ℕ} {e : ℤ} (_hh : 0 < h) (hx : x ∈ L) (hx0 : x ≠ 0) (ha : a ∈ L) (ha0 : a ≠ 0)
    (hb : b ∈ L) (hb0 : b ≠ 0) (hζ : IsOfFinOrder ζ) (hxy : x = y ^ (-(d : ℤ)))
    (heq : y ^ h = ζ * a ^ e * b ^ (-e)) : (h : ℤ) * v x = -(d * e) * v a + d * e * v b := by
  have hx_h : x ^ (h : ℤ) = ζ ^ (-(d : ℤ)) * (a ^ (e * -(d : ℤ)) * b ^ (-e * -(d : ℤ))) := by
    rw [hxy, ← zpow_mul, mul_comm (-(d : ℤ)) (h : ℤ), zpow_mul, zpow_natCast, heq, mul_zpow, mul_zpow,
      ← zpow_mul, ← zpow_mul, mul_assoc]
  have hA : a ^ (e * -(d : ℤ)) * b ^ (-e * -(d : ℤ)) ∈ L := L.mul_mem (L.zpow_mem ha _) (L.zpow_mem hb _)
  have hA0 : a ^ (e * -(d : ℤ)) * b ^ (-e * -(d : ℤ)) ≠ 0 := mul_ne_zero (zpow_ne_zero _ ha0) (zpow_ne_zero _ hb0)
  have hz : ζ ^ (-(d : ℤ)) = x ^ (h : ℤ) * (a ^ (e * -(d : ℤ)) * b ^ (-e * -(d : ℤ)))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hA0).2 hx_h.symm
  have hzL : ζ ^ (-(d : ℤ)) ∈ L := hz ▸ L.mul_mem (L.zpow_mem hx _) (L.inv_mem hA)
  obtain ⟨n, hn, hζn⟩ := hζ.exists_pow_eq_one
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hζn; exact zero_ne_one hζn
  have hz0 : ζ ^ (-(d : ℤ)) ≠ 0 := zpow_ne_zero _ hζ0
  have hvz : v (ζ ^ (-(d : ℤ))) = 0 := by
    refine v_fin L v hv hzL ⟨n, hn, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζn, one_zpow]
  have e1 := v_zpow L v hv hx hx0 (h : ℤ)
  rw [hx_h, hv _ hzL _ hA hz0 hA0, hv _ (L.zpow_mem ha _) _ (L.zpow_mem hb _) (zpow_ne_zero _ ha0)
    (zpow_ne_zero _ hb0), v_zpow L v hv ha ha0, v_zpow L v hv hb hb0, hvz] at e1
  linear_combination -e1
end vals

theorem eventually_natCast_notMem_asIdeal {K : Fld} [NumberField K] (N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (N : 𝓞 K) ∉ w.asIdeal := by
  have h : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hN
  rw [Filter.eventually_cofinite]
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, not_not] at hw ⊢
  exact Ideal.dvd_span_singleton.2 hw

theorem natCast_notMem_of_dvd {I : Ideal Zb} {a b : ℕ} (hab : a ∣ b) (hb : (b : Zb) ∉ I) : (a : Zb) ∉ I := by
  obtain ⟨m, rfl⟩ := hab
  intro h; apply hb; push_cast; exact I.mul_mem_right _ h

theorem natCast_notMem_smul₂ {P : Ideal Zb} {N : ℕ} (h : (N : Zb) ∉ P) (g : AbsGaloisRat) : (N : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (N : Zb) = N := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) N
  rwa [this]

theorem smul_max {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

theorem join (h1 : FrobPow) (h2 : HeckeFrob) (h3 : PrimesApart) (h4 : OrdAt2) : CharacterValuationAtAlmostAllPlaces := by
  unfold CharacterValuationAtAlmostAllPlaces
  intro _ hIns hWt B D A c hH hO hS hF0 hV η τ0 E hAri hSh hE hVIn
  obtain ⟨σ, hσ⟩ := h2 hIns hWt B D A c hH hO hS hF0 hV η τ0 hAri hSh
  obtain ⟨S, hS0, hS4⟩ := h4 B.p σ E hE (D.kF ⊔ A.M) (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) A.c0
  have hN0 : B.p * ∏ l ∈ S, l ≠ 0 :=
    mul_ne_zero B.fp.out.ne_zero (Finset.prod_ne_zero_iff.2 fun l hl h => hS0 (h ▸ hl))
  filter_upwards [h1 B D A, h3 B D A, eventually_natCast_notMem_asIdeal (K := D.K) _ hN0] with w hw1 hw3 hwN
  intro P f hP hf hω bl i hinj
  obtain ⟨d, hd, hφ⟩ := hw1 P f hP hf hω bl
  obtain ⟨hpr1, hpr2⟩ := hw3 P f hP hf hω bl hinj
  have hPN : ((B.p * ∏ l ∈ S, l : ℕ) : Zb) ∉ P := by
    intro h; apply hwN
    rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h
  have hPp : (B.p : Zb) ∉ P := natCast_notMem_of_dvd (dvd_mul_right _ _) hPN
  have hQm : ∀ j, ((A.t j)⁻¹ • P).IsMaximal := fun j => smul_max hP.1 _
  have hQN : ∀ j, ((B.p * ∏ l ∈ S, l : ℕ) : Zb) ∉ (A.t j)⁻¹ • P := fun j => natCast_notMem_smul₂ hPN _
  have hQp : ∀ j, (B.p : Zb) ∉ (A.t j)⁻¹ • P := fun j => natCast_notMem_of_dvd (dvd_mul_right _ _) (hQN j)
  have hQS : ∀ j, ∀ l ∈ S, (l : Zb) ∉ (A.t j)⁻¹ • P := fun j l hl =>
    natCast_notMem_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hl) _) (hQN j)
  obtain ⟨L, v, hEL, hkL, hv, hval⟩ := hS4 ((A.t (bl.x i))⁻¹ • P) (hQm _) (hQS _)
  have key : ∀ k, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      v (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) =
        -(d * e) * (if ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A))
          then 1 else 0) +
        d * e * (if ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A))
          then 1 else 0) := by
    intro k
    obtain ⟨φ, hφF, hxi⟩ := hφ k
    obtain ⟨h, α, ζ, e, hh, hα0, hspan, hζ, he, heq⟩ := hσ _ (hQm (bl.x k)) (hQp _) φ hφF
    obtain ⟨hva, hvc⟩ := hval α h _ (hQm (bl.x k)) hspan
    have hmem : (A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k) ∈ Gal (D.kF ⊔ A.M) := by
      have := mul_mem (bl.hxy k) (bl.hyx k)
      convert this using 1; group
    have hxE := (hVIn.2 P f (-2) (bl.x k) hP.1 hPp hf hmem).2
    have hα1 : ((α : CompositumField₂ A) : Qb) ≠ 0 := by
      intro h0; apply hα0
      have : (α : CompositumField₂ A) = 0 := by exact_mod_cast h0
      exact_mod_cast this
    have ha0 : σ ((α : CompositumField₂ A) : Qb) ≠ 0 := (map_ne_zero σ).2 hα1
    have hb0 : σ (A.c0 ((α : CompositumField₂ A) : Qb)) ≠ 0 := (map_ne_zero σ).2 ((map_ne_zero A.c0).2 hα1)
    have hxy : (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) =
        (η (A.xi φ) : Ql B.p) ^ (-(d : ℤ)) := by
      rw [hxi, map_zpow, Units.val_zpow_eq_zpow_val]
    have st := step L v hv hh (hEL hxE) (Units.ne_zero _) (hkL α).1 ha0 (hkL α).2 hb0 hζ hxy heq
    refine ⟨e, he, ?_⟩
    have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    apply mul_left_cancel₀ hh'
    rw [st, hva, hvc]
    split_ifs <;> ring
  refine ⟨v, fun a ha b hb => hv a (hEL ha) b (hEL hb), ?_, fun k hk => ?_⟩
  · have hdZ : Odd (d : ℤ) := (Int.odd_coe_nat d).2 hd
    have n1 : ¬ ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i i h.symm
    obtain ⟨e, he, hv'⟩ := key i
    rw [hv']
    simp only [n1, ↓reduceIte]
    rcases he with rfl | rfl
    · simpa using hdZ
    · simpa using hdZ
  · have n1 : ¬ ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i i h.symm
    have n2 : ¬ ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      hpr1 k i hk
    have n3 : ¬ ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i k h.symm
    obtain ⟨e, he, hv'⟩ := key k
    obtain ⟨e', he', hv''⟩ := key i
    rw [hv', hv'']
    simp only [n1, n2, n3, ↓reduceIte]
    have := hd.pos
    rcases he' with rfl | rfl
    · simp; omega
    · simp; omega

end ArtinGaloisProofs.FrobeniusPowerValuation
