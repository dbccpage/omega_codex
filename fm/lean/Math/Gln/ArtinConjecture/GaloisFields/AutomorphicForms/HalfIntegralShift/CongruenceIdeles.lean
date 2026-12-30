import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.FiniteOnUnits
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterExtension.AbelianQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix NumberField.InfinitePlace.Completion Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆)
variable {K : Type} [Field K] [NumberField K]

def UnitsCongruentOne₂ (ℓ : ℕ) (v : RamanujanSelberg.Pl K) : Subgroup (v.adicCompletion K)ˣ where
  carrier := {u | Valued.v (u : v.adicCompletion K) = 1 ∧ Valued.v ((u : v.adicCompletion K) - 1) ≤ Valued.v (ℓ : v.adicCompletion K)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul, map_mul, ha.1, hb.1, one_mul], ?_⟩
    rw [show ((a * b : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 = (a : v.adicCompletion K) * (b - 1) + (a - 1) by push_cast; ring]
    exact (Valued.v.map_add _ _).trans (max_le (by rw [map_mul, ha.1, one_mul]; exact hb.2) ha.2)
  inv_mem' {a} ha := by
    have h : Valued.v ((a⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, ha.1, inv_one]
    refine ⟨h, ?_⟩
    rw [show ((a⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
      -((a⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) * (a - 1) by rw [mul_sub, neg_mul, Units.inv_mul]; ring,
      map_mul, Valuation.map_neg, h, one_mul]
    exact ha.2

theorem isOpen_unitsCongruentOne₂ (ℓ : ℕ) (hℓ : ℓ ≠ 0) (v : RamanujanSelberg.Pl K) : IsOpen (UnitsCongruentOne₂ ℓ v : Set (v.adicCompletion K)ˣ) := by
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h0 : Valued.v (ℓ : v.adicCompletion K) ≠ 0 := by simp [hℓ]
  have o : IsOpen {x : v.adicCompletion K | Valued.v (x - 1) < min 1 (Valued.v (ℓ : v.adicCompletion K))} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (min 1 (Valued.v.restrict (ℓ : v.adicCompletion K))) (by simp [hℓ]), fun y hy => ?_⟩
    have hy' : Valued.v (y - x) < min 1 (Valued.v (ℓ : v.adicCompletion K)) := by
      simp only [Set.mem_setOf_eq, Units.val_mk0, lt_min_iff] at hy ⊢
      exact ⟨by simpa [Valuation.restrict_lt_one_iff] using hy.1, by simpa [Valuation.restrict_lt_iff] using hy.2⟩
    show Valued.v (y - 1) < _
    rw [show y - 1 = (y - x) + (x - 1) by ring]
    exact (Valued.v.map_add _ _).trans_lt (max_lt hy' hx)
  filter_upwards [(o.preimage Units.continuous_val).mem_nhds (by simp [zero_lt_iff.2 h0])] with u hu
  simp only [Set.mem_preimage, Set.mem_setOf_eq, lt_min_iff] at hu
  exact ⟨Valuation.map_eq_of_sub_lt Valued.v (y := (u : v.adicCompletion K)) (x := 1) (by simpa using hu.1) |>.trans (map_one _), hu.2.le⟩

def fv (v : RamanujanSelberg.Pl K) : (RamanujanSelberg.Ad K)ˣ →* (v.adicCompletion K)ˣ :=
  Units.map ((RestrictedProduct.evalRingHom (fun v : RamanujanSelberg.Pl K => v.adicCompletion K) v).comp (RingHom.snd _ _)).toMonoidHom

def G0 (ℓ : ℕ) : Subgroup (RamanujanSelberg.Ad K)ˣ := ⨅ v : RamanujanSelberg.Pl K, (UnitsCongruentOne₂ ℓ v).comap (fv v)

theorem mem_G0 {ℓ : ℕ} {a : (RamanujanSelberg.Ad K)ˣ} : a ∈ G0 ℓ ↔ ∀ v, fv v a ∈ UnitsCongruentOne₂ ℓ v := by
  simp [G0, Subgroup.mem_iInf]

theorem lℓ_one {ℓ : ℕ} {v : RamanujanSelberg.Pl K} (h : (ℓ : 𝓞 K) ∉ v.asIdeal) : Valued.v (ℓ : v.adicCompletion K) = 1 := by
  have e : (ℓ : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) := by simp
  rw [e]
  show Valued.v (((algebraMap (𝓞 K) K (ℓ : 𝓞 K) : K) : v.adicCompletion K)) = 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.2 h

theorem above_finite {ℓ : ℕ} (hℓ : ℓ ≠ 0) : {v : RamanujanSelberg.Pl K | (ℓ : 𝓞 K) ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)}) (by simp [hℓ])).subset fun v (hv : (ℓ : 𝓞 K) ∈ v.asIdeal) => by
    simpa [Ideal.dvd_span_singleton] using hv

theorem G0_nhds {ℓ : ℕ} (hℓ : ℓ ≠ 0) : (G0 (K := K) ℓ : Set (RamanujanSelberg.Ad K)ˣ) ∈ 𝓝 1 := by
  have o1 : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v : RamanujanSelberg.Pl K, x v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have c1 : Continuous fun a : (RamanujanSelberg.Ad K)ˣ => ((a : RamanujanSelberg.Ad K)).2 := continuous_snd.comp Units.continuous_val
  have c2 : Continuous fun a : (RamanujanSelberg.Ad K)ˣ => (((a⁻¹ : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)).2 := continuous_snd.comp Units.continuous_coe_inv
  have n1 := (o1.preimage c1).mem_nhds (x := 1) (fun v => one_mem _)
  have n2 := (o1.preimage c2).mem_nhds (x := 1) (by rw [Set.mem_preimage, inv_one]; exact fun v => one_mem _)
  have n3 : ∀ᶠ a : (RamanujanSelberg.Ad K)ˣ in 𝓝 1, ∀ v ∈ {v : RamanujanSelberg.Pl K | (ℓ : 𝓞 K) ∈ v.asIdeal}, fv v a ∈ UnitsCongruentOne₂ ℓ v :=
    (eventually_all_finite (above_finite hℓ)).2 fun v _ => by
      have cv : Continuous (fv (K := K) v) := Continuous.units_map _
        ((RestrictedProduct.continuous_eval v).comp continuous_snd)
      exact cv.continuousAt.preimage_mem_nhds ((isOpen_unitsCongruentOne₂ ℓ hℓ v).mem_nhds (by rw [map_one]; exact one_mem _))
  filter_upwards [n1, n2, n3] with a a1 a2 a3
  refine mem_G0.2 fun v => ?_
  by_cases h : (ℓ : 𝓞 K) ∈ v.asIdeal
  · exact a3 v h
  · have m := Units.mul_inv (fv v a)
    have e := congrArg Valued.v m
    rw [map_mul, map_one] at e
    have le1 : Valued.v (fv v a : v.adicCompletion K) ≤ 1 := a1 v
    have le2 : Valued.v (((fv v a)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≤ 1 := by
      rw [← map_inv]; exact a2 v
    have u1 : Valued.v (fv v a : v.adicCompletion K) = 1 :=
      le_antisymm le1 (by rw [← e]; exact mul_le_of_le_one_right' le2)
    refine ⟨u1, ?_⟩
    rw [lℓ_one h]
    exact (Valued.v.map_sub _ _).trans (max_le le1 (by simp))

def Cong (ℓ : ℕ) : Subgroup ℂˣ where
  carrier := {z | (∃ b, IsIntegral ℤ b ∧ (z : ℂ) = 1 + ℓ * b) ∧ ∃ b, IsIntegral ℤ b ∧ ((z⁻¹ : ℂˣ) : ℂ) = 1 + ℓ * b}
  one_mem' := ⟨⟨0, isIntegral_zero, by simp⟩, 0, isIntegral_zero, by simp⟩
  mul_mem' {x y} := by
    rintro ⟨⟨a, ha, ea⟩, a', ha', ea'⟩ ⟨⟨b, hb, eb⟩, b', hb', eb'⟩
    refine ⟨⟨a + b + ℓ * (a * b), (ha.add hb).add ((show IsIntegral ℤ (ℓ : ℂ) by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (ℓ : ℤ))).mul (ha.mul hb)), by rw [Units.val_mul, ea, eb]; ring⟩,
      a' + b' + ℓ * (a' * b'), (ha'.add hb').add ((show IsIntegral ℤ (ℓ : ℂ) by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (ℓ : ℤ))).mul (ha'.mul hb')), ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul, ea', eb']; ring
  inv_mem' {x} h := ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem Cong_star {ℓ : ℕ} {z : ℂˣ} (h : z ∈ Cong ℓ) : Units.map (starRingEnd ℂ).toMonoidHom z ∈ Cong ℓ := by
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := h
  refine ⟨⟨starRingEnd ℂ a, ha.map (starRingEnd ℂ).toIntAlgHom, ?_⟩, starRingEnd ℂ b, hb.map (starRingEnd ℂ).toIntAlgHom, ?_⟩
  · show starRingEnd ℂ (z : ℂ) = _
    rw [ea]; simp
  · rw [← map_inv]
    show starRingEnd ℂ ((z⁻¹ : ℂˣ) : ℂ) = _
    rw [eb]; simp

theorem root_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {z : ℂˣ} (hz : z ∈ Cong ℓ) {M : ℕ} (hM : 0 < M) (h : z ^ M = 1) : z = 1 := by
  by_contra hne
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, h⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (n := orderOf z) (by rwa [ne_eq, orderOf_eq_one_iff])
  have : Fact p.Prime := ⟨hp⟩
  set w := z ^ (orderOf z / p) with hwdef
  have hw : orderOf w = p := orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hdvd
  have hwp : IsPrimitiveRoot (w : ℂ) p := (IsPrimitiveRoot.coe_units_iff).2 (hw ▸ IsPrimitiveRoot.orderOf w)
  have hc : ∀ μ ∈ primitiveRoots p ℂ, ∃ b, IsIntegral ℤ b ∧ 1 - μ = (ℓ : ℂ) * b := fun μ hμ => by
    obtain ⟨i, -, rfl⟩ := hwp.eq_pow_of_pow_eq_one ((mem_primitiveRoots hp.pos).1 hμ).pow_eq_one
    obtain ⟨⟨b, hb, eb⟩, -⟩ := (Cong ℓ).pow_mem ((Cong ℓ).pow_mem hz (orderOf z / p)) i
    rw [← hwdef, Units.val_pow_eq_pow_val] at eb
    exact ⟨-b, hb.neg, by rw [eb]; ring⟩
  choose b hb eb using hc
  have e := congrArg (Polynomial.eval (1 : ℂ)) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hwp)
  rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod, ← Finset.prod_attach] at e
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at e
  rw [Finset.prod_congr rfl (fun μ _ => eb μ.1 μ.2), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach,
    hwp.card_primitiveRoots, Nat.totient_prime hp] at e
  have hd : ((ℓ ^ (p - 1) : ℕ) : ℤ) ∣ (p : ℤ) := by
    set B := ∏ μ ∈ (primitiveRoots p ℂ).attach, b μ.1 μ.2
    have hB : IsIntegral ℤ B := IsIntegral.prod _ fun μ _ => hb μ.1 μ.2
    have hB' : B = algebraMap ℚ ℂ ((p : ℚ) / (ℓ : ℚ) ^ (p - 1)) := by
      simp only [map_div₀, map_natCast, map_pow]
      rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))), mul_comm]
      exact e.symm
    rw [hB', CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective, IsIntegrallyClosed.isIntegral_iff] at hB
    obtain ⟨n, hn⟩ := hB
    have h0 : (ℓ : ℚ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [eq_div_iff h0] at hn
    refine ⟨n, ?_⟩
    have : ((n * (ℓ ^ (p - 1) : ℕ) : ℤ) : ℚ) = ((p : ℤ) : ℚ) := by push_cast; simpa using hn
    rw [mul_comm]; exact (Int.cast_injective this).symm
  have hle := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.1 hd)
  have h1 : ℓ ^ (p - 1) ≥ 3 ^ (p - 1) := Nat.pow_le_pow_left hℓ _
  have h2 : p < 3 ^ (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := q)
    simp only [show q + 2 - 1 = q + 1 from by omega, pow_succ]
    omega
  omega

end ArtinGaloisProofs.HalfIntegralShiftReduction
