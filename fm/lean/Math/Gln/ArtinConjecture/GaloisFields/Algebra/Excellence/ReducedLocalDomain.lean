import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FibreCondition
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CompletedLocalRingDomain

theorem idem_local {A : Type} [CommRing A] [IsLocalRing A] {f : A} (hf : f * f = f) : f = 0 ∨ f = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self f with h | h
  · right
    have : f * (f - 1) = 0 := by rw [mul_sub, hf, mul_one, sub_self]
    exact sub_eq_zero.1 (h.mul_right_eq_zero.1 this)
  · left
    have : (1 - f) * f = 0 := by rw [sub_mul, hf, one_mul, sub_self]
    exact h.mul_right_eq_zero.1 this

theorem isDomain_of {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsReduced A]
    (h : ∀ x : FractionRing A, IsIntegral A x → x ∈ (algebraMap A (FractionRing A)).range) : IsDomain A := by
  classical
  let S := (minimalPrimes.finite_of_isNoetherianRing A).toFinset
  have memS : ∀ q, q ∈ S ↔ q ∈ minimalPrimes A := fun q => Set.Finite.mem_toFinset _
  have hinf : ∀ z : A, (∀ q ∈ S, z ∈ q) → z = 0 := by
    intro z hz
    have : z ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.2 fun q hq => hz q ((memS q).2 hq)
    rwa [Ideal.radical_bot_of_isReduced] at this
  have hprime : ∀ q ∈ S, q.IsPrime := fun q hq => ((memS q).1 hq).1.1
  have hmin : ∀ q ∈ S, ∀ P : Ideal A, P.IsPrime → P ≤ q → P = q := fun q hq P hP hle =>
    (show Minimal (fun r : Ideal A => r.IsPrime ∧ ⊥ ≤ r) q from (memS q).1 hq).eq_of_le ⟨hP, bot_le⟩ hle
  obtain ⟨p, hp0, -⟩ := Ideal.exists_minimalPrimes_le (J := IsLocalRing.maximalIdeal A) (bot_le)
  have hp : p ∈ S := (memS p).2 hp0
  have := hprime p hp
  by_cases hall : ∀ q ∈ S, q = p
  · have hpb : ∀ z, z ∈ p → z = 0 := fun z hz => hinf z fun q hq => by rw [hall q hq]; exact hz
    have : NoZeroDivisors A := ⟨fun {a b} hab => by
      have : a * b ∈ p := by rw [hab]; exact p.zero_mem
      rcases (hprime p hp).mem_or_mem this with h1 | h1
      · exact Or.inl (hpb a h1)
      · exact Or.inr (hpb b h1)⟩
    exact NoZeroDivisors.to_isDomain A
  push Not at hall
  obtain ⟨p', hp', hne⟩ := hall
  let J : Ideal A := (S.erase p).inf id
  have hJ : ∀ q ∈ S, q ≠ p → J ≤ q := fun q hq hqp => Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hq⟩)
  have hpJ : ∀ z ∈ p, ∀ w ∈ J, z * w = 0 := by
    intro z hz w hw
    refine hinf _ fun q hq => ?_
    by_cases hqp : q = p
    · rw [hqp]; exact p.mul_mem_right w hz
    · exact q.mul_mem_left z (hJ q hq hqp hw)
  have havoid : ¬ ((p ⊔ J : Ideal A) : Set A) ⊆ ⋃ i ∈ (↑S : Set (Ideal A)), (id i : Set A) := by
    intro hsub
    obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime ⊥ ⊥ (fun i hi _ _ => hprime i hi)).1 hsub
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨i, hi, hile⟩ := (hprime q hq).inf_le'.1 (le_sup_right.trans hle)
      obtain ⟨hiq, hiS⟩ := Finset.mem_erase.1 hi
      exact hiq (hmin q hq i (hprime i hiS) hile)
    · exact hqp (hmin q hq p (hprime p hp) (le_sup_left.trans hle)).symm
  rw [Set.not_subset] at havoid
  obtain ⟨c, hc, hcu⟩ := havoid
  have hcq : ∀ q ∈ S, c ∉ q := fun q hq hcq => hcu (Set.mem_biUnion (x := q) hq hcq)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  have hab : a * b = 0 := hpJ a ha b hb
  have hcreg : a + b ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    refine hinf z fun q hq => ?_
    have : z * (a + b) ∈ q := by rw [hz]; exact q.zero_mem
    exact ((hprime q hq).mem_or_mem this).resolve_right (hcq q hq)
  let K := FractionRing A
  have hu : IsUnit (algebraMap A K (a + b)) := IsLocalization.map_units K (⟨a + b, hcreg⟩ : nonZeroDivisors A)
  let v := hu.unit
  have hv : (v : K) = algebraMap A K (a + b) := hu.unit_spec
  let e : K := algebraMap A K a * (v⁻¹ : Kˣ)
  have haa : algebraMap A K a * algebraMap A K a = algebraMap A K a * v := by
    rw [hv, ← map_mul, ← map_mul, mul_add, hab, add_zero]
  have he : e * e = e := by
    have := Units.mul_inv v
    simp only [e]
    linear_combination ((v⁻¹ : Kˣ) * (v⁻¹ : Kˣ) : K) * haa + (algebraMap A K a * (v⁻¹ : Kˣ)) * this
  have hint : IsIntegral A e := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · rw [Polynomial.degree_X]; norm_num
    · simp [Polynomial.eval₂_sub, pow_two, he]
  obtain ⟨f, hf⟩ := h e hint
  have hev : e * v = algebraMap A K a := by
    simp only [e, mul_assoc, Units.inv_mul, mul_one]
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hff : f * f = f := hinj (by rw [map_mul, hf, he])
  rcases idem_local hff with h0 | h1
  · have ha0 : a = 0 := hinj (by rw [← hev, ← hf, h0, map_zero, zero_mul])
    subst ha0
    exact (hcq p' hp' (by rw [zero_add]; exact hJ p' hp' hne hb)).elim
  · have hab' : a = a + b := hinj (by rw [← hev, ← hf, h1, map_one, one_mul, hv])
    have hb0 : b = 0 := by linear_combination -hab'
    subst hb0
    exact (hcq p hp (by rw [add_zero]; exact ha)).elim

end ArtinGaloisProofs.CompletedLocalRingDomain
