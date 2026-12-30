import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.LatticeChainLength

lemma exists_rel (m : ℕ) (hm : m ≠ 0) (ℓ : ℕ) (hℓ : ℓ.Prime) (N : ℕ)
    (v : Fin (N + 1) → Fin N → Localization.Away (m : ℤ)) :
    ∃ g : Fin (N + 1) → ℤ, ∑ j, g j • v j = 0 ∧ ∃ j, ¬ (ℓ : ℤ) ∣ g j := by
  have hle : Submonoid.powers (m : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hm)
  have : IsDomain (Localization.Away (m : ℤ)) :=
    IsLocalization.isDomain_localization hle
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (m : ℤ))) :=
    IsLocalization.injective _ hle
  have hz : ∀ d : ℤ, d ≠ 0 → (d : Localization.Away (m : ℤ)) ≠ 0 := fun d hd h0 =>
    hd (hinj (by rw [map_zero, ← h0]; exact eq_intCast _ d))
  have hdep : ¬ LinearIndependent (Localization.Away (m : ℤ)) v := fun h => by
    simpa using h.fintype_card_le_finrank
  obtain ⟨f, hf, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨⟨b, hb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples (Submonoid.powers (m : ℤ)) Finset.univ f
  choose F hF using fun j => hint j (Finset.mem_univ j)
  have hF' : ∀ j, (F j : Localization.Away (m : ℤ)) = (b : Localization.Away (m : ℤ)) * f j := by
    intro j
    have h := hF j
    rw [Algebra.smul_def, eq_intCast, eq_intCast] at h
    exact h
  have hF0 : F j0 ≠ 0 := fun h0 => by
    have h := hF' j0
    rw [h0, Int.cast_zero, eq_comm] at h
    exact hj0 ((mul_eq_zero.1 h).resolve_left (hz b (nonZeroDivisors.ne_zero (hle hb))))
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd F (Finset.univ_nonempty (α := Fin (N + 1)))
  have hd : Finset.univ.gcd F ≠ 0 := fun h0 =>
    hF0 (Finset.gcd_eq_zero_iff.1 h0 j0 (Finset.mem_univ _))
  refine ⟨g, ?_, ?_⟩
  · funext p
    have h := congrArg (fun x => (b : Localization.Away (m : ℤ)) * x) (congrFun hf p)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.mul_sum, ← mul_assoc, ← hF'] at h
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Pi.zero_apply]
    refine (mul_eq_zero.1 ?_).resolve_left (hz _ hd)
    rw [Finset.mul_sum, ← h]
    exact Finset.sum_congr rfl fun j hj => by rw [hg j hj, Int.cast_mul, mul_assoc]
  · by_contra hall
    push Not at hall
    have h1 : (ℓ : ℤ) ∣ Finset.univ.gcd g := Finset.dvd_gcd fun j _ => hall j
    rw [hg1] at h1
    exact hℓ.ne_one (Nat.dvd_one.1 (by exact_mod_cast h1))

lemma chain_le {G : Type} [AddCommGroup G] (ℓ : ℕ) (hℓ : ℓ.Prime) (N i : ℕ)
    (hrel : ∀ v : Fin (N + 1) → G,
      ∃ g : Fin (N + 1) → ℤ, ∑ j, g j • v j = 0 ∧ ∃ j, ¬ (ℓ : ℤ) ∣ g j)
    (C : Fin (i + 1) → AddSubgroup G) (hC : StrictMono C)
    (hend : ∀ x ∈ C (Fin.last i), (ℓ : ℤ) • x ∈ C 0) : i ≤ N := by
  by_contra hi
  push Not at hi
  have hlt : ∀ j : Fin (N + 1), C ⟨j.1, by omega⟩ < C ⟨j.1 + 1, by omega⟩ := fun j =>
    hC (by simp)
  choose v hv hv' using fun j => SetLike.exists_of_lt (hlt j)
  have hl : ∀ j q, (ℓ : ℤ) • v j ∈ C q := fun j q =>
    hC.monotone (Fin.zero_le q) (hend _ (hC.monotone (Fin.le_last _) (hv j)))
  obtain ⟨g, hg, j1, hj1⟩ := hrel v
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => ¬ (ℓ : ℤ) ∣ g j) id ⟨j1, by simpa using hj1⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hj hmax
  have hrest : ∑ p ∈ Finset.univ.erase j, g p • v p ∈ C ⟨j.1, by omega⟩ := by
    refine sum_mem fun p hp => ?_
    by_cases hd : (ℓ : ℤ) ∣ g p
    · obtain ⟨e, he⟩ := hd
      rw [he, mul_comm, mul_smul]
      exact zsmul_mem (hl p _) e
    · have hpj : p.1 < j.1 :=
        lt_of_le_of_ne (hmax p hd) (Fin.val_ne_of_ne (Finset.mem_erase.1 hp).1)
      exact zsmul_mem (hC.monotone (Fin.mk_le_mk.2 hpj) (hv p)) _
  have hgj : g j • v j ∈ C ⟨j.1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hg
    rw [eq_neg_of_add_eq_zero_left hg]
    exact neg_mem hrest
  obtain ⟨x, y, hxy⟩ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 hj)
  refine hv' j ?_
  have := add_mem (zsmul_mem (hl j _) x) (zsmul_mem hgj y)
  rwa [← mul_smul, ← mul_smul, ← add_smul, hxy, one_smul] at this

end ArtinAllFieldsLemmas.LatticeChainLength

open ArtinAllFieldsProofs.Dim ArtinAllFieldsLemmas.LatticeChainLength in
theorem ArtinAllFieldsProofs.Dim.latFin_holds : ArtinAllFieldsProofs.Dim.LatFin := by
  unfold ArtinAllFieldsProofs.Dim.LatFin
  intro N n ℓ k hn hℓ _ _ i ⟨c⟩
  obtain ⟨c, hc, hr⟩ := c
  refine chain_le ℓ hℓ N i
    (exists_rel (n * ℓ ^ k) (Nat.mul_ne_zero hn (pow_ne_zero _ hℓ.ne_zero)) ℓ hℓ N)
    (fun q => (c q).1) (fun a b h => hc h) (fun x hx => ?_)
  have h := hr x hx
  rwa [← Int.cast_smul_eq_zsmul (IntLocalizationAway n ℓ k), Int.cast_natCast]
