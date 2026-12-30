import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.FrobeniusDensity.PrincipalUnitClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.FrobeniusDensity.FrobeniusConjugateGeneration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.FrobeniusDensity.FrobeniusLift

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Chi)
open NumberField IsDedekindDomain AbsoluteGrothendieck.GenusZeroProLGluing
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def fx (k : Type) [Field k] (n : ℕ) : Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | ∀ ζ : Kb k, ζ ^ n = 1 → σ ζ = ζ}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb z h => by rw [AlgEquiv.mul_apply, hb z h, ha z h]
  inv_mem' := fun {a} ha z h => by
    have h1 : a⁻¹ (a z) = z := a.symm_apply_apply z
    rwa [ha z h] at h1

theorem rootsOfUnity_fixingSubgroup_normal (k : Type) [Field k] (n : ℕ) : (fx k n).Normal := ⟨fun a ha τ z h => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha _ (by rw [← map_pow, h, map_one])]
  exact τ.apply_symm_apply z⟩

theorem dn_form {k : Type} [Field k] [CharZero k] {δ : AbsGaloisGroup₂ k} {q a m : ℕ} (hq : q = l ^ a * m + 1) (hm : ¬ l ∣ m)
    (h1 : Chi δ (l ^ (a + 3)) q) (h2 : δ ∈ fx k (l ^ 2)) :
    ∃ (b : ℕ) (c : ℤ_[l]), a = b + 2 ∧ IsUnit c ∧ (chi l k δ : ℤ_[l]) = 1 + (l : ℤ_[l]) ^ (b + 2) * c := by
  obtain ⟨t, ht⟩ := co_chi l h1
  obtain ⟨s, hs⟩ := co_chi l (σ := δ) (j := 2) (a := 1) fun ζ h => by rw [pow_one]; exact h2 ζ h
  simp only [nsmul_eq_mul, hq] at ht hs
  push_cast at ht hs
  have hm' : IsUnit (m : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h5 => hm ?_)
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (m : ℤ)).1 (by exact_mod_cast h5)
  have hc := dn_unit hm' (-((l : ℤ_[l]) ^ 2 * t))
  have hl : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hnu : ¬ IsUnit (l : ℤ_[l]) := PadicInt.irreducible_p.not_isUnit
  have e : (l : ℤ_[l]) ^ a * (m + l * -((l : ℤ_[l]) ^ 2 * t)) = (l : ℤ_[l]) ^ 2 * -s := by linear_combination ht - hs
  have ha : 2 ≤ a := by
    by_contra hn
    obtain ⟨d, hd⟩ : ∃ d : ℕ, 2 = a + (d + 1) := ⟨1 - a, by omega⟩
    rw [show (l : ℤ_[l]) ^ 2 * -s = (l : ℤ_[l]) ^ a * (l * ((l : ℤ_[l]) ^ d * -s)) by rw [hd]; ring] at e
    rw [mul_left_cancel₀ (pow_ne_zero a hl) e] at hc
    exact hnu (isUnit_of_mul_isUnit_left hc)
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 2 := ⟨a - 2, by omega⟩
  exact ⟨b, _, rfl, hc, by linear_combination -ht⟩

theorem dn_main : DecompositionElementsDense l := by
  intro k _ _ P D hP hD
  have hp : l.Prime := Fact.out
  refine ⟨fx k (l ^ 2), rootsOfUnity_fixingSubgroup_normal k _, fun γ hγ => ?_, ?_⟩
  swap
  · rintro _ ⟨v, -, σ, -, rfl, h1, h2, -⟩
    exact ⟨σ, Subgroup.mem_zpowers σ, h1, h2⟩
  rw [mem_closure_iff_nhds_one]
  intro U hU
  rw [krullTopology_mem_nhds_one_iff_of_normal] at hU
  obtain ⟨E, hE, hN, hEU⟩ := hU
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (l ^ 2)
  let L0 := FiniteGaloisIntermediateField.adjoin k ({ζ} : Set (Kb k))
  let L : IntermediateField k (Kb k) := E ⊔ L0.toIntermediateField
  have hm : ζ ∈ L := (le_sup_right : L0.toIntermediateField ≤ L) (FiniteGaloisIntermediateField.subset_adjoin k _ rfl)
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_sup _ _
  have : IsGalois k L := isGalois_iff.2 ⟨inferInstance, IntermediateField.normal_sup k (Kb k) _ _⟩
  have : NumberField L := NumberField.of_module_finite k L
  have h0 := DegreeOnePrimeRigidity.DirichletDensity₂.th_zero
  obtain ⟨r, v, hr, hrS, hv, h⟩ := dn_fin h0 DegreeOnePrimeRigidity.frobeniusTheoremCyclic_holds (h0.2.1 _ _ (DegreeOnePrimeRigidity.DirichletDensity₂.th_den DegreeOnePrimeRigidity.Z.z_main k P hP).1
    (h0.1 {l} (Set.finite_singleton l))) (AlgEquiv.restrictNormalHom L γ)
  have hvP : v ∈ P := by_contra fun hn => hrS (Or.inl ⟨v, hn, hv⟩)
  have hl : (l : 𝓞 k) ∉ v.asIdeal := fun hl => hrS (Or.inr (by
    have h1 : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(l : 𝓞 k)}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hl)
    rw [hv, Ideal.absNorm_span_natCast] at h1
    exact (Nat.prime_dvd_prime_iff_eq hr Fact.out).1 (hr.dvd_of_dvd_pow h1)))
  obtain ⟨K, _, _, w, Ω, _, _, ι, h1, h2, h3⟩ := hD v hvP
  have hr2 := hr.two_le
  obtain ⟨a, m, hm', ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r - 1 ≠ 0 by omega) l hp.ne_one
  obtain ⟨δ, hδ, c1, Q, q1, q2, hf⟩ := dn_lift l h1 h2 hl L (a + 3)
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv] at c1
  obtain ⟨τ, n, e, i, hi⟩ := h Q _ q1 q2 hf
  obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (Kb k) τ
  have fix : ∀ g : AbsGaloisGroup₂ k, AlgEquiv.restrictNormalHom L g = 1 → ∀ z ∈ L, g z = z := fun g e2 z hz => by
    have e3 := AlgEquiv.restrictNormal_commutes g L ⟨z, hz⟩
    have e4 : g.restrictNormal L = 1 := e2
    rw [e4] at e3
    exact e3.symm
  have hδ2 : δ ∈ fx k (l ^ 2) := by
    have f1 : t * δ * t⁻¹ * (γ ^ i)⁻¹ ∈ fx k (l ^ 2) := fun ξ hξ => by
      obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
      refine fix _ ?_ _ (pow_mem hm j)
      have hi' : AlgEquiv.restrictNormalHom L γ ^ i = _ := hi
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, hi', mul_inv_cancel]
    have f2 := (rootsOfUnity_fixingSubgroup_normal k (l ^ 2)).conj_mem _ (mul_mem f1 (zpow_mem hγ i)) t⁻¹
    convert f2 using 1; group
  obtain ⟨b, c, rfl, hc, hχ⟩ := dn_form l (q := r) (by omega) hm' c1 hδ2
  refine ⟨t * δ ^ n * t⁻¹, ⟨_, ⟨v, hvP, δ, h3 ▸ hδ, rfl, hδ2, dn_inf hc hχ, fun u hu => dn_gen hc hχ
    (hu _ (by rw [hv, ham]; exact dvd_mul_right _ _))⟩, t, δ ^ n, zpow_mem (Subgroup.mem_zpowers δ) n, rfl⟩, hEU ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  rw [div_eq_mul_inv]
  refine fix _ ?_ z ((le_sup_left : E ≤ L) hz)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, ← e, mul_inv_cancel]

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.FrobeniusDensity₂
