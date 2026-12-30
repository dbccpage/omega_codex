import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
theorem gen_of {d : ℕ} (hd : d.Prime) {H : Type} [Group H] (ξ : H →* Multiplicative (ZMod d)) (g x : H) (hg : ξ g ≠ 1) :
    ∃ m : ℕ, ξ (x * (g ^ m)⁻¹) = 1 := by
  haveI := Fact.mk hd
  have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun e => hg e
  refine ⟨(Multiplicative.toAdd (ξ x) / Multiplicative.toAdd (ξ g)).val, ?_⟩
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id, div_mul_cancel₀ _ ha]
theorem chars_pow {d : ℕ} (hd : d.Prime) {H : Type} [Group H] (ξ : H →* Multiplicative (ZMod d)) (s : H) (hs : ξ s ≠ 1)
    (a b : H →* ℂˣ) (ka : ∀ g, ξ g = 1 → a g = 1) (kb : ∀ g, ξ g = 1 → b g = 1) (hA : ∀ g, a g = 1 → ξ g = 1)
    (pa : ∀ g, a g ^ d = 1) (pb : ∀ g, b g ^ d = 1) : ∃ i : ℕ, b = a ^ i := by
  have n1 : a s ≠ 1 := fun e => hs (hA s e)
  have o : orderOf (a s) = d := by
    haveI := Fact.mk hd
    exact orderOf_eq_prime (pa s) n1
  have pr : IsPrimitiveRoot (a s) d := o ▸ IsPrimitiveRoot.orderOf (a s)
  have pr' : IsPrimitiveRoot ((a s : ℂˣ) : ℂ) d := pr.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  haveI := NeZero.mk hd.ne_zero
  obtain ⟨i, -, hi⟩ := pr'.eq_pow_of_pow_eq_one (ξ := ((b s : ℂˣ) : ℂ)) (by
    rw [← Units.val_pow_eq_pow_val, pb s]; rfl)
  have hi' : a s ^ i = b s := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hi)
  refine ⟨i, MonoidHom.ext fun g => ?_⟩
  obtain ⟨m, hm⟩ := gen_of hd ξ s g hs
  have e1 := ka _ hm
  have e2 := kb _ hm
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at e1 e2
  rw [MonoidHom.pow_apply, e1, e2, ← hi', ← pow_mul, ← pow_mul, mul_comm]
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem le_of_gal {a b : Fld} (h : Gal a ≤ Gal b) : b ≤ a := fun x hx => by
  rw [← InfiniteGalois.fixedField_fixingSubgroup a, IntermediateField.mem_fixedField_iff]
  intro g hg; exact mem_Gal.1 (h hg) x hx
theorem eq_of_le (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (hd : d.Prime) (h : k' ≤ k₁) : k₁ = k' := by
  have e := IntermediateField.relfinrank_mul_relfinrank C.le h
  rw [relfinrank_cyc C hd, relfinrank_cyc C₁ Nat.prime_two] at e
  have h2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 ⟨_, e.symm⟩
  subst h2
  have : k'.relfinrank k₁ = 1 := by omega
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.1 this) h
theorem eq_of_le' (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (hd : d.Prime) (h : k₁ ≤ k') : k₁ = k' := by
  have e := IntermediateField.relfinrank_mul_relfinrank C₁.le h
  rw [relfinrank_cyc C hd, relfinrank_cyc C₁ Nat.prime_two] at e
  have h2 : 2 = d := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).1 ⟨_, e.symm⟩
  subst h2
  have : k₁.relfinrank k' = 1 := by omega
  exact le_antisymm h (IntermediateField.relfinrank_eq_one_iff.1 this)
theorem ker_sub (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : ¬ Gal k₁ ≤ Gal k') (h2 : k' ≤ k₁') {g : G}
    (hg₁ : g ∈ Gal k₁) (hg' : g ∈ Gal k') : g ∈ Gal k₁' := by
  by_contra hn
  obtain ⟨ξ, hξ, -⟩ := C₃.hom
  refine hne fun x hx => ?_
  have n1 : ξ ⟨g, hg₁⟩ ≠ 1 := fun e => hn ((hξ _).1 e)
  obtain ⟨m, hm⟩ := gen_of hd ξ ⟨g, hg₁⟩ ⟨x, hx⟩ n1
  have h3 : x * (g ^ m)⁻¹ ∈ Gal k' := Gal_anti h2 (by simpa using (hξ _).1 hm)
  have := (Gal k').mul_mem h3 ((Gal k').pow_mem hg' m)
  simpa using this
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem hecke_eq {K : Type} [Field K] [NumberField K] {a b : Hecke K} (h : ∀ x, a.χ x = b.χ x) : a = b := by
  cases a; cases b; simp only [Hecke.mk.injEq]; exact MonoidHom.ext h
theorem comp_hecke (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') :
    ∃ i i' : ℕ, η₃ = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le η).pow i ∧ LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le η = η₃.pow i' := by
  have hg : ¬ Gal k₁ ≤ Gal k' := fun h => hne (eq_of_le C C₁ hd (le_of_gal h))
  obtain ⟨χ, hχ, aχ⟩ := C.eta
  obtain ⟨χ₃, hχ₃, a₃⟩ := C₃.eta
  obtain ⟨ξ, hξ, hs⟩ := C₃.hom
  have cχ : Continuous χ := AutomorphicRepresentationsGL.SymmetricSquarePoles.cont_of (N := k') fun g hg => (hχ g).2 hg
  have a' := isArt_res C₁.le cχ aχ
  set χ' : Gal k₁ →* ℂˣ := χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti C₁.le)) with hχ'
  have l1 : ∀ g : Gal k₁, χ' g = 1 ↔ (g : G) ∈ Gal k₁' := fun g => by
    refine ((hχ _).trans ?_)
    exact ⟨fun h => ker_sub C₃ hd hg C₂.le g.2 h, fun h => Gal_anti C₂.le h⟩
  have sn : ξ ⟨s₃, C₃.mem⟩ ≠ 1 := by
    rw [hs]; intro e
    have e1 : (1 : ZMod d) = 0 := e
    have := Fact.mk hd
    exact one_ne_zero e1
  have p0 : ∀ g : Gal k, χ g ^ d = 1 := fun g => by
    rw [← map_pow]; exact (hχ _).2 (AutomorphicRepresentationsGL.SymmetricSquarePoles.CycExt.pw C g.1 g.2)
  have p' : ∀ g : Gal k₁, χ' g ^ d = 1 := fun g => p0 _
  have p₃ : ∀ g : Gal k₁, χ₃ g ^ d = 1 := fun g => by
    rw [← map_pow]; exact (hχ₃ _).2 (AutomorphicRepresentationsGL.SymmetricSquarePoles.CycExt.pw C₃ g.1 g.2)
  obtain ⟨i, hi⟩ := chars_pow hd ξ _ sn χ' χ₃ (fun g e => (l1 g).2 ((hξ g).1 e)) (fun g e => (hχ₃ g).2 ((hξ g).1 e))
    (fun g e => (hξ g).2 ((l1 g).1 e)) p' p₃
  obtain ⟨i', hi'⟩ := chars_pow hd ξ _ sn χ₃ χ' (fun g e => (hχ₃ g).2 ((hξ g).1 e)) (fun g e => (l1 g).2 ((hξ g).1 e))
    (fun g e => (hξ g).2 ((hχ₃ g).1 e)) p₃ p'
  refine ⟨i, i', hecke_eq fun x => ?_, hecke_eq fun x => ?_⟩
  · have := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isArtinCharacter_zpow (N := k₁') inferInstance (fun g hg => (l1 g).2 hg) a' (i : ℤ) x
    have e : χ' ^ (i : ℤ) = χ₃ := by rw [hi]; exact zpow_natCast χ' i
    rw [a₃ x, this, e]
  · have := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isArtinCharacter_zpow (N := k₁') inferInstance (fun g hg => (hχ₃ g).2 hg) a₃ (i' : ℤ) x
    have e : χ₃ ^ (i' : ℤ) = χ' := by rw [hi']; exact zpow_natCast χ₃ i'
    rw [a' x, this, e]
theorem comp_eta (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') :
    ∃ i i' : ℕ, ∀ (v : AutomorphicTensorProduct.Pl k) (v₁ : AutomorphicTensorProduct.Pl k₁), und C₁.le v₁ = v →
      lch η₃ v₁ = cN C₁.le v₁ (lch η v) ^ i ∧ cN C₁.le v₁ (lch η v) = lch η₃ v₁ ^ i' := by
  obtain ⟨i, i', h1, h2⟩ := comp_hecke C C₁ C₂ C₃ hd hne
  refine ⟨i, i', fun v v₁ hv => ⟨?_, ?_⟩⟩
  · conv_lhs => rw [h1]
    rw [localCharacter_npow, localCharacter_nmH_eq_characterCompNorm hv]
  · rw [← localCharacter_nmH_eq_characterCompNorm hv, h2, localCharacter_npow]
theorem under_eq_placeUnder_asIdeal {a b : Fld} [NumberField a] [NumberField b] (h : a ≤ b) {w : AutomorphicTensorProduct.Pl b} {P : Ideal Zb}
    (hP : P.under (𝓞 b) = w.asIdeal) : P.under (𝓞 a) = (und h w).asIdeal :=
  (AutomorphicRepresentationsGL.CM.over_iff h _ w hP).1 (placeUnder_eq_iff_comap₂.1 rfl).symm
theorem placeUnder_eq_of_under_eq₂ {a b : Fld} [NumberField a] [NumberField b] (h : a ≤ b) {v : AutomorphicTensorProduct.Pl a} {w : AutomorphicTensorProduct.Pl b} {P : Ideal Zb}
    (hP : P.under (𝓞 b) = w.asIdeal) (hQ : P.under (𝓞 a) = v.asIdeal) : und h w = v :=
  placeUnder_eq_iff_comap₂.2 ((AutomorphicRepresentationsGL.CM.over_iff h v w hP).2 hQ).symm
theorem multiplicative_zmod_two_eq_of_ne_one : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by decide
theorem going_up (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') {v₁ : AutomorphicTensorProduct.Pl k₁} {w : AutomorphicTensorProduct.Pl k'}
    (h : und C₁.le v₁ = und C.le w) : ∃ w₁, und C₃.le w₁ = v₁ ∧ und C₂.le w₁ = w := by
  have hg : ¬ Gal k' ≤ Gal k₁ := fun h => hne (eq_of_le' C C₁ hd (le_of_gal h))
  obtain ⟨h₀, h₀', h₀n⟩ : ∃ h₀, h₀ ∈ Gal k' ∧ h₀ ∉ Gal k₁ := by
    by_contra hc; push_neg at hc; exact hg hc
  have p0 := (ptV k₁ v₁).max
  have q0 := (ptV k' w).max
  have o1 : (ptV k₁ v₁).P.under (𝓞 k₁) = v₁.asIdeal := (ptV k₁ v₁).ov
  have o2 : (ptV k' w).P.under (𝓞 k') = w.asIdeal := (ptV k' w).ov
  have e0 : (ptV k₁ v₁).P.under (𝓞 k) = (ptV k' w).P.under (𝓞 k) := by
    rw [under_eq_placeUnder_asIdeal C₁.le o1, under_eq_placeUnder_asIdeal C.le o2, h]
  obtain ⟨g, hgk, hgq⟩ := trans_primes k (ptV k₁ v₁).P (ptV k' w).P e0
  obtain ⟨Q, hQm, h1, h2⟩ : ∃ Q : Ideal Zb, Q.IsMaximal ∧ Same k₁ (ptV k₁ v₁).P Q ∧ Same k' (ptV k' w).P Q := by
    by_cases hg1 : g ∈ Gal k₁
    · exact ⟨_, q0, ⟨g, hg1, hgq⟩, Same.refl _ _⟩
    · obtain ⟨ξ, hξ, -⟩ := C₁.hom
      have hh : h₀ ∈ Gal k := Gal_anti C.le h₀'
      have n1 : ξ ⟨g, hgk⟩ ≠ 1 := fun e => hg1 ((hξ _).1 e)
      have n2 : ξ ⟨h₀, hh⟩ ≠ 1 := fun e => h₀n ((hξ _).1 e)
      have e2 := multiplicative_zmod_two_eq_of_ne_one _ _ n1 n2
      have m1 : h₀⁻¹ * g ∈ Gal k₁ := by
        have : ξ (⟨h₀, hh⟩⁻¹ * ⟨g, hgk⟩) = 1 := by rw [map_mul, map_inv, e2]; simp
        exact (hξ _).1 this
      refine ⟨h₀⁻¹ • (ptV k' w).P, WeilDeligneTheory.max_smul _ q0, ⟨_, m1, ?_⟩, ⟨_, (Gal k').inv_mem h₀', rfl⟩⟩
      rw [hgq, mul_smul]
  obtain ⟨w₁, u, hu, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt k₁' hQm
  have hQ : Q.under (𝓞 k₁') = w₁.asIdeal := by
    have o3 : (ptV k₁' w₁).P.under (𝓞 k₁') = w₁.asIdeal := (ptV k₁' w₁).ov
    rw [← o3]; exact (Same.under ⟨u, hu, e⟩).symm
  exact ⟨w₁, placeUnder_eq_of_under_eq₂ C₃.le hQ ((Same.under h1).symm.trans o1),
    placeUnder_eq_of_under_eq₂ C₂.le hQ ((Same.under h2).symm.trans o2)⟩
end BaseChangeAndInduction.CompositumBaseChange
end
end
