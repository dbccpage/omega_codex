import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.UnitNotPower
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.CharacterConstruction
set_option autoImplicit false
noncomputable section
open ArtinSoluble
open scoped NumberField Classical

namespace ArtinGaloisProofs.GrunwaldWangCharacter
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain WeilDeligneTheory ArtinGaloisProofs.GrunwaldWangClassField

section Main
variable {k : Fld} [NumberField k] {p n : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem exists_character_split_inertia_surjective (hn : 0 < n) (S : Set (HeightOneSpectrum (𝓞 k))) (u l : HeightOneSpectrum (𝓞 k))
    (hu : u ∉ S) (hl : l ∉ S) (hul : u ≠ l)
    (hgens : ∀ q, q ∉ S → ∃ y, IsGenAt S q y)
    (hSu : ∀ c : kˣ, c ∈ SU S → gl l c ∈ CompletionPowers l (p ^ n) → gl u c ∈ CompletionPowers u (p ^ n))
    (hζ : ∃ ζ : u.adicCompletion k, IsPrimitiveRoot ζ (p ^ n))
    (hmv : Valued.v ((p : ℕ) : u.adicCompletion k) = 1) :
    ∃ χ : Gal k →* Multiplicative (ZMod (p ^ n)), IsOpen (χ.ker : Set (Gal k)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → v ∈ S →
        ∀ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Dec P → χ g = 1) ∧
      (∀ (P : Ideal AlgebraicIntegers₃), P.IsMaximal → P.under (𝓞 k) = u.asIdeal →
        ∀ a, ∃ g : Gal k, (g : GQ) ∈ CharactersWithLocalConditions.Ine P ∧ χ g = a) := by
  set m := p ^ n with hm
  have hm0 : 0 < m := pow_pos hp.out.pos _
  obtain ⟨ζ, hζ⟩ := hζ
  have hζp : IsPrimitiveRoot (ζ ^ (p ^ (n - 1))) p := by
    have h := hζ.pow_of_dvd (pow_ne_zero (n - 1) hp.out.ne_zero) (pow_dvd_pow p (Nat.sub_le n 1))
    have e : p ^ n / p ^ (n - 1) = p := by
      rw [pow_pred_mul hn, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
    rwa [e] at h
  obtain ⟨t, ht1, htp⟩ := exists_unit_not_pow hp.out u hζp hmv
  have ht0 : F.od t = 0 := F.mem_completionUnits_iff_valued.2 ht1
  have hnot : t ^ (p ^ (n - 1)) ∉ CompletionPowers u m := not_pow_mem u hn hζ htp
  set Z := Z2 S u l m with hZ
  have hZo : IsOpen (Z : Set (IdeleGroup₄ k)) := isOpen_Z2 hm0.ne'
  have hfi : Z.FiniteIndex := (ClassFieldsTheory.openSub k Z hZo).2.2.1 (by rintro _ ⟨c, rfl⟩; exact prin_unit_mem_Z2 c)
  have : Finite (IdeleGroup₄ k ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  set τ : IdeleGroup₄ k ⧸ Z := ((F.atI u t : IdeleGroup₄ k) : IdeleGroup₄ k ⧸ Z) with hτ
  have hexp : ∀ q : IdeleGroup₄ k ⧸ Z, q ^ m = 1 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (pow_mem_Z2 hgens a)
  have τ_pow' : ¬ τ ^ (p ^ (n - 1)) = 1 := by
    rw [hτ, ← QuotientGroup.mk_pow, ← map_pow]
    intro h
    have h' := (QuotientGroup.eq_one_iff _).1 h
    have hv : Valued.v ((t ^ (p ^ (n - 1)) : (u.adicCompletion k)ˣ) : u.adicCompletion k) = 1 := by
      rw [Units.val_pow_eq_pow_val, map_pow, ht1, one_pow]
    exact hnot (mem_localPowers_of_ideleAt_mem_twoPrimeSubgroup hu hSu hv hul h')
  have τ_ord : orderOf τ = p ^ n := by
    have e : n = n - 1 + 1 := by omega
    have h1 : τ ^ (p ^ (n - 1 + 1)) = 1 := by rw [← e]; exact hexp τ
    rw [e]
    exact orderOf_eq_prime_pow τ_pow' h1
  obtain ⟨ψ, hψ⟩ := exists_hom_zmod hm0 hexp τ τ_ord
  have hμo : IsOpen ((QuotientGroup.mk' Z).ker : Set (IdeleGroup₄ k)) := by rw [QuotientGroup.ker_mk']; exact hZo
  have hμp : ∀ c : kˣ, QuotientGroup.mk' Z (principalIdele₄ k c) = 1 := fun c =>
    (QuotientGroup.eq_one_iff _).2 (prin_unit_mem_Z2 c)
  have hH : WeilDeligneTheory.T.Hecke := WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  have hg := WeilDeligneTheory.exists_gal hH (A := IdeleGroup₄ k ⧸ Z) (QuotientGroup.mk' Z) hμo hμp
  obtain ⟨χ0, N, hNfd, hN, hχo, hrest⟩ := hg
  obtain ⟨-, hloc⟩ := hrest
  have : FiniteDimensional ℚ N := hNfd
  let χ : Gal k →* Multiplicative (ZMod m) := ψ.comp χ0
  have hχ : ∀ g, χ g = ψ (χ0 g) := fun _ => rfl
  have rel : ∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₃) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
      (g : Gal k) (hw : (g : GQ) ∈ WeilDeligneTheory.WW k P),
      ((F.atI v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hw⟩) : IdeleGroup₄ k) : IdeleGroup₄ k ⧸ Z) = χ0 g :=
    fun v P hP ho g hw => hloc v P hP ho ⟨g, hw⟩ g _ rfl (F.isLocalIdeleAtFinitePlace_localIdele v _)
  refine ⟨χ, ?_, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := χ0.ker) ?_ hχo
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [hχ, hg, map_one]
  · intro v P hP ho hvS g hg
    have hgl : (g : GQ) ∈ AutomorphyLiftingStatement.loc k P := ⟨hg, g.2⟩
    obtain ⟨w, hw, hwN⟩ := WeilDeligneTheory.exists_mem_weilGroup_inv_mul_mem_gal (hP := hP) N hgl
    have hwk : w ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc (hP := hP) hw).2
    have e1 : g = ⟨w, hwk⟩ * ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ := Subtype.ext (by simp)
    have hw1 : χ0 ⟨w, hwk⟩ = 1 := by
      rw [← rel v P hP ho _ hw, (QuotientGroup.eq_one_iff _).2 (ideleAt_mem_twoPrimeSubgroup_of_mem hu hl hvS _)]
    have h0 : χ0 g = 1 := by
      have hk : g ∈ χ0.ker := by
        rw [e1]
        exact mul_mem (MonoidHom.mem_ker.2 hw1) (MonoidHom.mem_ker.2 (hN ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ hwN))
      exact hk
    rw [hχ, h0, map_one]
  · intro P hP ho a
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (Multiplicative.ofAdd (1 : ZMod m)) ^ j = a := by
      refine ⟨((Multiplicative.toAdd a).val : ℤ), ?_⟩
      rw [← ofAdd_zsmul, zsmul_one]
      simp
    obtain ⟨w, hw⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, u, P, hP, ho⟩ (t ^ j)
    have hod := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, u, P, hP, ho⟩ w
    rw [hw, F.completion_ord_zpow, ht0, mul_zero] at hod
    have hII : (w : GQ) ∈ WeilDeligneTheory.LocalInertiaGroup k P := (WeilDeligneTheory.deg_eq_zero (hP := hP) w.2).1 (by simpa using hod.symm)
    refine ⟨⟨w, hII.2⟩, hII.1, ?_⟩
    rw [hχ, ← rel u P hP ho ⟨w, hII.2⟩ w.2]
    have hw' : weilReciprocityMap ⟨k, inferInstance, u, P, hP, ho⟩ ⟨(w : GQ), w.2⟩ = t ^ j := hw
    rw [hw', map_zpow, QuotientGroup.mk_zpow, ← hτ, map_zpow, hψ, hj]

end Main
end ArtinGaloisProofs.GrunwaldWangCharacter
