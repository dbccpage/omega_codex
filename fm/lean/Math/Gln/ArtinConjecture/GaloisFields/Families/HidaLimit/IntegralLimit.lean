import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.LimitFormula
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F11_one
open ArtinGalois.Fam ArtinGalois.Fam.F11_one
open DworkFamily.St (Ql)

theorem int_of_pows {R L : Type} [CommRing R] [IsNoetherianRing R] [Field L] [Algebra R L] (g Dv T : L) (N : ℕ)
    (h : ∀ k, 1 ≤ k → ∃ a : ℕ → R, g ^ k = (∑ i ∈ Finset.range N, algebraMap R L (a i) * T ^ i) / Dv) :
    IsIntegral R g := by
  let S : Set L := insert 1 ((fun i => T ^ i / Dv) '' (Finset.range N : Set ℕ))
  let M : Submodule R L := Submodule.span R S
  have hMfg : M.FG := Submodule.fg_span (Set.Finite.insert _ ((Finset.range _).finite_toSet.image _))
  have hgk : ∀ k, g ^ k ∈ M := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero]; exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨a, ha⟩ := h k hk
    rw [ha, Finset.sum_div]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [mul_div_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  have hle : Subalgebra.toSubmodule (Algebra.adjoin R {g}) ≤ M := by
    intro z hz
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨q, rfl⟩ := hz
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgk i)
  haveI : IsNoetherian R M := isNoetherian_of_fg_of_noetherian M hMfg
  haveI : IsNoetherian R (Subalgebra.toSubmodule (Algebra.adjoin R {g})) := isNoetherian_of_le hle
  exact isIntegral_of_submodule_noetherian _ inferInstance g (Algebra.self_mem_adjoin_singleton _ _)

section fam
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

variable (𝓕 Z Zn) in
def V (f : ∀ n, (Zn n).bar) (g Dv : Z.bar) : Prop :=
  ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p), 𝓕.ZAppr Z χ y Fs → y Dv ≠ 0 →
    (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) → Tendsto (fun n => yn n (f n)) NatHyperfilter₂ (𝓝 (y g))

theorem vanish (hd : ∀ h : Z.bar, h ≠ 0 → ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ y h ≠ 0) (h : Z.bar)
    (hv : ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → y h = 0) : h = 0 := by
  by_contra hne
  obtain ⟨χ, y, Fs, hy, hyh⟩ := hd h hne
  exact hyh (hv χ y Fs hy)

theorem cons_unique (hd : ∀ h : Z.bar, h ≠ 0 → ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ y h ≠ 0) (h2 : C2 𝓕 Z Zn)
    {f : ∀ n, (Zn n).bar} {g g' Dv Dv' : Z.bar} (hD : Dv ≠ 0) (hD' : Dv' ≠ 0)
    (hV : V 𝓕 Z Zn f g Dv) (hV' : V 𝓕 Z Zn f g' Dv') : g = g' := by
  have e : Dv * Dv' * (g - g') = 0 := by
    refine vanish hd _ fun χ y Fs hy => ?_
    by_cases h1 : y Dv = 0
    · rw [map_mul, map_mul, h1, zero_mul, zero_mul]
    by_cases h1' : y Dv' = 0
    · rw [map_mul, map_mul, h1', mul_zero, zero_mul]
    obtain ⟨yn, hyn⟩ := fam_exists h2 hy
    have := tendsto_nhds_unique (hV χ y Fs yn hy h1 hyn) (hV' χ y Fs yn hy h1' hyn)
    rw [map_mul, map_sub, this, sub_self, mul_zero]
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h (mul_ne_zero hD hD')
  · exact sub_eq_zero.1 h


set_option maxHeartbeats 800000 in
theorem cons (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z) (hd : ∀ h : Z.bar, h ≠ 0 → ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ y h ≠ 0)
    (h2 : C2 𝓕 Z Zn) (h3 : Sep 𝓕 Z Zn) {χ0 : Arith D} {y0 : Z.bar →+* Ql B.p} {Fs0 : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hy0 : 𝓕.ZAppr Z χ0 y0 Fs0) (f : ∀ n, (Zn n).bar) :
    ∃ g Dv : Z.bar, Dv ≠ 0 ∧ y0 Dv ≠ 0 ∧ V 𝓕 Z Zn f g Dv := by
  obtain ⟨s, P, -, -, hD0, hlim, hdeg⟩ := h3 χ0 y0 Fs0 hy0
  have hcz : CharZero (WeightIwasawaAlgebra D b.c') := RingHom.charZero (y0.comp Z.bB)
  obtain ⟨i1, i2, i3⟩ := SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  have hDne : (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)) ≠ 0 := fun h => hD0 (by rw [h, map_zero])
  have hk := fun k : ℕ => core hS hZ s P hlim hdeg hcz (fun n => f n ^ k)
  choose G hGd hG using hk
  have hrel : ∀ k, 1 ≤ k → (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)) ^ k * (G k).eval₂ Z.bB (Z.bT (𝓕.π s)) =
      (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)) * (G 1).eval₂ Z.bB (Z.bT (𝓕.π s)) ^ k := by
    intro k hk1
    rw [← sub_eq_zero]
    refine vanish hd _ fun χ y Fs hy => ?_
    rw [map_sub, map_mul, map_mul, map_pow, map_pow]
    by_cases h1 : y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))) = 0
    · rw [h1, zero_pow (by omega), zero_mul, zero_mul, sub_zero]
    obtain ⟨yn, hyn⟩ := fam_exists h2 hy
    have l1 := (hG 1 χ y Fs yn hy h1 hyn).pow k
    have lk := hG k χ y Fs yn hy h1 hyn
    have l1' : Tendsto (fun n => yn n (f n ^ k)) NatHyperfilter₂
        (𝓝 ((y ((G 1).eval₂ Z.bB (Z.bT (𝓕.π s))) / y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)))) ^ k)) := by
      simpa only [map_pow, pow_one] using l1
    have e := tendsto_nhds_unique lk l1'
    rw [div_pow, div_eq_div_iff h1 (pow_ne_zero _ h1)] at e
    linear_combination e
  set Dv := (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)) with hDv
  set T := Z.bT (𝓕.π s) with hT
  have hcoe : ∀ a : WeightIwasawaAlgebra D b.c', ((Z.bB a : Z.bar) : FractionRing Z.Z) = algebraMap (WeightIwasawaAlgebra D b.c') (FractionRing Z.Z) a :=
    fun a => (IsScalarTower.algebraMap_apply (WeightIwasawaAlgebra D b.c') Z.Z (FractionRing Z.Z) a).symm
  have hDL : (Dv : FractionRing Z.Z) ≠ 0 := fun h => hDne (Subtype.ext (by simpa using h))
  obtain ⟨g, hg⟩ : ∃ g : FractionRing Z.Z, g = (((G 1).eval₂ Z.bB T : Z.bar) : FractionRing Z.Z) / (Dv : FractionRing Z.Z) :=
    ⟨_, rfl⟩
  have hpow : ∀ k, 1 ≤ k → g ^ k = (((G k).eval₂ Z.bB T : Z.bar) : FractionRing Z.Z) / (Dv : FractionRing Z.Z) := by
    intro k hk
    have e := congrArg (fun w : Z.bar => (w : FractionRing Z.Z)) (hrel k hk)
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at e
    rw [hg, div_pow, div_eq_div_iff (pow_ne_zero _ hDL) hDL]
    linear_combination -e
  have hsum : ∀ k, (((G k).eval₂ Z.bB T : Z.bar) : FractionRing Z.Z) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        algebraMap (WeightIwasawaAlgebra D b.c') (FractionRing Z.Z) ((G k).coeff i) * (T : FractionRing Z.Z) ^ i := by
    intro k
    have e := hom_eval₂ (G k) Z.bB (integralClosure Z.Z (FractionRing Z.Z)).val.toRingHom T
    have e2 : (integralClosure Z.Z (FractionRing Z.Z)).val.toRingHom.comp Z.bB =
        algebraMap (WeightIwasawaAlgebra D b.c') (FractionRing Z.Z) := RingHom.ext hcoe
    rw [e2, eval₂_eq_sum_range' (n := P.natDegree + 1) (algebraMap (WeightIwasawaAlgebra D b.c') (FractionRing Z.Z)) (hGd k)] at e
    exact e
  have hint : IsIntegral (WeightIwasawaAlgebra D b.c') g := int_of_pows g (Dv : FractionRing Z.Z) (T : FractionRing Z.Z) (P.natDegree + 1)
    fun k hk => ⟨fun i => (G k).coeff i, (hpow k hk).trans (by rw [hsum k])⟩
  have hint' : IsIntegral Z.Z g := hint.tower_top
  let gz : Z.bar := ⟨g, hint'⟩
  have hgz : Dv * gz = (G 1).eval₂ Z.bB T := by
    apply Subtype.ext
    show (Dv : FractionRing Z.Z) * g = _
    rw [hg, mul_div_cancel₀ _ hDL]
  refine ⟨gz, Dv, hDne, hD0, fun χ y Fs yn hy h1 hyn => ?_⟩
  have l := hG 1 χ y Fs yn hy h1 hyn
  have e : y gz = y ((G 1).eval₂ Z.bB T) / y Dv := by
    rw [← hgz, map_mul, mul_div_cancel_left₀ _ h1]
  rw [e]
  simpa only [pow_one] using l


theorem integralLimit_of_separation (hS : WeightRingProperties) (hd : ∀ h : Z.bar, h ≠ 0 → ∃ χ y Fs, 𝓕.ZAppr Z χ y Fs ∧ y h ≠ 0) (hZ : 𝓕.IsGoodComponent Z)
    (h2 : C2 𝓕 Z Zn) (h3 : Sep 𝓕 Z Zn) : ExistsUniqueHidaLimit 𝓕 Z Zn := by
  intro f
  obtain ⟨χ0, y0, Fs0, hy0, -⟩ := hd 1 one_ne_zero
  obtain ⟨g, Dv, hD, -, hV⟩ := cons hS hZ hd h2 h3 hy0 f
  refine ⟨g, fun χ y Fs yn hy hyn => ?_, fun g' hg' => ?_⟩
  · obtain ⟨g1, D1, hD1, hyD1, hV1⟩ := cons hS hZ hd h2 h3 hy f
    rw [cons_unique hd h2 hD hD1 hV hV1]
    exact hV1 χ y Fs yn hy hyD1 hyn
  · have hV' : V 𝓕 Z Zn f g' 1 := fun χ y Fs yn hy _ hyn => hg' χ y Fs yn hy hyn
    exact cons_unique hd h2 one_ne_zero hD hV' hV

end fam
end ArtinGaloisProofs.F11_one
