import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem ptQ_inj (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (e : D.K.Prime → Fin (n + 1) → R0 O n)
    (he : ∀ (v : TamePrime D.K) i, e v.1 i = rootCharts O s h a n v i)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (σ : R →+* PowerSeries (ResidueField O))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (keep : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w)) - 1) ^ i.1)
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
      (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (σloc : IsLocalHom σ) (σsurj : Function.Surjective σ) (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
    (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hE : ∀ x y, x ≠ y → E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E x y (g * k) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) * E x y k + E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) =
        zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) :
    letI : Algebra O R := algebraViaPowerSeriesRing O n T R
    letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
    letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
    Function.Injective (algebraMap (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮))) := by
  intro x y hxy
  have h1 := congrArg MvPowerSeries.constantCoeff hxy
  simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply, MvPowerSeries.constantCoeff_C] at h1
  rw [Ideal.Quotient.eq] at h1
  have h2 : x - y ∈ 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) := by
    rw [Ideal.mem_comap, RingHom.comp_apply, map_sub, map_sub]; exact h1
  rw [hq, Ideal.mem_bot, sub_eq_zero] at h2
  exact h2

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem exists_oneAddPadicPow_X_eq_one_add_mul (c : ℤ_[p]) {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (i : τ) :
    ∃ G : MvPowerSeries τ S, oneAddPadicPow O c (MvPowerSeries.X i : MvPowerSeries τ S) = 1 + MvPowerSeries.X i * G := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  unfold oneAddPadicPow
  set F := (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) with hF
  refine ⟨PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries τ S) (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) F), ?_⟩
  have h0 : PowerSeries.constantCoeff F = 1 := by
    rw [hF, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff,
      Ring.choose_zero_right, one_smul, map_one]
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const F, h0, map_one]
  rw [← PowerSeries.coe_substAlgHom ha, map_add, map_mul, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X ha]
  ring

theorem deformedCharacter_mod_prime (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) (x : Fin (n + 1)) (g : 𝔾 p) :
    Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g)) =
      Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (f x)))) := by
  have key : ∀ (c : ℤ_[p]) (i : Option (Fin (n + 1) × T)),
      Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (oneAddPadicPow O c (MvPowerSeries.X i : FirstStepSeriesRing O n T))) = 1 := by
    intro c i
    obtain ⟨G, hG⟩ := exists_oneAddPadicPow_X_eq_one_add_mul (O := O) c (S := R0 O n) i
    rw [hG, map_add, map_one, map_add, map_one, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hX i), zero_mul,
      add_zero]
  unfold deformedCharacter
  rw [map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, key]
  simp only [key, Finset.prod_const_one, mul_one]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem ptQ_characters (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (e : D.K.Prime → Fin (n + 1) → R0 O n)
    (he : ∀ (v : TamePrime D.K) i, e v.1 i = rootCharts O s h a n v i)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (σ : R →+* PowerSeries (ResidueField O))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (keep : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w)) - 1) ^ i.1)
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
      (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (σloc : IsLocalHom σ) (σsurj : Function.Surjective σ) (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
    (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hE : ∀ x y, x ≠ y → E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E x y (g * k) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) * E x y k + E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) =
        zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) :
    letI : Algebra O R := algebraViaPowerSeriesRing O n T R
    letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
    letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
    ∃ M, (∀ g ∈ D.F ⊓ D.E.E, ∀ x, (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x x = algebraMap (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) (chr O (kindOf s (a + x.1) g) (fv D a n M x))) ∧
      ∀ v g i, (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).δ v g i = algebraMap (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) (chr O (kindOf s (a + i.1) g.1.1) (fv D a n M i)) := by
  refine ⟨RootBound₂ O s h a n, fun g hg x => ?_, fun v g i => ?_⟩
  · have hF : g ∈ D.F := (Subgroup.mem_inf.1 hg).1
    have hE' : g ∈ D.E.E := (Subgroup.mem_inf.1 hg).2
    simp only [quotientSeriesPoint, mkPt, mkR, rE, hF, hE', if_true, Matrix.of_apply, deformedCharacterImage, ↓reduceIte]
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      deformedCharacter_mod_prime s a n _ T γ 𝔮 hX]
  · simp only [quotientSeriesPoint, mkPt, deformedCharacterImage]
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      deformedCharacter_mod_prime s a n _ T γ 𝔮 hX]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem cls_core {G Q : Type} [CommRing Q] [IsDomain Q] (Γ : Set G) (e d : G → Q)
    (hyp : ∀ c : FractionRing Q, ∃ g ∈ Γ, algebraMap Q (FractionRing Q) (e g) ≠ c * algebraMap Q (FractionRing Q) (d g)) :
    ∀ c : FractionRing (MvPowerSeries Unit Q), ∃ g ∈ Γ,
      algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q)) (MvPowerSeries.X () * MvPowerSeries.C (e g)) ≠
        c * algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q)) (MvPowerSeries.C (d g)) := by
  classical
  intro c
  by_contra H
  push Not at H
  have hι : Function.Injective (algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q))) :=
    IsFractionRing.injective _ _
  have hκ : Function.Injective (algebraMap Q (FractionRing Q)) := IsFractionRing.injective _ _
  have hX : (MvPowerSeries.X () : MvPowerSeries Unit Q) ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (Finsupp.single () 1)) h0
    simp [MvPowerSeries.coeff_X] at this
  have hC : Function.Injective (MvPowerSeries.C : Q → MvPowerSeries Unit Q) := MvPowerSeries.C_injective
  by_cases hd : ∀ g ∈ Γ, d g = 0
  · obtain ⟨g, hg, hne⟩ := hyp 0
    rw [zero_mul] at hne
    have h1 := H g hg
    rw [hd g hg, map_zero, map_zero, mul_zero] at h1
    have h2 : MvPowerSeries.X () * MvPowerSeries.C (e g) = 0 := hι (by rw [h1, map_zero])
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hX h3
    · exact hne (by rw [hC (h3.trans (map_zero _).symm), map_zero])
  · push Not at hd
    obtain ⟨g0, hg0, hd0⟩ := hd
    have hd0' : algebraMap Q (FractionRing Q) (d g0) ≠ 0 := fun h => hd0 (hκ (h.trans (map_zero _).symm))
    obtain ⟨g, hg, hne⟩ := hyp (algebraMap Q (FractionRing Q) (e g0) / algebraMap Q (FractionRing Q) (d g0))
    apply hne
    have h1 := H g hg
    have h0 := H g0 hg0
    have key : algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q))
        (MvPowerSeries.X () * MvPowerSeries.C (e g * d g0 - e g0 * d g)) = 0 := by
      simp only [map_sub, map_mul] at h1 h0 ⊢
      linear_combination algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q)) (MvPowerSeries.C (d g0)) * h1 -
        algebraMap (MvPowerSeries Unit Q) (FractionRing (MvPowerSeries Unit Q)) (MvPowerSeries.C (d g)) * h0
    have key2 : MvPowerSeries.X () * MvPowerSeries.C (e g * d g0 - e g0 * d g) = 0 := hι (by rw [key, map_zero])
    rcases mul_eq_zero.1 key2 with h3 | h3
    · exact absurd h3 hX
    · have h4 : e g * d g0 - e g0 * d g = 0 := hC (h3.trans (map_zero _).symm)
      have h5 : e g * d g0 = e g0 * d g := sub_eq_zero.1 h4
      rw [div_mul_eq_mul_div, eq_div_iff hd0', ← map_mul, ← map_mul, h5]

theorem mem_F_and_mem_E_of_mem_Gamma {g : 𝔾 p} (hg : g ∈ D.Γ) : g ∈ D.F ∧ g ∈ D.E.E :=
  ⟨D.galois.le (Subgroup.mem_inf.1 hg).1, D.L₀_le_E (Subgroup.mem_inf.1 hg).1⟩

theorem complexConjugation_mem_field_F : complexConjugation p ∈ D.F := by simpa using D.real 1

theorem Γ_conj {g : 𝔾 p} (hg : g ∈ D.Γ) (k : 𝔾 p) (hk : k ∈ D.F) : k * g * k⁻¹ ∈ D.Γ := by
  refine Subgroup.mem_inf.2 ⟨D.galois.conj_mem k hk g (Subgroup.mem_inf.1 hg).1, ?_⟩
  have h2 := (Subgroup.mem_inf.1 hg).2
  simp only [epsKer, MonoidHom.mem_ker] at h2 ⊢
  have h3 : (eps p) g = 1 := h2
  simp [map_mul, map_inv, h3]

theorem chr_neg_mul {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (-c) f * chr O c f = 1 := by
  have ha : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  unfold chr
  rw [← PowerSeries.coe_substAlgHom ha, ← map_mul, ← map_mul, ← PowerSeries.binomialSeries_add, neg_add_cancel,
    PowerSeries.binomialSeries_zero, map_one, map_one]

theorem constantCoeff_fv_deformation (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split_ifs <;> simp

theorem kind_anti_2 (s : Seeds D) (m : ℕ) {g : 𝔾 p} (hg : g ∈ D.Γ) :
    kindOf s m (complexConjugation p * g * (complexConjugation p)⁻¹) = -kindOf s m g := by
  have hF := (mem_F_and_mem_E_of_mem_Gamma hg)
  have hg' : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E := Subgroup.mem_inf.2 ⟨s.galois.le hF.1, hF.2⟩
  unfold kindOf
  split_ifs
  · exact s.anti'.anti g hg'
  · exact s.anti.anti g hg'

theorem deformedCharacter_anticyclotomic_mod (s : Seeds D) (a n M : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) (x : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ D.Γ) :
    Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n M) T γ x (complexConjugation p * g * (complexConjugation p)⁻¹))) *
      Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n M) T γ x g)) = 1 := by
  rw [deformedCharacter_mod_prime s a n _ T γ 𝔮 hX, deformedCharacter_mod_prime s a n _ T γ 𝔮 hX, ← map_mul, ← map_mul, ← map_mul, kind_anti_2 s _ hg,
    chr_neg_mul _ _ (constantCoeff_fv_deformation a n M x), map_one, map_one, map_one]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem ptQ_class (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (e : D.K.Prime → Fin (n + 1) → R0 O n)
    (he : ∀ (v : TamePrime D.K) i, e v.1 i = rootCharts O s h a n v i)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (σ : R →+* PowerSeries (ResidueField O))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (keep : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w)) - 1) ^ i.1)
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
      (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (σloc : IsLocalHom σ) (σsurj : Function.Surjective σ) (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
    (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hE : ∀ x y, x ≠ y → E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E x y (g * k) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) * E x y k + E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) =
        zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) :
    letI : Algebra O R := algebraViaPowerSeriesRing O n T R
    letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
    letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
    ∀ x y, x ≠ y → ∀ c : FractionRing (MvPowerSeries Unit (R ⧸ 𝔮)), ∃ g ∈ D.Γ,
      algebraMap (MvPowerSeries Unit (R ⧸ 𝔮)) (FractionRing (MvPowerSeries Unit (R ⧸ 𝔮))) ((quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x y) ≠ c * algebraMap (MvPowerSeries Unit (R ⧸ 𝔮)) (FractionRing (MvPowerSeries Unit (R ⧸ 𝔮))) ((quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x x - (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g y y) := by
  intro x y hxy
  have hcF : complexConjugation p ∈ D.F := complexConjugation_mem_field_F
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have H := cls_core (D.Γ : Set (𝔾 p)) (fun g => Ideal.Quotient.mk 𝔮 (E x y g))
      (fun g => Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) -
        algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))
      (fun c => (hE x y hxy).2.2.2.2.2.2.2.2.2 c)
    intro c
    obtain ⟨g, hg, hne⟩ := H c
    refine ⟨g, hg, ?_⟩
    obtain ⟨hF, hE'⟩ := mem_F_and_mem_E_of_mem_Gamma hg
    have hne' : ¬ x = y := hxy
    have e1 : (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x y = MvPowerSeries.X () * MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (E x y g)) := by
      simp only [quotientSeriesPoint, mkPt, mkR, rE, hF, hE', Matrix.of_apply, ↓reduceIte, hne', hlt]
    have e2 : (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x x - (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g y y = MvPowerSeries.C (Ideal.Quotient.mk 𝔮
        (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) -
          algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g))) := by
      simp only [quotientSeriesPoint, mkPt, mkR, rE, hF, hE', Matrix.of_apply, ↓reduceIte, deformedCharacterImage, map_sub]
    rw [e1, e2]
    exact hne
  · have hyx : y ≠ x := fun h => hxy h.symm
    have H := cls_core (D.Γ : Set (𝔾 p))
      (fun g => -(Ideal.Quotient.mk 𝔮 (E y x (complexConjugation p * g * (complexConjugation p)⁻¹)) * Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g)) * Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g))))
      (fun g => Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) -
        algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g))) ?_
    · intro c
      obtain ⟨g, hg, hne⟩ := H c
      refine ⟨g, hg, ?_⟩
      obtain ⟨hF, hE'⟩ := mem_F_and_mem_E_of_mem_Gamma hg
      have hne' : ¬ x = y := hxy
      have hlt' : ¬ x < y := not_lt.2 hgt.le
      have e1 : (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x y = MvPowerSeries.X () * MvPowerSeries.C
          (-(Ideal.Quotient.mk 𝔮 (E y x (complexConjugation p * g * (complexConjugation p)⁻¹)) * Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g)) * Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) := by
        simp only [quotientSeriesPoint, mkPt, mkR, rE, hF, hE', Matrix.of_apply, ↓reduceIte, hne', hlt', deformedCharacterImage, map_neg, map_mul]
        ring
      have e2 : (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g x x - (quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).r g y y = MvPowerSeries.C (Ideal.Quotient.mk 𝔮
          (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) -
            algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g))) := by
        simp only [quotientSeriesPoint, mkPt, mkR, rE, hF, hE', Matrix.of_apply, ↓reduceIte, deformedCharacterImage, map_sub]
      rw [e1, e2]
      exact hne
    · intro c
      obtain ⟨k, hk, hne⟩ := (hE y x hyx).2.2.2.2.2.2.2.2.2 (-c)
      have hck : complexConjugation p * ((complexConjugation p)⁻¹ * k * complexConjugation p) * (complexConjugation p)⁻¹ = k := by group
      have hg : (complexConjugation p)⁻¹ * k * complexConjugation p ∈ D.Γ := by
        have := Γ_conj hk (complexConjugation p)⁻¹ (inv_mem hcF)
        rwa [inv_inv] at this
      refine ⟨(complexConjugation p)⁻¹ * k * complexConjugation p, hg, ?_⟩
      have hu := deformedCharacter_anticyclotomic_mod s a n (RootBound₂ O s h a n) T γ 𝔮 hX x hg
      have hv := deformedCharacter_anticyclotomic_mod s a n (RootBound₂ O s h a n) T γ 𝔮 hX y hg
      rw [hck] at hu hv
      have hu' := congrArg (algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮))) hu
      have hv' := congrArg (algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮))) hv
      rw [map_mul, map_one] at hu' hv'
      intro heq
      apply hne
      simp only [hck, map_neg, map_mul, map_sub] at heq ⊢
      linear_combination (-(algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x k)))) * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)))) * heq +
        (-(algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E y x k))) * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k))) * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y ((complexConjugation p)⁻¹ * k * complexConjugation p)))) -
          c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)))) * hu' +
        (-(algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E y x k))) + c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x k)))) * hv'

end ArtinAllFieldsProofs.GrowthAtP
end
end
