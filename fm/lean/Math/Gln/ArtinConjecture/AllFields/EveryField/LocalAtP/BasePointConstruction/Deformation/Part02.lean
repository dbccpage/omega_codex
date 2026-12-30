import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.QuotientRing
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.DistinctCharacters
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part05
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Evaluation
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem subst_one_add {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (P : PowerSeries (ResidueField O))
    (hP : PowerSeries.constantCoeff P = 1) {f : MvPowerSeries τ S} (hf : MvPowerSeries.constantCoeff f = 0) :
    ∃ w, PowerSeries.subst f P = 1 + f * w := by
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero hf
  refine ⟨PowerSeries.subst f (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) P), ?_⟩
  have e : P = 1 + PowerSeries.X * PowerSeries.mk fun k => PowerSeries.coeff (k + 1) P := by
    ext k
    rcases k with _ | k
    · simp [hP]
    · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  conv_lhs => rw [e]
  rw [← PowerSeries.coe_substAlgHom ha, map_add, map_one, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_X ha]

theorem bin_cc (c : ℤ_[p]) :
    PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O))) = 1 := by
  simp only [PowerSeries.binomialSeries, smul_eq_mul, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk, Ring.choose_zero_right, map_one]

section
variable {n : ℕ} {T : Finset D.K.Prime} {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R)

theorem mk_algebraMap_oneAddPadicPow_X (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) (c : ℤ_[p]) (i : Option (Fin (n + 1) × T)) :
    Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (oneAddPadicPow O c (MvPowerSeries.X i : FirstStepSeriesRing O n T))) = 1 := by
  obtain ⟨w, hw⟩ := subst_one_add (O := O) _ (bin_cc c) (f := (MvPowerSeries.X i : FirstStepSeriesRing O n T)) (MvPowerSeries.constantCoeff_X i)
  rw [oneAddPadicPow, hw, map_add, map_one, map_mul, map_add, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hX i), zero_mul,
    add_zero]

theorem chi_agree (s : Seeds D) (a M : ℕ) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) (x : Fin (n + 1)) (g : 𝔾 p) :
    Ideal.Quotient.mk 𝔮 (deformedCharacterImage O s a n M T γ R x g) = baseToQuotientHom O n T R 𝔮 (chr O (kindOf s (a + x.1) g) (fv D a n M x)) := by
  simp only [deformedCharacterImage, deformedCharacter, map_mul, map_prod, mk_algebraMap_oneAddPadicPow_X 𝔮 hX, Finset.prod_const_one, mul_one, baseToQuotientHom, RingHom.comp_apply]

end

theorem kind_ne (s : Seeds D) {v : D.K.Prime} (hv : s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (m : ℕ) :
    kindOf s m (frob v) ≠ 0 := by
  unfold kindOf; split_ifs
  · exact hv.2.1
  · exact hv.1

theorem eta_agree (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (T : Finset D.K.Prime) (hT : ∀ w ∈ T, w.place.prime s.F' ⊆ s.S.set ∪ A.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R) [𝔮.IsPrime]
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R, ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) (v : TamePrime D.K) (i : Fin (n + 1)) :
    Ideal.Quotient.mk 𝔮 (familyChart O s a n (RootBound₂ O s h a n) T γ R v i) = baseToQuotientHom O n T R 𝔮 (rootCharts O s h a n v i) := by
  have hs := ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose_spec
  change (∀ i, _) ∧ (v.1 ∉ s.S.primes → rootCharts O s h a n v = 0) ∧ ∀ x, chr O (kindOf s (a + x.1) (tau v.1)) (fv D a n (RootBound₂ O s h a n) x) =
    1 + ∑ i, rootCharts O s h a n v i * (chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n (RootBound₂ O s h a n) x) - 1) ^ i.1 at hs
  by_cases hv : ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F'
  · have hA : v.1.place ∈ A.set := by
      obtain ⟨w, hw, e⟩ := hv
      have m : v.1.place ∈ s.S.set ∪ A.set := hT w hw (e ▸ Place.mem_prime_self _ _)
      rcases m with m | m
      · exact (l.mem _ m).resolve_left v.2
      · exact m
    obtain ⟨η, hη⟩ := other v.1 v.2 hv
    have spec := Classical.epsilon_spec (p := fun η : Fin (n + 1) → R => ∀ x, deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) =
      1 + ∑ i, η i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1) ⟨η, hη⟩
    have he : familyChart O s a n (RootBound₂ O s h a n) T γ R v = Classical.epsilon fun η : Fin (n + 1) → R => ∀ x,
        deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) = 1 + ∑ i, η i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1 := by
      rw [familyChart, if_pos hv]
    rw [← he] at spec
    set ρ := baseToQuotientHom O n T R 𝔮
    have inj := baseToQuotientHom_injective 𝔮 hq
    have key : (fun i => Ideal.Quotient.mk 𝔮 (familyChart O s a n (RootBound₂ O s h a n) T γ R v i) - ρ (rootCharts O s h a n v i)) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun x => ρ (chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n (RootBound₂ O s h a n) x)) - 1)
        (fun x y e => ?_) (fun x => ?_)
      · by_contra hxy
        exact character_parameterSeries_ne a n (RootBound₂ O s h a n) (kind_ne s (h v.1 hA) _) (kind_ne s (h v.1 hA) _) hxy (inj (sub_left_inj.1 e))
      · have e1 := congrArg (Ideal.Quotient.mk 𝔮) (spec x)
        have e2 := congrArg ρ (hs.2.2 x)
        simp only [map_add, map_one, map_sum, map_mul, map_pow, map_sub, chi_agree 𝔮 s a _ γ hX] at e1 e2
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination e2 - e1
    have := congrFun key i
    simpa [sub_eq_zero] using this
  · have h0 : v.1 ∉ s.S.primes := fun m => by
      obtain ⟨w, hw, e⟩ := hTS v.1 m v.2
      exact hv ⟨w, hw, e.symm⟩
    rw [hs.2.1 h0, familyChart, if_neg hv]
    simp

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

theorem exists_L (s : Seeds D) (l : D.IsLevel A.set s.S)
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
    ∃ 𝔩 : Ideal (PlainUniversalRing O D Unit n), 𝔩.IsPrime ∧ 𝔩 ≤ RingHom.ker ((rootPt O s l h a n).hom O) ∧ 𝔩 ≤ RingHom.ker ((quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc).hom O) ∧
      ∀ᶠ S in far A, conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ 𝔩 := by
  letI : Algebra O R := algebraViaPowerSeriesRing O n T R
  letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
  letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
  haveI : IsCNL R := cnl
  haveI : IsDomain (R ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
  haveI : IsCNL (R ⧸ 𝔮) := CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective
  obtain ⟨hQ, -⟩ := ptQ_pre s l h a n e he T hT hTS γ hγ cnl 𝔮 σ inj keep other hq hX σloc σsurj σY σU σC E z zc hE
  have ev₀ := (root_ev (O := O) s l h a n).1
  have small₀ := (root_ev (O := O) s l h a n).2
  have pl₀ := isPl_rootPt (O := O) s l h a n
  have hptQ : quotientSeriesPoint O s a n (RootBound₂ O s h a n) T γ R 𝔮 E z zc = mkPt D
      (fun x g => MvPowerSeries.C (baseToQuotientHom O n T R 𝔮 (MvPowerSeries.constantCoeff (rootChi O s a n (RootBound₂ O s h a n) x g))))
      (fun x y g => MvPowerSeries.X () * MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (E x y g)))
      (fun v i => MvPowerSeries.C (baseToQuotientHom O n T R 𝔮 (MvPowerSeries.constantCoeff (MvPowerSeries.C (rootCharts O s h a n v i) : RootPowerSeriesRing O n))))
      (fun v x y => MvPowerSeries.X () * MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (trivializingElement z zc v x y))) 0 := by
    unfold quotientSeriesPoint
    congr 1
    · funext x g
      rw [chi_agree 𝔮 s a _ γ hX]
      simp [rootChi]
    · funext v i
      rw [eta_agree s l h a n T (fun w hw => (hT w hw).2.1) hTS γ 𝔮
        (fun w' hw hex => (other w' hw hex).imp fun _ hη => hη.2) hq hX]
      simp
  rw [hptQ] at hQ ⊢
  have hroot : rootPt O s l h a n = mkPt D (rootChi O s a n (RootBound₂ O s h a n))
      (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n)) (fun v i => MvPowerSeries.C (rootCharts O s h a n v i))
      (rootTrivialisingElement O s (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose a n
        (RootBound₂ O s h a n)) 0 := rfl
  rw [hroot] at ev₀ small₀ pl₀ ⊢
  obtain ⟨S', hS'⟩ := hQ.sol
  refine L_core (baseToQuotientHom O n T R 𝔮) (baseToQuotientHom_injective 𝔮 hq) (fun r hr => baseToQuotientHom_mem_maximalIdeal 𝔮 σ σloc σC hr) (fun c => rfl)
    _ _ _ _ (fun x g => by simp [rootChi]) (fun v i => by simp) (fun x y g => by simp [rootEntry]) (fun v x y => by simp [rootTrivialisingElement])
    ev₀ small₀ ⟨s.S, l⟩ pl₀ _ _ (fun x y g => by simp) (fun v x y => by simp) hQ.ev _ ⟨S', hS'⟩ ?_
  intro S v hv x y hxy ex
  have hA : v.1.place ∈ A.set := (S.2.mem _ (S.1.mem_primes.1 hv)).resolve_left v.2
  exact character_parameterSeries_ne a n (RootBound₂ O s h a n) (kind_ne s (h v.1 hA) _) (kind_ne s (h v.1 hA) _) hxy (MvPowerSeries.C_injective ex)

end ArtinAllFieldsProofs.GrowthAtP
end
end
