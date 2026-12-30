import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Separation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Solution
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.SolutionFrame
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


theorem deformationFamily_level (s : Seeds D) (l : D.IsLevel A.set s.S) (T : Finset D.K.Prime)
    (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set) :
    ∀ᶠ S in far A, D.IsLevel A.set S ∧ s.S.set ∪ (⋃ w ∈ T, w.place.prime s.F') ⊆ S.set := by
  have cj := s.galois.conj_mem
  have : (D.F.toSubgroup.subgroupOf s.F'.toSubgroup).FiniteIndex :=
    ⟨by have := s.index; rw [Subgroup.relIndex] at this; rw [this]; exact (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ w ∈ T, ∀ q : s.F'.toSubgroup ⧸ D.F.toSubgroup.subgroupOf s.F'.toSubgroup,
      ∀ᶠ S in far A, ((q.out : s.F'.toSubgroup) : 𝔾 p) • w.place ∈ S.set := by
    intro w hw q
    have hu : ((q.out : s.F'.toSubgroup) : 𝔾 p) • w.place ∈ s.S.set ∪ A.set := (hT w hw).2.1 ⟨_, q.out.2, rfl⟩
    rcases hu with hu | hu
    · exact (far_ge l).mono fun S le => le hu
    · exact (far_ge ((⊥ : A.Level).add hu).2).mono fun S le => le ((⊥ : A.Level).mem_add hu)
  filter_upwards [far_isLevel, far_ge l, (Finset.eventually_all T).2 fun w hw => Filter.eventually_all.2 (key w hw)]
    with S hL hge hall
  refine ⟨hL.1, ?_⟩
  rintro u (hu | hu)
  · exact hge hu
  simp only [Set.mem_iUnion] at hu
  obtain ⟨w, hw, g, hg, rfl⟩ := hu
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (D.F.toSubgroup.subgroupOf s.F'.toSubgroup) ⟨g, hg⟩
  set q : s.F'.toSubgroup ⧸ D.F.toSubgroup.subgroupOf s.F'.toSubgroup := QuotientGroup.mk ⟨g, hg⟩
  have e : g = (q.out : 𝔾 p) * ((h : s.F'.toSubgroup) : 𝔾 p)⁻¹ * (q.out : 𝔾 p)⁻¹ * (q.out : 𝔾 p) := by
    rw [hh]; simp [mul_assoc]
  have m : (q.out : 𝔾 p) * ((h : s.F'.toSubgroup) : 𝔾 p)⁻¹ * (q.out : 𝔾 p)⁻¹ ∈ D.F :=
    cj _ q.out.2 _ (inv_mem (Subgroup.mem_subgroupOf.1 h.2))
  rw [e, mul_smul]
  exact hL.1.stable _ m _ (hall w hw q)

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

theorem deformationFamily_coord_mem_maximalIdeal (s : Seeds D) (l : D.IsLevel A.set s.S)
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
    haveI := cnl
    ∀ i, (deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc).co i ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
  haveI := cnl
  have hf : ∀ x, MvPowerSeries.constantCoeff (fv (O := O) D a n (RootBound₂ O s h a n) x) = 0 := fv_constantCoeff₂ a n _
  have mser : ∀ φ : (MvPowerSeries (Fin n ⊕ Unit) R), φ ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) ↔ MvPowerSeries.constantCoeff φ ∈ maximalIdeal R := fun φ => by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  have memC : ∀ r : R, r ∈ maximalIdeal R → (MvPowerSeries.C r : (MvPowerSeries (Fin n ⊕ Unit) R)) ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun r hr =>
    (mser _).2 (by simpa using hr)
  have memXm : ∀ (j : Fin n ⊕ Unit) (q : (MvPowerSeries (Fin n ⊕ Unit) R)), MvPowerSeries.X j * q ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun j q =>
    (mser _).2 (by simp)
  have notunit : ∀ r : R, ¬ IsUnit (σ r) → r ∈ maximalIdeal R := fun r hr =>
    (IsLocalRing.mem_maximalIdeal _).2 fun hu => hr (hu.map σ)
  have algX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ maximalIdeal R := by
    intro i; apply notunit
    cases i with
    | none => rw [σY, PowerSeries.isUnit_iff_constantCoeff]; simp
    | some xv => rw [σU]; exact not_isUnit_zero
  have algC : ∀ z : R0 O n, MvPowerSeries.constantCoeff z = 0 → algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z) ∈ maximalIdeal R := by
    intro z hz; apply notunit; rw [σC, hz, map_zero]; exact not_isUnit_zero
  have chi1 : ∀ x g, deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g - 1 ∈ maximalIdeal R := by
    intro x g
    obtain ⟨W0, e0⟩ := exists_oneAddPadicPow_eq_one_add_mul (O := O) (kindOf s (a + x.1) g) _ (hf x)
    obtain ⟨W1, e1⟩ := exists_oneAddPadicPow_eq_one_add_mul (O := O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ g)
      (MvPowerSeries.X none : FirstStepSeriesRing O n T) (MvPowerSeries.constantCoeff_X _)
    have eV : ∀ v : T, ∃ W, oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) = 1 + MvPowerSeries.X (some (x, v)) * W :=
      fun v => exists_oneAddPadicPow_eq_one_add_mul _ _ (MvPowerSeries.constantCoeff_X _)
    choose Wv hWv using eV
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    simp only [deformedCharacterImage, deformedCharacter, chr_eq_oneAddPadicPow, e0, e1, hWv, map_mul, map_add, map_one, map_prod]
    simp [(IsLocalRing.residue_eq_zero_iff _).2 (algC _ (hf x)), (IsLocalRing.residue_eq_zero_iff _).2 (algX _)]
  have etaS : ∀ v i, familyChart O s a n (RootBound₂ O s h a n) T γ R v i ∈ maximalIdeal R := by
    intro v i
    by_cases hv : ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F'
    · obtain ⟨η, hη0, hη⟩ := other v.1 v.2 hv
      have spec : ∀ x, deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) =
          1 + ∑ i, familyChart O s a n (RootBound₂ O s h a n) T γ R v i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1 := by
        unfold familyChart; rw [if_pos hv]; exact Classical.epsilon_spec (p := fun η : Fin (n + 1) → R => ∀ x,
          deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) = 1 + ∑ i, η i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1) ⟨η, hη⟩
      obtain ⟨w, hw, ew⟩ := hv
      have hA : v.1.place ∈ A.set := by
        have hm : v.1.place ∈ w.place.prime s.F' := ew ▸ Place.mem_prime_self _ _
        rcases (hT w hw).2.1 hm with h1 | h1
        · exact (l.2 _ h1).resolve_left v.2
        · exact h1
      have inj : Function.Injective fun x => deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1 := fun x y e => by
        by_contra hxy
        exact deformedCharacterImage_frob_ne s h a n T γ 𝔮 hq hX v.1 hA hxy (sub_left_inj.1 e)
      have hz : Matrix.vandermonde (fun x => deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) *ᵥ
          (familyChart O s a n (RootBound₂ O s h a n) T γ R v - η) = 0 := by
        funext x
        have e1 := (spec x).symm.trans (hη x)
        simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.sub_apply, Pi.zero_apply, mul_sub,
          Finset.sum_sub_distrib]
        rw [add_right_inj] at e1
        rw [sub_eq_zero]
        simpa only [mul_comm, deformedCharacterImage] using e1
      have := sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.det_vandermonde_ne_zero_iff).2 inj) hz)
      rw [this]
      exact (IsLocalRing.mem_maximalIdeal _).2 (hη0 i)
    · have e : familyChart O s a n (RootBound₂ O s h a n) T γ R v = 0 := if_neg hv
      rw [e]; exact zero_mem _
  have m1 : ∀ r : R, r - 1 ∈ maximalIdeal R → (MvPowerSeries.C r : (MvPowerSeries (Fin n ⊕ Unit) R)) - 1 ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun r hr => by
    rw [← map_one MvPowerSeries.C, ← map_sub]; exact memC _ hr
  have offX : ∀ q : (MvPowerSeries (Fin n ⊕ Unit) R), MvPowerSeries.constantCoeff q = 0 → q ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun q hq => (mser q).2 (by rw [hq]; exact zero_mem _)
  let χ' : Fin (n + 1) → 𝔾 p → (MvPowerSeries (Fin n ⊕ Unit) R) := fun x g => MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g)
  let E0 : Fin (n + 1) → Fin (n + 1) → 𝔾 p → (MvPowerSeries (Fin n ⊕ Unit) R) := fun x y g => MvPowerSeries.X (.inr ()) * MvPowerSeries.C (E x y g)
  have rEN : ∀ g i k, (rE χ' E0 g - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
    intro g i k
    by_cases hik : i = k
    · subst hik; simp only [rE, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, if_true, χ']
      exact m1 _ (chi1 _ _)
    · apply offX
      simp only [rE, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hik, if_neg hik, sub_zero, E0]
      split_ifs <;> simp
  have mkRN : ∀ g i k, (mkR D χ' E0 g - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
    intro g i k
    unfold mkR
    split_ifs
    · exact rEN _ i k
    · exact rEN _ i k
    · simp
  have dmulN : ∀ (A B : Mat n (MvPowerSeries (Fin n ⊕ Unit) R)), (∀ i k, (A - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R)) → (∀ i k, (B - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R)) →
      ∀ i k, (scaledMul (disc n) (fun j => MvPowerSeries.X (.inl j)) (fun _ => 0) A B - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
    intro A B hA hB i k
    rw [Matrix.sub_apply, dmul_disc_apply]
    by_cases hik : i = k
    · subst hik
      have a1 := hA i i; have b1 := hB i i
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at a1 b1
      rw [if_pos rfl, Matrix.one_apply_eq, show A i i * B i i - 1 = (A i i - 1) * B i i + (B i i - 1) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ a1) b1
    · have a1 := hA i k; have b1 := hB i k
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hik, sub_zero] at a1 b1
      rw [if_neg hik, Matrix.one_apply_ne hik, sub_zero]
      exact add_mem (Ideal.mul_mem_left _ _ b1) (Ideal.mul_mem_right _ _ a1)
  have frmN : ∀ (zz : Fin (n + 1) → Fin (n + 1) → (MvPowerSeries (Fin n ⊕ Unit) R)), (∀ i k, i ≠ k → zz i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R)) →
      ∀ i k, (frm zz - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
    intro zz hz i k
    by_cases hik : i = k
    · subst hik; simp [frm]
    · simp only [frm, Matrix.sub_apply, Matrix.of_apply, if_neg hik, Matrix.one_apply_ne hik, sub_zero]; exact hz i k hik
  have starN : ∀ (c : 𝔾 p) (y : Mat n (MvPowerSeries (Fin n ⊕ Unit) R)), (∀ i k, (y - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R)) → (∀ i, IsUnit (y i i)) →
      ∀ i k, (star D (disc n) (fun j => MvPowerSeries.X (.inl j)) (fun _ => 0) c y - 1) i k ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := by
    intro c y hy hu i k
    by_cases hc : c ∈ D.E.E
    · have : star D (disc n) (fun j => MvPowerSeries.X (.inl j)) (fun _ => 0) c y = y := by unfold LocalAtP.star; rw [if_pos hc]
      rw [this]; exact hy i k
    · rw [star_disc_eq_ity_of_notMem _ hc y hu]
      by_cases hik : i = k
      · subst hik
        have y1 := hy i i
        simp only [Matrix.sub_apply, Matrix.one_apply_eq] at y1
        simp only [ity, Matrix.sub_apply, Matrix.of_apply, if_true, Matrix.one_apply_eq]
        rw [show Ring.inverse (y i i) - 1 = (1 - y i i) * Ring.inverse (y i i) by
          rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (hu i)]]
        exact Ideal.mul_mem_right _ _ (by rw [← neg_sub]; exact neg_mem y1)
      · have y1 := hy k i
        simp only [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hik), sub_zero] at y1
        simp only [ity, Matrix.sub_apply, Matrix.of_apply, if_neg hik, Matrix.one_apply_ne hik, sub_zero]
        exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ y1))
  have unitsF : ∀ (zz : Fin (n + 1) → Fin (n + 1) → (MvPowerSeries (Fin n ⊕ Unit) R)) i, IsUnit (frm zz i i) := fun zz i => by simp [frm]
  have zN : ∀ v i k, i ≠ k → (MvPowerSeries.X (.inr ()) * MvPowerSeries.C (trivializingElement z zc v i k) : (MvPowerSeries (Fin n ⊕ Unit) R)) ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) :=
    fun v i k _ => memXm _ _
  rintro (a | u | ⟨g, i, k⟩)
  · cases a with
    | loc a =>
      cases a with
      | par a =>
        cases a with
        | w => simp [Pl.co, Sol.co, Loc.co, Par.co, deformationFamily, mkPt]
        | δ v g i => simpa [Pl.co, Sol.co, Loc.co, Par.co, deformationFamily, mkPt] using m1 _ (chi1 i g.1.1)
      | t j => simpa [Pl.co, Sol.co, Loc.co, deformationFamily, mkPt] using memXm (.inl j) 1
      | c v g a =>
        cases a with
        | y i k =>
          by_cases hik : i = k
          · subst hik; simpa [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, deformationFamily, mkPt] using m1 _ (chi1 i g.1.1)
          · simp [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, deformationFamily, mkPt, hik]
        | e j => simp [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, deformationFamily, mkPt]
    | x g a =>
      cases a with
      | y i k => simpa [Pl.co, Sol.co, ElementCoordinate.val, deformationFamily, mkPt] using mkRN g.1 i k
      | e j => simp [Pl.co, Sol.co, ElementCoordinate.val, deformationFamily, mkPt]
    | η v i => simpa [Pl.co, Sol.co, deformationFamily, mkPt] using memC _ (etaS v i)
    | j v a =>
      cases a with
      | y i k =>
        simpa [Pl.co, Sol.co, ElementCoordinate.val, deformationFamily, mkPt] using dmulN _ _ (mkRN (carry D v))
          (starN (carry D v) _ (frmN _ (zN (base D v))) (unitsF _)) i k
      | e j => simp [Pl.co, Sol.co, ElementCoordinate.val, deformationFamily, mkPt]
  · simp [Pl.co, deformationFamily, mkPt]
  · simpa [Pl.co, deformationFamily, mkPt] using mkRN g i k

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


theorem deformationFamily_isLocalHom_algebraMap (n : ℕ) (T : Finset D.K.Prime) (R : Type) [CommRing R] [Nontrivial R] [Algebra (FirstStepSeriesRing O n T) R] :
    letI : Algebra O R := algebraViaPowerSeriesRing O n T R
    IsLocalHom (algebraMap O (MvPowerSeries (Fin n ⊕ Unit) R)) := by
  let _ : Algebra O R := algebraViaPowerSeriesRing O n T R
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have h0 : algebraMap O (ResidueField O) a = 0 :=
    (IsLocalRing.residue_eq_zero_iff a).2 ((mem_maximalIdeal _).2 hna)
  have e1 : algebraMap O R a = algebraMap (FirstStepSeriesRing O n T) R (algebraMap O (FirstStepSeriesRing O n T) a) := rfl
  rw [MvPowerSeries.algebraMap_apply, e1, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, h0] at ha
  simp at ha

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


theorem comm_of_cob {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (A B : Mat n R)
    (h : ∀ i k, i ≠ k → ∃ c, A i k = c * (A k k - A i i) ∧ B i k = c * (B k k - B i i)) :
    scaledMul (disc n) t (fun _ => 0) A B = scaledMul (disc n) t (fun _ => 0) B A := by
  ext i k
  rw [dmul_disc_apply, dmul_disc_apply]
  split_ifs with hik
  · ring
  · obtain ⟨c, hA, hB⟩ := h i k hik
    rw [hA, hB]; ring

theorem comm_of_one {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (A B : Mat n R)
    (hd : ∀ i, A i i = 1) (ho : ∀ i k, i ≠ k → A i k = 0) :
    scaledMul (disc n) t (fun _ => 0) A B = scaledMul (disc n) t (fun _ => 0) B A := by
  ext i k
  rw [dmul_disc_apply, dmul_disc_apply]
  split_ifs with hik
  · ring
  · rw [hd, hd, ho i k hik]; ring


end ArtinAllFieldsProofs.GrowthAtP
end
end
