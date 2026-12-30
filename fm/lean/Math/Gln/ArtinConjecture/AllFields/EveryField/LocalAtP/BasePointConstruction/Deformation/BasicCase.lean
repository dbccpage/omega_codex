import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Solution
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Separation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Commutation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.LocalBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.ChoiceOfPrimes
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic.Basis
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

set_option maxHeartbeats 800000 in
theorem isPl_deformationFamily (s : Seeds D) (l : D.IsLevel A.set s.S)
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
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) (S : D.K.Lev) (hS : D.IsLevel A.set S) (hSS : s.S.set ∪ (⋃ w ∈ T, w.place.prime s.F') ⊆ S.set) :
    IsPlainSolution (disc n) D.F (MvPowerSeries (Fin n ⊕ Unit) R) S (deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc) := by
  have hf : ∀ x, MvPowerSeries.constantCoeff (fv (O := O) D a n (RootBound₂ O s h a n) x) = 0 := fv_constantCoeff₂ a n _
  have hFF : ∀ g ∈ D.F ⊓ D.E.E, g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E := fun g hg => ⟨s.galois.le hg.1, hg.2⟩
  let χ' : Fin (n + 1) → 𝔾 p → (MvPowerSeries (Fin n ⊕ Unit) R) := fun x g => MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g)
  let E0 : Fin (n + 1) → Fin (n + 1) → 𝔾 p → (MvPowerSeries (Fin n ⊕ Unit) R) := fun x y g => MvPowerSeries.X (.inr ()) * MvPowerSeries.C (E x y g)
  let E' : Fin (n + 1) → Fin (n + 1) → 𝔾 p → (MvPowerSeries (Fin n ⊕ Unit) R) := fun x y g => if x = y then 0 else E0 x y g
  let η' : TamePrime D.K → Fin (n + 1) → (MvPowerSeries (Fin n ⊕ Unit) R) := fun v i => MvPowerSeries.C (familyChart O s a n (RootBound₂ O s h a n) T γ R v i)
  let z' : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → (MvPowerSeries (Fin n ⊕ Unit) R) := fun v x y => MvPowerSeries.X (.inr ()) * MvPowerSeries.C (trivializingElement z zc v x y)
  let t' : Fin n → (MvPowerSeries (Fin n ⊕ Unit) R) := fun j => MvPowerSeries.X (.inl j)
  have hrE : ∀ g, rE χ' E0 g = rE χ' E' g := fun g => by
    ext x y
    simp only [rE, Matrix.of_apply]
    by_cases h1 : x = y
    · simp only [h1, if_true]
    · have h3 : y ≠ x := Ne.symm h1
      simp only [h1, h3, E', if_false]
  have hR : mkR D χ' E0 = mkR D χ' E' := by funext g; simp only [mkR, hrE]
  have eq : (deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc) = mkPt D χ' E' η' z' t' := by
    show mkPt D χ' E0 η' z' t' = _
    unfold mkPt; rw [hR]
  rw [eq]
  have one : ∀ x, χ' x 1 = 1 := fun x => by
    simp only [χ', deformedCharacterImage, deformedCharacter_one s a n _ hf T γ hγ x, map_one]
  have e1 : ∀ x y, E' x y 1 = 0 := fun x y => by
    by_cases hxy : x = y
    · simp [E', hxy]
    · simp [E', E0, hxy, (hE x y hxy).1]
  have mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, χ' x (g * k) = χ' x g * χ' x k := fun x g hg k hk => by
    simp only [χ', deformedCharacterImage, deformedCharacter_mul s a n _ hf T γ hγ x (hFF g hg) (hFF k hk), map_mul]
  have anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ' x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ' x g = 1 := fun x g hg => by
    simp only [χ', deformedCharacterImage, ← map_mul, deformedCharacter_conj_mul_self s a n _ hf T γ hγ x (hFF g hg), map_one]
  have coc : ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E' x y (g * k) = χ' x g * E' x y k + E' x y g * χ' y k :=
    fun x y hxy g hg k hk => by
      have ne : x ≠ y := hxy.ne
      simp only [E', E0, χ', deformedCharacterImage, if_neg ne, (hE x y ne).2.1 g hg k hk, map_add, map_mul]
      ring
  have ch := DeformedCharacterContinuity.char s a hf (fun w m => (hT w m).2.2) hγ (algebraMap (FirstStepSeriesRing O n T) R) (fun x u => by simpa [σC, hf x] using u.map σ)
    fun i => le_maximalIdeal Ideal.IsPrime.ne_top' (hX i)
  have : IsCNL (MvPowerSeries (Fin n ⊕ Unit) R) := {}
  have : IsLocalHom (MvPowerSeries.C : R →+* MvPowerSeries (Fin n ⊕ Unit) R) := ⟨fun r u => by simpa using u.map MvPowerSeries.constantCoeff⟩
  obtain ⟨cont, contD⟩ := DeformedCharacterContinuity.cont (D := D) (χ := χ') (E := E') (fun x => isCont_map MvPowerSeries.C (DeformedCharacterContinuity.cont_k (ch x).1)) fun x y ne => by
    simp only [E', if_neg ne]
    exact (isCont_map (MvPowerSeries.C : R →+* MvPowerSeries (Fin n ⊕ Unit) R) (hE x y ne).2.2.1).map (.mulLeft _ _)
  have antiHom : ∀ {Q : Set (Place p)} {γ0 : 𝔾 p → ℤ_[p]}, IsAnti D s.F' Q γ0 → Q ⊆ S.set →
      (fun g : D.K.G => γ0 g) ∈ S.homs ℤ_[p] := fun a hQ =>
    S.mem_homs_padic.2 ⟨fun g k => a.add _ (hFF _ (mem_inf_subgroups g)) _ (hFF _ (mem_inf_subgroups k)),
      a.cont.comp_continuous continuous_subtype_val fun g => hFF _ (mem_inf_subgroups g),
      fun w hw g hI => a.unr w (fun h => hw (h.elim (fun h => S.isLevel.pPlaces_subset h) fun h => hQ h)) g (hFF _ (mem_inf_subgroups g)) hI⟩
  have tors : ∀ (v : WildPrime D.K) (g : Dec v.1) x, ↑g ∈ Tors v.1 → χ' x g.1.1 = 1 := by
    intro v g x hg
    have z0 : ∀ {Q : Set (Place p)} {γ0 : 𝔾 p → ℤ_[p]}, IsAnti D s.F' Q γ0 → Q ⊆ S.set → γ0 g.1.1 = 0 :=
      fun a hQ => MC.TupleFiniteness.CyclicFiniteness.homs_tors (antiHom a hQ) v.2 hg
    have k0 : kindOf s (a + x.1) g.1.1 = 0 := by
      unfold kindOf; split_ifs
      exacts [z0 s.anti' fun u hu => hSS (.inl hu), z0 s.anti (Set.empty_subset _)]
    simp only [χ', deformedCharacterImage, deformedCharacter_eq_one_of_eq_zero s a n _ hf T γ x k0 (z0 s.anti₁ (Set.empty_subset _))
      (fun w hw => z0 (hγ w hw) fun u hu => hSS (.inr hu)), map_one]
  have mkR_eq : ∀ g ∈ D.F ⊓ D.E.E, mkR D χ' E' g = rE χ' E' g := fun g hg => by
    have h1 : g ∈ D.F := hg.1
    have h2 : g ∈ D.E.E := hg.2
    unfold mkR; rw [if_pos h1, if_pos h2]
  have orb : ∀ {K : Subgroup (𝔾 p)} {u w : Place p}, u ∈ w.prime K → u.prime K = w.prime K := by
    rintro K u w ⟨g, hg, rfl⟩
    ext v; constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k * g, mul_mem hk hg, mul_smul _ _ _⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k * g⁻¹, mul_mem hk (inv_mem hg), by rw [mul_smul, inv_smul_smul]⟩
  have offT : ∀ v : TamePrime D.K, ¬ (∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F') →
      v.1.place ∉ pPlaces p ∪ (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F') := by
    intro v hv
    rintro (h | h | h)
    · exact v.2 h
    · obtain ⟨w, hw, e⟩ := hTS v.1 (s.S.mem_primes.2 h) v.2; exact hv ⟨w, hw, e.symm⟩
    · simp only [Set.mem_iUnion] at h; obtain ⟨w, hw, hm⟩ := h; exact hv ⟨w, hw, orb hm⟩
  have hτI : ∀ v : TamePrime D.K, (tau v.1 : 𝔾 p) ∈ v.1.place.I := fun v => (isTau_tau v.2).1.1.1
  have unr : ∀ g ∈ inertiaOff D.K.G S.set, mkR D χ' E' g = 1 := by
    rintro g ⟨w, hwS, hwI⟩
    have hw : w ∉ pPlaces p ∪ (s.S.set ∪ ⋃ v ∈ T, v.place.prime s.F') := fun h =>
      hwS (h.elim (fun h => S.isLevel.pPlaces_subset h) fun h => hSS h)
    have hg' : g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ v ∈ T, v.place.prime s.F') := ⟨w, fun h => hw (.inr h), hwI⟩
    rw [mkR_eq g (mem_inf_subgroups g)]
    ext x y
    simp only [rE, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : x = y
    · subst h1; simp only [if_true, χ', deformedCharacterImage, deformedCharacter_eq_one_of_mem_inertia s a n _ hf T γ hγ x (hFF _ (mem_inf_subgroups g)) hw hwI, map_one]
    · have h3 : y ≠ x := Ne.symm h1
      by_cases h2 : x < y
      · simp [h1, h2, E', E0, (hE x y h1).2.2.2.1 g hg']
      · simp [h1, h2, h3, E', E0, (hE y x h3).2.2.2.2.1 g hg']
  have triv : ∀ v : WildPrime D.K, base D v = v → ∀ (g : Dec v.1) x y, x ≠ y → mkR D χ' E' g.1.1 x y = z' v x y * (χ' y g.1.1 - χ' x g.1.1) := by
    intro v _ g x y hxy
    rw [mkR_eq _ (mem_inf_subgroups g.1)]
    simp only [rE, Matrix.of_apply, if_neg hxy, z', trivializingElement]
    by_cases h2 : x < y
    · have e := (hE x y hxy).2.2.2.2.2.1 v g
      simp only [if_pos h2, E', E0, if_neg hxy, χ', deformedCharacterImage]
      rw [e]; simp only [map_mul, map_sub]; ring
    · have h3 : y ≠ x := Ne.symm hxy
      have e := congrArg (MvPowerSeries.C : R →+* (MvPowerSeries (Fin n ⊕ Unit) R)) ((hE y x h3).2.2.2.2.2.2.1 v g)
      simp only [map_mul, map_sub] at e
      simp only [if_neg h2, E', E0, if_neg h3, χ', deformedCharacterImage, map_neg]
      linear_combination (-(MvPowerSeries.X (.inr ()) : (MvPowerSeries (Fin n ⊕ Unit) R))) * e
  have chartD : ∀ (v : TamePrime D.K) x, χ' x (tau v.1) = 1 + ∑ i, η' v i * (χ' x (frob v.1) - 1) ^ i.1 := by
    intro v x
    by_cases hv : ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F'
    · obtain ⟨η, -, hη⟩ := other v.1 v.2 hv
      have spec : ∀ x, deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) =
          1 + ∑ i, familyChart O s a n (RootBound₂ O s h a n) T γ R v i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1 := by
        unfold familyChart; rw [if_pos hv]; exact Classical.epsilon_spec (p := fun η : Fin (n + 1) → R => ∀ x,
          deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (tau v.1) = 1 + ∑ i, η i * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1) - 1) ^ i.1) ⟨η, hη⟩
      simp only [χ', η']
      rw [spec x]
      simp only [map_add, map_one, map_sum, map_mul, map_pow, map_sub]
    · have e : familyChart O s a n (RootBound₂ O s h a n) T γ R v = 0 := if_neg hv
      simp only [χ', η', e, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, deformedCharacterImage,
        deformedCharacter_eq_one_of_mem_inertia s a n _ hf T γ hγ x (hFF _ (mem_inf_subgroups _)) (offT v hv) (hτI v), map_one]
  have comm : ∀ v : TamePrime D.K, v.1 ∈ S.primes → scaledMul (disc n) t' (fun _ => 0) (mkR D χ' E' (tau v.1)) (mkR D χ' E' (frob v.1)) =
      scaledMul (disc n) t' (fun _ => 0) (mkR D χ' E' (frob v.1)) (mkR D χ' E' (tau v.1)) := by
    intro v _
    rw [mkR_eq _ (mem_inf_subgroups (tau v.1)), mkR_eq _ (mem_inf_subgroups (frob v.1))]
    by_cases hv : ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F'
    · refine comm_of_cob _ _ _ fun i k hik => ?_
      let gτ : Dec v.1 := ⟨tau v.1, Place.I_le_D _ (hτI v)⟩
      let gφ : Dec v.1 := ⟨frob v.1, (isFrob_frob v.1).mem_D⟩
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · obtain ⟨c, hc⟩ := (hE i k hik).2.2.2.2.2.2.2.1 v.1 v.2 hv
        have cτ : E i k (tau v.1) = c * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (tau v.1) - deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (tau v.1)) := hc gτ
        have cφ : E i k (frob v.1) = c * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (frob v.1) - deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (frob v.1)) := hc gφ
        refine ⟨MvPowerSeries.X (.inr ()) * MvPowerSeries.C c, ?_, ?_⟩
        · simp only [rE, Matrix.of_apply, if_neg hik, if_pos hlt, if_true, E', E0, χ', cτ, map_mul, map_sub]; ring
        · simp only [rE, Matrix.of_apply, if_neg hik, if_pos hlt, if_true, E', E0, χ', cφ, map_mul, map_sub]; ring
      · have hki : k ≠ i := Ne.symm hik
        have hnl : ¬ i < k := not_lt.2 hgt.le
        obtain ⟨c, hc⟩ := (hE k i hki).2.2.2.2.2.2.2.2.1 v.1 v.2 hv
        have c0τ : E k i (complexConjugation p * (tau v.1 : 𝔾 p) * (complexConjugation p)⁻¹) * deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (tau v.1) * deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (tau v.1) = c * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (tau v.1) - deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (tau v.1)) := hc gτ
        have c0φ : E k i (complexConjugation p * (frob v.1 : 𝔾 p) * (complexConjugation p)⁻¹) * deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (frob v.1) * deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (frob v.1) = c * (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R k (frob v.1) - deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R i (frob v.1)) := hc gφ
        have cτ := congrArg (MvPowerSeries.C : R →+* (MvPowerSeries (Fin n ⊕ Unit) R)) c0τ
        have cφ := congrArg (MvPowerSeries.C : R →+* (MvPowerSeries (Fin n ⊕ Unit) R)) c0φ
        simp only [map_mul, map_sub] at cτ cφ
        refine ⟨-(MvPowerSeries.X (.inr ()) * MvPowerSeries.C c), ?_, ?_⟩
        · simp only [rE, Matrix.of_apply, if_neg hik, if_neg hnl, if_true, E', E0, if_neg hki, χ']
          linear_combination (-(MvPowerSeries.X (.inr ()) : (MvPowerSeries (Fin n ⊕ Unit) R))) * cτ
        · simp only [rE, Matrix.of_apply, if_neg hik, if_neg hnl, if_true, E', E0, if_neg hki, χ']
          linear_combination (-(MvPowerSeries.X (.inr ()) : (MvPowerSeries (Fin n ⊕ Unit) R))) * cφ
    · have hw := offT v hv
      have hoff : (tau v.1 : ↥D.K.G) ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F') :=
        ⟨v.1.place, fun h => hw (.inr h), hτI v⟩
      refine comm_of_one _ _ _ (fun i => ?_) fun i k hik => ?_
      · simp only [rE, Matrix.of_apply, if_true, χ', deformedCharacterImage, deformedCharacter_eq_one_of_mem_inertia s a n _ hf T γ hγ i (hFF _ (mem_inf_subgroups _)) hw (hτI v), map_one]
      · by_cases hlt : i < k
        · simp [rE, hik, hlt, E', E0, (hE i k hik).2.2.2.1 _ hoff]
        · simp [rE, hik, hlt, Ne.symm hik, E', E0, (hE k i (Ne.symm hik)).2.2.2.2.1 _ hoff]
  have sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → ∀ x y, x ≠ y → χ' x (frob v.1) ≠ χ' y (frob v.1) := by
    intro v hv x y hxy heq
    have hA : v.1.place ∈ A.set := (hS.2 _ (S.mem_primes.1 hv)).resolve_left v.2
    obtain ⟨h1, h2, -⟩ := h v.1 hA
    have hk : ∀ m, kindOf s m (frob v.1) ≠ 0 := fun m => by unfold kindOf; split_ifs; exacts [h2, h1]
    have e1 := congrArg MvPowerSeries.constantCoeff heq
    simp only [χ', MvPowerSeries.constantCoeff_C] at e1
    have hI : Ideal.map (algebraMap (FirstStepSeriesRing O n T) R) (Ideal.span (Set.range MvPowerSeries.X)) ≤ 𝔮 := by
      rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i
    let φq : FirstStepSeriesRing O n T ⧸ Ideal.span (Set.range MvPowerSeries.X) →+* R ⧸ 𝔮 :=
      Ideal.quotientMap 𝔮 (algebraMap (FirstStepSeriesRing O n T) R) (Ideal.map_le_iff_le_comap.1 hI)
    have key : ∀ x, Ideal.Quotient.mk 𝔮 (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v.1)) =
        Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n (RootBound₂ O s h a n) x)))) :=
      fun x => by
        have := congrArg φq (mk_deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob v.1))
        simpa [φq, Ideal.quotientMap_mk, deformedCharacterImage] using this
    have e2 := Ideal.Quotient.eq.1 ((key x).symm.trans ((congrArg _ e1).trans (key y)))
    have e3 : chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n (RootBound₂ O s h a n) x) -
        chr O (kindOf s (a + y.1) (frob v.1)) (fv D a n (RootBound₂ O s h a n) y) ∈ 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) :=
      Ideal.mem_comap.2 (by simpa [map_sub] using e2)
    rw [hq, Ideal.mem_bot, sub_eq_zero] at e3
    exact chr_ne a n _ hxy (hk _) (hk _) e3
  have ηz : ∀ v : TamePrime D.K, v.1 ∉ S.primes → η' v = 0 := fun v hv => by
    have : ¬ ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F' := by
      rintro ⟨w, hw, e⟩
      refine hv (S.mem_primes.2 (hSS (Or.inr ?_)))
      simp only [Set.mem_iUnion]
      exact ⟨w, hw, e ▸ Place.mem_prime_self _ _⟩
    funext i; simp [η', familyChart, this]
  exact isPl_mkPt S χ' E' η' z' t' one e1 mul anti coc cont contD tors unr triv chartD comm sep ηz

end ArtinAllFieldsProofs.GrowthAtP
