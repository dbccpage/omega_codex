import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.ClosedVanishingLocus
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
section
namespace FermatProofs.S_Ideal_exists_forall_iff_map_eq_bot_of_forall_away

set_option autoImplicit false
universe u

namespace IdealCutAux

theorem eq_zero_of_forall_pow_mul_eq_zero {A' : Type u} [CommRing A'] {N : ℕ} (s : Fin N → A')
    (hs : Ideal.span (Set.range s) = ⊤) (x : A') (h : ∀ k, ∃ n : ℕ, s k ^ n * x = 0) : x = 0 := by
  classical
  choose n hn using h
  let m : ℕ := Finset.univ.sup n
  have hm : ∀ k, s k ^ m * x = 0 := by
    intro k
    have hk : n k ≤ m := Finset.le_sup (Finset.mem_univ k)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd, pow_add, mul_comm (s k ^ n k), mul_assoc, hn k, mul_zero]
  have htop : Ideal.span (Set.range fun k => s k ^ m) = ⊤ := by
    have := Ideal.span_pow_eq_top (Set.range s) hs m
    rwa [← Set.range_comp] at this
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htop.symm ▸ Submodule.mem_top : (1 : A') ∈ Ideal.span (Set.range fun k => s k ^ m))
  calc x = (∑ k, c k * s k ^ m) * x := by rw [hc, one_mul]
    _ = ∑ k, c k * (s k ^ m * x) := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ = 0 := by simp only [hm, mul_zero, Finset.sum_const_zero]

end IdealCutAux

theorem IdealCutAux.finite_case
    (A : Type u) [CommRing A]
    (P : ∀ (A' : Type u) [CommRing A'], (A →+* A') → Prop)
    (hPmap : ∀ (A' A'' : Type u) [CommRing A'] [CommRing A''] (χ : A' →+* A'') (φ : A →+* A'),
      P A' φ → P A'' (χ.comp φ))
    (hLocalizationImageSubalgebra : ∀ (A' : Type u) [CommRing A'] (φ : A →+* A') (κ : Type u) (s : κ → A'),
      Ideal.span (Set.range s) = ⊤ →
      (∀ k, P (Localization.Away (s k)) ((algebraMap A' (Localization.Away (s k))).comp φ)) → P A' φ)
    (N : ℕ) (r : Fin N → A) (hr : Ideal.span (Set.range r) = ⊤)
    (K : ∀ i : Fin N, Ideal (Localization.Away (r i)))
    (hK : ∀ (i : Fin N) (A' : Type u) [CommRing A'] (χ : Localization.Away (r i) →+* A'),
      P A' (χ.comp (algebraMap A (Localization.Away (r i)))) ↔ Ideal.map χ (K i) = ⊥) :
    ∃ I : Ideal A, ∀ (A' : Type u) [CommRing A'] (φ : A →+* A'), P A' φ ↔ Ideal.map φ I = ⊥ := by
  classical

  let L : ∀ i : Fin N, Type u := fun i => Localization.Away (r i)
  let lam : ∀ i : Fin N, A →+* Localization.Away (r i) := fun i => algebraMap A (Localization.Away (r i))

  let I : Ideal A := ⨅ i, (K i).comap (lam i)
  have hI : ∀ a : A, a ∈ I ↔ ∀ i, lam i a ∈ K i := by
    intro a; simp only [I, Ideal.mem_iInf, Ideal.mem_comap]

  have compat : ∀ (i j : Fin N) (a : A), lam i a ∈ K i → ∃ m : ℕ, lam j (r i ^ m * a) ∈ K j := by
    intro i j a ha

    let Q := Localization.Away (r j) ⧸ K j
    let π : Localization.Away (r j) →+* Q := Ideal.Quotient.mk (K j)
    have hP1 : P Q (π.comp (lam j)) := (hK j Q π).2 (by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker])

    let Qi := Localization.Away (π (lam j (r i)))
    let ψ : A →+* Qi := (algebraMap Q Qi).comp (π.comp (lam j))
    have hP2 : P Qi ψ := hPmap Q Qi (algebraMap Q Qi) _ hP1
    have hunit : IsUnit (ψ (r i)) := IsLocalization.Away.algebraMap_isUnit (π (lam j (r i)))

    let χ : Localization.Away (r i) →+* Qi := IsLocalization.Away.lift (r i) hunit
    have hχ : χ.comp (lam i) = ψ := IsLocalization.Away.lift_comp (r i) hunit
    have hP3 : P Qi (χ.comp (lam i)) := by rw [hχ]; exact hP2
    have hKi : Ideal.map χ (K i) = ⊥ := (hK i Qi χ).1 hP3
    have h0 : ψ a = 0 := by
      rw [← hχ, RingHom.comp_apply]
      have : χ (lam i a) ∈ Ideal.map χ (K i) := Ideal.mem_map_of_mem _ ha
      rwa [hKi, Ideal.mem_bot] at this

    obtain ⟨⟨c, hc⟩, hca⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π (lam j (r i)))) Qi _).1 h0
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hc
    refine ⟨m, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_mul, map_pow]
    exact hca

  have sat : ∀ (i : Fin N) (a : A), lam i a ∈ K i → ∃ m : ℕ, r i ^ m * a ∈ I := by
    intro i a ha
    choose m hm using fun j => compat i j a ha
    refine ⟨Finset.univ.sup m, (hI _).2 fun j => ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) (Finset.mem_univ j))
    rw [hd, add_comm, pow_add, mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (hm j)

  have desc : ∀ i, Ideal.map (lam i) I = K i := by
    intro i
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha; exact (hI a).1 ha i
    · intro k hk
      obtain ⟨⟨a, s⟩, hks⟩ := IsLocalization.surj (Submonoid.powers (r i)) k
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
      have ha : lam i a ∈ K i := by
        rw [← hks]; exact Ideal.mul_mem_right _ _ hk
      obtain ⟨m, hm⟩ := sat i a ha

      have hu : IsUnit (lam i (r i ^ (m + n))) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (r i)).pow _
      obtain ⟨u, hu'⟩ := hu
      have hks' : k * lam i (r i ^ n) = lam i a := by rw [hn]; exact hks
      have e1 : lam i (r i ^ m * a) = k * ↑u := by
        rw [hu', map_mul, ← hks', pow_add, map_mul]; ring
      have hk' : k = lam i (r i ^ m * a) * ↑u⁻¹ := by
        rw [e1, mul_assoc, Units.mul_inv, mul_one]
      rw [hk']
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hm)
  refine ⟨I, fun A' _ φ => ?_⟩

  have fact : ∀ i, ∃ χ : Localization.Away (r i) →+* Localization.Away (φ (r i)),
      χ.comp (lam i) = (algebraMap A' (Localization.Away (φ (r i)))).comp φ := fun i =>
    ⟨IsLocalization.Away.lift (r i) (g := (algebraMap A' (Localization.Away (φ (r i)))).comp φ)
      (IsLocalization.Away.algebraMap_isUnit (φ (r i))), IsLocalization.Away.lift_comp _ _⟩
  have hspan : Ideal.span (Set.range fun k => φ (r k)) = ⊤ := by
    have := congrArg (Ideal.map φ) hr
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
  constructor
  ·
    intro hP
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    rw [RingHom.mem_ker]
    apply eq_zero_of_forall_pow_mul_eq_zero (fun k => φ (r k)) hspan
    intro k
    obtain ⟨χ, hχ⟩ := fact k
    have hPk : P _ (χ.comp (lam k)) := by rw [hχ]; exact hPmap _ _ _ _ hP
    have hKk := (hK k _ χ).1 hPk
    have h0 : (algebraMap A' (Localization.Away (φ (r k)))) (φ a) = 0 := by
      have : χ (lam k a) ∈ Ideal.map χ (K k) := Ideal.mem_map_of_mem _ ((hI a).1 ha k)
      rw [hKk, Ideal.mem_bot] at this
      rw [← RingHom.comp_apply, ← hχ, RingHom.comp_apply]; exact this
    obtain ⟨⟨c, hc⟩, hca⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ (r k))) _ _).1 h0
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hc
    exact ⟨n, hca⟩
  ·
    intro hIφ
    have hspan' : Ideal.span (Set.range fun k : ULift.{u} (Fin N) => φ (r k.down)) = ⊤ := by
      have : (fun k : ULift.{u} (Fin N) => φ (r k.down)) = (fun k => φ (r k)) ∘ ULift.down := rfl
      rw [this, ULift.down_surjective.range_comp]; exact hspan
    apply hLocalizationImageSubalgebra A' φ (ULift.{u} (Fin N)) (fun k => φ (r k.down)) hspan'
    intro k'
    obtain ⟨k⟩ := k'
    obtain ⟨χ, hχ⟩ := fact k
    show P _ ((algebraMap A' (Localization.Away (φ (r k)))).comp φ)
    rw [← hχ]
    apply (hK k _ χ).2
    rw [← desc k, Ideal.map_map, hχ, ← Ideal.map_map, hIφ, Ideal.map_bot]

open IdealCutAux in
theorem solution
    (A : Type u) [CommRing A]
    (P : ∀ (A' : Type u) [CommRing A'], (A →+* A') → Prop)
    (hPmap : ∀ (A' A'' : Type u) [CommRing A'] [CommRing A''] (χ : A' →+* A'') (φ : A →+* A'),
      P A' φ → P A'' (χ.comp φ))
    (hLocalizationImageSubalgebra : ∀ (A' : Type u) [CommRing A'] (φ : A →+* A') (κ : Type u) (s : κ → A'),
      Ideal.span (Set.range s) = ⊤ →
      (∀ k, P (Localization.Away (s k)) ((algebraMap A' (Localization.Away (s k))).comp φ)) → P A' φ)
    (κ : Type u) (r : κ → A) (hr : Ideal.span (Set.range r) = ⊤)
    (K : ∀ i : κ, Ideal (Localization.Away (r i)))
    (hK : ∀ (i : κ) (A' : Type u) [CommRing A'] (χ : Localization.Away (r i) →+* A'),
      P A' (χ.comp (algebraMap A (Localization.Away (r i)))) ↔ Ideal.map χ (K i) = ⊥) :
    ∃ I : Ideal A, ∀ (A' : Type u) [CommRing A'] (φ : A →+* A'), P A' φ ↔ Ideal.map φ I = ⊥ := by
  classical

  have h1 : (1 : A) ∈ Ideal.span (Set.range r) := by rw [hr]; trivial
  obtain ⟨T, hTsub, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  have hpre : ∀ t : T, ∃ i : κ, r i = t := fun t => hTsub t.2
  choose idx hidx using hpre
  let N := T.card
  let e : Fin N → κ := fun k => idx (T.equivFin.symm k)
  have he : Ideal.span (Set.range fun k => r (e k)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrange : Set.range (fun k => r (e k)) = (T : Set A) := by
      ext a
      constructor
      · rintro ⟨k, rfl⟩; show r (idx (T.equivFin.symm k)) ∈ (T : Set A); rw [hidx]; exact (T.equivFin.symm k).2
      · intro ha; exact ⟨T.equivFin ⟨a, ha⟩, by simp [e, hidx]⟩
    rw [hrange]; exact h1T
  exact IdealCutAux.finite_case A P hPmap hLocalizationImageSubalgebra N (fun k => r (e k)) he (fun k => K (e k)) (fun k => hK (e k))
end S_Ideal_exists_forall_iff_map_eq_bot_of_forall_away
end FermatProofs
end
section

set_option autoImplicit false
universe u

theorem Ideal.exists_forall_iff_map_eq_bot_of_forall_away
    (A : Type u) [CommRing A]
    (P : ∀ (A' : Type u) [CommRing A'], (A →+* A') → Prop)
    (hPmap : ∀ (A' A'' : Type u) [CommRing A'] [CommRing A''] (χ : A' →+* A'') (φ : A →+* A'),
      P A' φ → P A'' (χ.comp φ))
    (hLocalizationImageSubalgebra : ∀ (A' : Type u) [CommRing A'] (φ : A →+* A') (κ : Type u) (s : κ → A'),
      Ideal.span (Set.range s) = ⊤ →
      (∀ k, P (Localization.Away (s k)) ((algebraMap A' (Localization.Away (s k))).comp φ)) → P A' φ)
    (κ : Type u) (r : κ → A) (hr : Ideal.span (Set.range r) = ⊤)
    (K : ∀ i : κ, Ideal (Localization.Away (r i)))
    (hK : ∀ (i : κ) (A' : Type u) [CommRing A'] (χ : Localization.Away (r i) →+* A'),
      P A' (χ.comp (algebraMap A (Localization.Away (r i)))) ↔ Ideal.map χ (K i) = ⊥) :
    ∃ I : Ideal A, ∀ (A' : Type u) [CommRing A'] (φ : A →+* A'), P A' φ ↔ Ideal.map φ I = ⊥ := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_forall_iff_map_eq_bot_of_forall_away.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_forall_factors_iff_of_idealCut

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

namespace IdealCutUniqueness

theorem ideal_eq_of_forall_map_eq_bot_iff {B : Type u} [CommRing B] (J₁ J₂ : Ideal B)
    (h : ∀ (A : Type u) [CommRing A] (φ : B →+* A), Ideal.map φ J₁ = ⊥ ↔ Ideal.map φ J₂ = ⊥) : J₁ = J₂ := by
  apply le_antisymm
  · have h2 : Ideal.map (Ideal.Quotient.mk J₂) J₂ = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    have h1 := (h _ (Ideal.Quotient.mk J₂)).mpr h2
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h1
    exact h1
  · have h1 : Ideal.map (Ideal.Quotient.mk J₁) J₁ = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    have h2 := (h _ (Ideal.Quotient.mk J₁)).mp h1
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h2
    exact h2

theorem specMap_ofHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (χ : B →+* C) :
    Spec.map (CommRingCat.ofHom (χ.comp φ)) = Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

end IdealCutUniqueness

open IdealCutUniqueness in
theorem solution
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)

    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))

    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)

    (hQcut : ∀ (U : H.Opens) (hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by
  classical

  have cut : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H), ∃ I : Ideal A,
      ∀ (A' : Type u) [CommRing A'] (φ : A →+* A'), Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u) ↔ Ideal.map φ I = ⊥ := by
    intro A _ u

    have hx : ∀ x : ↥(Spec (CommRingCat.of A)), ∃ (U : H.affineOpens) (r : A),
        x ∈ PrimeSpectrum.basicOpen r ∧ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ⊆ u.base ⁻¹' (U : Set H) := by
      intro x
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        H.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (u.base x)) isOpen_univ
      have hopen : IsOpen (u.base ⁻¹' (U : Set H)) := U.isOpen.preimage u.base.hom.continuous
      obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (show x ∈ u.base ⁻¹' (U : Set H) from hxU) hopen
      exact ⟨⟨U, hU⟩, r, hxr, hrU⟩
    choose U r hxr hrU using hx

    have hspan : Ideal.span (Set.range r) = ⊤ := by
      rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
      exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxr x⟩

    have hrange : ∀ x, Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r x)))) ≫ u).base ⊆
        Set.range ((U x : H.Opens)).ι.base := by
      intro x
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      apply hrU x
      show (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r x))))).base z ∈ PrimeSpectrum.basicOpen (r x)
      have := Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away (r x)) (r x))
        ((Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r x))))).base z)
      exact this.mp ⟨z, rfl⟩
    let g' : ∀ x, Spec (CommRingCat.of (Localization.Away (r x))) ⟶ ((U x : H.Opens) : Scheme.{u}) :=
      fun x => IsOpenImmersion.lift ((U x : H.Opens)).ι _ (hrange x)
    have hg' : ∀ x, g' x ≫ ((U x : H.Opens)).ι =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r x)))) ≫ u :=
      fun x => IsOpenImmersion.lift_fac _ _ _
    let e : ∀ x, Spec (CommRingCat.of Γ(H, (U x : H.Opens))) ≅ ((U x : H.Opens) : Scheme.{u}) :=
      fun x => (U x).2.isoSpec.symm
    let ψ : ∀ x, Γ(H, (U x : H.Opens)) →+* Localization.Away (r x) :=
      fun x => (Spec.preimage (g' x ≫ (U x).2.isoSpec.hom)).hom
    have hψ : ∀ x, Spec.map (CommRingCat.ofHom (ψ x)) ≫ (e x).hom ≫ ((U x : H.Opens)).ι =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r x)))) ≫ u := by
      intro x
      rw [← hg' x]
      change Spec.map (CommRingCat.ofHom (Spec.preimage (g' x ≫ (U x).2.isoSpec.hom)).hom) ≫ (U x).2.isoSpec.inv ≫ _ = _
      rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]

    have hJ : ∀ x, ∃ J : Ideal Γ(H, (U x : H.Opens)), ∀ (A' : Type u) [CommRing A'] (φ : Γ(H, (U x : H.Opens)) →+* A'),
        Q A' (Spec.map (CommRingCat.ofHom φ) ≫ (e x).hom ≫ ((U x : H.Opens)).ι) ↔ Ideal.map φ J = ⊥ :=
      fun x => hQcut (U x) (U x).2 _ (e x)
    choose J hJ using hJ
    refine Ideal.exists_forall_iff_map_eq_bot_of_forall_away A (fun A' _ φ => Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u)) ?_ ?_ _ r hspan
      (fun x => Ideal.map (ψ x) (J x)) ?_
    ·
      intro A' A'' _ _ χ φ h
      beta_reduce at h ⊢
      rw [specMap_ofHom_comp, Category.assoc]
      exact hQmap A' A'' χ _ h
    ·
      intro A' _ φ κ s hs hk
      refine hQloc A' _ κ s hs fun k => ?_
      have := hk k
      beta_reduce at this
      rwa [specMap_ofHom_comp, Category.assoc] at this
    ·
      intro x A' _ χ
      beta_reduce
      rw [specMap_ofHom_comp, Category.assoc, ← hψ x, ← Category.assoc, ← specMap_ofHom_comp, hJ x, Ideal.map_map]

  choose I hI using cut
  have hIbc : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R) ⟶ H),
      I R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R s).map ψ := by
    intro R R' _ _ ψ s
    apply ideal_eq_of_forall_map_eq_bot_iff
    intro A' _ φ
    rw [← hI R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) A' φ, Ideal.map_map, ← hI R s A' (φ.comp ψ),
      specMap_ofHom_comp, Category.assoc]
  obtain ⟨Z, ι, hι, hZ⟩ :=
    AlgebraicGeometry.Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot H I hIbc
  refine ⟨Z, ι, hι, fun A _ u => (hZ A u).trans ?_⟩
  have := hI A u A (RingHom.id A)
  rw [Ideal.map_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at this
  exact this.symm
end S_AlgebraicGeometry_exists_isClosedImmersion_forall_factors_iff_of_idealCut
end FermatProofs
end
section

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.exists_isClosedImmersion_forall_factors_iff_of_idealCut
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)

    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))

    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)

    (hQcut : ∀ (U : H.Opens) (hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_forall_factors_iff_of_idealCut.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

namespace FinitePresentationIdealCut

theorem finitePresentation_app_of_fg_cut {C H : Scheme.{u}} (ι : C ⟶ H) [IsClosedImmersion ι]
    (U : H.Opens) (hU : IsAffineOpen U) (J : Ideal Γ(H, U)) (hJ : J.FG)
    (hcut : ∀ (A : Type u) [CommRing A] (φ : Γ(H, U) →+* A),
      (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ↔
        Ideal.map φ J = ⊥) :
    (ι.app U).hom.FinitePresentation := by
  have hV : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  refine RingHom.FinitePresentation.of_surjective _ (ι.app_surjective U hU) ?_
  suffices hker : RingHom.ker (ι.app U).hom = J by rw [hker]; exact hJ
  apply le_antisymm
  ·
    intro k hk
    have hQ : Ideal.map (Ideal.Quotient.mk J) J = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    obtain ⟨v, hv⟩ := (hcut _ (Ideal.Quotient.mk J)).mpr hQ
    have hrange : Set.range v ⊆ Set.range (ι ⁻¹ᵁ U).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      show ι (v x) ∈ U
      rw [← Scheme.Hom.comp_apply, hv, Scheme.Hom.comp_apply, ← SetLike.mem_coe, ← hU.range_fromSpec]
      exact ⟨_, rfl⟩
    let w : Spec (CommRingCat.of (Γ(H, U) ⧸ J)) ⟶ ↑(ι ⁻¹ᵁ U) := IsOpenImmersion.lift (ι ⁻¹ᵁ U).ι v hrange
    have hw : w ≫ (ι ⁻¹ᵁ U).ι = v := IsOpenImmersion.lift_fac _ _ _
    let ψ : Γ(C, ι ⁻¹ᵁ U) ⟶ CommRingCat.of (Γ(H, U) ⧸ J) := Spec.preimage (w ≫ hV.isoSpec.hom)
    have hψ : Spec.map ψ = w ≫ hV.isoSpec.hom := Spec.map_preimage _
    have key : ι.app U ≫ ψ = CommRingCat.ofHom (Ideal.Quotient.mk J) := by
      apply Spec.map_injective
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, Scheme.Hom.app_eq_appLE,
        IsAffineOpen.SpecMap_appLE_fromSpec ι hU hV le_rfl, hψ, Category.assoc,
        ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hw, hv]
    have : (Ideal.Quotient.mk J) k = 0 := by
      have := congrArg (fun f : Γ(H, U) ⟶ CommRingCat.of (Γ(H, U) ⧸ J) => f.hom k) key
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
      rw [← this, RingHom.mem_ker.mp hk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  ·
    rw [← Ideal.map_eq_bot_iff_le_ker]
    refine (hcut _ (ι.app U).hom).mp ⟨hV.fromSpec, ?_⟩
    rw [CommRingCat.ofHom_hom, Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec ι hU hV le_rfl]

theorem finitePresentation_map_of_isAffineOpen {C : Scheme.{u}} (V W : C.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (e : V ≤ W) :
    (C.presheaf.map (homOfLE e).op).hom.FinitePresentation := by
  have := HasRingHomProperty.appLE @LocallyOfFinitePresentation (𝟙 C) inferInstance ⟨W, hW⟩ ⟨V, hV⟩ e
  simp [Scheme.Hom.appLE] at this
  exact this

end FinitePresentationIdealCut

open FinitePresentationIdealCut in

theorem solution
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)

    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))

    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)

    (hQcut : ∀ (U : H.Opens) (hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by
  obtain ⟨C, ι, hι, hC⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_forall_factors_iff_of_idealCut H Q hQmap hQloc
      (fun U hU B _ e => (hQcut U hU B e).imp fun J hJ => hJ.2)
  refine ⟨C, ι, hι, ?_, hC⟩
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)]
  intro U V e
  obtain ⟨J, hJfg, hJ⟩ := hQcut U.1 U.2 Γ(H, U.1) U.2.isoSpec.symm
  have happ : (ι.app U.1).hom.FinitePresentation := by
    refine finitePresentation_app_of_fg_cut ι U.1 U.2 J hJfg fun A _ φ => ?_
    rw [hC A, ← hJ A φ, Iso.symm_hom, IsAffineOpen.isoSpec_inv_ι]
  have hres : (C.presheaf.map (homOfLE e).op).hom.FinitePresentation :=
    finitePresentation_map_of_isAffineOpen V.1 (ι ⁻¹ᵁ U.1) V.2 (U.2.preimage ι) e
  show (ι.app U.1 ≫ C.presheaf.map (homOfLE e).op).hom.FinitePresentation
  rw [CommRingCat.hom_comp]
  exact hres.comp happ
end S_AlgebraicGeometry_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut
end FermatProofs
end
section

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)

    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))

    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)

    (hQcut : ∀ (U : H.Opens) (hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut.solution
end
section
namespace FermatProofs.S_Module_Projective_exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot

set_option autoImplicit false

universe u v

open TensorProduct

theorem solution
    (B : Type u) [CommRing B] (M : Type v) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Projective B M] (x : M) :
    ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
      (letI : Algebra B A := φ.toAlgebra; ((1 : A) ⊗ₜ[B] x : A ⊗[B] M) = 0) ↔ Ideal.map φ J = ⊥ := by
  classical

  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := M)
  let p : (Fin n → B) →ₗ[B] M := Fintype.linearCombination B s
  have hp : Function.Surjective p := by
    intro m
    have hm : m ∈ Submodule.span B (Set.range s) := by rw [hs]; exact Submodule.mem_top
    rw [← Fintype.range_linearCombination B s] at hm
    exact hm

  obtain ⟨g, hg⟩ := Module.projective_lifting_property p (LinearMap.id : M →ₗ[B] M) hp
  refine ⟨Ideal.span (Set.range fun i : Fin n => g x i), Submodule.fg_span (Set.finite_range _), ?_⟩
  intro A _ φ
  letI : Algebra B A := φ.toAlgebra
  have hφ : ∀ b : B, algebraMap B A b = φ b := fun b => rfl

  have hJ : Ideal.map φ (Ideal.span (Set.range fun i : Fin n => g x i)) = ⊥ ↔ ∀ i, φ (g x i) = 0 := by
    rw [Ideal.map_span, Ideal.span_eq_bot]
    constructor
    · intro h i
      exact h _ ⟨g x i, ⟨i, rfl⟩, rfl⟩
    · rintro h _ ⟨b, ⟨i, rfl⟩, rfl⟩
      exact h i
  rw [hJ]

  have hcoord : ∀ i : Fin n,
      (TensorProduct.rid B A) (LinearMap.lTensor A ((LinearMap.proj i).comp g) ((1 : A) ⊗ₜ[B] x)) = φ (g x i) := by
    intro i
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.rid_tmul]
    rw [Algebra.smul_def, hφ, mul_one]
  constructor
  ·
    intro h0 i
    have := hcoord i
    rw [h0, map_zero, map_zero] at this
    exact this.symm
  ·
    intro hzero
    have hx : x = p (g x) := by
      have := congrArg (fun f : M →ₗ[B] M => f x) hg
      simpa using this.symm

    have hgx : ((1 : A) ⊗ₜ[B] (g x) : A ⊗[B] (Fin n → B)) = 0 := by
      have hdecomp : g x = ∑ i : Fin n, (g x i) • (Pi.single i (1 : B) : Fin n → B) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, TensorProduct.tmul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, hφ, hzero i, zero_mul, TensorProduct.zero_tmul]
    calc ((1 : A) ⊗ₜ[B] x : A ⊗[B] M) = LinearMap.lTensor A p ((1 : A) ⊗ₜ[B] (g x)) := by
          rw [LinearMap.lTensor_tmul, ← hx]
      _ = 0 := by rw [hgx, map_zero]
end S_Module_Projective_exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot
end FermatProofs
end
section

set_option autoImplicit false
universe u v
open TensorProduct

theorem Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot
    (B : Type u) [CommRing B] (M : Type v) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Projective B M] (x : M) :
    ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
      (letI : Algebra B A := φ.toAlgebra; ((1 : A) ⊗ₜ[B] x : A ⊗[B] M) = 0) ↔ Ideal.map φ J = ⊥ := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Projective_exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_map_mem_iff_tmul_mkQ_piece_eq_zero

set_option autoImplicit false
open MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

namespace P1Aux

variable {σ : Type} {R S : Type} [CommRing R] [CommRing S]

theorem homogeneousComponent_map (f : R →+* S) (p : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (MvPolynomial.map f p) = MvPolynomial.map f (homogeneousComponent d p) := by
  ext μ
  (unfold MvPolynomial.coeff at *; (rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]))
  split_ifs
  · rfl
  · exact (map_zero f).symm

theorem homogeneousComponent_mul_left [DecidableEq σ] {p : MvPolynomial σ R} {k : ℕ} (hp : p.IsHomogeneous k)
    (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if k ≤ m then p * homogeneousComponent (m - k) q else 0 := by
  classical
  ext μ
  (unfold MvPolynomial.coeff at *; (rw [coeff_homogeneousComponent]))
  have hpdeg : ∀ α : σ →₀ ℕ, coeff α p ≠ 0 → Finsupp.degree α = k := fun α hα => by
    by_contra h
    exact hα (hp.coeff_eq_zero h)
  split_ifs with hμ hk
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent]
    by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
    · rw [hα, zero_mul, zero_mul]
    · have h1 := hpdeg x.1 hα
      have h2 : Finsupp.degree x.2 = m - k := by
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, hμ] at this
        omega
      rw [if_pos h2]
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
    · rw [hα, zero_mul]
    · exfalso
      have h1 := hpdeg x.1 hα
      have := congrArg Finsupp.degree hx
      rw [map_add, h1, hμ] at this
      omega
  · rw [coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent]
    split_ifs with h2
    · by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
      · rw [hα, zero_mul]
      · exfalso
        have h1 := hpdeg x.1 hα
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, h2] at this
        omega
    · rw [mul_zero]
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end P1Aux

theorem solution
    (n : ℕ) (h : ℕ → ℕ) (B A : Type) [CommRing B] [CommRing A] (φ : B →+* A)
    (P : Point B n h) (Q : Point A n h) (hQ : Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) B) (hF : F.IsHomogeneous d) :
    MvPolynomial.map φ F ∈ Q.I ↔
      (letI : Algebra B A := φ.toAlgebra
       ((1 : A) ⊗ₜ[B] (Submodule.Quotient.mk ⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩ : piece P.I d) :
          A ⊗[B] piece P.I d) = 0) := by
  classical
  letI : Algebra B A := φ.toAlgebra
  have hφ : algebraMap B A = φ := RingHom.algebraMap_toAlgebra φ

  let ψ : MvPolynomial (Fin (n + 1)) B →ₗ[B] MvPolynomial (Fin (n + 1)) A :=
    { toFun := fun p => MvPolynomial.map φ p
      map_add' := fun p q => map_add _ p q
      map_smul' := fun b p => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_C,
          IsScalarTower.algebraMap_apply B A (MvPolynomial (Fin (n + 1)) A), MvPolynomial.algebraMap_eq, hφ] }
  have hψ : ∀ p, ψ p = MvPolynomial.map φ p := fun _ => rfl
  set Md := homogeneousSubmodule (Fin (n + 1)) B d with hMd
  set K : Submodule B ↥Md := Submodule.comap Md.subtype (P.I.restrictScalars B) with hKdef
  have hKmem : ∀ G : ↥Md, G ∈ K ↔ (G : MvPolynomial (Fin (n + 1)) B) ∈ P.I := fun G => by
    rw [hKdef, Submodule.mem_comap, Submodule.restrictScalars_mem]; rfl
  constructor
  ·
    intro hmem

    let S : ℕ → Submodule A (MvPolynomial (Fin (n + 1)) A) := fun e =>
      Submodule.span A (MvPolynomial.map φ '' {G | G ∈ P.I ∧ G.IsHomogeneous e})
    have hSgen : ∀ (e : ℕ) (G : MvPolynomial (Fin (n + 1)) B), G ∈ P.I → G.IsHomogeneous e →
        MvPolynomial.map φ G ∈ S e := fun e G hG hGe => Submodule.subset_span ⟨G, ⟨hG, hGe⟩, rfl⟩

    have hSX : ∀ (i : Fin (n + 1)) (e : ℕ), S e ≤ (S (e + 1)).comap (LinearMap.mulLeft A (X i)) := by
      intro i e
      refine Submodule.span_le.2 ?_
      rintro _ ⟨G, ⟨hG, hGe⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      have h1 : X i * MvPolynomial.map φ G = MvPolynomial.map φ (X i * G) := by rw [map_mul, map_X]
      rw [h1]
      refine hSgen (e + 1) _ (Ideal.mul_mem_left _ _ hG) ?_
      rw [← Nat.add_comm 1 e]
      exact (isHomogeneous_X B i).mul hGe

    let Tset : Set (MvPolynomial (Fin (n + 1)) A) := {F' | ∀ e : ℕ, homogeneousComponent e F' ∈ S e}
    have hT0 : (0 : MvPolynomial (Fin (n + 1)) A) ∈ Tset := fun e => by
      rw [map_zero]; exact Submodule.zero_mem _
    have hTadd : ∀ a b, a ∈ Tset → b ∈ Tset → a + b ∈ Tset := fun a b ha hb e => by
      rw [map_add]; exact Submodule.add_mem _ (ha e) (hb e)
    have hTC : ∀ (c : A) (F'), F' ∈ Tset → C c * F' ∈ Tset := fun c F' hF' e => by
      rw [C_mul', map_smul]; exact Submodule.smul_mem _ _ (hF' e)
    have hTX : ∀ (i : Fin (n + 1)) (F'), F' ∈ Tset → X i * F' ∈ Tset := fun i F' hF' e => by
      show homogeneousComponent e (X i * F') ∈ S e
      rw [P1Aux.homogeneousComponent_mul_left (isHomogeneous_X A i)]
      split_ifs with he
      · have := hSX i (e - 1) (hF' (e - 1))
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Nat.sub_add_cancel he] at this
        exact this
      · exact Submodule.zero_mem _
    have hTmul : ∀ (c F' : MvPolynomial (Fin (n + 1)) A), F' ∈ Tset → c * F' ∈ Tset := by
      intro c
      induction c using MvPolynomial.induction_on with
      | C a => exact fun F' hF' => hTC a F' hF'
      | add p q hp hq => exact fun F' hF' => by rw [add_mul]; exact hTadd _ _ (hp F' hF') (hq F' hF')
      | mul_X p i hp => exact fun F' hF' => by rw [mul_assoc]; exact hp _ (hTX i F' hF')
    let T : Ideal (MvPolynomial (Fin (n + 1)) A) :=
      { carrier := Tset
        zero_mem' := hT0
        add_mem' := fun {a b} ha hb => hTadd a b ha hb
        smul_mem' := fun c {F'} hF' => by rw [smul_eq_mul]; exact hTmul c F' hF' }
    have hQT : Q.I ≤ T := by
      rw [hQ, Ideal.map_le_iff_le_comap]
      intro G hG e
      show homogeneousComponent e (MvPolynomial.map φ G) ∈ S e
      rw [P1Aux.homogeneousComponent_map]
      exact hSgen e _ (P.homogeneous G hG e) (homogeneousComponent_isHomogeneous e G)
    have hFS : MvPolynomial.map φ F ∈ S d := by
      have h1 : homogeneousComponent d (MvPolynomial.map φ F) ∈ S d := hQT hmem d
      rwa [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d _).2 (hF.map φ)), if_pos rfl] at h1

    let π : MvPolynomial (Fin (n + 1)) B →ₗ[B] ↥Md :=
      LinearMap.codRestrict Md (homogeneousComponent d) fun p =>
        (mem_homogeneousSubmodule d _).2 (homogeneousComponent_isHomogeneous d p)
    have hπ : ∀ (G : MvPolynomial (Fin (n + 1)) B) (hG : G ∈ Md), π G = ⟨G, hG⟩ := fun G hG => by
      apply Subtype.ext
      show homogeneousComponent d G = G
      rw [homogeneousComponent_of_mem hG, if_pos rfl]
    let eA := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) B A
    let ρ : MvPolynomial (Fin (n + 1)) A →ₗ[A] A ⊗[B] ↥Md :=
      (π.baseChange A) ∘ₗ (eA.symm : MvPolynomial (Fin (n + 1)) A →ₐ[A] A ⊗[B] MvPolynomial (Fin (n + 1)) B).toLinearMap
    have hρ : ∀ G : MvPolynomial (Fin (n + 1)) B, ρ (MvPolynomial.map φ G) = (1 : A) ⊗ₜ[B] π G := by
      intro G
      have h1 : eA ((1 : A) ⊗ₜ[B] G) = MvPolynomial.map φ G := by
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, hφ]
      show π.baseChange A (eA.symm (MvPolynomial.map φ G)) = _
      rw [← h1, AlgEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
    let W : Submodule A (A ⊗[B] ↥Md) := LinearMap.range (K.subtype.baseChange A)
    have hSW : S d ≤ W.comap ρ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨G, ⟨hG, hGd⟩, rfl⟩
      have hGM : G ∈ Md := (mem_homogeneousSubmodule d G).2 hGd
      rw [SetLike.mem_coe, Submodule.mem_comap, hρ, hπ G hGM]
      refine ⟨(1 : A) ⊗ₜ[B] ⟨⟨G, hGM⟩, (hKmem _).2 hG⟩, ?_⟩
      rw [LinearMap.baseChange_tmul]
      rfl
    have hFW : (1 : A) ⊗ₜ[B] (⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩ : ↥Md) ∈ W := by
      have := hSW hFS
      rw [Submodule.mem_comap, hρ, hπ F ((mem_homogeneousSubmodule d F).mpr hF)] at this
      exact this
    obtain ⟨z, hz⟩ := hFW

    have hkill : ∀ w : A ⊗[B] ↥K, (K.mkQ.baseChange A) ((K.subtype.baseChange A) w) = 0 := by
      intro w
      induction w using CompatibilityTheory.TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul a k =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Submodule.mkQ_apply, Submodule.subtype_apply,
          (Submodule.Quotient.mk_eq_zero K).2 k.2, tmul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    have : (1 : A) ⊗ₜ[B] (Submodule.Quotient.mk ⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩ : ↥Md ⧸ K) =
        (K.mkQ.baseChange A) ((1 : A) ⊗ₜ[B] (⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩ : ↥Md)) := by
      rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply]
    rw [this, ← hz, hkill]
  ·
    intro h0
    let N := MvPolynomial (Fin (n + 1)) A ⧸ Q.I
    let f₀ : ↥Md →ₗ[B] N := (Ideal.Quotient.mkₐ B Q.I).toLinearMap ∘ₗ ψ ∘ₗ Md.subtype
    have hf₀ : ∀ G : ↥Md, f₀ G = Ideal.Quotient.mk Q.I (MvPolynomial.map φ (G : MvPolynomial (Fin (n + 1)) B)) :=
      fun G => rfl
    have hK : K ≤ LinearMap.ker f₀ := by
      intro G hG
      rw [LinearMap.mem_ker, hf₀, Ideal.Quotient.eq_zero_iff_mem, hQ]
      exact Ideal.mem_map_of_mem _ ((hKmem G).1 hG)
    let f : (↥Md ⧸ K) →ₗ[B] N := K.liftQ f₀ hK
    let Ψ : A ⊗[B] (↥Md ⧸ K) →ₗ[A] N := f.liftBaseChange A
    have h1 := congrArg Ψ h0
    rw [map_zero, LinearMap.liftBaseChange_tmul, one_smul, Submodule.liftQ_apply, hf₀,
      Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
end S_AlgebraicGeometry_HilbertFunctor_map_mem_iff_tmul_mkQ_piece_eq_zero
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

theorem AlgebraicGeometry.HilbertFunctor.map_mem_iff_tmul_mkQ_piece_eq_zero
    (n : ℕ) (h : ℕ → ℕ) (B A : Type) [CommRing B] [CommRing A] (φ : B →+* A)
    (P : Point B n h) (Q : Point A n h) (hQ : Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) B) (hF : F.IsHomogeneous d) :
    MvPolynomial.map φ F ∈ Q.I ↔
      (letI : Algebra B A := φ.toAlgebra
       ((1 : A) ⊗ₜ[B] (Submodule.Quotient.mk ⟨F, (mem_homogeneousSubmodule d F).mpr hF⟩ : piece P.I d) :
          A ⊗[B] piece P.I d) = 0) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_map_mem_iff_tmul_mkQ_piece_eq_zero.solution
end
section
namespace FermatProofs.S_MvPolynomial_mem_ideal_iff_forall_map_mem_map_localizationAway

set_option autoImplicit false
open MvPolynomial

namespace P3LocalMem

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem exists_pow_C_mul_mem {σ : Type} {A : Type} [CommRing A] (a : A)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A)
    (h : MvPolynomial.map (algebraMap A (Localization.Away a)) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away a))) I) :
    ∃ n : ℕ, (C a : MvPolynomial σ A) ^ n * f ∈ I := by
  set M : Submonoid (MvPolynomial σ A) := (Submonoid.powers a).map (C (σ := σ)) with hM
  haveI : IsLocalization M (MvPolynomial σ (Localization.Away a)) :=
    MvPolynomial.isLocalization (Submonoid.powers a) (Localization.Away a)
  rw [← MvPolynomial.algebraMap_def] at h
  obtain ⟨⟨⟨g, hg⟩, ⟨s, hs⟩⟩, hgs⟩ := (IsLocalization.mem_map_algebraMap_iff M _).mp h
  simp only at hgs
  rw [← map_mul] at hgs
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M _).mp hgs
  simp only at hc'
  obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_map.mp hc
  refine ⟨k + m, ?_⟩
  have : (C a : MvPolynomial σ A) ^ (k + m) * f = C (a ^ k) * (f * C (a ^ m)) := by
    rw [pow_add, map_pow, map_pow]; ring
  rw [this, hc']
  exact I.mul_mem_left _ hg

end P3LocalMem

theorem solution
    {σ : Type} (A : Type) [CommRing A] {ι : Type} (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A) :
    f ∈ I ↔ ∀ i : ι,
      MvPolynomial.map (algebraMap A (Localization.Away (r i))) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away (r i)))) I := by
  constructor
  · intro hf i
    exact Ideal.mem_map_of_mem _ hf
  · intro H
    have hs : Ideal.span ((C : A →+* MvPolynomial σ A) '' Set.range r) = ⊤ := by
      rw [← Ideal.map_span, hr, Ideal.map_top]
    apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I _ hs f
    rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩⟩
    obtain ⟨n, hn⟩ := P3LocalMem.exists_pow_C_mul_mem (r i) I f (H i)
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
end S_MvPolynomial_mem_ideal_iff_forall_map_mem_map_localizationAway
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial

theorem MvPolynomial.mem_ideal_iff_forall_map_mem_map_localizationAway
    {σ : Type} (A : Type) [CommRing A] {ι : Type} (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A) :
    f ∈ I ↔ ∀ i : ι,
      MvPolynomial.map (algebraMap A (Localization.Away (r i))) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away (r i)))) I := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_mem_ideal_iff_forall_map_mem_map_localizationAway.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

namespace P2Aux

variable {σ : Type} {R : Type} [CommRing R]

theorem exists_le_degree_eq (μ : σ →₀ ℕ) : ∀ r : ℕ, r ≤ Finsupp.degree μ → ∃ ν : σ →₀ ℕ, ν ≤ μ ∧ Finsupp.degree ν = r := by
  classical
  intro r
  induction r with
  | zero => intro _; exact ⟨0, bot_le, map_zero _⟩
  | succ r ih =>
    intro hr
    obtain ⟨ν, hνμ, hν⟩ := ih (Nat.le_of_succ_le hr)
    have hne : ν ≠ μ := by
      intro h
      rw [h] at hν
      omega
    have hex : ∃ i, ν i < μ i := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hνμ (Finsupp.le_def.2 hall))
    obtain ⟨i, hi⟩ := hex
    refine ⟨ν + Finsupp.single i 1, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro k
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hik
      · subst hik; exact hi
      · rw [add_zero]; exact Finsupp.le_def.1 hνμ k
    · rw [map_add, Finsupp.degree_single, hν]

theorem homogeneousComponent_mul_left [DecidableEq σ] {p : MvPolynomial σ R} {k : ℕ} (hp : p.IsHomogeneous k)
    (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if k ≤ m then p * homogeneousComponent (m - k) q else 0 := by
  classical
  ext μ
  (unfold MvPolynomial.coeff at *; (rw [coeff_homogeneousComponent]))
  have hpdeg : ∀ α : σ →₀ ℕ, coeff α p ≠ 0 → Finsupp.degree α = k := fun α hα => by
    by_contra h
    exact hα (hp.coeff_eq_zero h)
  split_ifs with hμ hk
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent]
    by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
    · rw [hα, zero_mul, zero_mul]
    · have h1 := hpdeg x.1 hα
      have h2 : Finsupp.degree x.2 = m - k := by
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, hμ] at this
        omega
      rw [if_pos h2]
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
    · rw [hα, zero_mul]
    · exfalso
      have h1 := hpdeg x.1 hα
      have := congrArg Finsupp.degree hx
      rw [map_add, h1, hμ] at this
      omega
  · rw [coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent]
    split_ifs with h2
    · by_cases hα : AddMonoidAlgebra.coeff p x.1 = 0
      · rw [hα, zero_mul]
      · exfalso
        have h1 := hpdeg x.1 hα
        have := congrArg Finsupp.degree hx
        rw [map_add, h1, h2] at this
        omega
    · rw [mul_zero]
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end P2Aux

namespace HomogeneousMembershipLocus

theorem forall_mem_iff_of_span
    {R : Type} [CommRing R] (n : ℕ) {J : Type} (gen : J → MvPolynomial (Fin (n + 1)) R) (deg : J → ℕ)
    (hgen : ∀ j, (gen j).IsHomogeneous (deg j))
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) R)) (hspan : Ideal.span (Set.range gen) = I₀)
    (A : Type) [CommRing A] (ψ : R →+* A) (N : Ideal (MvPolynomial (Fin (n + 1)) A)) (m : ℕ) :
    (∀ d : ℕ, m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
        F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ N) ↔
    (∀ (j : J) (μ : Fin (n + 1) →₀ ℕ), μ.degree = max m (deg j) - deg j →
          MvPolynomial.monomial μ (1 : A) * MvPolynomial.map ψ (gen j) ∈ N) := by
  classical
  have hmapI : Ideal.map (MvPolynomial.map ψ) I₀ = Ideal.span (Set.range fun j => MvPolynomial.map ψ (gen j)) := by
    rw [← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  constructor
  · intro h j μ hμ
    have hdeg : Finsupp.degree μ + deg j = max m (deg j) := by rw [hμ]; omega
    refine h (max m (deg j)) (le_max_left _ _) _ ?_ ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hspan ▸ Ideal.subset_span ⟨j, rfl⟩))
    · rw [← hdeg]
      exact (isHomogeneous_monomial (1 : A) rfl).mul ((hgen j).map _)
  · intro h d hmd F hF hFd
    rw [hmapI] at hF
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hF
    have hFeq : F = homogeneousComponent d F := by
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d F).2 hFd), if_pos rfl]
    rw [hFeq, ← hc, Finsupp.sum, map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [smul_eq_mul, mul_comm, P2Aux.homogeneousComponent_mul_left ((hgen j).map _)]
    split_ifs with hej
    · rw [homogeneousComponent_apply, Finset.mul_sum]
      refine Ideal.sum_mem _ fun μ hμ => ?_
      rw [Finset.mem_filter] at hμ
      have hr : max m (deg j) - deg j ≤ Finsupp.degree μ := by rw [hμ.2]; omega
      obtain ⟨ν, hνμ, hν⟩ := P2Aux.exists_le_degree_eq μ _ hr
      have hmono : monomial μ (coeff μ (c j)) = C (coeff μ (c j)) * monomial (μ - ν) (1 : A) * monomial ν 1 := by
        rw [mul_assoc, monomial_mul, tsub_add_cancel_of_le hνμ, one_mul, C_mul_monomial, mul_one]
      have key := h j ν hν
      have : MvPolynomial.map ψ (gen j) * monomial μ (coeff μ (c j)) =
          (C (coeff μ (c j)) * monomial (μ - ν) (1 : A)) * (monomial ν 1 * MvPolynomial.map ψ (gen j)) := by
        rw [hmono]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ key
    · exact Submodule.zero_mem _

end HomogeneousMembershipLocus

namespace HilbR

theorem ringHom_eq_of_specMap_eq {R A : Type} [CommRing R] [CommRing A] {ψ ψ' : R →+* A}
    (h : Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom ψ')) : ψ = ψ' := by
  have := Spec.map_inj.mp h
  exact congrArg CommRingCat.Hom.hom this

theorem exists_ringHom {R A : Type} [CommRing R] [CommRing A] {H : Scheme.{0}}
    (πH : H ⟶ Spec (CommRingCat.of R)) (u : Spec (CommRingCat.of A) ⟶ H) :
    ∃ ψ : R →+* A, u ≫ πH = Spec.map (CommRingCat.ofHom ψ) :=
  ⟨(Spec.preimage (u ≫ πH)).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩

end HilbR

theorem solution
    (R : Type) [CommRing R] (n : ℕ) (h : ℕ → ℕ)
    (hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] (ψ : R →+* A),
      Point A n h ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) πH)
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B) (P : Point A n h) (Q : Point B n h),
        Q.I = Ideal.map (MvPolynomial.map φ) P.I →
        (pt B (φ.comp ψ) Q).1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).1)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) R)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀)
    (hfg : I₀.FG) (m : ℕ) :
    ∃ (C : Scheme.{0}) (ι : C ⟶ Hilb), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h),
        (∃ c : Spec (CommRingCat.of A) ⟶ C, c ≫ ι = (pt A ψ P).1) ↔
          ∀ (d : ℕ), m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
            F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ P.I := by
  classical

  obtain ⟨s, hs⟩ := hfg
  let J : Type := Σ g : ↥s, Fin (g.1.totalDegree + 1)
  let gen : J → MvPolynomial (Fin (n + 1)) R := fun j => homogeneousComponent (j.2 : ℕ) j.1.1
  let deg : J → ℕ := fun j => (j.2 : ℕ)
  have hgen : ∀ j, (gen j).IsHomogeneous (deg j) := fun j => homogeneousComponent_isHomogeneous _ _
  have hspan : Ideal.span (Set.range gen) = I₀ := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hI₀ _ (hs ▸ Ideal.subset_span j.1.2) _
    · rw [← hs, Ideal.span_le]
      intro g hg
      rw [← sum_homogeneousComponent g]
      refine Ideal.sum_mem _ fun i hi => ?_
      exact Ideal.subset_span ⟨⟨⟨g, hg⟩, ⟨i, Finset.mem_range.1 hi⟩⟩, rfl⟩

  let K : Type := Σ (j : J), {μ : Fin (n + 1) →₀ ℕ // Finsupp.degree μ = max m (deg j) - deg j}
  haveI : ∀ j : J, Finite {μ : Fin (n + 1) →₀ ℕ // Finsupp.degree μ = max m (deg j) - deg j} := fun j =>
    ((Finsupp.finite_of_degree_le (σ := Fin (n + 1)) (max m (deg j) - deg j)).subset
      fun μ (hμ : μ ∈ {μ : Fin (n + 1) →₀ ℕ | Finsupp.degree μ = max m (deg j) - deg j}) => le_of_eq hμ).to_subtype
  haveI : Finite K := inferInstance
  let test : ∀ (A : Type) [CommRing A], (R →+* A) → K → MvPolynomial (Fin (n + 1)) A :=
    fun A _ ψ k => monomial k.2.1 (1 : A) * MvPolynomial.map ψ (gen k.1)

  let Cond : ∀ (A : Type) [CommRing A], (R →+* A) → Point A n h → Prop := fun A _ ψ P =>
    ∀ (d : ℕ), m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
      F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ P.I
  have hCond : ∀ (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h),
      Cond A ψ P ↔ ∀ k : K, test A ψ k ∈ P.I := by
    intro A _ ψ P
    refine (HomogeneousMembershipLocus.forall_mem_iff_of_span n gen deg hgen I₀ hspan A ψ P.I m).trans ⟨?_, ?_⟩
    · intro H k
      exact H k.1 k.2.1 k.2.2
    · intro H j μ hμ
      exact H ⟨j, ⟨μ, hμ⟩⟩

  have hpush : ∀ (A A' : Type) [CommRing A] [CommRing A'] (ψ : R →+* A) (φ : A →+* A') (k : K),
      MvPolynomial.map φ (test A ψ k) = test A' (φ.comp ψ) k := by
    intro A A' _ _ ψ φ k
    change MvPolynomial.map φ (monomial k.2.1 (1 : A) * MvPolynomial.map ψ (gen k.1)) =
      monomial k.2.1 (1 : A') * MvPolynomial.map (φ.comp ψ) (gen k.1)
    rw [map_mul, map_monomial, map_one, MvPolynomial.map_map]

  have hbc' : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B) (P : Point A n h)
      (hφ : (Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).1) ≫ πH = Spec.map (CommRingCat.ofHom (φ.comp ψ))),
      ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I ∧
        (pt B (φ.comp ψ)).symm ⟨Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).1, hφ⟩ = Q := by
    intro A B _ _ ψ φ P hφ
    obtain ⟨Q, hQ⟩ := hbc A B φ P
    refine ⟨Q, hQ, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (hnat A B ψ φ P Q hQ).symm

  have hcomp : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B)
      (u : Spec (CommRingCat.of A) ⟶ Hilb), u ≫ πH = Spec.map (CommRingCat.ofHom ψ) →
      (Spec.map (CommRingCat.ofHom φ) ≫ u) ≫ πH = Spec.map (CommRingCat.ofHom (φ.comp ψ)) := by
    intro A B _ _ ψ φ u hu
    rw [Category.assoc, hu, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

  let Q : ∀ (A : Type) [CommRing A], (Spec (CommRingCat.of A) ⟶ Hilb) → Prop := fun A _ u =>
    ∀ (ψ : R →+* A) (hψ : u ≫ πH = Spec.map (CommRingCat.ofHom ψ)), Cond A ψ ((pt A ψ).symm ⟨u, hψ⟩)
  have key := AlgebraicGeometry.exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut Hilb Q
    (by
      intro A A' _ _ φ u hu ψ' hψ'
      obtain ⟨ψ, hψ⟩ := HilbR.exists_ringHom πH u
      have hψ'eq : ψ' = φ.comp ψ := HilbR.ringHom_eq_of_specMap_eq (hψ'.symm.trans (hcomp A A' ψ φ u hψ))
      subst hψ'eq
      have hu' : Cond A ψ ((pt A ψ).symm ⟨u, hψ⟩) := hu ψ hψ
      have hptP : (pt A ψ ((pt A ψ).symm ⟨u, hψ⟩)).1 = u := by rw [Equiv.apply_symm_apply]
      obtain ⟨Q', hQ'I, hQ'pt⟩ := hbc' A A' ψ φ ((pt A ψ).symm ⟨u, hψ⟩)
        (by rw [hptP]; exact hcomp A A' ψ φ u hψ)
      have hpt_eq : (pt A' (φ.comp ψ)).symm ⟨Spec.map (CommRingCat.ofHom φ) ≫ u, hψ'⟩ = Q' := by
        rw [← hQ'pt]
        congr 2
        rw [hptP]
      show Cond A' (φ.comp ψ) ((pt A' (φ.comp ψ)).symm ⟨Spec.map (CommRingCat.ofHom φ) ≫ u, hψ'⟩)
      rw [hpt_eq, hCond]
      rw [hCond] at hu'
      intro k
      rw [← hpush A A' ψ φ k, hQ'I]
      exact Ideal.mem_map_of_mem _ (hu' k))
    (by
      intro A _ u idx r hr hloc ψ hψ
      rw [hCond]
      intro k
      rw [MvPolynomial.mem_ideal_iff_forall_map_mem_map_localizationAway A r hr]
      intro i
      have hptP : (pt A ψ ((pt A ψ).symm ⟨u, hψ⟩)).1 = u := by rw [Equiv.apply_symm_apply]
      have hi' := hcomp A (Localization.Away (r i)) ψ (algebraMap A (Localization.Away (r i))) u hψ
      obtain ⟨Qi, hQiI, hQipt⟩ :=
        hbc' A (Localization.Away (r i)) ψ (algebraMap A (Localization.Away (r i))) ((pt A ψ).symm ⟨u, hψ⟩)
          (by rw [hptP]; exact hi')
      have hi : Cond (Localization.Away (r i)) ((algebraMap A (Localization.Away (r i))).comp ψ)
          ((pt (Localization.Away (r i)) ((algebraMap A (Localization.Away (r i))).comp ψ)).symm
            ⟨Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u, hi'⟩) := hloc i _ hi'
      have hpt_eq : (pt (Localization.Away (r i)) ((algebraMap A (Localization.Away (r i))).comp ψ)).symm
            ⟨Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u, hi'⟩ = Qi := by
        rw [← hQipt]
        congr 2
        rw [hptP]
      rw [hpt_eq, hCond] at hi
      rw [← hQiI, hpush]
      exact hi k)
    (by
      intro U hU B _ eU
      obtain ⟨ψB, hψB⟩ := HilbR.exists_ringHom πH (eU.hom ≫ U.ι)
      let PB : Point B n h := (pt B ψB).symm ⟨eU.hom ≫ U.ι, hψB⟩
      have hptB : (pt B ψB PB).1 = eU.hom ≫ U.ι := by
        change (pt B ψB ((pt B ψB).symm ⟨eU.hom ≫ U.ι, hψB⟩)).1 = _
        rw [Equiv.apply_symm_apply]
      let D : K → ℕ := fun k => max m (deg k.1)
      let G : K → MvPolynomial (Fin (n + 1)) B := fun k => test B ψB k
      have hG : ∀ k : K, (G k).IsHomogeneous (D k) := fun k => by
        have hdeg : Finsupp.degree k.2.1 + deg k.1 = max m (deg k.1) := by rw [k.2.2]; omega
        change (monomial k.2.1 (1 : B) * MvPolynomial.map ψB (gen k.1)).IsHomogeneous (max m (deg k.1))
        have this : (monomial k.2.1 (1 : B) * MvPolynomial.map ψB (gen k.1)).IsHomogeneous
            (Finsupp.degree k.2.1 + deg k.1) :=
          (isHomogeneous_monomial (1 : B) rfl).mul ((hgen k.1).map ψB)
        rwa [hdeg] at this
      have hx : ∀ k : K, ∃ Jk : Ideal B, Jk.FG ∧ ∀ (A : Type) [CommRing A] (φ : B →+* A),
          (letI : Algebra B A := φ.toAlgebra
           ((1 : A) ⊗ₜ[B] (Submodule.Quotient.mk ⟨G k, (mem_homogeneousSubmodule (D k) (G k)).mpr (hG k)⟩ :
              piece PB.I (D k)) : A ⊗[B] piece PB.I (D k)) = 0) ↔ Ideal.map φ Jk = ⊥ := fun k => by
        haveI := PB.finite_piece (D k)
        haveI := PB.projective_piece (D k)
        exact Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot B (piece PB.I (D k)) _
      choose Jf hJf' using hx
      have hJf : ∀ (k : K) (A : Type) [CommRing A] (φ : B →+* A), _ := fun k => (hJf' k).2
      refine ⟨⨆ k, Jf k, Submodule.fg_iSup _ fun k => (hJf' k).1, fun A _ φ => ?_⟩
      have hφ' := hcomp B A ψB φ (eU.hom ≫ U.ι) hψB
      obtain ⟨Qφ, hQφI, hQφpt⟩ := hbc' B A ψB φ PB (by rw [hptB]; exact hφ')
      have hpt_eq : (pt A (φ.comp ψB)).symm ⟨Spec.map (CommRingCat.ofHom φ) ≫ eU.hom ≫ U.ι, hφ'⟩ = Qφ := by
        rw [← hQφpt]
        congr 2
        rw [hptB]
      have hk : ∀ k : K, test A (φ.comp ψB) k ∈ Qφ.I ↔ Ideal.map φ (Jf k) = ⊥ := fun k => by
        rw [← hpush B A ψB φ]
        exact (AlgebraicGeometry.HilbertFunctor.map_mem_iff_tmul_mkQ_piece_eq_zero n h B A φ PB Qφ hQφI
          (D k) (G k) (hG k)).trans (hJf k A φ)
      show (∀ (ψ' : R →+* A) (hψ' : (Spec.map (CommRingCat.ofHom φ) ≫ eU.hom ≫ U.ι) ≫ πH =
          Spec.map (CommRingCat.ofHom ψ')), Cond A ψ' ((pt A ψ').symm ⟨_, hψ'⟩)) ↔ _
      rw [Ideal.map_iSup, iSup_eq_bot]
      constructor
      · intro hall k
        have := hall (φ.comp ψB) hφ'
        rw [hpt_eq, hCond] at this
        exact (hk k).1 (this k)
      · intro hall ψ' hψ'
        have hψ'eq : ψ' = φ.comp ψB := HilbR.ringHom_eq_of_specMap_eq (hψ'.symm.trans hφ')
        subst hψ'eq
        rw [hpt_eq, hCond]
        intro k
        exact (hk k).2 (hall k))
  obtain ⟨C, ι, hι, hlfp, hC⟩ := key
  refine ⟨C, ι, hι, hlfp, fun A _ ψ P => ?_⟩
  refine (hC A (pt A ψ P).1).trans ⟨fun H => ?_, fun H ψ' hψ' => ?_⟩
  · have := H ψ (pt A ψ P).2
    rwa [Subtype.coe_eta, Equiv.symm_apply_apply] at this
  · have hψ'eq : ψ' = ψ := HilbR.ringHom_eq_of_specMap_eq (hψ'.symm.trans (pt A ψ P).2)
    subst hψ'eq
    rwa [Subtype.coe_eta, Equiv.symm_apply_apply]
end S_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg
end FermatProofs
end
section

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg
    (R : Type) [CommRing R] (n : ℕ) (h : ℕ → ℕ)
    (hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] (ψ : R →+* A),
      Point A n h ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) πH)
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B) (P : Point A n h) (Q : Point B n h),
        Q.I = Ideal.map (MvPolynomial.map φ) P.I →
        (pt B (φ.comp ψ) Q).1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).1)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) R)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p ∈ I₀)
    (hfg : I₀.FG) (m : ℕ) :
    ∃ (C : Scheme.{0}) (ι : C ⟶ Hilb), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h),
        (∃ c : Spec (CommRingCat.of A) ⟶ C, c ≫ ι = (pt A ψ P).1) ↔
          ∀ (d : ℕ), m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
            F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ P.I := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_forall_mem_of_isHomogeneous_of_le_of_fg.solution
end
