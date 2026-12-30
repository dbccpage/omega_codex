import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.ResolutionLocalization
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.StablyFree
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.StablyFreeIdealPrincipal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2
open IsLocalRing RingTheory.Sequence

section ideal
variable {A : Type} [CommRing A] (S : Submonoid A) {B : Type} [CommRing B] [Algebra A B]
  [IsLocalization S B]

def idealMap (J : Ideal A) (J' : Ideal B) (hJ : J.map (algebraMap A B) = J') : J →ₗ[A] J' where
  toFun p := ⟨algebraMap A B p, hJ ▸ Ideal.mem_map_of_mem _ p.2⟩
  map_add' p q := by apply Subtype.ext; simp
  map_smul' c p := by apply Subtype.ext; simp [Algebra.smul_def]

theorem isLocalizedModule_idealMap (hinj : Function.Injective (algebraMap A B)) (J : Ideal A)
    (J' : Ideal B) (hJ : J.map (algebraMap A B) = J') :
    IsLocalizedModule S (idealMap J J' hJ) := by
  refine IsLocalizedModule.mk (isUnit_end_of_isLocalization (B := B) S _) ?_ ?_
  · rintro ⟨y, hy⟩
    rw [← hJ, IsLocalization.mem_map_algebraMap_iff S B] at hy
    obtain ⟨⟨a, s⟩, h⟩ := hy
    refine ⟨(a, s), ?_⟩
    apply Subtype.ext
    simp only [idealMap, LinearMap.coe_mk, AddHom.coe_mk]
    change (s : A) • y = _
    rw [Algebra.smul_def, mul_comm]
    exact h
  · intro p q h
    refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    exact Subtype.ext (hinj (congrArg Subtype.val h))

end ideal

section regular
variable {A : Type} [CommRing A]

theorem exists_gen_seq [IsRegularLocalRing A] [ArtinAllFields.IsCM A] :
    ∃ l : List A, Ideal.ofList l = maximalIdeal A ∧ IsWeaklyRegular A l ∧
      l.length = (maximalIdeal A).spanFinrank := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  have hof : Ideal.ofList s.toList = maximalIdeal A := by
    rw [← hspan]
    unfold Ideal.ofList
    congr 1
    ext y; simp
  refine ⟨s.toList, hof, ?_, by rw [Finset.length_toList, hcard]⟩
  refine (ArtinAllFields.IsCM.isRegular (fun a ha => ?_) ?_).toIsWeaklyRegular
  · rw [← hof]; exact Ideal.subset_span ha
  · have h1 := maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at h1
    have h2 : (maximalIdeal A).height = ((maximalIdeal A).spanFinrank : ℕ∞) := by
      exact_mod_cast h1
    rw [hof, h2, Finset.length_toList, hcard]

end regular

section primehead
variable {A : Type} [CommRing A]

theorem prime_head (hDom : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsDomain R)
    [IsRegularLocalRing A] {x : A} {rest : List A}
    (hof : Ideal.ofList (x :: rest) = maximalIdeal A) (hreg : IsWeaklyRegular A (x :: rest))
    (hlen : (x :: rest).length = (maximalIdeal A).spanFinrank) : Prime x := by
  classical
  have := hDom A
  have hr := ((isWeaklyRegular_cons_iff A x rest).mp hreg).1
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hr (by simp : (0 : A) • (1 : A) = (0 : A) • (0 : A)))
  have hxm : x ∈ maximalIdeal A := by
    rw [← hof]; exact Ideal.subset_span (List.mem_cons_self)
  set I := Ideal.span {x} with hI
  have hIm : I ≤ maximalIdeal A := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hxm
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hIm))
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  have : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal A).map (Ideal.Quotient.mk I) = maximalIdeal (A ⧸ I) := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal A) with h | h
    · exfalso
      have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk I)) h
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.comap_top,
        Ideal.mk_ker, sup_eq_left.mpr hIm] at h2
      exact (maximalIdeal.isMaximal A).ne_top h2
    · exact eq_maximalIdeal h
  have hgen : maximalIdeal (A ⧸ I) = Ideal.ofList (rest.map (Ideal.Quotient.mk I)) := by
    rw [← hmap, ← hof, Ideal.map_ofList, List.map_cons, Ideal.ofList_cons,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), Ideal.span_singleton_eq_bot.mpr rfl,
      bot_sup_eq]
  have hspan : (maximalIdeal (A ⧸ I)).spanFinrank ≤ rest.length := by
    rw [hgen]
    unfold Ideal.ofList
    have hfin : {r | r ∈ rest.map (Ideal.Quotient.mk I)}.Finite :=
      (List.finite_toSet _)
    refine (Submodule.spanFinrank_span_le_ncard_of_finite hfin).trans ?_
    have : {r | r ∈ rest.map (Ideal.Quotient.mk I)} =
        ((rest.map (Ideal.Quotient.mk I)).toFinset : Set (A ⧸ I)) := by
      ext; simp
    rw [this, Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans (by simp)
  have hdim : ringKrullDim (A ⧸ I) + 1 = ringKrullDim A := by
    apply ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hr
    rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hxm
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A), ← hlen, List.length_cons] at hdim
  have hdimQ : ringKrullDim (A ⧸ I) = (rest.length : WithBot ℕ∞) := by
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ I))))
    rw [← he] at hdim ⊢
    have h3 : e + 1 = (rest.length : ℕ∞) + 1 := by
      have := hdim
      push_cast at this
      exact_mod_cast this
    have h4 : e = (rest.length : ℕ∞) := by
      induction e using ENat.recTopCoe with
      | top =>
        rw [top_add] at h3
        exact absurd h3.symm (by norm_cast)
      | coe k =>
        have h5 : k + 1 = rest.length + 1 := by exact_mod_cast h3
        rw [show k = rest.length by omega]
    rw [h4]; rfl
  have : IsRegularLocalRing (A ⧸ I) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdimQ]; exact_mod_cast hspan
  have := hDom (A ⧸ I)
  exact (Ideal.span_singleton_prime hx0).mp ((Ideal.Quotient.isDomain_iff_prime I).mp inferInstance)

end primehead

section main

theorem projective_of_localizations_principal {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (I : Ideal B)
    (h : ∀ (𝔫 : Ideal B) [𝔫.IsMaximal],
      (I.map (algebraMap B (Localization.AtPrime 𝔫))).IsPrincipal) :
    Module.Projective B I := by
  have : Module.FinitePresentation B I := Module.finitePresentation_of_finite B I
  apply Module.projective_of_localization_maximal
  intro 𝔫 h𝔫
  let C := Localization.AtPrime 𝔫
  let J := I.map (algebraMap B C)
  have hle : 𝔫.primeCompl ≤ nonZeroDivisors B := Ideal.primeCompl_le_nonZeroDivisors 𝔫
  have hinj : Function.Injective (algebraMap B C) := IsLocalization.injective C hle
  have := isLocalizedModule_idealMap 𝔫.primeCompl hinj I J rfl
  let e : LocalizedModule 𝔫.primeCompl I ≃ₗ[C] J :=
    LinearEquiv.extendScalarsOfIsLocalization 𝔫.primeCompl C
      (IsLocalizedModule.iso 𝔫.primeCompl (idealMap I J rfl))
  have : IsDomain C := IsLocalization.isDomain_localization hle
  have hP : Module.Projective C J := by
    obtain ⟨g, hg⟩ := (h 𝔫).principal
    by_cases hg0 : g = 0
    · have hJ : J = ⊥ := by
        change Ideal.map (algebraMap B (Localization.AtPrime 𝔫)) I = ⊥
        rw [hg, hg0]; exact Ideal.span_singleton_eq_bot.mpr rfl
      have : Subsingleton J := by
        rw [hJ]; infer_instance
      infer_instance
    · let e2 : C ≃ₗ[C] J :=
        LinearEquiv.toSpanNonzeroSingleton C C g hg0 ≪≫ₗ LinearEquiv.ofEq _ _ hg.symm
      exact Module.Projective.of_equiv e2
  exact Module.Projective.of_equiv e.symm

theorem ufd_aux
    (hDom : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsDomain R)
    (hReg : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsRegularRing R)
    (hCM : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], ArtinAllFields.IsCM R) :
    ∀ (n : ℕ) (A : Type) [CommRing A] [IsRegularLocalRing A],
      (maximalIdeal A).spanFinrank = n → UniqueFactorizationMonoid A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ hn
  have := hDom A
  have := hCM A
  obtain ⟨l, hof, hreg, hlen⟩ := exists_gen_seq (A := A)
  rcases l with _ | ⟨x, rest⟩
  · apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    intro p hp hh
    exfalso
    have hp0 : p = ⊥ := by
      have := le_maximalIdeal hp.ne_top
      rw [← hof, Ideal.ofList_nil] at this
      exact le_bot_iff.mp this
    rw [hp0, Ideal.height_bot] at hh
    exact zero_ne_one hh
  · have hx := prime_head hDom hof hreg hlen
    have hxm : x ∈ maximalIdeal A := by
      rw [← hof]; exact Ideal.subset_span (List.mem_cons_self)
    let B := Localization.Away x
    rw [UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime hx B]
    have hle : Submonoid.powers x ≤ nonZeroDivisors A :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hx.ne_zero
    have : IsDomain B := IsLocalization.isDomain_localization hle
    have : IsNoetherianRing B :=
      IsLocalization.isNoetherianRing (Submonoid.powers x) B inferInstance
    have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hle
    apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    intro I hI hh
    have hproj : Module.Projective B I := by
      apply projective_of_localizations_principal
      intro 𝔫 h𝔫
      let C := Localization.AtPrime 𝔫
      let 𝔮 := 𝔫.comap (algebraMap A B)
      have : IsLocalization.AtPrime C 𝔮 :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers x) C 𝔫
      have := hReg A
      let eC : Localization.AtPrime 𝔮 ≃ₐ[A] C := IsLocalization.algEquiv 𝔮.primeCompl _ _
      have : IsRegularLocalRing C := IsRegularLocalRing.of_ringEquiv eC.toRingEquiv
      have : IsDomain C := IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors 𝔫)
      have hxq : x ∉ 𝔮 := by
        intro hxq
        have hu : IsUnit (algebraMap A B x) := IsLocalization.Away.algebraMap_isUnit x
        exact h𝔫.ne_top (Ideal.eq_top_of_isUnit_mem _ hxq hu)
      have hlt : 𝔮 < maximalIdeal A :=
        lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
          (fun h => hxq (h ▸ hxm))
      have hht := Ideal.height_strict_mono_of_isPrime hlt
      have hC : (maximalIdeal C).spanFinrank < n := by
        have e1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := C)
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮 C] at e1
        have e2 := maximalIdeal_height_eq_ringKrullDim (R := A)
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A), hn] at e2
        have e1' : ((maximalIdeal C).spanFinrank : ℕ∞) = 𝔮.height := by exact_mod_cast e1
        have e2' : (maximalIdeal A).height = (n : ℕ∞) := by exact_mod_cast e2
        have : ((maximalIdeal C).spanFinrank : ℕ∞) < n := by rw [e1', ← e2']; exact hht
        exact_mod_cast this
      have := ih _ hC C rfl
      by_cases hIn : I ≤ 𝔫
      · have hdisj : Disjoint (𝔫.primeCompl : Set B) I :=
          Set.disjoint_left.mpr fun b hb hbI => hb (hIn hbI)
        have := IsLocalization.isPrime_of_isPrime_disjoint 𝔫.primeCompl C I hI hdisj
        apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
        rw [IsLocalization.height_map_of_disjoint 𝔫.primeCompl I hdisj, hh]
      · obtain ⟨b, hbI, hbn⟩ := Set.not_subset.mp hIn
        have htop : I.map (algebraMap B C) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hbI)
            (IsLocalization.map_units C (⟨b, hbn⟩ : 𝔫.primeCompl))
        rw [htop]
        exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
    let P : Ideal A := I.comap (algebraMap A B)
    have hPI : P.map (algebraMap A B) = I := IsLocalization.map_under (Submonoid.powers x) B I
    have hffrA : HasFiniteFreeResolution₃ A P (x :: rest).length := finiteFreeResolution_of_isWeaklyRegular (x :: rest) hof hreg P
    have := isLocalizedModule_idealMap (Submonoid.powers x) hinj P I hPI
    have hffrB : HasFiniteFreeResolution₃ B I (x :: rest).length :=
      finiteFreeResolution_of_isLocalizedModule (S := Submonoid.powers x) hinj _ P I (idealMap P I hPI) hffrA
    obtain ⟨a, b, ⟨e⟩⟩ := stablyFree_of_finiteFreeResolution _ I hffrB hproj
    exact isPrincipal_of_prod_equiv I e

theorem ufd_of
    (hDom : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsDomain R)
    (hReg : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsRegularRing R)
    (hCM : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], ArtinAllFields.IsCM R)
    (A : Type) [CommRing A] [IsRegularLocalRing A] : UniqueFactorizationMonoid A :=
  ufd_aux hDom hReg hCM _ A rfl

end main

end ArtinAllFieldsProofs.RRegular2
