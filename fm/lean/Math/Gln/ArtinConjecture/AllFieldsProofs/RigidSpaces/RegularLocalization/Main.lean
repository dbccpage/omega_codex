import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.GlobalBound
import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Localization
import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.SerreCriterion
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular1
open IsLocalRing

theorem withBot_eq_of_add_one {D : WithBot ℕ∞} {n : ℕ} (h : D + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    D = n := by
  induction D using WithBot.recBotCoe with
  | bot =>
    have h' : (⊥ : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by simpa using h
    exact absurd h' WithBot.bot_ne_coe
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h' : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      have h'' : (⊤ : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h'
      rw [top_add] at h''
      exact absurd h''.symm (ENat.natCast_ne_top _)
    | coe k =>
      have h2 : ((k + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have h3 : k + 1 = n + 1 := by exact_mod_cast h2
      have : k = n := by omega
      subst this; rfl

theorem isLocalRing_quotient {A : Type} [CommRing A] [IsLocalRing A] {I : Ideal A} (h : I ≠ ⊤) :
    IsLocalRing (A ⧸ I) :=
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem exists_quotient (A : Type) [CommRing A] [IsRegularLocalRing A] [IsDomain A] (n : ℕ)
    (hn : ringKrullDim A = (n + 1 : ℕ)) :
    ∃ x ∈ maximalIdeal A, x ≠ 0 ∧ ∃ _ : IsRegularLocalRing (A ⧸ Ideal.span {x}),
      ringKrullDim (A ⧸ Ideal.span {x}) = n := by
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfg
  have hsf : (maximalIdeal A).spanFinrank = n + 1 := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hn
    exact_mod_cast h
  rw [hsf] at hs
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe hs
  have hsn : s.ncard = n + 1 := by
    rw [← Set.Finite.cast_ncard_eq hsfin] at hs
    exact_mod_cast hs
  obtain ⟨x, hx⟩ : s.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsn
  have hxm : x ∈ maximalIdeal A := hspan ▸ Submodule.subset_span hx
  have hdiff : (s \ {x}).ncard = n := by
    rw [Set.ncard_sdiff_singleton_of_mem hx, hsn]
    rfl
  have hspan' : maximalIdeal A = Ideal.span {x} ⊔ Ideal.span (s \ {x}) := by
    rw [← hspan, ← Submodule.span_union]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy, hyx⟩
    · rintro (rfl | ⟨hy, -⟩)
      · exact hx
      · exact hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : maximalIdeal A = Ideal.span (s \ {0}) := by
      rw [hspan']
      simp
    have hle := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (hsfin.sdiff (t := {0}))
    rw [show Submodule.span A (s \ {0}) = maximalIdeal A from this.symm, hsf, hdiff] at hle
    omega
  have hne : Ideal.span {x} ≠ ⊤ := by
    intro h
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (top_le_iff.mp (h ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))))
  have : IsLocalRing (A ⧸ Ideal.span {x}) := isLocalRing_quotient hne
  have : IsNoetherianRing (A ⧸ Ideal.span {x}) := inferInstance
  have hdim : ringKrullDim (A ⧸ Ideal.span {x}) = n := by
    have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
      (IsSMulRegular.of_ne_zero hx0) (by rw [ringJacobson_eq_maximalIdeal A]; exact hxm)
    rw [hn] at h
    exact withBot_eq_of_add_one h
  refine ⟨x, hxm, hx0, ?_, hdim⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hdim, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective, hspan', Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A ⧸ Ideal.span {x})
    ((hsfin.sdiff (t := {x})).image (Ideal.Quotient.mk (Ideal.span {x})))
  have h2 := Set.ncard_image_le (f := Ideal.Quotient.mk (Ideal.span {x})) (hsfin.sdiff (t := {x}))
  rw [hdiff] at h2
  exact_mod_cast h1.trans h2


open ArtinAllFieldsProofs.HomStack

theorem finiteFreeResolution_of_isRegularLocalRing (hdom : ∀ (B : Type) [CommRing B] [IsRegularLocalRing B], IsDomain B) :
    ∀ (n : ℕ) (A : Type) [CommRing A] [IsRegularLocalRing A], ringKrullDim A = (n : WithBot ℕ∞) →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], HasFiniteFreeResolution₂ A M n := by
  intro n
  induction n with
  | zero =>
    intro A _ _ hA M _ _ _
    have hm : (maximalIdeal A).spanFinrank = 0 := by
      have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hA
      exact_mod_cast h
    have hbot : maximalIdeal A = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hm
    have hfield : IsField A := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot
    let _ : Field A := hfield.toField
    have : Module.Free A M := Module.Free.of_divisionRing A M
    exact HasFiniteFreeResolution₂.of_free
  | succ n ih =>
    intro A _ _ hA M _ _ _
    have := hdom A
    obtain ⟨x, hxm, hx0, hreg, hdim⟩ := exists_quotient A n hA
    exact global hxm (IsSMulRegular.of_ne_zero hx0)
      (fun N _ _ _ => ih (A ⧸ Ideal.span {x}) hdim N) M

theorem finiteFreeResolution_residueField_localization (hdom : ∀ (B : Type) [CommRing B] [IsRegularLocalRing B], IsDomain B)
    (A : Type) [CommRing A] [IsRegularLocalRing A] (P : Ideal A) [P.IsPrime] :
    ∃ n : ℕ, HasFiniteFreeResolution₂ (Localization.AtPrime P) (ResidueField (Localization.AtPrime P)) n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) :=
    ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩
  have hQ : HasFiniteFreeResolution₂ A (A ⧸ P) n := finiteFreeResolution_of_isRegularLocalRing hdom n A hn (A ⧸ P)
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ P) P.primeCompl = nonZeroDivisors (A ⧸ P) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero ?_
      intro h0
      exact ha (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    · intro hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨a, fun h => nonZeroDivisors.ne_zero hy (Ideal.Quotient.eq_zero_iff_mem.mpr h), rfl⟩
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ P) P.primeCompl) P.ResidueField := by
    rw [hsub]
    infer_instance
  have hmod := (isLocalizedModule_iff_isLocalization (S := P.primeCompl) (A := A ⧸ P)
    (Aₛ := P.ResidueField)).mpr hloc
  exact ⟨n, HasFiniteFreeResolution₂.of_isLocalizedModule P.primeCompl (Localization.AtPrime P) n
    (IsScalarTower.toAlgHom A (A ⧸ P) P.ResidueField).toLinearMap hQ⟩

theorem isRegularRing_of_isRegularLocalRing
    (hdom : ∀ (B : Type) [CommRing B] [IsRegularLocalRing B], IsDomain B)
    (A : Type) [CommRing A] [IsRegularLocalRing A] : IsRegularRing A :=
  isRegularRing_iff.mpr fun P _ =>
    let ⟨_, h⟩ := finiteFreeResolution_residueField_localization hdom A P
    serre h

end ArtinAllFieldsProofs.RRegular1
