import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingFields
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter Matrix Galois

variable {p n : ℕ} [Fact p.Prime] {P : DeRhamRing p} {L k : Type} [Field L] [Field k]

namespace Transport

theorem exists_hom (i : L →+* k) (e : AlgebraicClosure k ≃+* AlgebraicClosure L)
    (he : ∀ x, e.symm (algebraMap _ _ x) = algebraMap _ _ (i x)) :
    ∃ f : GaloisGroup k →ₜ* GaloisGroup L, ∀ σ x, f σ (e x) = e (σ x) := by
  let _ := i.toAlgebra
  let _ := e.symm.toRingHom.toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure k) :=
    .of_algebraMap_eq fun x => (he x).symm
  refine ⟨Field.absoluteGaloisGroup.mapOfAlgebra L k, fun σ x => e.symm_apply_eq.1 ?_⟩
  exact ((σ.restrictScalars L).restrictNormal_commutes (AlgebraicClosure L) (e x)).trans
    (congrArg σ (e.symm_apply_apply x))

theorem exists_inverse_homs (i : L ≃+* k) : ∃ (e : AlgebraicClosure k ≃+* AlgebraicClosure L)
    (f : GaloisGroup k →ₜ* GaloisGroup L) (f' : GaloisGroup L →ₜ* GaloisGroup k),
    (∀ σ x, f σ (e x) = e (σ x)) ∧ (∀ σ x, f' σ (e.symm x) = e.symm (σ x)) ∧
    Function.LeftInverse f f' := by
  let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure k) (AlgebraicClosure L) i.symm
  obtain ⟨f, hf⟩ := exists_hom i.toRingHom e (IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ _)
  obtain ⟨f', hf'⟩ := exists_hom i.symm.toRingHom e.symm (IsAlgClosure.equivOfEquiv_algebraMap _ _ _)
  exact ⟨e, f, f', hf, hf', fun σ => AlgEquiv.ext fun x => by
    simpa [hf'] using hf (f' σ) (e.symm x)⟩

variable {e : AlgebraicClosure k ≃+* AlgebraicClosure L} {f : GaloisGroup k →ₜ* GaloisGroup L}
  {t : GaloisGroup L →ₜ* GL (Fin n) (PadicAlgCl p)}

theorem dual_comp (σ : GaloisGroup k) : dual (t.comp f) σ = dual t (f σ) :=
  congrArg (fun τ => (t τ).valᵀ) (map_inv f σ)

theorem irreducible_comp (hf : Function.Surjective f) (h : AbelianCuspForms.Irreducible t) :
    AbelianCuspForms.Irreducible (t.comp f) :=
  ⟨h.1, fun V hV => h.2 V (hf.forall.2 hV)⟩

theorem isDeRhamEverywhere_comp (hf : ∀ σ x, f σ (e x) = e (σ x))
    (h : IsDeRhamEverywhere P (dual t)) : IsDeRhamEverywhere P (dual (t.comp f)) := fun ι => by
  refine eq_top_mono (Submodule.span_mono fun d hd g σ hσ => ?_) (h (ι.comp e.symm.toRingHom))
  rw [dual_comp]
  exact hd g (f σ) (e.surjective.forall.2 fun x => by simpa [hf] using hσ x)

theorem hasWeights_of_comp (hf : ∀ σ x, f σ (e x) = e (σ x))
    {ι : AlgebraicClosure k →+* PadicAlgCl p} {ι' : AlgebraicClosure L →+* PadicAlgCl p}
    (hι : ∀ x, ι' (e x) = ι x) {w : Multiset ℤ} (h : HasWeights (dual (t.comp f)) ι w) :
    HasWeights (dual t) ι' w := by
  obtain ⟨b, a, ha, h⟩ := h
  refine ⟨b, a, ha, h.mono fun g ⟨σ, hσ, hb⟩ => ⟨f σ, ?_, by rwa [← dual_comp]⟩⟩
  exact e.surjective.forall.2 fun x => by rw [hf, hι, hι, hσ]

variable [NumberField L] [NumberField k]

theorem cyclotomicCharacter_map (hf : ∀ σ x, f σ (e x) = e (σ x)) (σ : GaloisGroup k) :
    cyclotomicCharacter _ p (f σ).toRingEquiv = cyclotomicCharacter _ p σ.toRingEquiv := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) (p ^ m)
  have hζ' := hζ.map_of_injective e.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p _ _ hζ'.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one]
  exact hf σ ζ

theorem eventually_unramified_of_comp (hf : ∀ σ x, f σ (e x) = e (σ x))
    (h : ∀ᶠ v : Place k in cofinite, ∀ σ, IsInertia v σ → t.comp f σ = 1) :
    ∀ᶠ v : Place L in cofinite, ∀ σ, IsInertia v σ → t σ = 1 := by
  have := f.toMonoidHom.range.quotient_finite_of_isOpen
    (InductionPlaces.isOpenEmbedding (f := f.toMonoidHom) hf f.continuous).isOpen_range
  filter_upwards [InductionPlaces.eventually_isInertia (f := f.toMonoidHom) hf h] with v hv σ hσ
  obtain ⟨w, τ, hw, hτ, rfl⟩ := hv σ hσ
  exact hw τ hτ

theorem isAbelianRep_of_comp (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) (hf : ∀ σ x, f σ (e x) = e (σ x))
    (h : IsAbelianRep (t.comp f)) : IsAbelianRep t :=
  abelianDescent (abelianIffWeil h₀) (abelianSubquotient jordanHolder) L k p n e f t hf h

theorem weilOfWeightOne_of_comp (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) (hf : ∀ σ x, f σ (e x) = e (σ x))
    (h : AbelianCuspForms.WeilOfWeightOne (t.comp f)) : AbelianCuspForms.WeilOfWeightOne t := by
  obtain ⟨t', -, ht, M, _, hM, ψ, Q, hQ⟩ := (abelianIffWeil h₀ L p n t).1.1
    (isAbelianRep_of_comp h₀ hf ((abelianIffWeil h₀ k p n _).2 h))
  obtain ⟨_, _, _, _, _, h⟩ := h
  refine ⟨M, _, hM, ψ, Q, ?_⟩
  filter_upwards [hQ, eventually_unramified_of_comp hf
    (h.mono fun v hv σ ⟨𝔓, h₁, h₂, hσ⟩ => (hv.1 𝔓 h₁ h₂ σ).1 hσ)] with v hv hI
  exact ⟨fun 𝔓 h₁ h₂ σ => ⟨fun hσ => hI σ ⟨𝔓, h₁, h₂, hσ⟩,
    fun hσ => (ht σ).symm.trans ((hv.1 𝔓 h₁ h₂ σ).2 hσ)⟩, hv.2⟩

theorem weilOfWeightOne_of_constituent (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) {d : ℕ}
    {A : AbelianCuspForms.Pair L (PadicAlgCl p)} (h : AbelianCuspForms.Constituent A.A A.φ d t) :
    AbelianCuspForms.WeilOfWeightOne t :=
  (((h₀ L p).sum n t).2 ⟨1, fun _ => A, fun _ => n, fun _ => d, fun _ => t,
    (LinearEquiv.funUnique (Fin 1) _ _).symm, fun _ => h, fun _ _ _ => rfl⟩).2

theorem exists_constituent (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) (ht : AbelianCuspForms.Irreducible t)
    (hw : AbelianCuspForms.WeilOfWeightOne t) :
    ∃ (A : AbelianCuspForms.Pair L (PadicAlgCl p)) (d : ℕ), AbelianCuspForms.Constituent A.A A.φ d t := by
  have hss : AbelianCuspForms.Semisimple t := fun V hV => by
    obtain rfl | rfl := ht.2 V hV
    · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
    · exact ⟨⊥, by simp [AbelianCuspForms.Stable], isCompl_top_bot⟩
  obtain ⟨r, A, m, d, s, j, hs, hj⟩ := ((h₀ L p).sum n t).1 ⟨hss, hw⟩
  have : Nonempty (Fin n) := ⟨⟨0, ht.1⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (j.map_ne_zero_iff.2 one_ne_zero)
  let π := LinearMap.proj i ∘ₗ j.toLinearMap
  have hπ (σ x) : π ((t σ).val *ᵥ x) = (s i σ).val *ᵥ π x := hj σ x i
  have hinj : Function.Injective π := LinearMap.ker_eq_bot.1 <|
    (ht.2 _ fun σ x hx => by rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.1 hx, mulVec_zero]).resolve_right
      fun h => hi (LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) 1)
  let u := LinearEquiv.piCongrRight fun _ : Fin (d i) =>
    .ofBijective π ⟨hinj, (Function.surjective_eval i).comp j.surjective⟩
  obtain ⟨hd, -, T, c, hc, hT, hrange⟩ := hs i
  refine ⟨A i, d i, hd, ht, T, c ∘ₗ u.toLinearMap, hc.comp u.injective, fun σ x => ?_, ?_⟩
  · exact (congrArg c (funext fun a => hπ σ (x a))).trans (hT σ (u x))
  · rwa [← u.surjective.range_comp c] at hrange

end Transport

open Transport
variable [NumberField L] [NumberField k]

theorem FontaineMazurOver.of_ringEquiv (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) (i : L ≃+* k)
    (h : FontaineMazurOver P k) : FontaineMazurOver P L := by
  intro n t hirr hram hdR hw
  obtain ⟨e, f, f', hf, hf', hinv⟩ := exists_inverse_homs i
  have ht : (t.comp f).comp f' = t := DFunLike.ext _ _ fun σ => congrArg t (hinv σ)
  refine (h n (t.comp f) (irreducible_comp hinv.surjective hirr)
    (eventually_unramified_of_comp hf' (by rwa [ht])) (isDeRhamEverywhere_comp hf hdR)
    fun ι w hι => hw (ι.comp e.symm.toRingHom) w (hasWeights_of_comp hf (by simp) hι)).imp ?_
    (isAbelianRep_of_comp h₀ hf)
  rintro ⟨U, hU, w, hw, h⟩
  refine ⟨U.map f.toMonoidHom,
    ⟨ne_zero_of_dvd_ne_zero hU.index_ne_zero (U.index_map_dvd hinv.surjective)⟩, w, hw, ?_⟩
  rintro τ ⟨σ, hσ, hτ : f σ = τ⟩
  rw [← hτ, cyclotomicCharacter_map hf]
  exact h σ hσ

theorem ConstituentsAreDeRhamOver.of_ringEquiv (h₀ : AbelianCuspForms.GaloisFormAllNumberFields) (i : L ≃+* k)
    (h : ConstituentsAreDeRhamOver P k) : ConstituentsAreDeRhamOver P L := by
  intro n d t A hA
  obtain ⟨e, f, f', hf, hf', hinv⟩ := exists_inverse_homs i
  have ht : (t.comp f).comp f' = t := DFunLike.ext _ _ fun σ => congrArg t (hinv σ)
  obtain ⟨B, d', hB⟩ := exists_constituent h₀ (irreducible_comp hinv.surjective hA.2.1)
    (weilOfWeightOne_of_comp h₀ hf' (ht.symm ▸ weilOfWeightOne_of_constituent h₀ hA))
  obtain ⟨hdR, hw⟩ := h n d' _ B hB
  exact ⟨ht ▸ isDeRhamEverywhere_comp hf' hdR, fun ι => (hw (ι.comp e.toRingHom)).imp fun _ =>
    .imp_left (hasWeights_of_comp hf fun _ => rfl)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
