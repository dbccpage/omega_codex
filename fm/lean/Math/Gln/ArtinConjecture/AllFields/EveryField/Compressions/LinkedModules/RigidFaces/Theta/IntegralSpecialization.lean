import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
open RankInduction₂ IsLocalRing LocalRingUniversalProperty Function
open ArtinSoluble.CA (IsCNL)
variable {U U' B R : Type} [CommRing U] [CommRing U'] [CommRing B] [CommRing R] {Y 𝔭 𝔰 : Ideal U} {f : U →+* B}

theorem exists_fin [Algebra U R] [Algebra U' B] {v : Set B} (fg : (Submodule.span U' v).FG) (int : ∀ x ∈ v, IsIntegral U' x) {σ : B →+* R} {i : U' →+* U}
    (e : σ.comp (algebraMap U' B) = (algebraMap U R).comp i) : ∃ A : Subalgebra U R, Module.Finite U A ∧ ∀ x ∈ v, σ x ∈ A := by
  obtain ⟨s, le, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset v).1 fg
  refine ⟨Algebra.adjoin U (σ '' s), Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image σ)
    (Set.forall_mem_image.2 fun x m => (int x (le m)).map_of_comp_eq i σ e.symm), fun x m => ?_⟩
  replace m := h.le (Submodule.subset_span m)
  induction m using Submodule.span_induction with
  | mem x m => exact Algebra.subset_adjoin ⟨x, m, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, e]; exact mul_mem (Subalgebra.algebraMap_mem _ _) a

theorem exists_join {Λ : Type} [CommRing Λ] {f' : U' →+* Λ} (h : f.Finite) (h' : f'.Finite) {s : U →+* R} {σ : B →+* R} {σ' : Λ →+* R} {i} (e : σ.comp f = s) (e' : σ'.comp f' = s.comp i) :
    ∃ (A : Type) (_ : CommRing A) (g : U →+* A) (φ : A →+* R) (τ : B →+* A) (τ' : Λ →+* A), g.Finite ∧ Injective φ ∧ φ.comp g = s ∧ φ.comp τ = σ ∧ φ.comp τ' = σ' ∧ τ'.comp f' = g.comp i := by
  algebraize [f, f', s]
  obtain ⟨A, _, m⟩ := exists_fin (U' := U) (v := .univ) (by simpa using Module.Finite.fg_top) (fun x _ => .of_finite _ x) (i := .id U) e
  obtain ⟨A', _, m'⟩ := exists_fin (U' := U') (v := .univ) (by simpa using Module.Finite.fg_top) (fun x _ => .of_finite _ x) e'
  exact ⟨↥(A ⊔ A'), inferInstance, algebraMap _ _, (A ⊔ A').val, σ.codRestrict _ fun x => Algebra.mem_sup_left (m x trivial), σ'.codRestrict _ fun x => Algebra.mem_sup_right (m' x trivial),
    RingHom.finite_algebraMap.2 (A.finite_sup A'), Subtype.val_injective, rfl, rfl, rfl, RingHom.ext fun x => Subtype.ext congr($e' x)⟩

theorem local_of_finite [IsLocalRing U] [IsLocalRing B] (h : f.Finite) : IsLocalHom f :=
  ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f h.to_isIntegral _))

theorem completeNoetherianLocal_of_finite [IsDomain B] (h : f.Finite) (c : IsCNL (U ⧸ Y)) (l : Y ≤ RingHom.ker f) : IsCNL B :=
  ArtinSoluble.CA.isCNL_of_finite_of_isDomain (Ideal.Quotient.lift Y f l) (.of_comp_finite (f := Ideal.Quotient.mk Y) h)

theorem exists_spec [Y.IsPrime] (r : RegAt Y 𝔭) (h : f.Finite) {j : B →+* _} (e : j.comp f = gen Y) {s : U →+* R} (l : Y ≤ RingHom.ker s) (u : ∀ a ∉ 𝔭, IsUnit (s a)) :
    ∃ σ : B →+* R, σ.comp f = s ∧ (∀ x a c, gen Y c * j x = gen Y a → s c * σ x = s a) ∧ ∀ x, ∃ a, ∃ c ∉ 𝔭, gen Y c * j x = gen Y a := by
  have fr (x) : ∃ a, ∃ c ∉ 𝔭, gen Y c * j x = gen Y a := by
    obtain ⟨a, b, nb, k⟩ := ThetaCoefficients.exists_frac (j x)
    obtain ⟨a', b', m, z⟩ := ThetaCoefficients.exists_denom ‹_› r (.id U) (gen Y) (fun _ => ThetaCoefficients.gen_eq_zero.1) (e ▸ (h.to_isIntegral x).map j) k nb
    simp only [← ThetaCoefficients.gen_eq_zero (J := Y), map_sub, map_mul, RingHom.id_apply] at z nb
    exact ⟨a', b', m, mul_left_cancel₀ nb (by linear_combination gen Y b' * k - z)⟩
  choose a c m k using id fr
  choose σ hσ using fun x => (u _ (m x)).dvd (a := s (a x))
  have sp (x a' c') (h : gen Y c' * j x = gen Y a') : s c' * σ x = s a' := by
    have : s (c' * a x - c x * a') = 0 := l (ThetaCoefficients.gen_eq_zero.1 (by rw [map_sub, map_mul, map_mul, ← k, ← h]; ring))
    rw [map_sub, map_mul, map_mul, hσ] at this
    exact (u _ (m x)).mul_left_cancel (by linear_combination this)
  have al (a) : σ (f a) = s a := by simpa using sp (f a) a 1 (by simp [← e])
  refine ⟨.mk' ⟨⟨σ, by simpa using al 1⟩, fun x y => ?_⟩ fun x y => ?_, RingHom.ext al, sp, fr⟩ <;> apply ((u _ (m x)).mul (u _ (m y))).mul_left_cancel
  · have := sp (x * y) (a x * a y) (c x * c y) (by simp only [map_mul, ← k]; ring)
    simp only [map_mul, hσ] at this; dsimp; linear_combination this
  · have := sp (x + y) (a x * c y + c x * a y) (c x * c y) (by simp only [map_mul, map_add, ← k]; ring)
    simp only [map_mul, map_add, hσ] at this; dsimp; linear_combination this

theorem exists_order [Y.IsPrime] [IsCNL B] (r : RegAt Y 𝔭) (h : f.Finite) {j : B →+* _} (e : j.comp f = gen Y) (q : 𝔰.IsPrime) (ge : Y ≤ 𝔰) (le : 𝔰 ≤ 𝔭) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsCNL O) (π : B →+* O) (𝔮 : Ideal O), Surjective π ∧ 𝔮.IsPrime ∧ RingHom.ker (π.comp f) = 𝔰 ∧ 𝔮.comap (π.comp f) = 𝔭 ∧
      ∀ x, ∃ a, ∃ c ∉ 𝔭, gen Y c * j x = gen Y a ∧ π (f c) * π x = π (f a) := by
  obtain ⟨R, _, _, _, s, g⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (s : U →+* R), IsGerm 𝔰 𝔭 s := by
    have p := r.1
    have := (germ_bot p).isPrime q bot_le le
    exact ⟨_ ⧸ 𝔰.map (algebraMap U (Localization.AtPrime 𝔭)), inferInstance, inferInstance, .of_surjective' _ Ideal.Quotient.mk_surjective, _, (germ_bot p).quot bot_le⟩
  obtain ⟨σ, rfl, sp, fr⟩ := exists_spec r h e (s := s) (fun _ m => g.zero (ge m)) fun _ => g.unit.2
  exact ⟨σ.range, inferInstance, inferInstance, ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ σ.rangeRestrict_surjective, σ.rangeRestrict, (maximalIdeal R).comap σ.range.subtype, σ.rangeRestrict_surjective,
    inferInstance, le_antisymm (fun _ z => sat_le q le_rfl le (g.ker.1 (congrArg Subtype.val z))) fun _ m => Subtype.ext (g.zero m), Ideal.ext fun _ => g.unit.not_left,
    fun x => let ⟨a, c, m, k⟩ := fr x; ⟨a, c, m, k, Subtype.ext (sp x a c k)⟩⟩

theorem exists_image [IsLocalRing U] [IsCNL B] [IsLocalRing R] [IsDomain R] (h : f.Finite) (σ : B →+* R) (l : IsLocalHom (σ.comp f)) {𝔮 : Ideal R} (z : 𝔮.comap (σ.comp f) ≤ RingHom.ker (σ.comp f)) :
    IsLocalHom σ ∧ ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (π : B →+* O) (j : O →+* R), IsLocalHom j ∧ 𝔮.comap j = ⊥ ∧ j.comp π = σ := by
  have lo : IsLocalHom σ := ((local_hom_TFAE σ).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f h.to_isIntegral _ (by
    rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)))
  refine ⟨lo, σ.range, inferInstance, ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ σ.rangeRestrict_surjective, σ.rangeRestrict, σ.range.subtype,
    ⟨σ.rangeRestrict_surjective.forall.2 fun x u => (IsUnit.of_map σ x u).map _⟩, (Submodule.eq_bot_iff _).2 (σ.rangeRestrict_surjective.forall.2 fun x m => Subtype.ext (by_contra fun ne => ?_)), rfl⟩
  let := f.toAlgebra
  have := RingHom.ker_isPrime σ
  exact (CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff (R := U) (I := RingHom.ker σ) (J := 𝔮.comap σ) (Ideal.ker_le_comap σ) ⟨m, ne⟩ (h.to_isIntegral x)).not_ge z

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidFaceTheta
