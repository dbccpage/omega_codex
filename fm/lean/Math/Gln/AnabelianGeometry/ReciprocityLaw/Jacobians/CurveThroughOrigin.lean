import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry AbelianCuspForms ProPGrothendieck.FW

namespace Arc

variable {K : Type} [Field K]

section algebra
open PowerSeries IntermediateField

variable {R F σ : Type} [CommRing R] [Algebra K R] [Field F] [Algebra K F]

theorem exists_lift (g : MvPolynomial σ K →ₐ[K] R) (hg : g.toRingHom.FormallySmooth)
    (ε : R →ₐ[K] K) :
    ∃ ψ : R →ₐ[K] K⟦X⟧, ∀ i, ψ (g (.X i)) = algebraMap K _ (ε (g (.X i))) + X := by
  let l : MvPolynomial σ K →ₐ[K] K⟦X⟧ :=
    MvPolynomial.aeval fun i => algebraMap K _ (ε (g (.X i))) + X
  let I : Ideal K⟦X⟧ := .span {X}
  let e : R →ₐ[K] K⟦X⟧ ⧸ I := (Algebra.ofId K _).comp ε
  have he : e.comp g = (Ideal.Quotient.mkₐ K I).comp l := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply _ l, MvPolynomial.aeval_X, map_add, AlgHom.commutes]
    simp [e, I]
  let := g.toRingHom.toAlgebra
  let := l.toRingHom.toAlgebra
  have : Algebra.FormallySmooth (MvPolynomial σ K) R := hg
  obtain ⟨ψ, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (R := MvPolynomial σ K) (I := I) ⟨e.toRingHom, fun p => congr($he p)⟩
  have hψ (p) : ψ (g p) = l p := ψ.commutes p
  exact ⟨⟨ψ.toRingHom, fun c => by
    have := hψ (algebraMap K _ c)
    rwa [g.commutes, l.commutes] at this⟩, fun i => (hψ _).trans (MvPolynomial.aeval_X _ _)⟩

theorem fn_of_formallyUnramified [Algebra.EssFiniteType K F] (g : MvPolynomial σ K →ₐ[K] F)
    (hg : g.toRingHom.FormallyUnramified) {t : F} (ht : Transcendental K t)
    (h : ∀ i, g (.X i) ∈ K⟮t⟯) : Fn K F := by
  let l : MvPolynomial σ K →ₐ[K] K⟮t⟯ := MvPolynomial.aeval fun i => ⟨_, h i⟩
  have hl : g = K⟮t⟯.val.comp l := MvPolynomial.algHom_ext fun i => by simp [l]
  rw [hl] at hg
  have : Algebra.FormallyUnramified K⟮t⟯ F :=
    RingHom.formallyUnramified_algebraMap.1 (.of_comp (f := l.toRingHom) hg)
  have : Algebra.EssFiniteType K⟮t⟯ F := .of_comp K _ _
  have := Algebra.FormallyUnramified.finite_of_free K⟮t⟯ F
  have : Algebra.IsAlgebraic (Algebra.adjoin K {t}) F := isAlgebraic_adjoin_iff_top.1 inferInstance
  have : Algebra.Transcendental K F := ⟨t, ht⟩
  exact ⟨fg_top_iff.2 ‹_›, le_antisymm
    (by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K {t})
    (Cardinal.one_le_iff_pos.2 (trdeg_pos K F))⟩

theorem exists_rational_place (ι : F →ₐ[K] FractionRing K⟦X⟧) {t : F}
    (ht : ι t = algebraMap K⟦X⟧ _ X) :
    ∃ V : Pl K F, ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F c) < 1 := by
  let w := ValuationRing.valuation K⟦X⟧ (FractionRing K⟦X⟧)
  let V := w.valuationSubring.comap ι.toRingHom
  have hV (x) : x ∈ V ↔ ∃ p : K⟦X⟧, algebraMap _ _ p = ι x := ValuationRing.mem_integer_iff _ _ _
  have hc (c : K) : algebraMap K⟦X⟧ _ (algebraMap K _ c) = ι (algebraMap K F c) := by
    rw [ι.commutes, ← IsScalarTower.algebraMap_apply]
  have key (x) (p : K⟦X⟧) (h : ι x = algebraMap _ _ p) (hp : constantCoeff p = 0) :
      x = 0 ∨ x⁻¹ ∉ V := by
    refine or_iff_not_imp_left.2 fun hx hi => ?_
    obtain ⟨q, hq⟩ := (hV _).1 hi
    have : p * q = 1 := IsFractionRing.injective _ (FractionRing K⟦X⟧) <| by
      rw [map_mul, hq, ← h, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    simpa [hp] using congr(constantCoeff $this)
  refine ⟨⟨V, fun c => (hV _).2 ⟨_, hc c⟩, fun h => ?_⟩, fun x hx => ?_⟩
  · obtain rfl | h' := key t X ht (by simp)
    · simpa using ht.symm
    · exact h' (h ▸ ValuationSubring.mem_top _)
  · obtain ⟨p, hp⟩ := (hV x).1 hx
    exact ⟨constantCoeff p, V.mem_nonunits_iff_or.2 <|
      key _ (p - algebraMap K _ (constantCoeff p)) (by rw [map_sub, map_sub, hp, hc]) (by simp)⟩

theorem transcendental_X : Transcendental K (X : K⟦X⟧) := fun h =>
  Polynomial.transcendental_X K <| (isAlgebraic_algHom_iff (Polynomial.coeToPowerSeries.algHom K)
    fun p q h => by simpa using h).1 (by simpa using h)

theorem exists_curve [IsDomain R] (hR : (algebraMap K R).IsStandardSmooth) (ε : R →ₐ[K] K)
    (hε : ¬ Function.Injective ε) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (φ : R →ₐ[K] F), Fn K F ∧
      (∃ V : Pl K F, ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F c) < 1) ∧
      ∃ r, Transcendental K (φ r) := by
  have : Algebra.IsStandardSmooth K R := RingHom.isStandardSmooth_algebraMap.1 hR
  obtain ⟨n, g₀, hC, hg⟩ := hR.exists_etale_mvPolynomial
  obtain ⟨hu, hs⟩ := (RingHom.etale_iff_formallyUnramified_and_smooth _).1 hg
  obtain hn | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · have : Algebra.FormallyUnramified K R := RingHom.formallyUnramified_algebraMap.1 <|
      hC ▸ .comp (.of_surjective (MvPolynomial.C_surjective _)) hu
    have := Algebra.FormallyUnramified.finite_of_free K R
    let := fieldOfFiniteDimensional K R
    exact (hε ε.toRingHom.injective).elim
  let g : MvPolynomial (Fin n) K →ₐ[K] R := ⟨g₀, fun c => congr($hC c)⟩
  obtain ⟨ψ, hψ⟩ := exists_lift g hs.formallySmooth ε
  let χ := (IsScalarTower.toAlgHom K K⟦X⟧ (FractionRing K⟦X⟧)).comp ψ
  obtain ⟨p, _, hp⟩ : ∃ p : Ideal R, p.IsPrime ∧ ∀ r, r ∈ p ↔ χ r = 0 :=
    ⟨_, RingHom.ker_isPrime χ, fun _ => Iff.rfl⟩
  let φ := IsScalarTower.toAlgHom K R p.ResidueField
  obtain ⟨ι, hι⟩ : ∃ ι : p.ResidueField →ₐ[K] FractionRing K⟦X⟧,
      ∀ r, ι (φ r) = algebraMap _ _ (ψ r) :=
    ⟨Ideal.ResidueField.liftₐ p χ (fun r => (hp r).1) fun r hr => Ne.isUnit (mt (hp r).2 hr),
      fun r => Ideal.ResidueField.liftₐ_algebraMap ..⟩
  let r (j) : R := g (.X j) - algebraMap K R (ε (g (.X j)))
  have hr (j) : ι (φ (r j)) = algebraMap K⟦X⟧ _ X := by
    rw [hι, map_sub ψ, hψ, ψ.commutes, add_sub_cancel_left]
  have ht : Transcendental K (φ (r i)) := fun h => transcendental_X (K := K) <|
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective _ (FractionRing K⟦X⟧))).1
      (hr i ▸ h.algHom ι)
  have : Algebra.EssFiniteType K p.ResidueField := .comp K R _
  have hφ : (algebraMap R p.ResidueField).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.2 (.comp R (Localization.AtPrime p) _)
  refine ⟨p.ResidueField, _, _, φ, fn_of_formallyUnramified (φ.comp g) (hu.comp hφ) ht fun j => ?_,
    exists_rational_place ι (hr i), _, ht⟩
  have : φ (r j) = φ (r i) := ι.injective ((hr j).trans (hr i).symm)
  rw [map_sub φ (g (.X j)), φ.commutes, sub_eq_iff_eq_add] at this
  rw [AlgHom.comp_apply, this]
  exact add_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)

end algebra

section geometry
variable {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T]
  [Algebra K T] {X : Over (Spec (.of K))}

theorem specHom_comp (f : R →ₐ[K] S) (g : S →ₐ[K] T) :
    specHom (g.comp f) = specHom g ≫ specHom f :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom (f : R →+* S))
    (CommRingCat.ofHom (g : S →+* T)))

theorem specHom_id : specHom (AlgHom.id K R) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)

theorem specHom_bijective : Function.Bijective (specHom (K := K) (R := R) (S := S)) := by
  refine ⟨fun f g h => AlgHom.coe_ringHom_injective
    (congrArg CommRingCat.Hom.hom (Spec.map_injective congr($(h).left))), fun u => ?_⟩
  obtain ⟨f, hf⟩ := Spec.map_surjective (R := .of R) (S := .of S) u.left
  have : CommRingCat.ofHom (algebraMap K R) ≫ f = CommRingCat.ofHom (algebraMap K S) :=
    Spec.map_injective (by rw [Spec.map_comp, hf]; exact Over.w u)
  exact ⟨⟨f.hom, fun c => congr($(this).hom c)⟩, Over.OverMorphism.ext hf⟩

theorem exists_algHom (j : specAlong (algebraMap K R) ⟶ X) [IsOpenImmersion j.left]
    (e : specAlong (algebraMap K K) ⟶ X) (x : Spec (.of K)) (hx : e.left x ∈ Set.range j.left) :
    ∃ ε : R →ₐ[K] K, specHom ε ≫ j = e := by
  obtain ⟨u, hu⟩ : ∃ u, u ≫ j.left = e.left := ⟨_, IsOpenImmersion.lift_fac _ _ <|
    Set.range_subset_iff.2 fun y => Subsingleton.elim x y ▸ hx⟩
  obtain ⟨ε, hε⟩ := specHom_bijective.2
    (Over.homMk u (by rw [← Over.w j, reassoc_of% hu, Over.w]))
  exact ⟨ε, hε ▸ Over.OverMorphism.ext hu⟩

theorem exists_chart [Smooth X.hom] [IsIntegral X.left] (x : X.left) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (j : specAlong (algebraMap K R) ⟶ X),
      IsDomain R ∧ (algebraMap K R).IsStandardSmooth ∧ IsOpenImmersion j.left ∧
      IsDominant j.left ∧ x ∈ Set.range j.left := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth X.hom x
  obtain rfl : U = ⊤ :=
    top_unique fun y _ => Subsingleton.elim (α := Spec (.of K)) (X.hom x) y ▸ e hx
  let f : CommRingCat.of K ⟶ Γ(X.left, V) := (Scheme.ΓSpecIso _).inv ≫ X.hom.appLE ⊤ V e
  have hf : hV.fromSpec ≫ X.hom = Spec.map f := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom hU hV e, IsAffineOpen.fromSpec_top,
      Spec.map_comp, Scheme.isoSpec_Spec_inv]
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hx' : x ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hx
  exact ⟨Γ(X.left, V), inferInstance, f.hom.toAlgebra, Over.homMk hV.fromSpec hf, inferInstance,
    RingHom.isStandardSmooth_respectsIso.2 _
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv h,
    inferInstanceAs (IsOpenImmersion hV.fromSpec),
    ⟨hV.fromSpec.isOpenEmbedding.isOpen_range.dense ⟨x, hx'⟩⟩, hx'⟩

end geometry
end Arc

open MonObj in
theorem curveThroughOrigin : CurveThroughOrigin := by
  intro K _ _ A hA
  have : GrpObj (Over.mk A.X.hom) := A.grp
  have : Smooth A.X.hom := smooth_of_grpObj A.X.hom
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨R, _, _, j, _, hR, _, _, hj⟩ :=
    Arc.exists_chart (X := A.X) ((1 : Point A K).left (IsLocalRing.closedPoint K))
  obtain ⟨ε, hε⟩ := Arc.exists_algHom j 1 _ hj
  have hinj : ¬ Function.Injective ε := fun h => by
    have he : (Algebra.ofId K R).comp ε = .id K R := AlgHom.ext fun r => h (by simp)
    have : j ≫ 𝟙 A.X = j ≫ 1 := by
      rw [MonObj.comp_one, ← MonObj.comp_one (specHom (Algebra.ofId K R)), ← hε, ← Category.assoc,
        ← Arc.specHom_comp, he, Arc.specHom_id, Category.id_comp, Category.comp_id]
    exact hA <| Over.OverMorphism.ext <| ext_of_isDominant_of_isSeparated A.X.hom
      (by rw [Over.w, Over.w]) j.left congr($(this).left)
  obtain ⟨F, _, _, φ, hF, hV, r, hr⟩ := Arc.exists_curve hR ε hinj
  refine ⟨F, _, _, specHom φ ≫ j, hF, hV, ?_⟩
  rintro ⟨c, hc : specHom _ ≫ c = _⟩
  obtain ⟨δ, rfl⟩ := Arc.exists_algHom j c
    ((specHom (Algebra.ofId K F)).left (IsLocalRing.closedPoint F))
    ⟨(specHom φ).left (IsLocalRing.closedPoint F),
      congrArg (fun u : Point A F => u.left (IsLocalRing.closedPoint F)) hc.symm⟩
  have : Mono j := Over.mono_of_mono_left j
  rw [← Category.assoc, cancel_mono, ← Arc.specHom_comp] at hc
  obtain rfl := Arc.specHom_bijective.1 hc
  exact hr (isAlgebraic_algebraMap _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
