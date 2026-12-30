import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.PointsOfCovers
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Basic

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

section algebra
theorem valuationSubring_le_of_centre {B L : Type} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    {w w' : ValuationSubring L} (φ : B →+* w) (φ' : B →+* w') (h : ∀ b, (φ b : L) = algebraMap B L b)
    (h' : ∀ b, (φ' b : L) = algebraMap B L b)
    (e : (IsLocalRing.maximalIdeal w).comap φ = (IsLocalRing.maximalIdeal w').comap φ') : w ≤ w' := by
  intro x hx
  set p := (IsLocalRing.maximalIdeal w').comap φ' with hp
  have key (t s : B) (hs : s ∉ p) (H : x * algebraMap B L s = algebraMap B L t) : x ∈ w' := by
    obtain ⟨u, hu⟩ : IsUnit (φ' s) := by simpa [hp] using hs
    have : x = ((φ' t * (u⁻¹ : w'ˣ) : w') : L) := by
      have h1 : ((φ' s * (u⁻¹ : w'ˣ) : w') : L) = 1 := by rw [← hu, Units.mul_inv]; rfl
      push_cast at h1 ⊢
      rw [h', ← H, ← h', mul_assoc, h1, mul_one]
    rw [this]
    exact Subtype.mem _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hb0 : algebraMap B L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  by_cases h0 : p = ⊥
  · exact key a b (by rw [h0]; exact nonZeroDivisors.ne_zero hb) (div_mul_cancel₀ _ hb0)
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B h0 (Localization.AtPrime p)
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap B (Localization.AtPrime p) a) (algebraMap B _ b)
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj p.primeCompl c
  have inj := IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  dsimp only at hts
  rcases hc with hc | hc
  · have H : a * t = b * s := inj (by rw [map_mul, map_mul, ← hts, ← hc, mul_assoc])
    have H' : algebraMap B L a / algebraMap B L b * algebraMap B L t = algebraMap B L s := by
      rw [div_mul_eq_mul_div, ← map_mul, H, map_mul, mul_div_cancel_left₀ _ hb0]
    refine key s t (fun ht => s.2 ?_) H'
    rw [← e] at ht
    refine e.le ?_
    rw [Ideal.mem_comap, show φ s = ⟨_, hx⟩ * φ t from Subtype.ext (by push_cast; rw [h, h, H'])]
    exact Ideal.mul_mem_left _ _ ht
  · have H : b * t = a * s := inj (by rw [map_mul, map_mul, ← hts, ← hc, mul_assoc])
    exact key t s s.2 (by rw [div_mul_eq_mul_div, ← map_mul, ← H, map_mul, mul_div_cancel_left₀ _ hb0])

theorem existsUnique_algHom_of_isIntegralClosure {A B F L E : Type} [CommRing A] [IsDomain A] [CommRing B] [Field F] [Field L]
    [Field E] [Algebra A F] [IsFractionRing A F] [Algebra F L] [Algebra.IsAlgebraic F L] [Algebra A L] [IsScalarTower A F L]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L] [Algebra F E] (β : B →+* E)
    (hβ : ∀ a, β (algebraMap A B a) = algebraMap F E (algebraMap A F a)) :
    ∃! j : L →ₐ[F] E, (j : L →+* E).comp (algebraMap B L) = β := by
  have := IsIntegralClosure.isLocalization A F L B
  have hu (m : Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) : IsUnit (β m) := by
    obtain ⟨_, a, ha, rfl⟩ := m
    rw [hβ]
    exact ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha).isUnit).map _
  have hc : (IsLocalization.lift (S := L) hu).comp (algebraMap F L) = algebraMap F E :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L, IsLocalization.lift_eq, hβ])
  refine ⟨⟨IsLocalization.lift hu, fun a => congr($hc a)⟩, IsLocalization.lift_comp hu, fun j hj => ?_⟩
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
    (hj.trans (IsLocalization.lift_comp hu).symm))
end algebra

section scheme
variable {R : Type} [CommRing R] {Y Z : Scheme.{0}}

theorem ev_app (y : Spec (.of R) ⟶ Y) (π : Y ⟶ Z) {f : Spec (.of R) ⟶ Z} (e : y ≫ π = f) (U : Z.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (h' : ⊤ ≤ y ⁻¹ᵁ π ⁻¹ᵁ U) : (ev y _ h').comp (π.app U).hom = ev f U h := by
  subst e
  rw [ev, ev, ← CommRingCat.hom_comp, ← Category.assoc, Scheme.Hom.comp_appLE]

theorem isIntegralClosure_normalization (f : Spec (.of R) ⟶ Z) [QuasiCompact f] [QuasiSeparated f] {U : Z.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U) :
    letI := (ev f U h).toAlgebra
    letI := (ev f.toNormalization _ h').toAlgebra
    IsIntegralClosure Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) Γ(Z, U) R := by
  let := (ev f U h).toAlgebra
  let := (ev f.toNormalization _ h').toAlgebra
  let := (f.app U).hom.toAlgebra
  let r : Γ(Spec (.of R), f ⁻¹ᵁ U) ≅ CommRingCat.of R :=
    (Spec (.of R)).presheaf.mapIso (eqToIso (top_le_iff.1 h).symm).op ≪≫ Scheme.ΓSpecIso (.of R)
  let r' : Γ(Spec (.of R), f ⁻¹ᵁ U) ≃ₐ[Γ(Z, U)] R := { r.commRingCatIsoToRingEquiv with commutes' := fun a => rfl }
  let n := (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
  have hn (b) : algebraMap _ R b = r' (n b).1 := by
    have := congr(($(f.normalizationObjIso_hom_val hU) ≫ r.hom).hom b)
    refine Eq.trans ?_ this.symm
    have h2 := f.toNormalization.appLE_map (U := f.fromNormalization ⁻¹ᵁ U) (V := f ⁻¹ᵁ U) (V' := ⊤)
      (by simp [← Scheme.Hom.comp_preimage]) (homOfLE h).op
    exact congr(($h2.symm ≫ (Scheme.ΓSpecIso (.of R)).hom).hom b)
  refine ⟨fun b b' e => ?_, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · rw [hn, hn] at e
    exact n.injective (Subtype.ext (r'.injective e))
  · refine ⟨n.symm ⟨r'.symm x, hx.map r'.symm⟩, ?_⟩
    rw [hn, n.apply_symm_apply]
    exact r'.apply_symm_apply x
  · rintro ⟨b, rfl⟩
    rw [hn]
    exact IsIntegral.map r' (n b).2

theorem comap_ev_eq {S : Type} [CommRing S] [IsLocalRing R] [IsLocalRing S] (c : Spec (.of R) ⟶ Y) (c' : Spec (.of S) ⟶ Y)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ c ⁻¹ᵁ V) (h' : ⊤ ≤ c' ⁻¹ᵁ V)
    (e : c (IsLocalRing.closedPoint R) = c' (IsLocalRing.closedPoint S)) :
    (IsLocalRing.maximalIdeal R).comap (ev c V h) = (IsLocalRing.maximalIdeal S).comap (ev c' V h') := by
  have h1 : hV.fromSpec (sp (ev c V h) (IsLocalRing.closedPoint R)) = c (IsLocalRing.closedPoint R) :=
    congr($(specMap_ev_comp_fromSpec c hV h) (IsLocalRing.closedPoint R))
  have h2 : hV.fromSpec (sp (ev c' V h') (IsLocalRing.closedPoint S)) = c' (IsLocalRing.closedPoint S) :=
    congr($(specMap_ev_comp_fromSpec c' hV h') (IsLocalRing.closedPoint S))
  exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective (h1.trans (e.trans h2.symm)))

theorem etale_of_app (π : Y ⟶ Z) [IsAffineHom π]
    (h : ∀ U : Z.Opens, IsAffineOpen U → (U : Set Z).Nonempty → (π.app U).hom.Etale) : Etale π := by
  have H (y : Y) : ∃ U : Z.Opens, IsAffineOpen U ∧ π y ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, h, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π y)) isOpen_univ
    exact ⟨U, hU, h⟩
  choose U hU hy using H
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) (fun y => π ⁻¹ᵁ U y)
    (top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩) fun y => ?_
  have : Etale (Spec.map (π.appLE (U y) (π ⁻¹ᵁ U y) le_rfl)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale), ← Scheme.Hom.app_eq_appLE]
    exact h _ (hU y) ⟨_, hy y⟩
  rw [← ((hU y).preimage π).isoSpec_hom_fromSpec, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec π (hU y) ((hU y).preimage π) le_rfl]
  infer_instance
end scheme

variable {F : Type} [Field F] [Algebra K F]

structure IsNorm (G : Generic X F) (L : Type) [Field L] [Algebra F L] (Y : Cover X) (y : (fib (G.ext L)).obj Y) : Prop where
  desc (Y' : Cover X) (y' : (fib (G.ext L)).obj Y') : ∃ u : Y ⟶ Y', (fib _).map u y = y'
  points (E : Type) [Field E] [Algebra F E] (z : (fib (G.ext E)).obj Y) : ∃! j : L →ₐ[F] E, sp (j : L →+* E) ≫ lft y = lft z
  centre (w w' : ValuationSubring L) (c : Spec (.of w) ⟶ Y.obj.left) (c' : Spec (.of w') ⟶ Y.obj.left)
    (hc : sp w.subtype ≫ c = lft y) (hc' : sp w'.subtype ≫ c' = lft y)
    (h : c (IsLocalRing.closedPoint w) = c' (IsLocalRing.closedPoint w')) : w = w'

theorem exists_isNorm [CharZero K] [IsSeparated X.hom] (G : Generic X F) (hF : IsCurve K F) (L : Type) [Field L] [Algebra F L]
    [FiniteDimensional F L] {S : Set (ValuationSubring F)} (hS : G.Cusps S) (j : L →ₐ[F] unr K F S) :
    ∃ (Y : Cover X) (y : (fib (G.ext L)).obj Y), IsNorm G L Y y := by
  let f := G.ext L
  have : QuasiCompact f := ⟨fun U _ _ => (Set.toFinite _).isCompact⟩
  let π := f.fromNormalization
  let t := f.toNormalization
  have e : t ≫ π = f := f.toNormalization_fromNormalization
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have chart (U : X.left.Opens) (hU : IsAffineOpen U) (hne : (U : Set X.left).Nonempty) :
      ∃ h' : ⊤ ≤ t ⁻¹ᵁ π ⁻¹ᵁ U, (π.app U).hom.Etale ∧ IsDedekindDomain Γ(f.normalization, π ⁻¹ᵁ U) ∧
        (letI := (ev t _ h').toAlgebra; IsFractionRing Γ(f.normalization, π ⁻¹ᵁ U) L) ∧
        ∀ (E : Type) [Field E] [Algebra F E] (β : Γ(f.normalization, π ⁻¹ᵁ U) →+* E),
          β.comp (π.app U).hom = (algebraMap F E).comp (ev G.η U (G.top_le hne)) →
          ∃! j : L →ₐ[F] E, (j : L →+* E).comp (ev t _ h') = β := by
    have h : ⊤ ≤ f ⁻¹ᵁ U := top_le_comp _ (G.top_le hne)
    have h' : ⊤ ≤ t ⁻¹ᵁ π ⁻¹ᵁ U := by rwa [← Scheme.Hom.comp_preimage, e]
    let B : Type := Γ(f.normalization, π ⁻¹ᵁ U)
    let : Algebra (Fn X U) F := (evK G.overK hU (G.top_le hne)).toAlgebra
    let : Algebra (Fn X U) L := (show Fn X U →+* L from ev f U h).toAlgebra
    let : Algebra (Fn X U) B := (show Fn X U →+* B from (π.app U).hom).toAlgebra
    let : Algebra B L := (ev t _ h').toAlgebra
    let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    have : IsScalarTower K F L := .of_algebraMap_eq' rfl
    have : IsScalarTower K (Fn X U) F := .of_algHom (evK G.overK hU (G.top_le hne))
    have : IsScalarTower (Fn X U) F L := .of_algebraMap_eq' (ev_comp (algebraMap F L) rfl hU (G.top_le hne) h)
    have : IsScalarTower (Fn X U) B L := .of_algebraMap_eq' (ev_app t π e U h h').symm
    have : IsFractionRing (Fn X U) F := G.frac hU hne
    have : IsDedekindDomain (Fn X U) := G.dedekind hU hne
    have : IsIntegralClosure B (Fn X U) L := isIntegralClosure_normalization f hU h h'
    have : IsDomain B := (IsIntegralClosure.algebraMap_injective B (Fn X U) L).isDomain _
    have hv (v : ValuationSubring F) (hv : IsPlace K v) (hA : ∀ a : Fn X U, algebraMap (Fn X U) F a ∈ v) : v ∉ S :=
      (hS v hv).2 ⟨sp ((ev G.η U (G.top_le hne)).codRestrict v hA) ≫ hU.fromSpec,
        (specMap_comp_assoc₂ _ _ _).trans (specMap_ev_comp_fromSpec G.η hU (G.top_le hne))⟩
    exact ⟨h', etale_of_isIntegralClosure hF j (Fn X U) B hv, IsIntegralClosure.isDedekindDomain (Fn X U) F L B,
      IsIntegralClosure.isFractionRing_of_finite_extension (Fn X U) F L B, fun E _ _ β hβ =>
        existsUnique_algHom_of_isIntegralClosure (A := Fn X U) β fun a => congr($hβ a)⟩
  have het : Etale π := etale_of_app π fun U hU hne => (chart U hU hne).2.1
  have hfin : IsFinite π := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType π).2 ⟨inferInstance, inferInstance⟩
  refine ⟨⟨Over.mk π, hfin, het⟩, mkFib t e, fun Y' y' => ?_, fun E _ _ z => ?_, fun w w' c c' hc hc' h => ?_⟩
  · exact ⟨ObjectProperty.homMk (Over.homMk (f.normalizationDesc (lft y') Y'.obj.hom (lift_comp_coverHom y').symm)
      (f.normalizationDesc_comp _ _ _)), fibre_point_ext (f.toNormalization_normalizationDesc _ _ (lift_comp_coverHom y').symm)⟩
  · obtain ⟨U, hU, hne, -⟩ := exists_affine G.η
    obtain ⟨h', -, -, -, H⟩ := chart U hU hne
    let z' : Spec (.of E) ⟶ f.normalization := lft z
    have hz : z' ≫ π = G.ext E := lift_comp_coverHom z
    have h1 : ⊤ ≤ G.ext E ⁻¹ᵁ U := top_le_comp _ (G.top_le hne)
    have h2 : ⊤ ≤ z' ⁻¹ᵁ π ⁻¹ᵁ U := by rwa [← Scheme.Hom.comp_preimage, hz]
    refine (existsUnique_congr fun i => ?_).1
      (H E (ev z' _ h2) ((ev_app z' π hz U h1 h2).trans (ev_comp _ rfl hU _ h1)))
    change _ ↔ sp (i : L →+* E) ≫ t = z'
    refine ⟨fun hi => ?_, fun hi => (ev_comp _ hi (hU.preimage π) h' h2).symm⟩
    exact (congrArg (sp (i : L →+* E) ≫ ·) (specMap_ev_comp_fromSpec t (hU.preimage π) h').symm).trans
      ((specMap_comp_assoc₂ _ _ _).trans (hi ▸ specMap_ev_comp_fromSpec z' (hU.preimage π) h2))
  · change Spec (.of w) ⟶ f.normalization at c
    change Spec (.of w') ⟶ f.normalization at c'
    obtain ⟨U, hU, hne, h1⟩ := exists_affine (c ≫ π)
    obtain ⟨h', -, _, hfr, -⟩ := chart U hU hne
    have h2 : ⊤ ≤ c ⁻¹ᵁ π ⁻¹ᵁ U := h1
    have h3 : ⊤ ≤ c' ⁻¹ᵁ π ⁻¹ᵁ U := top_le_of_closedPoint c' (h ▸ h2 (Set.mem_univ (IsLocalRing.closedPoint w)))
    let := (ev t _ h').toAlgebra
    have e1 := ev_comp w.subtype (f' := t) hc (hU.preimage π) h2 h'
    have e2 := ev_comp w'.subtype (f' := t) hc' (hU.preimage π) h3 h'
    have e3 := comap_ev_eq c c' (hU.preimage π) h2 h3 h
    exact le_antisymm
      (valuationSubring_le_of_centre _ _ (fun b => congr($e1.symm b)) (fun b => congr($e2.symm b)) e3)
      (valuationSubring_le_of_centre _ _ (fun b => congr($e2.symm b)) (fun b => congr($e1.symm b)) e3.symm)

end SectionsAndComplements.SchemesToFields
