import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
section
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open nonZeroDivisors

theorem finite_integralClosure_of_pow_smul_mem_span (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [CharZero A]
    [CommRing B] [IsReduced B] [Algebra A B]
    (htf : ∀ a : A, a ≠ 0 → ∀ b : B, a • b = 0 → b = 0)
    (ϖ : A) (hϖ : ϖ ≠ 0) (F : Finset B)
    (hF : ∀ b : B, ∃ n : ℕ, ϖ ^ n • b ∈ Submodule.span A (F : Set B)) :
    Module.Finite A (integralClosure A B) := by
  classical
  let M : Submonoid B := Algebra.algebraMapSubmonoid B A⁰
  let E := Localization M
  let L := FractionRing A
  letI : Algebra L E := localizationAlgebra A⁰ B
  haveI : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq fun a => by
    have : algebraMap L E (algebraMap A L a) = algebraMap B E (algebraMap A B a) :=
      IsLocalization.map_eq (T := M) _ a
    rw [this]; exact (IsScalarTower.algebraMap_apply A B E a)
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_iff_right.2 fun b hb => ?_
    refine htf a (nonZeroDivisors.ne_zero ha) b ?_
    rw [Algebra.smul_def, mul_comm]; exact hb
  have hinj : Function.Injective (algebraMap B E) := IsLocalization.injective E hM
  haveI : IsReduced E := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨n, hn⟩ := hx
    have h1 : algebraMap B E b ^ n = 0 := by
      have h2 := congrArg (· * (algebraMap B E s) ^ n) hn
      simp only [zero_mul, ← mul_pow, IsLocalization.mk'_spec] at h2
      exact h2
    have h3 : b ^ n = 0 := hinj (by rw [map_pow, h1, map_zero])
    have h4 : b = 0 := IsReduced.eq_zero b ⟨n, h3⟩
    rw [h4, IsLocalization.mk'_zero]
  have hfinE : Module.Finite L E := by
    refine ⟨⟨F.image (algebraMap B E), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨b, ⟨_, a, ha, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨n, hn⟩ := hF b
    have hs : ∀ (c : A) (z : E), algebraMap A L c • z = algebraMap B E (algebraMap A B c) * z := by
      intro c z
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A L E, IsScalarTower.algebraMap_apply A B E]
    have h1 : ∀ y ∈ Submodule.span A (F : Set B), algebraMap B E y ∈
        Submodule.span L ((F.image (algebraMap B E) : Finset E) : Set E) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (by simpa using ⟨y, hy, rfl⟩)
      | zero => simp
      | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul c y _ h1 =>
        have : algebraMap B E (c • y) = (algebraMap A L c) • algebraMap B E y := by
          rw [hs, Algebra.smul_def, map_mul]
        rw [this]; exact Submodule.smul_mem _ _ h1
    have hu : algebraMap A L (a * ϖ ^ n) ≠ 0 := by
      refine IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ?_)
      exact mul_ne_zero (nonZeroDivisors.ne_zero ha) (pow_ne_zero _ hϖ)
    have h2 : (algebraMap A L (a * ϖ ^ n)) • IsLocalization.mk' E b
        (⟨algebraMap A B a, ⟨a, ha, rfl⟩⟩ : M) = algebraMap B E (ϖ ^ n • b) := by
      have hs' : IsLocalization.mk' E b (⟨algebraMap A B a, ⟨a, ha, rfl⟩⟩ : M) *
          algebraMap B E (algebraMap A B a) = algebraMap B E b := IsLocalization.mk'_spec E b _
      rw [hs, Algebra.smul_def, map_mul, map_mul, map_mul]
      linear_combination (algebraMap B E (algebraMap A B (ϖ ^ n))) * hs'
    have h3 : IsLocalization.mk' E b (⟨algebraMap A B a, ⟨a, ha, rfl⟩⟩ : M) =
        (algebraMap A L (a * ϖ ^ n))⁻¹ • algebraMap B E (ϖ ^ n • b) := by
      rw [← h2, smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (h1 _ hn)
  haveI : IsArtinianRing E := IsArtinianRing.of_finite L E
  have key : ∀ m : MaximalSpectrum E, IsNoetherian A (integralClosure A (E ⧸ m.asIdeal)) := by
    intro m
    letI : Field (E ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    haveI : FiniteDimensional L (E ⧸ m.asIdeal) := Module.Finite.quotient L (m.asIdeal.restrictScalars L)
    haveI : CharZero L := IsFractionRing.charZero A
    exact IsIntegralClosure.isNoetherian A L (E ⧸ m.asIdeal) (integralClosure A (E ⧸ m.asIdeal))
  let φ : ∀ m : MaximalSpectrum E, integralClosure A B →ₗ[A] integralClosure A (E ⧸ m.asIdeal) := fun m =>
    ((((IsScalarTower.toAlgHom A E (E ⧸ m.asIdeal)).comp (IsScalarTower.toAlgHom A B E)).comp
      (integralClosure A B).val).codRestrict (integralClosure A (E ⧸ m.asIdeal))
        (fun x => x.2.map ((IsScalarTower.toAlgHom A E (E ⧸ m.asIdeal)).comp (IsScalarTower.toAlgHom A B E)))).toLinearMap
  have hΦ : Function.Injective (LinearMap.pi φ) := by
    intro x y hxy
    have : algebraMap B E x.1 = algebraMap B E y.1 := by
      apply (IsArtinianRing.equivPi E).injective
      funext m
      have := congrArg Subtype.val (congrFun hxy m)
      rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply]; exact this
    exact Subtype.ext (hinj this)
  haveI : IsNoetherian A (integralClosure A B) := isNoetherian_of_injective _ hΦ
  infer_instance

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence

theorem nbhd {X : SmallScheme₄} [IsLocallyNoetherian X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsNoetherianRing Γ(X, U) ∧ IsDomain Γ(X, U) ∧
      IsIntegrallyClosed Γ(X, U) := by
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have noeth : IsNoetherianRing Γ(X, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  let gm := (X.presheaf.germ U₀ x hx).hom
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).1 noeth (RingHom.ker gm)
  have hW : ∃ W : X.Opens, x ∈ W ∧ ∃ hWU : W ≤ U₀, ∀ a ∈ s, (X.presheaf.map (homOfLE hWU).op).hom a = 0 := by
    classical
    have hsub : ∀ a ∈ s, gm a = 0 := fun a ha => by
      have : a ∈ RingHom.ker gm := hs ▸ Ideal.subset_span ha
      exact this
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨U₀, hx, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨W, hxW, hWU, hW⟩ := ih fun b hb => hsub b (Finset.mem_insert_of_mem hb)
      have h0 : X.presheaf.germ U₀ x hx a = X.presheaf.germ U₀ x hx 0 := by
        rw [map_zero]; exact hsub a (Finset.mem_insert_self _ _)
      obtain ⟨W', hxW', i1, i2, hW'⟩ := TopCat.Presheaf.germ_eq X.presheaf x hx hx a 0 h0
      have hle : W ⊓ W' ≤ U₀ := inf_le_left.trans hWU
      refine ⟨W ⊓ W', ⟨hxW, hxW'⟩, hle, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · have : X.presheaf.map (homOfLE hle).op =
            X.presheaf.map i1.op ≫ X.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op := by
          rw [← Functor.map_comp]; rfl
        rw [this]; simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        erw [hW']; simp
      · have : X.presheaf.map (homOfLE hle).op =
            X.presheaf.map (homOfLE hWU).op ≫ X.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op := by
          rw [← Functor.map_comp]; rfl
        rw [this]; simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hW b hb, map_zero]
  obtain ⟨W, hxW, hWU, hW⟩ := hW
  obtain ⟨g, hgW, hxg⟩ := hU₀.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  have hVU : X.basicOpen g ≤ U₀ := X.basicOpen_le g
  have hV : IsAffineOpen (X.basicOpen g) := hU₀.basicOpen g
  let ρ := (X.presheaf.map (homOfLE hVU).op).hom
  letI : Algebra Γ(X, U₀) Γ(X, X.basicOpen g) := ρ.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) :=
    hU₀.isLocalization_of_eq_basicOpen g (homOfLE hVU) rfl
  have hres : ∀ a, gm a = 0 → ρ a = 0 := by
    intro a ha
    have ha' : a ∈ Ideal.span (s : Set Γ(X, U₀)) := hs ▸ ha
    have hle : Ideal.span (s : Set Γ(X, U₀)) ≤ RingHom.ker ρ := by
      refine Ideal.span_le.2 fun b hb => ?_
      have : X.presheaf.map (homOfLE hVU).op =
          X.presheaf.map (homOfLE hWU).op ≫ X.presheaf.map (homOfLE hgW).op := by
        rw [← Functor.map_comp]; rfl
      show ρ b = 0
      simp only [ρ]
      rw [this]; simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hW b hb, map_zero]
    exact hle ha'
  have hinj : Function.Injective (X.presheaf.germ (X.basicOpen g) x hxg).hom := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g) b
    simp only at hab
    have h1 : gm a = (X.presheaf.germ (X.basicOpen g) x hxg).hom (algebraMap _ _ a) :=
      (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) x hxg a).symm
    have h2 : gm a = 0 := by rw [h1, ← hab, map_mul, hb, zero_mul]
    have h3 : b * algebraMap _ _ (g ^ n) = 0 := hab.trans (hres a h2)
    have hu : IsUnit (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (g ^ n)) :=
      IsLocalization.map_units _ (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    exact hu.mul_left_eq_zero.1 h3
  haveI := (h x).1
  have hdom : IsDomain Γ(X, X.basicOpen g) := hinj.isDomain _
  refine ⟨_, hV, hxg, IsLocalization.isNoetherianRing (Submonoid.powers g) _ noeth, hdom, ?_⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  let y : PrimeSpectrum Γ(X, X.basicOpen g) := ⟨p, hp.isPrime⟩
  have hy : hV.fromSpec y ∈ X.basicOpen g := by
    have : hV.fromSpec y ∈ Set.range hV.fromSpec := ⟨y, rfl⟩
    rwa [hV.range_fromSpec] at this
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : (X.basicOpen g : X.Opens))
  have hl := hV.isLocalization_stalk' y hy
  haveI := (h (hV.fromSpec y)).2
  have hl' : IsLocalization p.primeCompl (X.presheaf.stalk (hV.fromSpec y)) := hl
  exact IsIntegrallyClosed.of_equiv (R := X.presheaf.stalk (hV.fromSpec y)) (IsLocalization.algEquiv p.primeCompl
    (X.presheaf.stalk (hV.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence

theorem fin_ic' (A C B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [CharZero A]
    [CommRing C] [CommRing B] [IsReduced B] [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
    (ϖ : A) (hϖ : ϖ ≠ 0) [IsLocalization.Away ϖ C] [Module.Finite C B] [Module.Flat C B] :
    Module.Finite A (integralClosure A B) := by
  classical
  have hM : Submonoid.powers ϖ ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hϖ)
  haveI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hM
  have hinj : Function.Injective (algebraMap A C) := IsLocalization.injective C hM
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule C B).FG)
  refine finite_integralClosure_of_pow_smul_mem_span A B (fun a ha b hb => ?_) ϖ hϖ G fun b => ?_
  · have h1 : algebraMap A C a ≠ 0 := fun h => ha (hinj (by rw [h, map_zero]))
    rw [← algebraMap_smul C a b] at hb
    exact Module.Flat.isSMulRegular_of_isRegular (M := B) (IsRegular.of_ne_zero h1) (by simpa using hb)
  · have hb : b ∈ Submodule.span C (G : Set B) := hG ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem y hy => exact ⟨0, by simpa using Submodule.subset_span hy⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ h1 h2 =>
      obtain ⟨n, hn⟩ := h1
      obtain ⟨m, hm⟩ := h2
      refine ⟨n + m, ?_⟩
      rw [smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [add_comm, pow_add, mul_smul]; exact Submodule.smul_mem _ _ hn
      · rw [pow_add, mul_smul]; exact Submodule.smul_mem _ _ hm
    | smul c y _ h1 =>
      obtain ⟨n, hn⟩ := h1
      obtain ⟨⟨a₀, ⟨_, m, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers ϖ) c
      simp only at hc
      refine ⟨n + m, ?_⟩
      have : ϖ ^ (n + m) • c • y = a₀ • ϖ ^ n • y := by
        calc ϖ ^ (n + m) • c • y = (algebraMap A C (ϖ ^ m) * c) • (ϖ ^ n • y) := by
              rw [pow_add, mul_comm (ϖ ^ n), mul_smul, mul_smul (algebraMap A C _) c, algebraMap_smul,
                smul_comm (ϖ ^ n) c y]
          _ = a₀ • ϖ ^ n • y := by rw [mul_comm, hc, algebraMap_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hn

theorem isFinite_restrict {X Y : SmallScheme₄} (f : X ⟶ Y) [IsAffineHom f] (U : Y.Opens) (hU : IsAffineOpen U)
    (h : (f.app U).hom.Finite) : IsFinite (f ∣_ U) := by
  haveI : IsAffine U := hU
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  refine ⟨hU.preimage f, ?_⟩
  rw [morphismRestrict_appTop]
  have e : U.ι ''ᵁ ⊤ = U := by simp
  have h' : (f.app (U.ι ''ᵁ ⊤)).hom.Finite := by rw [e]; exact h
  exact (RingHom.finite_respectsIso.cancel_right_isIso _ _).2 h'

theorem away_app {Y W : SmallScheme₄} (g : Γ(Y, ⊤)) (j : W ⟶ Y) [IsOpenImmersion j]
    (hj : j.opensRange = Y.basicOpen g) (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (j ⁻¹ᵁ U) ∧
    @IsLocalization.Away _ _ ((Y.presheaf.map (homOfLE le_top).op).hom g) Γ(W, j ⁻¹ᵁ U) _ (j.app U).hom.toAlgebra := by
  set ϖ := (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom g with hϖ
  have hD : Y.basicOpen ϖ = U ⊓ j.opensRange := by
    rw [hj, hϖ]; exact Y.basicOpen_res g _
  have hDU : Y.basicOpen ϖ ≤ U := Y.basicOpen_le ϖ
  have hDr : Y.basicOpen ϖ ≤ j.opensRange := hD ▸ inf_le_right
  have hV : j ⁻¹ᵁ U = j ⁻¹ᵁ Y.basicOpen ϖ := by
    rw [hD]; ext x; simp
  have isAffineOpen_coverInter : IsAffineOpen (j ⁻¹ᵁ U) := hV ▸ (hU.basicOpen ϖ).preimage_of_isOpenImmersion j hDr
  refine ⟨isAffineOpen_coverInter, ?_⟩
  letI : Algebra Γ(Y, U) Γ(Y, Y.basicOpen ϖ) := (Y.presheaf.map (homOfLE hDU).op).hom.toAlgebra
  have hloc : IsLocalization.Away ϖ Γ(Y, Y.basicOpen ϖ) :=
    hU.isLocalization_of_eq_basicOpen ϖ (homOfLE hDU) rfl
  haveI := j.isIso_app _ hDr
  let θ : Γ(Y, Y.basicOpen ϖ) ≅ Γ(W, j ⁻¹ᵁ U) := asIso (j.app _) ≪≫ W.presheaf.mapIso (eqToIso hV).op
  have hθ : (Y.presheaf.map (homOfLE hDU).op) ≫ θ.hom = j.app U := by
    simp [θ, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have := (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers ϖ) θ.commRingCatIsoToRingEquiv).1 hloc
  have e : (θ.commRingCatIsoToRingEquiv.toRingHom).comp (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen ϖ)) =
      (j.app U).hom := congrArg CommRingCat.Hom.hom hθ
  rw [e] at this
  exact this

theorem isFinite_norm {Y W X : SmallScheme₄} [IsLocallyNoetherian Y]
    (hN : ∀ x : Y, IsDomain (Y.presheaf.stalk x) ∧ IsIntegrallyClosed (Y.presheaf.stalk x))
    (hc : ∀ U : Y.Opens, IsAffineOpen U → IsDomain Γ(Y, U) → CharZero Γ(Y, U))
    (g : Γ(Y, ⊤)) (j : W ⟶ Y) [IsOpenImmersion j] (hj : j.opensRange = Y.basicOpen g) (a : X ⟶ W)
    [IsFinite a] [Flat a] [IsReduced X] [QuasiCompact (a ≫ j)] [QuasiSeparated (a ≫ j)] :
    IsFinite (a ≫ j).fromNormalization := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite) fun y => ?_
  obtain ⟨U, hU, hy, noeth, dom, ic⟩ := nbhd hN y
  refine ⟨U, hy, isFinite_restrict _ U hU ?_⟩
  rw [Scheme.Hom.fromNormalization_app _ hU]
  refine (RingHom.finite_respectsIso.cancel_right_isIso _ _).2 ?_
  letI : Algebra Γ(Y, U) Γ(X, (a ≫ j) ⁻¹ᵁ U) := ((a ≫ j).app U).hom.toAlgebra
  haveI := hc U hU dom
  obtain ⟨isAffineOpen_coverInter, hloc⟩ := away_app g j hj U hU
  letI : Algebra Γ(Y, U) Γ(W, j ⁻¹ᵁ U) := (j.app U).hom.toAlgebra
  letI : Algebra Γ(W, j ⁻¹ᵁ U) Γ(X, (a ≫ j) ⁻¹ᵁ U) := (a.app (j ⁻¹ᵁ U)).hom.toAlgebra
  haveI : IsScalarTower Γ(Y, U) Γ(W, j ⁻¹ᵁ U) Γ(X, (a ≫ j) ⁻¹ᵁ U) := .of_algebraMap_eq' (by
    simp [RingHom.algebraMap_toAlgebra]
    rfl)
  haveI : Module.Finite Γ(W, j ⁻¹ᵁ U) Γ(X, (a ≫ j) ⁻¹ᵁ U) := RingHom.finite_algebraMap.1 (a.finite_app _ isAffineOpen_coverInter)
  haveI : Module.Flat Γ(W, j ⁻¹ᵁ U) Γ(X, (a ≫ j) ⁻¹ᵁ U) := by
    have := a.flat_appLE isAffineOpen_coverInter (isAffineOpen_coverInter.preimage a) le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact this
  by_cases hB : Subsingleton Γ(X, (a ≫ j) ⁻¹ᵁ U)
  · haveI : Subsingleton (integralClosure Γ(Y, U) Γ(X, (a ≫ j) ⁻¹ᵁ U)) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    exact RingHom.finite_algebraMap.2 ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  have hϖ : (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom g ≠ 0 := by
    intro h0
    refine hB ?_
    have hD : Y.basicOpen ((Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom g) = U ⊓ j.opensRange := by
      rw [hj]; exact Y.basicOpen_res g _
    rw [h0, Scheme.basicOpen_zero] at hD
    have hV : (a ≫ j) ⁻¹ᵁ U = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hx
      have : (a ≫ j) x ∈ U ⊓ j.opensRange := ⟨hx, by simp⟩
      rw [← hD] at this
      exact this
    have h1 : X.basicOpen (1 : Γ(X, (a ≫ j) ⁻¹ᵁ U)) = ⊥ := by
      rw [Scheme.basicOpen_of_isUnit _ isUnit_one, hV]
    have h2 := (basicOpen_eq_bot_iff _).1 h1
    exact subsingleton_of_zero_eq_one h2.symm
  exact RingHom.finite_algebraMap.2 (fin_ic' _ Γ(W, j ⁻¹ᵁ U) _ _ hϖ)

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence

theorem isPullback_toNormalization {T S' Y : SmallScheme₄} (a : T ⟶ S') (e : S' ⟶ Y) [Mono e] [IsIntegralHom a] [Smooth e]
    [QuasiCompact (a ≫ e)] [QuasiSeparated (a ≫ e)] :
    IsPullback (a ≫ e).toNormalization a (a ≫ e).fromNormalization e := by
  let f := a ≫ e
  let φ : T ⟶ pullback f e := pullback.lift (𝟙 T) a (by simp [f])
  have hφ1 : φ ≫ pullback.fst f e = 𝟙 T := pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd f e = a := pullback.lift_snd _ _ _
  haveI : IsSplitEpi (pullback.fst f e) := ⟨⟨φ, hφ1⟩⟩
  haveI : IsIso (pullback.fst f e) := isIso_of_mono_of_isSplitEpi _
  have hsnd : pullback.snd f e = pullback.fst f e ≫ a := by
    rw [← cancel_mono e, Category.assoc]
    exact pullback.condition.symm
  have hφ : IsIso φ := by
    exact ⟨⟨pullback.fst f e, hφ1, (cancel_mono (pullback.fst f e)).1 (by simp [hφ1])⟩⟩
  haveI : IsIntegralHom (pullback.snd f e) := by rw [hsnd]; infer_instance
  let Θ : T ⟶ pullback f.fromNormalization e :=
    φ ≫ (pullback.snd f e).toNormalization ≫ f.normalizationPullback e
  haveI : IsIso Θ := by simp only [Θ]; infer_instance
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso Θ) ?_ ?_
  · exact Scheme.Hom.toNormalization_fromNormalization _ |>.trans (by rfl)
  · simp only [asIso_hom, Θ, Category.assoc]
    rw [Scheme.Hom.toNormalization_normalizationPullback_fst, reassoc_of% hφ1]
  · simp only [asIso_hom, Θ, Category.assoc]
    rw [Scheme.Hom.normalizationPullback_snd, Scheme.Hom.toNormalization_fromNormalization, hφ2]

theorem isLocalization_away_of_irreducible_dvr (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (ϖ : R) (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K := by
  have h0 : ∀ n : ℕ, algebraMap R K (ϖ ^ n) ≠ 0 := fun n =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hϖ.ne_zero))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact (h0 n).isUnit
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    refine ⟨⟨a * (u⁻¹ : Rˣ).1, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    have hu : algebraMap R K u.1 * algebraMap R K (u⁻¹ : Rˣ).1 = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hu0 : algebraMap R K u.1 ≠ 0 := fun h => by simp [h] at hu
    simp only [map_mul]
    have hV : algebraMap R K (u⁻¹ : Rˣ).1 = (algebraMap R K u.1)⁻¹ := eq_inv_of_mul_eq_one_right hu
    have := h0 n
    rw [hV]; field_simp
  · intro x y h
    exact ⟨1, by rw [IsFractionRing.injective R K h]⟩

theorem range_spm_eq_basicOpen (R K : Type) [CommRing R] [Field K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K] :
    Set.range (spm (algebraMap R K)) = ((Sp R).basicOpen ((Scheme.ΓSpecIso (.of R)).inv ϖ) : Set (Sp R)) := by
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.localization_away_comap_range (R := R) K ϖ

theorem C0_ex (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [Field K]
    [Algebra R K] [IsFractionRing R K] {Y S' T : SmallScheme₄} (f : Y ⟶ Sp R) (fS : S' ⟶ Sp K) (e : S' ⟶ Y)
    (he : IsPullback e fS f (spm (algebraMap R K))) [Smooth f] (a : T ⟶ S') [IsFinite a] [Flat a]
    [IsReduced T] :
    ∃ (C₀ : SmallScheme₄) (ν : C₀ ⟶ Y) (j₀ : T ⟶ C₀), IsFinite ν ∧ IsPullback j₀ a ν e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI := isLocalization_away_of_irreducible_dvr R K ϖ hϖ
  haveI oi : IsOpenImmersion (spm (algebraMap R K)) := IsOpenImmersion.of_isLocalization ϖ
  haveI : IsOpenImmersion e := MorphismProperty.of_isPullback (P := @IsOpenImmersion) he.flip oi
  haveI : IsAffineHom e := MorphismProperty.of_isPullback (P := @IsAffineHom) he.flip inferInstance
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hN := fun x => Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R f x
  have hc : ∀ U : Y.Opens, IsAffineOpen U → IsDomain Γ(Y, U) → CharZero Γ(Y, U) := by
    intro U hU hd
    have h1 := f.flat_appLE (isAffineOpen_top _) hU (le_top : U ≤ f ⁻¹ᵁ ⊤)
    let φ : R →+* Γ(Y, U) := (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
    have h2 : φ.Flat := RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)) h1
    refine charZero_of_injective_ringHom (f := φ) ?_
    letI := φ.toAlgebra
    haveI : Module.Flat R Γ(Y, U) := h2
    refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    by_contra h0
    have h3 := Module.Flat.isSMulRegular_of_isRegular (M := Γ(Y, U)) (IsRegular.of_ne_zero h0)
    have : r • (1 : Γ(Y, U)) = r • 0 := by
      rw [Algebra.smul_def, mul_one, smul_zero]; exact hr
    exact one_ne_zero (h3 this)
  let g : Γ(Y, ⊤) := f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)
  have hj : e.opensRange = Y.basicOpen g := by
    have h1 : (Y.basicOpen g : Set Y) = f ⁻¹' Set.range (spm (algebraMap R K)) := by
      rw [range_spm_eq_basicOpen R K ϖ]
      exact congrArg (fun V : Y.Opens => (V : Set Y)) (Scheme.preimage_basicOpen f _).symm
    have h2 := Scheme.Pullback.range_fst f (spm (algebraMap R K))
    have h3 : Set.range e = Set.range (pullback.fst f (spm (algebraMap R K))) := by
      have h4 : ∀ x, pullback.fst f (spm (algebraMap R K)) (he.isoPullback.hom x) = e x := fun x => by
        rw [← Scheme.Hom.comp_apply, he.isoPullback_hom_fst]
      ext z; constructor
      · rintro ⟨x, rfl⟩; exact ⟨he.isoPullback.hom x, h4 x⟩
      · rintro ⟨x, rfl⟩
        refine ⟨he.isoPullback.inv x, ?_⟩
        have h5 : he.isoPullback.hom (he.isoPullback.inv x) = x := by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
        rw [← h4, h5]
    apply SetLike.coe_injective
    rw [h1, ← h2, ← h3]
    exact Scheme.Hom.coe_opensRange e
  exact ⟨_, _, _, isFinite_norm hN hc g e hj a, isPullback_toNormalization a e⟩

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence

theorem C_ex (clos : FlatClosureGenericFibre) (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y S' T : SmallScheme₄} (f : Y ⟶ Sp R) (fS : S' ⟶ Sp K) (e : S' ⟶ Y)
    (he : IsPullback e fS f (spm (algebraMap R K))) [Smooth f] [IsProper f] (fT : T ⟶ Sp K) (a₁ a₂ : T ⟶ S')
    [IsFinite a₂] [Flat a₂] [IsReduced T] (h₁ : a₁ ≫ fS = fT) (h₂ : a₂ ≫ fS = fT) :
    ∃ (C₀ : SmallScheme₄) (ν : C₀ ⟶ Y) (C : SmallScheme₄) (g : C ⟶ Sp R) (b : C ⟶ C₀) (c₁ : C ⟶ Y) (j' : T ⟶ C),
      IsFinite ν ∧ (∀ (W : SmallScheme₄) (x y : W ⟶ C), x ≫ b = y ≫ b → x ≫ c₁ = y ≫ c₁ → x = y) ∧
      IsProper (b ≫ ν) ∧ c₁ ≫ f = g ∧ (b ≫ ν) ≫ f = g ∧ LocallyOfFiniteType g ∧ Flat g ∧
      IsPullback j' fT g (spm (algebraMap R K)) ∧ j' ≫ b ≫ ν = a₂ ≫ e ∧ j' ≫ c₁ = a₁ ≫ e := by
  obtain ⟨C₀, ν, j₀, hν, hp⟩ := C0_ex R K f fS e he a₂
  have hpv : IsPullback j₀ fT (ν ≫ f) (spm (algebraMap R K)) := by
    have := hp.paste_vert he
    rwa [h₂] at this
  let g₀ := ν ≫ f
  let M := pullback g₀ f
  let fM : M ⟶ Sp R := pullback.fst g₀ f ≫ g₀
  have hw : j₀ ≫ g₀ = (a₁ ≫ e) ≫ f := by
    rw [hpv.w, Category.assoc, he.w, ← Category.assoc, h₁]
  let j₁ : T ⟶ M := pullback.lift j₀ (a₁ ≫ e) hw
  have hj1 : j₁ ≫ pullback.fst g₀ f = j₀ := pullback.lift_fst _ _ _
  have hj2 : j₁ ≫ pullback.snd g₀ f = a₁ ≫ e := pullback.lift_snd _ _ _
  have h : j₁ ≫ fM = fT ≫ spm (algebraMap R K) := by
    simp only [fM]; rw [reassoc_of% hj1]; exact hpv.w
  haveI : IsProper (pullback.fst g₀ f) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsProper fM := inferInstance
  let P := pullback fM (spm (algebraMap R K))
  let L : T ⟶ P := pullback.lift j₁ fT h
  let q : P ⟶ T := hpv.lift (pullback.fst fM _ ≫ pullback.fst g₀ f) (pullback.snd fM _)
    (by rw [Category.assoc]; exact pullback.condition)
  have hq1 : q ≫ j₀ = pullback.fst fM _ ≫ pullback.fst g₀ f := hpv.lift_fst _ _ _
  have hq2 : q ≫ fT = pullback.snd fM _ := hpv.lift_snd _ _ _
  have hLq : L ≫ q = 𝟙 T := by
    apply hpv.hom_ext
    · rw [Category.assoc, hq1, pullback.lift_fst_assoc, hj1, Category.id_comp]
    · rw [Category.assoc, hq2, pullback.lift_snd, Category.id_comp]
  have hs : IsPullback q (pullback.fst fM (spm (algebraMap R K))) j₀ (pullback.fst g₀ f) := by
    refine IsPullback.of_right (h₁₂ := fT) (h₂₂ := g₀) (v₁₂ := j₀) (v₁₃ := spm (algebraMap R K)) ?_ hq1 ?_
    · rw [hq2]; exact (IsPullback.of_hasPullback fM (spm (algebraMap R K))).flip
    · exact hpv.flip
  haveI : IsSeparated q := MorphismProperty.of_isPullback (P := @IsSeparated) hs.flip inferInstance
  haveI : IsClosedImmersion (L ≫ q) := by rw [hLq]; infer_instance
  haveI : IsClosedImmersion L := IsClosedImmersion.of_comp L q
  obtain ⟨C, c, j, hc, hjc, hpb, hfl⟩ := (clos R K).1 M T fM fT j₁ h ‹_›
  haveI : IsProper (pullback.fst g₀ f ≫ ν) := inferInstance
  have hg : c ≫ pullback.snd g₀ f ≫ f = c ≫ fM := by
    simp only [fM]; rw [pullback.condition]
  refine ⟨C₀, ν, C, c ≫ fM, c ≫ pullback.fst g₀ f, c ≫ pullback.snd g₀ f, j, hν, ?_, ?_, ?_, ?_, ?_, hfl,
    hpb, ?_, ?_⟩
  · intro W x y e1 e2
    rw [← cancel_mono c]
    apply pullback.hom_ext
    · simpa using e1
    · simpa using e2
  · simp only [Category.assoc]; infer_instance
  · rw [Category.assoc]; exact hg
  · simp only [Category.assoc, fM, g₀]
  · infer_instance
  · simp only [Category.assoc]; rw [reassoc_of% hjc, reassoc_of% hj1]; exact hp.w
  · rw [reassoc_of% hjc, hj2]

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace IntegralClosureCorrespondence
open AbS

theorem fin_pts {k : Type} [Field k] {X Y : SmallScheme₄} (ν : X ⟶ Y) [IsFinite ν] (y : Sp k ⟶ Y) :
    {x : Sp k ⟶ X | x ≫ ν = y}.Finite := by
  let p := pullback.snd ν y
  haveI : IsFinite p := inferInstance
  haveI : IsAffine (pullback ν y) := isAffine_of_isAffineHom p
  let G := Γ(pullback ν y, ⊤)
  let ι : k →+* G := p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI : Algebra k G := ι.toAlgebra
  haveI : Module.Finite k G := by
    have h1 := p.finite_appTop
    have h2 : (Scheme.ΓSpecIso (.of k)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
    exact RingHom.finite_algebraMap.1 (h1.comp h2)
  let F : {x : Sp k ⟶ X // x ≫ ν = y} → (G →ₐ[k] k) := fun x =>
    { toRingHom := (Scheme.ΓSpecIso (.of k)).hom.hom.comp (pullback.lift x.1 (𝟙 _) (by simpa using x.2)).appTop.hom
      commutes' := by
        intro r
        have hsp : pullback.lift x.1 (𝟙 _) (by simpa using x.2) ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
        have h1 : (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
            (pullback.lift x.1 (𝟙 _) (by simpa using x.2)).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
          rw [← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hsp]; simp
        exact congrArg (fun f => f.hom r) h1 }
  have hF : Function.Injective F := by
    intro x x' e
    have h2 : (pullback.lift x.1 (𝟙 _) (by simpa using x.2)).appTop =
        (pullback.lift x'.1 (𝟙 _) (by simpa using x'.2)).appTop := by
      ext a
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1
      exact DFunLike.congr_fun e a
    have h3 := ext_of_isAffine h2
    apply Subtype.ext
    have h4 : pullback.lift x.1 (𝟙 _) (by simpa using x.2) ≫ pullback.fst ν y =
        pullback.lift x'.1 (𝟙 _) (by simpa using x'.2) ≫ pullback.fst ν y := by rw [h3]
    rwa [pullback.lift_fst, pullback.lift_fst] at h4
  have : Finite {x : Sp k ⟶ X // x ≫ ν = y} := Finite.of_injective F hF
  exact Set.finite_coe_iff.1 (show Finite {x : Sp k ⟶ X | x ≫ ν = y} from this)

instance algClosedκ (c : Ctx) : IsAlgClosed c.κ := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, hq, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective (residue c.𝒪) residue_surjective p)) hp
  have hdeg : (q.map c.𝒪.subtype).degree ≠ 0 := by
    rw [Polynomial.Monic.degree_map hm, Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast (Irreducible.natDegree_pos hi).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral c.𝒪 α := ⟨q, hm, by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hα; exact hα⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue c.𝒪 a, ?_⟩
  have h0 : q.eval a = 0 := by
    apply c.𝒪.subtype_injective
    have : (q.map c.𝒪.subtype).eval (c.𝒪.subtype a) = 0 := hα
    rw [Polynomial.eval_map_apply] at this
    simpa using this
  rw [← hq, Polynomial.eval_map_apply, h0, map_zero]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω]

def castInfiniteLevelPoint {s s' : 𝓞 k →+* Ω} (e : s = s') (p : InfiniteLevelPoint₂ D s) : InfiniteLevelPoint₂ D s' := e ▸ p
theorem castInfiniteLevelPoint_rel {s s' : 𝓞 k →+* Ω} (e : s = s') {δ : D.G} {p p' : InfiniteLevelPoint₂ D s} (h : Rel δ p p') :
    Rel δ (castInfiniteLevelPoint e p) (castInfiniteLevelPoint e p') := by subst e; exact h
theorem lv_castInfiniteLevelPoint_iff {s s' : 𝓞 k →+* Ω} (e : s = s') {i : Lev D} {p : InfiniteLevelPoint₂ D s} {u : NaiveModuliObject₂ i Ω} :
    IsImageAtLevel₂ i (castInfiniteLevelPoint e p) u ↔ IsImageAtLevel₂ i p u := by subst e; exact Iff.rfl

theorem specMap_comp_specMap₁₈ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : B →+* C) (ψ : A →+* B) :
    spm φ ≫ spm ψ = spm (φ.comp ψ) := by
  rw [spm, spm, ← Spec.map_comp]; rfl

end IntegralClosureCorrespondence
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS IntegralClosureCorrespondence

theorem corrEx_of_finRed_of_clos (fr : FinRed) (clos : FlatClosureGenericFibre) (fc : FinCrit) (sl : SpecialPointIsReduction) (rel : RelCalc) (act : Act)
    (ent : Entry) (lv : LevelStructureCalculus) : HeckeCorrespondenceExists₂ := by
  intro c h K _ _ _ j T S' e δ δ₂ a₁ a₂ he hcomp hk1 hk2 hfin het hsm
  let σ : h.R →+* c.Ω := c.𝒪.subtype.comp h.r
  have injσ : Function.Injective σ := c.𝒪.subtype_injective.comp h.inj
  haveI : CharZero h.R := σ.charZero
  haveI : Smooth h.S.f := hsm
  haveI : IsProper h.S.f := h.proper
  haveI : IsReduced T.X := T.red
  haveI : IsFinite a₂ := hfin
  haveI : Etale a₂ := het
  let sK : K →+* c.Ω := IsFractionRing.lift injσ
  have hsK : sK.comp (algebraMap h.R K) = σ := by
    ext x; exact IsFractionRing.lift_algebraMap injσ x
  have hs : sK.comp ((algebraMap h.R K).comp h.s₀) = c.𝒪.subtype.comp c.s := by
    rw [← RingHom.comp_assoc, hsK, ← h.hs]; rfl
  have unit : IsUnit ((sK.comp ((algebraMap h.R K).comp h.s₀)) c.D.dis) := by
    refine IsUnit.mk0 _ fun h0 => ?_
    have hinj : Function.Injective (sK.comp ((algebraMap h.R K).comp h.s₀)) :=
      sK.injective.comp ((IsFractionRing.injective h.R K).comp h.inj₀)
    have h1 : c.D.dis = 0 := hinj (by rw [h0, map_zero])
    exact c.D.a_ne (sub_eq_zero.1 h1)
  have key : ∀ x'' : Sp c.Ω ⟶ T.X, x'' ≫ T.f = spm sK → ∃ p p' : c.P, Rel (δ₂⁻¹ * δ) p p' ∧
      (∀ u : NaiveModuliObject₂ h.i c.Ω, IsImageAtLevel₂ h.i p u → (x'' ≫ a₂) ≫ S'.c = S'.pt sK u) ∧
      (∀ u : NaiveModuliObject₂ h.i c.Ω, IsImageAtLevel₂ h.i p' u → (x'' ≫ a₁) ≫ S'.c = S'.pt sK u) := by
    intro x'' hx
    obtain ⟨uT, huT⟩ := T.pt_surj sK (x'' ≫ T.c) (by rw [Category.assoc]; exact hx)
    have hadm : uT.Adm (sK.comp ((algebraMap h.R K).comp h.s₀)) :=
      (T.adm sK uT sK.injective).1 ⟨x'', huT.symm⟩
    obtain ⟨p₁, hp₁⟩ := ((lv c.k c.D c.Ω _ j unit).1 uT).1 hadm
    obtain ⟨p₂, hp₂⟩ := act c.k c.D c.Ω _ p₁ δ₂ unit
    obtain ⟨p₃, hp₃⟩ := act c.k c.D c.Ω _ p₁ δ unit
    obtain ⟨-, r2, r3, -⟩ := rel c.k c.D c.Ω (sK.comp ((algebraMap h.R K).comp h.s₀))
    refine ⟨castInfiniteLevelPoint hs p₂, castInfiniteLevelPoint hs p₃, castInfiniteLevelPoint_rel hs (r2 _ _ _ _ _ (r3 _ _ _ hp₂) hp₃), fun u hu => ?_, fun u hu => ?_⟩
    · have := hk2.2 c.Ω sK p₁ p₂ uT u x'' hp₂ hp₁ ((lv_castInfiniteLevelPoint_iff hs).1 hu) huT.symm
      simpa using this
    · have := hk1.2 c.Ω sK p₁ p₃ uT u x'' hp₃ hp₁ ((lv_castInfiniteLevelPoint_iff hs).1 hu) huT.symm
      simpa using this
  obtain ⟨C₀, ν, C, g, b, c₁, j', hν, hjm, hprop, hg1, hg2, hlft, hflat, hpb, hc2, hc1⟩ :=
    C_ex clos h.R K h.S.f S'.f e he T.f a₁ a₂ hk1.1 hk2.1
  refine ⟨C, g, c₁, b ≫ ν, j', hg1, hg2, ?_, hflat, hpb, hc2, hc1⟩
  haveI := hprop
  haveI := hflat
  haveI := hlft
  haveI := hν
  let ρ : h.R →+* c.κ := (residue c.𝒪).comp h.r
  haveI : IsLocalHom ρ := inferInstance
  have hspm : spm σ = spm sK ≫ spm (algebraMap h.R K) := by rw [specMap_comp_specMap₁₈, hsK]
  have red : ∀ y : Sp c.𝒪 ⟶ C, y ≫ g = spm h.r → ∃ p p' : c.P, Rel (δ₂⁻¹ * δ) p p' ∧
      h.Red p (spm (residue c.𝒪) ≫ y ≫ b ≫ ν) ∧ h.Red p' (spm (residue c.𝒪) ≫ y ≫ c₁) := by
    intro y hy
    have hgen : (spm c.𝒪.subtype ≫ y) ≫ g = spm sK ≫ spm (algebraMap h.R K) := by
      rw [Category.assoc, hy, specMap_comp_specMap₁₈]; exact hspm
    let x'' : Sp c.Ω ⟶ T.X := hpb.lift _ _ hgen
    have hx1 : x'' ≫ j' = spm c.𝒪.subtype ≫ y := hpb.lift_fst _ _ _
    have hx2 : x'' ≫ T.f = spm sK := hpb.lift_snd _ _ _
    obtain ⟨p, p', hr, hp, hp'⟩ := key x'' hx2
    obtain ⟨u, hu⟩ := ent c.k c.D c.Ω _ h.i p
    obtain ⟨u', hu'⟩ := ent c.k c.D c.Ω _ h.i p'
    refine ⟨p, p', hr, ⟨u, y ≫ b ≫ ν, hu, ?_, ?_, rfl⟩, ⟨u', y ≫ c₁, hu', ?_, ?_, rfl⟩⟩
    · rw [Category.assoc, Category.assoc, ← Category.assoc b, hg2, hy]
    · have h1 := hcomp c.Ω sK u (x'' ≫ a₂) (hp u hu)
      rw [hsK] at h1
      have h2 : spm c.𝒪.subtype ≫ y ≫ b ≫ ν = x'' ≫ a₂ ≫ e := by
        rw [← Category.assoc (spm _), ← hx1, Category.assoc, hc2]
      have e2 : spm c.𝒪.subtype ≫ (y ≫ b ≫ ν) ≫ h.S.c = (x'' ≫ a₂) ≫ e ≫ h.S.c := by
        rw [← Category.assoc (spm _), h2]; simp only [Category.assoc]
      exact e2.trans h1
    · rw [Category.assoc, hg1, hy]
    · have h1 := hcomp c.Ω sK u' (x'' ≫ a₁) (hp' u' hu')
      rw [hsK] at h1
      have h2 : spm c.𝒪.subtype ≫ y ≫ c₁ = x'' ≫ a₁ ≫ e := by
        rw [← Category.assoc (spm _), ← hx1, Category.assoc, hc1]
      have e2 : spm c.𝒪.subtype ≫ (y ≫ c₁) ≫ h.S.c = (x'' ≫ a₁) ≫ e ≫ h.S.c := by
        rw [← Category.assoc (spm _), h2]; simp only [Category.assoc]
      exact e2.trans h1
  refine fc h.R c.Ω c.κ σ ρ C h.S.X (b ≫ ν) h.S.f injσ ?_ ?_
  · intro y hy
    let y₁ : Sp c.Ω ⟶ S'.X := he.lift y (spm sK) (by rw [hy, hspm])
    have hy1 : y₁ ≫ e = y := he.lift_fst _ _ _
    have hy2 : y₁ ≫ S'.f = spm sK := he.lift_snd _ _ _
    refine ((fin_pts a₂ y₁).image (· ≫ j')).subset fun x hx => ?_
    have hx0 : x ≫ b ≫ ν = y := hx
    have hxg : x ≫ g = spm sK ≫ spm (algebraMap h.R K) := by
      rw [← hg2, ← hspm, ← hy, ← hx0]; simp only [Category.assoc]
    refine ⟨hpb.lift x _ hxg, ?_, hpb.lift_fst _ _ _⟩
    apply he.hom_ext
    · rw [Category.assoc, ← hc2, hy1, ← hx0, hpb.lift_fst_assoc]
    · rw [Category.assoc, hk2.1, hy2, hpb.lift_snd]
  · intro y hy
    have hF := fr c h (δ₂⁻¹ * δ) y
    have hfin2 := (fin_pts ν y).prod hF
    refine (hfin2.preimage (f := fun x : Sp c.κ ⟶ C => (x ≫ b, x ≫ c₁))
      (fun x _ x' _ e => hjm _ x x' (congrArg Prod.fst e) (congrArg Prod.snd e))).subset fun x hx => ?_
    have hx0 : x ≫ b ≫ ν = y := hx
    have hxg : x ≫ g = spm ρ := by rw [← hg2, Category.assoc, ← Category.assoc b, ← Category.assoc x, hx0, hy]
    letI : Algebra h.R c.Ω := σ.toAlgebra
    haveI : FaithfulSMul h.R c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 injσ
    haveI : Algebra.IsAlgebraic h.R c.Ω := by
      refine ⟨fun z => ?_⟩
      obtain ⟨P, hP0, hP⟩ := h.alg z
      obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (c.𝒪.subtype.comp h.r).rangeRestrict
        (c.𝒪.subtype.comp h.r).rangeRestrict_surjective P
      refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
      rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at hP
      exact hP
    obtain ⟨y₀, hy₀, hy₀'⟩ := ((clos h.R K).2 C T.X g T.f j' hpb).2.1 (x.base (closedPoint c.κ))
    obtain ⟨yt, hy1, hy2⟩ := sl h.R c.Ω c.𝒪 h.r rfl C g x hxg ⟨y₀, hy₀, hy₀'⟩
    obtain ⟨p, p', hr, hp, hp'⟩ := red yt hy1
    have e1 : spm (residue c.𝒪) ≫ yt ≫ b ≫ ν = y := by rw [← Category.assoc, hy2, hx0]
    have e2 : spm (residue c.𝒪) ≫ yt ≫ c₁ = x ≫ c₁ := by rw [← Category.assoc, hy2]
    rw [e1] at hp
    rw [e2] at hp'
    refine ⟨?_, p, p', hr, hp, hp'⟩
    show (x ≫ b) ≫ ν = y
    rw [Category.assoc]; exact hx0

end UnitaryShimuraModels
end
end
