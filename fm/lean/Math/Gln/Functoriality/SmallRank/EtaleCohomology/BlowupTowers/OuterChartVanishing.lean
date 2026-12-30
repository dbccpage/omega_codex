import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.OuterChartVanishing
open EtaleDuality.CartesianLiftOuterSide EtaleDuality.LocalIdealMembership
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem isClosed_commonZeros (hA : MixedExtensionArrowCalculus Λ) {S : SmallScheme₂} {k : ℕ} (F : Fin k → Γ(S, ⊤)) : IsClosed (Zer F) := (hA.zer (𝟙 S) F).2

theorem commonZeros_comp (hA : MixedExtensionArrowCalculus Λ) {S T T' : SmallScheme₂} {k : ℕ} (F : Fin k → Γ(S, ⊤)) (q : T ⟶ S) (t : T' ⟶ T) (q' : T' ⟶ S)
    (hq : t ≫ q = q') : Zer (pullbackSectionTuple q' F) = t ⁻¹' Zer (pullbackSectionTuple q F) := by
  rw [← hq, (hA.zer (t ≫ q) F).1, (hA.zer q F).1]
  rfl

theorem commonZeros_pullback_comp_specMap (hA : MixedExtensionArrowCalculus Λ) {A R : Type} [CommRing A] [CommRing R] (s : A →+* R) {k : ℕ} (F : Fin k → A) {T : SmallScheme₂}
    (p : T ⟶ Sp R) : Zer (pullbackSectionTuple p (globalSectionFamily (s ∘ F))) = (p ≫ specMapOfRingHom₂ s) ⁻¹' Zer (globalSectionFamily F) := by
  have e : globalSectionFamily (s ∘ F) = pullbackSectionTuple (specMapOfRingHom₂ s) (globalSectionFamily F) := funext fun i => (spec_map_app_globalSection s (F i)).symm
  rw [e, (hA.zer p _).1, (hA.zer (specMapOfRingHom₂ s) _).1]
  rfl

theorem commonZeros_eq_preimage_specMap (hA : MixedExtensionArrowCalculus Λ) {A R : Type} [CommRing A] [CommRing R] (s : A →+* R) {k : ℕ} (F : Fin k → A) :
    Zer (globalSectionFamily (s ∘ F)) = (specMapOfRingHom₂ s) ⁻¹' Zer (globalSectionFamily F) := by
  have e : globalSectionFamily (s ∘ F) = pullbackSectionTuple (specMapOfRingHom₂ s) (globalSectionFamily F) := funext fun i => (spec_map_app_globalSection s (F i)).symm
  rw [e, (hA.zer (specMapOfRingHom₂ s) _).1]

theorem arrow_vanishes_on_chart_union (hA : MixedExtensionArrowCalculus Λ) (hK5 : StK5 Λ l) (hExc : ProEtaleExcision Λ) (hCD : ConstructibleComplexCalculus Λ)
    {A R : Type} [CommRing A] [CommRing R] {r : ℕ} {f : Fin r → A} {h : Fin 1 → A} (s : A →+* R) (φ : R →+* R)
    (hctr : IsContractingEndomorphism l (s ∘ f) (s ∘ h) φ) (hkill : Kill Λ (globalSectionFamily (s ∘ f)) (globalSectionFamily (s ∘ h))) (hpro : IsProEt (specMapOfRingHom₂ s))
    {X' : SmallScheme₂} [IsQuasiCompactSeparated X'] [IsNoetherian X'] (π : X' ⟶ Sp A) {h0 : Fin 0 → Γ(Sp A, ⊤)} (C : Ch X' (r + 1) 0 0)
    (hC : C.IsUniversalBlowup π (gens f h) h0) (x₂ : MixedExtension Λ X' (Zer (pullbackSectionTuple π (globalSectionFamily f))) (Zer (pullbackSectionTuple π (globalSectionFamily h))))
    (xs : MixedExtension Λ (Sp A) (Zer (globalSectionFamily f)) (Zer (globalSectionFamily h))) (α₂ : DerivedArrowOver π 0 x₂.A xs.A) (h₂ : x₂.IsCanonicalArrow₂ xs π α₂)
    (hp₂ : α₂.IsPush) {κ : Type} [Field κ] (x₀ : Sp κ ⟶ Sp A) [IsClosedImmersion x₀] (cl : Sp κ ⟶ Sp R)
    (hcl : cl ≫ specMapOfRingHom₂ s = x₀) {L₀ : D Λ (Sp A)} (ρ₀ : DerivedArrowOver (𝟙 _) 0 L₀ (done Λ _)) (hρ₀ : IsRes (Set.range x₀) ρ₀)
    (m : ℤ) (c : DerivedArrowOver (𝟙 X') m x₂.A ((derivedEtalePullback Λ π).obj L₀)) : (DerivedArrowOver.cartesianArrow (unionW C).ι x₂.A).comp c (unionW C).ι m = 0 := by
  obtain ⟨hWq, hWn⟩ := NoetherianOpenSeparated.qs_isNoetherian_of_isOpenImmersion (unionW C).ι
  set o := (unionW C).ι with ho
  set g := pullback.snd (specMapOfRingHom₂ s) (o ≫ π) with hg
  set pW := pullback.fst (specMapOfRingHom₂ s) (o ≫ π) with hpW
  have hsq : g ≫ o ≫ π = pW ≫ specMapOfRingHom₂ s := pullback.condition.symm
  have hWR : IsQuasiCompactSeparated (pullback (specMapOfRingHom₂ s) (o ≫ π)) := isQuasiCompactSeparated_of_isAffineHom (pullback.snd (specMapOfRingHom₂ s) (o ≫ π))
  obtain ⟨xW⟩ := hA.ex (S := (unionW C : SmallScheme₂)) (Zer (pullbackSectionTuple (o ≫ π) (globalSectionFamily f))) (Zer (pullbackSectionTuple (o ≫ π) (globalSectionFamily h))) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  obtain ⟨xWR⟩ := hA.ex (S := pullback (specMapOfRingHom₂ s) (o ≫ π)) (Zer (pullbackSectionTuple pW (globalSectionFamily (s ∘ f)))) (Zer (pullbackSectionTuple pW (globalSectionFamily (s ∘ h))))
    (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  obtain ⟨xR⟩ := hA.ex (S := Sp R) (Zer (globalSectionFamily (s ∘ f))) (Zer (globalSectionFamily (s ∘ h))) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  have e1 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple (o ≫ π) (globalSectionFamily F)) = o ⁻¹' Zer (pullbackSectionTuple π (globalSectionFamily F)) :=
    fun F => commonZeros_comp hA _ π o _ rfl
  have e2 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple pW (globalSectionFamily (s ∘ F))) = g ⁻¹' Zer (pullbackSectionTuple (o ≫ π) (globalSectionFamily F)) := by
    intro k F
    rw [commonZeros_pullback_comp_specMap hA s F pW, ← hsq, (hA.zer (o ≫ π) _).1]
    rfl
  have e3 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple pW (globalSectionFamily (s ∘ F))) = pW ⁻¹' Zer (globalSectionFamily (s ∘ F)) :=
    fun F => (hA.zer pW _).1
  obtain ⟨αWX, hWX, -⟩ := hA.arr xW x₂ o (isClosed_commonZeros hA _) (e1 f) (e1 h)
  obtain ⟨αWRW, hWRW, -⟩ := hA.arr xWR xW g (isClosed_commonZeros hA _) (e2 f) (e2 h)
  obtain ⟨α5, h5, -⟩ := hA.arr xWR xR pW (isClosed_commonZeros hA _) (e3 f) (e3 h)
  obtain ⟨αR, hR, -⟩ := hA.arr xR xs (specMapOfRingHom₂ s) (isClosed_commonZeros hA _) (commonZeros_eq_preimage_specMap hA s f) (commonZeros_eq_preimage_specMap hA s h)
  have hgp : IsProEt g := hpro.bc (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (o ≫ π))
  have cWX : αWX.IsCartesianOfDegree := hA.cart xW x₂ o αWX (isClosed_commonZeros hA _) (e1 f) (e1 h) hWX (baseChangeAlong_etale _ _)
  have : IsQuasiCompactSeparated xW.V := hA.qs _ xW
  have hcartesianW : αWRW.IsCartesianOfDegree := hA.cart xWR xW g αWRW (isClosed_commonZeros hA _) (e2 f) (e2 h) hWRW (bcAlong_of_isProEt _ _ hgp)
  have z5 : α5 = 0 := hK5 (s ∘ f) (s ∘ h) φ hctr hkill pW (locMem_W C hC s pW g hsq) xWR xR α5 h5
  have h0 : (αWRW.comp αWX (g ≫ o) 0).comp α₂ (g ≫ o ≫ π) 0 = 0 := by
    have a1 := hA.comp xWR x₂ xs (Category.assoc g o π) _ _ (hA.comp xWR xW x₂ rfl _ _ hWRW hWX) h₂
    have a2 := hA.comp xWR xR xs hsq.symm _ _ h5 hR
    obtain ⟨β, -, hβ⟩ := hA.arr xWR xs (g ≫ o ≫ π) (isClosed_commonZeros hA _) (by rw [commonZeros_pullback_comp_specMap hA s f pW, hsq]) (by rw [commonZeros_pullback_comp_specMap hA s h pW, hsq])
    rw [hβ _ a1, ← hβ _ a2, z5, DerivedArrowOver.zero_comp]
  have hz := comp_eq_zero_of_cartesian_comp_eq_zero π o g α₂ (αWRW.comp αWX (g ≫ o) 0) (hcartesianW.comp cWX rfl (by omega)) h0
  have hi : (pullback.snd (o ≫ π) x₀ ≫ cl) ≫ specMapOfRingHom₂ s = pullback.fst (o ≫ π) x₀ ≫ o ≫ π := by
    rw [Category.assoc, hcl, pullback.condition]
  obtain ⟨ρ', hρ', -⟩ := indep_pull (o ≫ π) hρ₀
  have hT : IsClosed ((o ≫ π) ⁻¹' Set.range x₀) :=
    (x₀.isClosedEmbedding.isClosed_range).preimage (o ≫ π).continuous
  have hL : IsConstructibleComplex ((derivedEtalePullback Λ (o ≫ π)).obj L₀) := (hCD.res _ hT (hCD.done _)).1 ρ' hρ'
  have hV : VanOn ((derivedEtalePullback Λ (o ≫ π)).obj L₀) (Set.range (pullback.fst (o ≫ π) x₀))ᶜ := by
    rw [Scheme.Pullback.range_fst]
    exact hρ'.1
  have hK : Bdd ((derivedEtalePullback Λ o).obj x₂.A) := (DerivedArrowOver.cart_isCartesianOfDegree o x₂.A).bdd ⟨0, (hA.ge x₂).2.2.2⟩
  exact extensionByZero_comp_restrict_eq_zero π o g α₂ hp₂ (fun m c hc => hExc g (pullback.fst (o ≫ π) x₀) (pullback.lift _ _ hi) hgp
    (pullback.lift_snd _ _ _) _ _ hK hL hV m c hc) hz m c
end EtaleDuality.OuterChartVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.InnerChartVanishing
open EtaleDuality.CartesianLiftOuterSide EtaleDuality.InnerSideVanishing EtaleDuality.LocalIdealMembership EtaleDuality.OuterChartVanishing
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem sideB (hA : MixedExtensionArrowCalculus Λ) (hK4 : StK4 Λ l)
    {A R : Type} [CommRing A] [CommRing R] {r : ℕ} {f : Fin r → A} {h : Fin 1 → A} (s : A →+* R) (φ : R →+* R)
    (hctr : IsContractingEndomorphism l (s ∘ f) (s ∘ h) φ) (hkill : Kill Λ (globalSectionFamily (s ∘ h)) (globalSectionFamily (s ∘ f))) (hpro : IsProEt (specMapOfRingHom₂ s))
    {X' : SmallScheme₂} (π : X' ⟶ Sp A) {h0 : Fin 0 → Γ(Sp A, ⊤)} (C : Ch X' (r + 1) 0 0)
    (hC : C.IsUniversalBlowup π (gens f h) h0) [IsAffineHom (C.j 0 ≫ π)]
    (x₁ : MixedExtension Λ X' (Zer (pullbackSectionTuple π (globalSectionFamily h))) (Zer (pullbackSectionTuple π (globalSectionFamily f)))) (x : MixedExtension Λ (Sp A) (Zer (globalSectionFamily h)) (Zer (globalSectionFamily f)))
    (απ : DerivedArrowOver π 0 x₁.A x.A) (h₁ : x₁.IsCanonicalArrow₂ x π απ) (hp₁ : απ.IsPush) (hA1 : Bdd x₁.A)
    {κ : Type} [Field κ] (x₀ : Sp κ ⟶ Sp A) (cl : Sp κ ⟶ Sp R) (hcl : cl ≫ specMapOfRingHom₂ s = x₀) (hac : AcycMap Λ cl)
    {F G : SmallScheme₂} (i : F ⟶ X') (q : F ⟶ Sp κ) (sq : IsPullback i q π x₀) (hbc : BCAlong Λ π x₀)
    (e : G ⟶ F) (hGe : ∀ y, i (e y) ∉ unionW C) (a : ℤ) (hKD : ∀ c : PullbackHypercohomologyAlong x₁.A i a, c.res e (e ≫ i) = 0 → c = 0)
    (hfin : Finite (EtaleHypercohomology ((derivedEtalePullback Λ x₀).obj x.A) a)) (d : EtaleHypercohomology ((derivedEtalePullback Λ x₀).obj x.A) a) : d = 0 := by
  have : IsQuasiCompactSeparated (C.A 0) := isQuasiCompactSeparated_of_isAffineHom (C.j 0 ≫ π)
  set g := pullback.snd (specMapOfRingHom₂ s) (C.j 0 ≫ π) with hg
  set pO := pullback.fst (specMapOfRingHom₂ s) (C.j 0 ≫ π) with hpO
  have hsq : g ≫ C.j 0 ≫ π = pO ≫ specMapOfRingHom₂ s := pullback.condition.symm
  have : IsQuasiCompactSeparated (pullback (specMapOfRingHom₂ s) (C.j 0 ≫ π)) := isQuasiCompactSeparated_of_isAffineHom (pullback.snd (specMapOfRingHom₂ s) (C.j 0 ≫ π))
  obtain ⟨xO⟩ := hA.ex (S := C.A 0) (Zer (pullbackSectionTuple (C.j 0 ≫ π) (globalSectionFamily h))) (Zer (pullbackSectionTuple (C.j 0 ≫ π) (globalSectionFamily f))) (isClosed_commonZeros hA _)
    (isClosed_commonZeros hA _)
  obtain ⟨xOR⟩ := hA.ex (S := pullback (specMapOfRingHom₂ s) (C.j 0 ≫ π)) (Zer (pullbackSectionTuple pO (globalSectionFamily (s ∘ h)))) (Zer (pullbackSectionTuple pO (globalSectionFamily (s ∘ f))))
    (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  obtain ⟨xR⟩ := hA.ex (S := Sp R) (Zer (globalSectionFamily (s ∘ h))) (Zer (globalSectionFamily (s ∘ f))) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  have e1 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple (C.j 0 ≫ π) (globalSectionFamily F)) = C.j 0 ⁻¹' Zer (pullbackSectionTuple π (globalSectionFamily F)) :=
    fun F => commonZeros_comp hA _ π (C.j 0) _ rfl
  have e2 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple pO (globalSectionFamily (s ∘ F))) = g ⁻¹' Zer (pullbackSectionTuple (C.j 0 ≫ π) (globalSectionFamily F)) := by
    intro k F
    rw [commonZeros_pullback_comp_specMap hA s F pO, ← hsq, (hA.zer (C.j 0 ≫ π) _).1]
    rfl
  have e3 : ∀ {k : ℕ} (F : Fin k → A), Zer (pullbackSectionTuple pO (globalSectionFamily (s ∘ F))) = pO ⁻¹' Zer (globalSectionFamily (s ∘ F)) :=
    fun F => (hA.zer pO _).1
  obtain ⟨αOX, hOX, -⟩ := hA.arr xO x₁ (C.j 0) (isClosed_commonZeros hA _) (e1 h) (e1 f)
  obtain ⟨αORO, hORO, -⟩ := hA.arr xOR xO g (isClosed_commonZeros hA _) (e2 h) (e2 f)
  obtain ⟨α4, h4, -⟩ := hA.arr xOR xR pO (isClosed_commonZeros hA _) (e3 h) (e3 f)
  obtain ⟨αR, hR, -⟩ := hA.arr xR x (specMapOfRingHom₂ s) (isClosed_commonZeros hA _) (commonZeros_eq_preimage_specMap hA s h) (commonZeros_eq_preimage_specMap hA s f)
  have hgp : IsProEt g := hpro.bc (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (C.j 0 ≫ π))
  have cOX : αOX.IsCartesianOfDegree := hA.cart xO x₁ (C.j 0) αOX (isClosed_commonZeros hA _) (e1 h) (e1 f) hOX (baseChangeAlong_etale _ _)
  have : IsQuasiCompactSeparated xO.V := hA.qs _ xO
  have hcartesianO : αORO.IsCartesianOfDegree := hA.cart xOR xO g αORO (isClosed_commonZeros hA _) (e2 h) (e2 f) hORO (bcAlong_of_isProEt _ _ hgp)
  have : IsQuasiCompactSeparated x.V := hA.qs _ x
  have cR : αR.IsCartesianOfDegree := hA.cart xR x (specMapOfRingHom₂ s) αR (isClosed_commonZeros hA _) (commonZeros_eq_preimage_specMap hA s h) (commonZeros_eq_preimage_specMap hA s f) hR (bcAlong_of_isProEt _ _ hpro)
  have hO : pO ≫ specMapOfRingHom₂ s = (g ≫ C.j 0) ≫ π := by rw [Category.assoc, hsq]
  have h44 : α4.comp αR ((g ≫ C.j 0) ≫ π) 0 hO = (αORO.comp αOX (g ≫ C.j 0) 0).comp απ ((g ≫ C.j 0) ≫ π) 0 := by
    have a1 := hA.comp xOR xR x hO _ _ h4 hR
    have a2 := hA.comp xOR x₁ x rfl _ _ (hA.comp xOR xO x₁ rfl _ _ hORO hOX) h₁
    obtain ⟨β, -, hβ⟩ := hA.arr xOR x ((g ≫ C.j 0) ≫ π) (isClosed_commonZeros hA _) (by rw [commonZeros_pullback_comp_specMap hA s h pO, hO])
      (by rw [commonZeros_pullback_comp_specMap hA s f pO, hO])
    rw [hβ _ a1, ← hβ _ a2]
  have hH : Set.range (e ≫ i) ⊆ Set.range (C.j 0) := by
    rintro _ ⟨y, rfl⟩
    exact mem_O C _ (hGe y)
  have hw : (e ≫ q ≫ cl) ≫ specMapOfRingHom₂ s = IsOpenImmersion.lift (C.j 0) (e ≫ i) hH ≫ C.j 0 ≫ π := by
    rw [Category.assoc, Category.assoc, hcl, ← sq.w, IsOpenImmersion.lift_fac_assoc, Category.assoc]
  refine fibre_class_restriction_factors π απ hp₁ hA1 x₀ i q sq hbc e a hKD (specMapOfRingHom₂ s) cl hcl hac αR cR ⟨0, (hA.ge xR).2.2.2⟩
    (g ≫ C.j 0) pO hO (αORO.comp αOX (g ≫ C.j 0) 0) (hcartesianO.comp cOX rfl (by omega)) α4 h44
    (fun hf c => hK4 (s ∘ f) (s ∘ h) φ hctr hkill pO (locMem_O C hC s pO g hsq) xOR xR α4 h4 a hf c) hfin
    (pullback.lift _ _ hw) ?_ (pullback.lift_fst _ _ _) d
  rw [← Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac]
end EtaleDuality.InnerChartVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
open EtaleDuality.CartesianLiftOuterSide EtaleDuality.SmoothClosedComposition EtaleDuality.LocalIdealMembership EtaleDuality.OuterChartVanishing EtaleDuality.InnerChartVanishing
variable {Λ : Type} [Field Λ] [Finite Λ] {l : ℕ} [Coef Λ l 1]

theorem stK6 (hT : TensorDataExists Λ) (hDual : StDual Λ l) (hKD1 : MixedExtensionDualShift Λ l) (hKD2 : TransposeArrowVanishing Λ) (hK2 : StK2 Λ l)
    (hKill : StKill Λ l) (hK4 : StK4 Λ l) (hK5 : StK5 Λ l) (hExc : ProEtaleExcision Λ) (hW : BlowupTowerProperties) (hWp : StWp)
    (hA : MixedExtensionArrowCalculus Λ) (hFixedPointSumPushforward : StPush Λ) (hMXc : MixedExtensionConstructible Λ l) (hPt : StPt Λ) (hCD : ConstructibleComplexCalculus Λ) : BlowupTowerStalkVanishing Λ l := by
  intro κ _ _ hl A _ a _ r f h U hU n _ R _ _ s φ ρ hpro hsec hctr x
  have hcl : specMapOfRingHom₂ (ρ.comp (IsLocalRing.residue R)) ≫ specMapOfRingHom₂ s = specMapOfRingHom₂ ((ρ.comp (IsLocalRing.residue R)).comp s) :=
    (Spec.map_comp (CommRingCat.ofHom s) (CommRingCat.ofHom (ρ.comp (IsLocalRing.residue R)))).symm
  obtain ⟨hsurj, hunitA⟩ := split a _ hsec
  have : IsClosedImmersion (specMapOfRingHom₂ ((ρ.comp (IsLocalRing.residue R)).comp s)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have huR : IsUnit (l : R) := unit_loc ρ l hl
  have hac : AcycMap Λ (specMapOfRingHom₂ (ρ.comp (IsLocalRing.residue R))) := acycMap_sh (Λ := Λ) R ρ
  have ef : ∀ {k : ℕ} (F : Fin k → A), pullbackSectionTuple (specMapOfRingHom₂ s) (globalSectionFamily F) = globalSectionFamily (s ∘ F) :=
    fun F => funext fun i => spec_map_app_globalSection s (F i)
  have hk5 := hKill (globalSectionFamily f) (globalSectionFamily h) (hK2 κ hl a (globalSectionFamily f) (globalSectionFamily h)) huR (specMapOfRingHom₂ s) hpro
  have hk4 := hKill (globalSectionFamily h) (globalSectionFamily f) (hK2 κ hl a (globalSectionFamily h) (globalSectionFamily f)) huR (specMapOfRingHom₂ s) hpro
  rw [ef, ef] at hk5 hk4
  obtain ⟨X', π, C, hC⟩ := hW.ex (S := Sp A) 0 (gens f h) (fun i : Fin 0 => i.elim0)
  obtain ⟨hAff, hlft, hqc, hsep, hiso⟩ := hW.chart C hC
  obtain ⟨hproj, hprop⟩ := hWp.proj C hC
  obtain ⟨X'', b, j, hb, hj, hjb⟩ := hWp.cpt a C hC
  have := hlft; have := hqc; have := hsep; have := hj; have := hprop; have := hAff 0
  have : IsProper b := hb.isProper
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom π
  have : IsNoetherian X' := NoetherianOpenSeparated.noeth (π ≫ a)
  have hPBC : UniversalPushforwardBaseChange Λ π := properBaseChange_of_isProj (n := l ^ 1) (by rw [pow_one]; exact hunitA l hl) hproj
  have hsub : ∀ V : Set (Sp A), V ⊆ (Zer (globalSectionFamily h) ∪ Zer (globalSectionFamily f))ᶜ → V ⊆ (Zer (gens f h))ᶜ := by
    intro V hV y hy hz
    refine hV hy (Or.inl fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact hz 0
  have hopen : IsOpen (Zer (gens f h))ᶜ := (isClosed_commonZeros hA _).isOpen_compl
  have io1 := isoOver_mono (U' := (Zer (globalSectionFamily h) ∪ Zer (globalSectionFamily f))ᶜ) hiso hopen (hsub _ subset_rfl)
  have io2 := isoOver_mono (U' := (Zer (globalSectionFamily f) ∪ Zer (globalSectionFamily h))ᶜ) hiso hopen (hsub _ (by rw [Set.union_comm]))
  have io3 := isoOver_mono (U' := (U : Set (Sp A))) hiso hopen (hsub _ (by rw [hU, Set.union_comm]))
  have : IsIso (π ∣_ U) := io3 U rfl
  have hsm : SmoothOfRelativeDimension n ((π ⁻¹ᵁ U).ι ≫ j ≫ b) := by
    rw [hjb]
    exact smooth_tr π a U n
  have : IsQuasiCompactSeparated x.V := hA.qs _ x
  obtain ⟨xs⟩ := hA.ex (S := Sp A) (Zer (globalSectionFamily f)) (Zer (globalSectionFamily h)) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  have : IsQuasiCompactSeparated xs.V := hA.qs _ xs
  obtain ⟨x₁⟩ := hA.ex (Zer (pullbackSectionTuple π (globalSectionFamily h))) (Zer (pullbackSectionTuple π (globalSectionFamily f))) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  obtain ⟨x₂⟩ := hA.ex (Zer (pullbackSectionTuple π (globalSectionFamily f))) (Zer (pullbackSectionTuple π (globalSectionFamily h))) (isClosed_commonZeros hA _) (isClosed_commonZeros hA _)
  obtain ⟨απ, h₁, -⟩ := hA.arr x₁ x π (isClosed_commonZeros hA _) (hA.zer π _).1 (hA.zer π _).1
  obtain ⟨α₂, h₂, -⟩ := hA.arr x₂ xs π (isClosed_commonZeros hA _) (hA.zer π _).1 (hA.zer π _).1
  have hp₁ : απ.IsPush := hFixedPointSumPushforward x₁ x π απ (isClosed_commonZeros hA _) (hA.zer π _).1 (hA.zer π _).1 h₁ hPBC io1
  have hp₂ : α₂.IsPush := hFixedPointSumPushforward x₂ xs π α₂ (isClosed_commonZeros hA _) (hA.zer π _).1 (hA.zer π _).1 h₂ hPBC io2
  let T := hT.some
  let z := (hDual T κ hl b hb).some
  have hU' : ((π ⁻¹ᵁ U : X'.Opens) : Set X') = (Zer (pullbackSectionTuple π (globalSectionFamily f)) ∪ Zer (pullbackSectionTuple π (globalSectionFamily h)))ᶜ := by
    rw [(hA.zer π _).1, (hA.zer π _).1, ← Set.preimage_union, ← Set.preimage_compl, ← hU]
    rfl
  obtain ⟨E, πd, ε, hdual, hε⟩ := hKD1 T κ hl b hb z j (DerivedArrowOver.cartesianArrow j z.ω) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ (π ⁻¹ᵁ U) hU' n x₁ x₂
  set x₀ := specMapOfRingHom₂ ((ρ.comp (IsLocalRing.residue R)).comp s) with hx₀
  have : IsClosedImmersion (pullback.fst π x₀ ≫ j) :=
    closed_comp (pullback.fst π x₀) j b (pullback.snd π x₀) (by
      rw [hjb, ← Category.assoc, pullback.condition, Category.assoc, hsec, Category.comp_id])
  obtain ⟨J0, L₀, R0, -, hρ₀, -, -⟩ := exists_res_tri (x₀.isClosedEmbedding.isClosed_range) (done Λ (Sp A))
  obtain ⟨ρ', hρ', -⟩ := indep_pull π hρ₀
  have hρi : IsRes (Set.range (pullback.fst π x₀)) ρ' := by
    rw [Scheme.Pullback.range_fst]
    exact hρ'
  obtain ⟨G, e, he, hre⟩ := exists_closed ((pullback.fst π x₀) ⁻¹' (Set.range (unionW C).ι)ᶜ)
    (((unionW C).ι.isOpenEmbedding.isOpen_range).isClosed_compl.preimage (pullback.fst π x₀).continuous)
  have hKD := hKD2 T z j (DerivedArrowOver.cartesianArrow j z.ω) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (pullback.fst π x₀) (unionW C).ι e hre πd ε ρ'
    hdual hε (hMXc κ hl (π ≫ a) x₁ (isClosed_commonZeros hA _)).2.2.1 hρi
    (arrow_vanishes_on_chart_union hA hK5 hExc hCD s φ hctr hk5 hpro π C hC x₂ xs α₂ h₂ hp₂ x₀ _ hcl R0.b hρ₀)
  have hGe : ∀ y, pullback.fst π x₀ (e y) ∉ unionW C := by
    intro y hy
    have : e y ∈ Set.range e := ⟨y, rfl⟩
    rw [hre] at this
    exact this (by rw [Scheme.Opens.range_ι]; exact hy)
  have hcons : IsConstructibleComplex ((derivedEtalePullback Λ x₀).obj x.A) :=
    hCD.cart x₀ (DerivedArrowOver.cartesianArrow x₀ x.A) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hMXc κ hl a x (isClosed_commonZeros hA _)).2.2
  refine (isZero_iff_hypercohomology _).2 fun m => ⟨fun d d' => ?_⟩
  have hfin : Finite (EtaleHypercohomology ((derivedEtalePullback Λ x₀).obj x.A) m) := ((hPt inferInstance κ _).1 hcons).2 m
  have key := fun d => sideB hA hK4 s φ hctr hk4 hpro π C hC x₁ x απ h₁ hp₁ ⟨0, (hA.ge x₁).2.2.2⟩ x₀ _ hcl hac
    (pullback.fst π x₀) (pullback.snd π x₀) (IsPullback.of_hasPullback π x₀)
    (hPBC π (𝟙 X') (𝟙 _) IsPullback.of_id_fst x₀) e hGe m (hKD m) hfin d
  rw [key d, key d']
end EtaleDuality
end
end
