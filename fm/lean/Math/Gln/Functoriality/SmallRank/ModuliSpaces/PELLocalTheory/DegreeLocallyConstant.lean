import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PreimageOrder
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.BaseChangeDivisibility
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.DegreeBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
section bc
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {g : ℕ}
theorem nsmul_id_baseChange₃ {σ : R →+* S} {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g X X' a X X' a hX hX
  rw [← (hb _).1, map_nsmul, ← (hb (Hom.id X)).2 (Hom.id X') (by simp)]
theorem baseChange_comp_factor₂ {σ : R →+* S} {τ : S →+* S'} {X : AbS R g} {X' : AbS S g} {X'' : AbS S' g} {a : X'.A ⟶ X.A}
    {G : X''.A ⟶ X.A} (hX : IsBC σ X X' a) (h : IsBC (τ.comp σ) X X'' G) :
    ∃ c : X''.A ⟶ X'.A, c ≫ a = G ∧ IsBC τ X' X'' c := by
  have w : G ≫ X.f = (X''.f ≫ spm τ) ≫ spm σ := by rw [h.pb.w, AbS.specMap_comp₂₈, Category.assoc]
  have e := hX.pb.lift_fst _ _ w
  exact ⟨_, e, IsBC.cancel hX (e.symm ▸ h) (hX.pb.lift_snd _ _ w)⟩
theorem hom_step {σ : R →+* S} {τ : S →+* S'} {X Y : AbS R g} {X' Y' : AbS S g} {X'' Y'' : AbS S' g}
    {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A} {c : X''.A ⟶ X'.A} {e : Y''.A ⟶ Y'.A}
    (hY : IsBC σ Y Y' b) (cX : IsBC τ X' X'' c) (cY : IsBC τ Y' Y'' e)
    {z : Hom X Y} {v : Hom X' Y'} {u : Hom X'' Y''}
    (hv : Hom.m v ≫ b = a ≫ Hom.m z) (hu : Hom.m u ≫ e ≫ b = (c ≫ a) ≫ Hom.m z) :
    Hom.m u ≫ e = c ≫ Hom.m v := by
  apply hY.pb.hom_ext
  · rw [Category.assoc, hu, Category.assoc, Category.assoc, hv]
  · rw [Category.assoc, Category.assoc, Hom.over, cY.pb.w, ← Category.assoc, Hom.over, cX.pb.w]
end bc
section loc
variable {T : Type} [CommRing T]
theorem lift_at (p : PrimeSpectrum T) {A : Type} [CommRing A] (σ : T →+* A) (h : ∀ y, y ∉ p.asIdeal → IsUnit (σ y)) :
    ∃ τ : Localization.AtPrime p.asIdeal →+* A, τ.comp (algebraMap T _) = σ :=
  ⟨IsLocalization.lift (M := p.asIdeal.primeCompl) (g := σ) fun y => h y y.2, IsLocalization.lift_comp _⟩
theorem loc_const [IsNoetherianRing T] (deg : PrimeSpectrum T → ℕ)
    (h : ∀ p q : PrimeSpectrum T, p.asIdeal ≤ q.asIdeal → deg p = deg q) : IsLocallyConstant deg := by
  have hF : {p : PrimeSpectrum T | p.asIdeal ∈ minimalPrimes T}.Finite :=
    (minimalPrimes.finite_of_isNoetherianRing T).preimage (fun _ _ _ _ e => PrimeSpectrum.ext e)
  have hc : ∀ S : Set ℕ, IsClosed (deg ⁻¹' S) := fun S => by
    have e : deg ⁻¹' S = ⋃ p ∈ {p : PrimeSpectrum T | p.asIdeal ∈ minimalPrimes T ∧ deg p ∈ S},
        PrimeSpectrum.zeroLocus (p.asIdeal : Set T) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe, exists_prop]
      constructor
      · intro hq
        obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q.asIdeal) bot_le
        have : p.IsPrime := hp.1.1
        exact ⟨⟨p, this⟩, ⟨hp, by rwa [h ⟨p, this⟩ q hpq]⟩, hpq⟩
      · rintro ⟨p, ⟨-, hp⟩, hpq⟩
        rwa [← h p q hpq]
    rw [e]
    exact (hF.subset fun p hp => hp.1).isClosed_biUnion fun p _ => PrimeSpectrum.isClosed_zeroLocus _
  intro S
  rw [← isClosed_compl_iff, ← Set.preimage_compl]
  exact hc _
end loc
section dg
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] (L : SplitPlaceIdempotents₂ O W) {g : ℕ}
theorem degreeAt_further_baseChange {T B A : Type} [CommRing T] [CommRing B] [CommRing A] [IsNoetherianRing B] [IsNoetherianRing A]
    [Nontrivial A] (s : T →+* B) (τ : B →+* A) {X Y : AbelianSchemeWithAction₂ O T g} {XB YB : AbelianSchemeWithAction₂ O B g} {XA YA : AbelianSchemeWithAction₂ O A g}
    {a : XB.X.A ⟶ X.X.A} {b : YB.X.A ⟶ Y.X.A} {a' : XA.X.A ⟶ X.X.A} {b' : YA.X.A ⟶ Y.X.A}
    (oX : IsActionBaseChange₂ s X XB a) (oY : IsActionBaseChange₂ s Y YB b) (pX : IsActionBaseChange₂ (τ.comp s) X XA a') (pY : IsActionBaseChange₂ (τ.comp s) Y YA b')
    {φ : Hom X.X Y.X} {φB : Hom XB.X YB.X} {φA : Hom XA.X YA.X} (hB : Hom.m φB ≫ b = a ≫ Hom.m φ)
    (hA : Hom.m φA ≫ b' = a' ≫ Hom.m φ) {w : W} {d : ℕ} (h : L.HasDegreeAtPlace w φB d) : L.HasDegreeAtPlace w φA d := by
  obtain ⟨c, rfl, cX⟩ := baseChange_comp_factor₂ oX.bc pX.bc
  obtain ⟨e, rfl, cY⟩ := baseChange_comp_factor₂ oY.bc pY.bc
  have lin : ∀ (X₀ : AbelianSchemeWithAction₂ O T g) (X₁ : AbelianSchemeWithAction₂ O B g) (X₂ : AbelianSchemeWithAction₂ O A g) (a₁ : X₁.X.A ⟶ X₀.X.A) (c₁ : X₂.X.A ⟶ X₁.X.A),
      IsActionBaseChange₂ s X₀ X₁ a₁ → IsActionBaseChange₂ (τ.comp s) X₀ X₂ (c₁ ≫ a₁) → IsBC τ X₁.X X₂.X c₁ → IsActionBaseChange₂ τ X₁ X₂ c₁ :=
    fun X₀ X₁ X₂ a₁ c₁ o p q => ⟨q, fun o' => hom_step o.bc q q (o.lin o') (by
      rw [← Category.assoc]; exact p.lin o')⟩
  have k := (baseChangeCalculus_of_divisibilityCalculus divisibilityAtPlaceCalculus_holds₂ O W L g B A τ).2 XB YB XB XA YA XA c e c (lin _ _ _ _ _ oX pX cX)
    (lin _ _ _ _ _ oY pY cY) (lin _ _ _ _ _ oX pX cX)
  exact (k.2.2 φB φA (hom_step oY.bc cX cY hB (by rw [← Category.assoc]; exact hA))).2.2.2.1 w d inferInstance h
theorem exists_baseChange_degreeAt₂ {T B : Type} [CommRing T] [IsNoetherianRing T] [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (s : T →+* B) (w : W) {X Y : AbelianSchemeWithAction₂ O T g} {φ : Hom X.X Y.X} (hφ : IsLinearWithQuasiInverse φ) :
    ∃ (d : ℕ) (XB YB : AbelianSchemeWithAction₂ O B g) (a : XB.X.A ⟶ X.X.A) (b : YB.X.A ⟶ Y.X.A) (φB : Hom XB.X YB.X), IsActionBaseChange₂ s X XB a ∧
      IsActionBaseChange₂ s Y YB b ∧ Hom.m φB ≫ b = a ≫ Hom.m φ ∧ IsLinearWithQuasiInverse φB ∧ L.HasDegreeAtPlace w φB d := by
  have K := baseChangeCalculus_of_divisibilityCalculus divisibilityAtPlaceCalculus_holds₂ O W L g T B s
  obtain ⟨XB, a, oX⟩ := K.1 X
  obtain ⟨YB, b, oY⟩ := K.1 Y
  obtain ⟨u, hu⟩ := bcHom_holds T B s g g X.X XB.X a Y.X YB.X b oX.bc oY.bc
  have hq := ((K.2 X Y X XB YB XB a b a oX oY oX).2.2 φ (u φ) (hu φ).1).2.1 hφ
  obtain ⟨d, hd⟩ := (degreeAtPlaceCalculus_holds₂ O W L g B w XB YB YB (u φ) hq).1
  exact ⟨d, XB, YB, a, b, u φ, oX, oY, (hu φ).1, hq, hd⟩
end dg
end MiddleDegreeVanishing.HeckeCorrespondence.DegreeBaseChange
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS DegreeBaseChange
theorem degreeAtPlaceLocallyConstant_holds₂ : DegreeAtPlaceLocallyConstant := by
  intro O _ _ _ _ _ W _ L g T _ _ w X Y φ hφ
  have nt : ∀ p : PrimeSpectrum T, IsNoetherianRing (Localization.AtPrime p.asIdeal) := fun p =>
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
  have ex := fun p : PrimeSpectrum T => exists_baseChange_degreeAt₂ L (algebraMap T (Localization.AtPrime p.asIdeal)) w hφ
  choose deg XB YB a b φB oX oY hB hQ hD using ex
  refine ⟨deg, loc_const deg fun p q hpq => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := lift_at q (algebraMap T (Localization.AtPrime p.asIdeal)) fun y hy =>
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨y, fun h => hy (hpq h)⟩
    have h := degreeAt_further_baseChange L _ τ (oX q) (oY q) (hτ.symm ▸ oX p) (hτ.symm ▸ oY p) (hB q) (hB p) (hD q)
    exact (degreeAtPlaceCalculus_holds₂ O W L g _ w (XB p) (YB p) (YB p) (φB p) (hQ p)).2.1 _ _ (hD p) h
  · intro A _ _ _ σ X' Y' a' b' φ' pX pY hc
    set p := PrimeSpectrum.comap σ (closedPoint A) with hp
    obtain ⟨τ, hτ⟩ := lift_at p σ fun y hy => by
      by_contra hu
      exact hy ((mem_maximalIdeal _).2 hu)
    exact degreeAt_further_baseChange L _ τ (oX p) (oY p) (hτ.symm ▸ pX) (hτ.symm ▸ pY) (hB p) hc (hD p)
theorem qiLoc : QuasiInverseIsLocal := by
  intro T _ _ g X Y φ ψ₀ n m hn hψ H
  have hiso : IsIsog φ := (isogOf_holds T g X Y φ ψ₀ n hn hψ).1
  obtain ⟨J, hJ⟩ := (killsKernelIsClosed_holds₂ T g X Y X φ (m • Hom.id X)).1 hiso
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    obtain ⟨A, _, σ, X', Y', a, b, φ', ψ', hσ, hX, hY, hc, hq⟩ := H x hx0
    have hk : Kills φ' (m • Hom.id X') := by
      intro B _ _ y h0
      have e : Hom.app (Hom.comp ψ' φ') _ y = 0 := by
        rw [Hom.comp_app, h0]; simp
      rw [hq] at e
      exact e
    exact hσ ((hJ A σ X' Y' X' a b a φ' (m • Hom.id X') hX hY hX hc (nsmul_id_baseChange₃ hX m)).1 hk hx)
  have hk := (hJ T (RingHom.id T) X Y X (𝟙 _) (𝟙 _) (𝟙 _) φ (m • Hom.id X) (IsBC.id X) (IsBC.id Y) (IsBC.id X)
    (by simp) (by simp)).2 (by rw [hJ0]; exact bot_le)
  obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X Y X φ (m • Hom.id X) hiso hk
  exact ⟨χ, hχ⟩
end MiddleDegreeVanishing.HeckeCorrespondence
