import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.ResidueFieldTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.KrullDimensionTranscendenceDegree
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem level_ok_comp {i : Lev D} {R R' : Type} [CommRing R] [CommRing R'] {s : 𝓞 k →+* R} (φ : R →+* R')
    (h : i.Ok s) : i.Ok (φ.comp s) :=
  ⟨by simpa using h.1.map φ, by simpa using h.2.1.map φ, by simpa using h.2.2.map φ⟩

theorem adm_of_pt {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀)
    {F : Type} [CommRing F] (sF : R →+* F) (u : NaiveModuliObject₂ i F) (xF : Sp F ⟶ S.X) (hx : xF ≫ S.c = S.pt sF u)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : F →+* Ω) (u' : NaiveModuliObject₂ i Ω) (gA : u'.X.A ⟶ u.X.A)
    (hbc : u.IsNaiveObjectBaseChange₂ σ u' gA) (hinj : Function.Injective (σ.comp sF)) : u'.Adm ((σ.comp sF).comp s₀) :=
  (S.adm (σ.comp sF) u' hinj).1 ⟨spm σ ≫ xF, by rw [Category.assoc, hx, S.pt_bc sF σ u u' gA hbc]⟩

theorem kott_and_kEq_of_point (hDI : DescInj) (hOB : ModuliObjectBaseChange) (hLv : LevelStructureCalculus) {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : Sh i s₀) {F : Type} [Field F] [CharZero F] (sF : R →+* F)
    (hinj : Function.Injective sF) (hok : i.Ok (sF.comp s₀)) (u : NaiveModuliObject₂ i F) (xF : Sp F ⟶ S.X)
    (hx : xF ≫ S.c = S.pt sF u) : KottwitzCondition₂ D (sF.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t := by
  refine hDI k D i F (sF.comp s₀) u hok fun x hx0 => ?_
  obtain ⟨u', gA, hbc⟩ := (hOB k D F (AlgebraicClosure F) (algebraMap F _)).1 i u
  have hadm := adm_of_pt S sF u xF hx (algebraMap F (AlgebraicClosure F)) u' gA hbc
    ((algebraMap F _).injective.comp hinj)
  have hunit : IsUnit ((((algebraMap F (AlgebraicClosure F)).comp sF).comp s₀) D.dis) :=
    hok.2.2.map (algebraMap F (AlgebraicClosure F))
  exact ⟨AlgebraicClosure F, inferInstance, inferInstance, algebraMap F _, u', gA,
    fun h => hx0 ((algebraMap F _).injective (by rw [h, map_zero])), hbc, hadm.1,
    (hLv k D _ _ i hunit).2.1 u' hadm⟩

theorem mark_down (hBP : PointBaseChange) {i : Lev D} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u : NaiveModuliObject₂ i K)
    (u' : NaiveModuliObject₂ i Ω) (gA : u'.X.A ⟶ u.X.A) (hbc : u.IsNaiveObjectBaseChange₂ (algebraMap K Ω) u' gA) {t : ℕ}
    (μ : Mark D u'.X u'.ι u'.u.pol t) :
    ∃ η : D.V →+ u.X.P Ω, (∀ (b : D.O) y, η (b • y) = orderActionOnPoints u.ι b (η y)) ∧ (∀ y, η y = 0 ↔ y ∈ D.Λ) ∧
      (∀ (x : u.X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x) := by
  obtain ⟨e, he⟩ := hBP K Ω (algebraMap K Ω) D.g u.X u'.X gA hbc.1 (Sp Ω) (spm (algebraMap Ω Ω))
  have h0 : spm (algebraMap Ω Ω) ≫ spm (algebraMap K Ω) = spm (algebraMap K Ω) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Algebra.algebraMap_self, RingHom.id_comp]
  have h1 : 𝟙 (Sp Ω) ≫ spm (algebraMap Ω Ω) ≫ spm (algebraMap K Ω) = spm (algebraMap K Ω) := by
    rw [Category.id_comp, h0]
  have h2 : 𝟙 (Sp Ω) ≫ spm (algebraMap K Ω) = spm (algebraMap Ω Ω) ≫ spm (algebraMap K Ω) := by
    rw [Category.id_comp, h0]
  let r := Pt.res u.X (𝟙 _) h1
  let r' := Pt.res u.X (𝟙 _) h2
  have hr'r : ∀ z, r' (r z) = z := fun z => Subtype.ext (by simp [r, r'])
  have hrr' : ∀ z, r (r' z) = z := fun z => Subtype.ext (by simp [r, r'])
  refine ⟨r.comp (e.toAddMonoidHom.comp μ.η), fun b y => ?_, fun y => ?_, fun x n hn hx => ?_⟩
  · apply Subtype.ext
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, μ.lin]
    simp only [r, Pt.res_val, he, orderActionOnPoints, Hom.app_val, Category.assoc, Category.id_comp]
    rw [hbc.2.1 b]
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, ← μ.ker]
    constructor
    · intro h
      have := congrArg r' h
      rw [hr'r, map_zero] at this
      exact e.map_eq_zero_iff.1 this
    · intro h; rw [h, map_zero, map_zero]
  · obtain ⟨y, hy⟩ := μ.surj (e.symm (r' x)) n hn (by rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero])
    exact ⟨y, by simp [hy, hrr']⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS

theorem exists_isBaseChange_transfer {R R' S' : Type} [CommRing R] [CommRing R'] [CommRing S'] {g : ℕ} (φ : R →+* R')
    (ψ : S' →+* R') (X : AbS R g) (X₁ X₂ : AbS R' g) (Y : AbS S' g) (g₁ : X₁.A ⟶ X.A) (g₂ : X₂.A ⟶ X.A)
    (h : X₂.A ⟶ Y.A) (h1 : IsBC φ X X₁ g₁) (h2 : IsBC φ X X₂ g₂) (hY : IsBC ψ Y X₂ h) :
    ∃ h' : X₁.A ⟶ Y.A, IsBC ψ Y X₁ h' := by
  let ι := IsPullback.isoIsPullback _ _ h1.pb h2.pb
  have hι1 : ι.hom ≫ g₂ = g₁ := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hι2 : ι.hom ≫ X₂.f = X₁.f := IsPullback.isoIsPullback_hom_snd _ _ _ _
  have sq : IsPullback ι.hom X₁.f X₂.f (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hι2, Category.comp_id]⟩
  have pb := sq.paste_horiz hY.pb
  rw [Category.id_comp] at pb
  refine ⟨ι.hom ≫ h, pb, fun {T} t' x y => ?_⟩
  let x₂ : X₂.Pt t' := ⟨x.1 ≫ ι.hom, by rw [Category.assoc, hι2, x.2]⟩
  let y₂ : X₂.Pt t' := ⟨y.1 ≫ ι.hom, by rw [Category.assoc, hι2, y.2]⟩
  have claim : (x + y).1 ≫ ι.hom = (x₂ + y₂).1 := by
    apply h2.pb.hom_ext
    · rw [Category.assoc, hι1, h1.add t' x y, h2.add t' x₂ y₂]
      congr 2 <;> (apply Subtype.ext; simp [x₂, y₂, hι1])
    · rw [Category.assoc, hι2, (x + y).2, (x₂ + y₂).2]
  rw [← Category.assoc, claim, hY.add t' x₂ y₂]
  congr 2

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem specMap_comp₁₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm (g.comp f) = spm g ≫ spm f := by rw [← Spec.map_comp]; rfl

theorem inj_charZero {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] [CommRing O'] [IsDomain O'] [CharZero O'] (φ : O →+* O') :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push Not at hne
  obtain ⟨a, ha, ha0⟩ := hne
  have hbot : RingHom.ker φ ≠ ⊥ := fun h => ha0 (by
    have : a ∈ RingHom.ker φ := ha
    rw [h] at this; exact (Submodule.mem_bot _).1 this)
  have hmax := Ideal.IsPrime.isMaximal (RingHom.ker_isPrime φ) hbot
  have heq := IsLocalRing.eq_maximalIdeal hmax
  have hp0 : ringChar (ResidueField O) ≠ 0 := CharP.char_ne_zero_of_finite (R := ResidueField O) _
  have hm : ((ringChar (ResidueField O) : ℕ) : O) ∈ maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.Nat.cast_ringChar]
  rw [← heq, RingHom.mem_ker, map_natCast] at hm
  exact hp0 (Nat.cast_eq_zero.1 hm)

set_option synthInstance.maxHeartbeats 400000 in
theorem keyM (hGR : GoodRed) (hEO : ExtObj) (hOB : ModuliObjectBaseChange) (hLv : LevelStructureCalculus) (hDI : DescInj) (hBP : PointBaseChange)
    {dv : Div D} {i : Lev D} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Finite (ResidueField O)] {s₀ : 𝓞 k →+* O} (S : Sh i s₀) (hok : i.Ok s₀) (hl : IsUnit (dv.l : O))
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [CharZero O']
    [Finite (ResidueField O')] [IsAdicComplete (maximalIdeal O') O'] (φ : O →+* O') [IsLocalHom φ]
    (x : Sp (FractionRing O') ⟶ S.X) (hx : x ≫ S.f = spm ((algebraMap O' _).comp φ)) :
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsLocalRing O'') (ψ : O' →+* O'')
      (_ : IsLocalHom ψ) (χ : FractionRing O' →+* FractionRing O'') (y : Sp O'' ⟶ S.M),
      χ.comp (algebraMap O' _) = (algebraMap O'' _).comp ψ ∧ y ≫ S.π = spm (ψ.comp φ) ∧
      spm (algebraMap O'' (FractionRing O'')) ≫ y = spm χ ≫ x ≫ S.c := by
  set K' := FractionRing O'
  set sK := (algebraMap O' K').comp φ
  have hinjK : Function.Injective sK := (IsFractionRing.injective O' K').comp (inj_charZero φ)
  obtain ⟨u, hu⟩ := S.pt_surj sK (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have KK := kott_and_kEq_of_point hDI hOB hLv S sK hinjK (level_ok_comp sK hok) u x hu.symm
  set Ω := AlgebraicClosure K'
  obtain ⟨u', gA, hbc⟩ := (hOB k D K' Ω (algebraMap K' Ω)).1 i u
  have hadm := adm_of_pt S sK u x hu.symm (algebraMap K' Ω) u' gA hbc ((algebraMap K' Ω).injective.comp hinjK)
  obtain ⟨μ, -, -⟩ := hadm.2
  obtain ⟨η, hlin, hker, hsurj⟩ := mark_down hBP u u' gA hbc μ
  obtain ⟨K'', hfin, O'', hdvr, hfr, φ₂, hloc, Y, X', gX, gY, hcomp, hbcX, hbcY⟩ :=
    hGR k D dv O' K' Ω u.X u.ι η (by simpa using hl.map φ) hlin hker hsurj
  obtain ⟨u'', g'', hbc''⟩ := (hOB k D K' K'' (algebraMap K' K'')).1 i u
  obtain ⟨gY', hbcY'⟩ := exists_isBaseChange_transfer (algebraMap K' K'') O''.subtype u.X u''.X X' Y g'' gX gY hbc''.1 hbcX hbcY
  have : CharZero K'' := RingHom.charZero (algebraMap K'' Ω)
  have : CharZero O'' := RingHom.charZero O''.subtype
  have KK'' := kott_and_kEq_of_point hDI hOB hLv S ((algebraMap K' K'').comp sK) ((algebraMap K' K'').injective.comp hinjK)
    (level_ok_comp _ hok) u'' (spm (algebraMap K' K'') ≫ x)
    (by rw [S.pt_bc sK _ u u'' g'' hbc'', hu, Category.assoc])
  obtain ⟨O₃, K₃, _, _, _, _, _, _, φ₃, _, χ₃, v, u₃, g₁, g₂, hχ, hbc1, hbc2⟩ :=
    hEO k D i O'' K'' u'' Y gY' (by simpa using hok.1.map (φ₂.comp φ)) (by simpa using hok.2.1.map (φ₂.comp φ))
      hbcY' KK''.2
  have eq0 : χ₃.comp ((algebraMap K' K'').comp (algebraMap O' K')) = (algebraMap O₃ K₃).comp (φ₃.comp φ₂) := by
    ext a
    have h1 : algebraMap K' K'' (algebraMap O' K' a) = algebraMap O'' K'' (φ₂ a) :=
      (RingHom.congr_fun hcomp a).symm
    simp only [RingHom.comp_apply]
    rw [h1]; exact RingHom.congr_fun hχ (φ₂ a)
  let e := (IsLocalization.algEquiv (nonZeroDivisors O₃) K₃ (FractionRing O₃)).toRingEquiv.toRingHom
  have he : e.comp (algebraMap O₃ K₃) = algebraMap O₃ (FractionRing O₃) := by
    ext a; exact (IsLocalization.algEquiv (nonZeroDivisors O₃) K₃ (FractionRing O₃)).commutes a
  refine ⟨O₃, inferInstance, inferInstance, inferInstance, φ₃.comp φ₂, inferInstance,
    e.comp (χ₃.comp (algebraMap K' K'')), S.pt ((φ₃.comp φ₂).comp φ) v, ?_, S.pt_over _ _, ?_⟩
  · rw [← he]; ext a; exact congrArg e (RingHom.congr_fun eq0 a)
  · have eq1 : (algebraMap O₃ K₃).comp ((φ₃.comp φ₂).comp φ) = χ₃.comp ((algebraMap K' K'').comp sK) :=
      RingHom.ext fun a => (RingHom.congr_fun eq0 (φ a)).symm
    rw [← he, specMap_comp₁₃ (algebraMap O₃ K₃) e, Category.assoc,
      ← S.pt_bc ((φ₃.comp φ₂).comp φ) (algebraMap O₃ K₃) v u₃ g₂ hbc2, eq1,
      S.pt_bc ((algebraMap K' K'').comp sK) χ₃ u'' u₃ g₁ hbc1, S.pt_bc sK (algebraMap K' K'') u u'' g'' hbc'', hu,
      specMap_comp₁₃ (χ₃.comp (algebraMap K' K'')) e, specMap_comp₁₃ (algebraMap K' K'') χ₃]
    simp only [Category.assoc]

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem charZero_of_inj {A B : Type} [CommRing A] [CommRing B] [CharZero A] (f : A →+* B)
    (hf : Function.Injective f) : CharZero B :=
  ⟨fun a b h => Nat.cast_injective (R := A) (hf (by rw [map_natCast, map_natCast]; exact h))⟩

theorem mul_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} {t₁ t₂ : T ⟶ Sp R} (h : t₁ = t₂)
    (a b : X.Pt t₁) (a' b' : X.Pt t₂) (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (X.L.mul t₁ a b).1 = (X.L.mul t₂ a' b').1 := by
  subst h; rw [Subtype.ext ha, Subtype.ext hb]

theorem isBaseChange_id_of_isIso {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g} (θ : Hom X Y) (hθ : IsIso (Hom.m θ)) :
    IsBC (RingHom.id T) Y X (Hom.m θ) := by
  have hid : spm (RingHom.id T) = 𝟙 _ := by simp [spm]
  have : IsIso (spm (RingHom.id T)) := by rw [hid]; infer_instance
  refine ⟨IsPullback.of_horiz_isIso ⟨by rw [Hom.over, hid, Category.comp_id]⟩, fun {T'} t' x y => ?_⟩
  have h1 := congrArg Subtype.val (θ.2 t' x y)
  rw [Pt.res_val] at h1
  rw [h1]
  exact mul_val Y (by rw [hid, Category.comp_id]) _ _ _ _ rfl rfl

theorem kottwitz_and_kEq_of_iso (hOB : ModuliObjectBaseChange) {i : Lev D} {T : Type} [CommRing T] (s : 𝓞 k →+* T)
    (hs : IsUnit (s D.dis)) (u u' : NaiveModuliObject₂ i T) (h : u.Iso u')
    (hK : KottwitzCondition₂ D s u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) : KottwitzCondition₂ D s u.X u.ι ∧ KEq u.X u.u.pol i.t := by
  obtain ⟨θ, hθ, hlin, hL, -, -⟩ := h
  have hc := (hOB k D T T (RingHom.id T)).2.2 u'.X u.X (Hom.m θ) u'.ι u.ι (isBaseChange_id_of_isIso θ hθ)
    (fun b => congrArg Hom.m (hlin b))
  exact ⟨by simpa using hc.1 s hs hK.1, hc.2 _ _ i.t u'.u.pol_isInvertible u.u.pol_isInvertible hL hK.2⟩

def AffPts {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : Prop :=
  ∀ U : S.X.Opens, IsAffineOpen U → ∃ (T₀ : Type) (_ : CommRing T₀) (_ : IsNoetherianRing T₀)
    (sU : R →+* T₀) (e : Sp T₀ ⟶ S.X), e ≫ S.f = spm sU ∧
    (∀ (T : Type) [CommRing T] (x : Sp T ⟶ S.X), ⊤ ≤ x ⁻¹ᵁ U → ∃ ψ : T₀ →+* T, x = spm ψ ≫ e) ∧
    ∀ f : T₀, f ≠ 0 → ∃ (κ : Type) (_ : Field κ) (φ : T₀ →+* κ), φ f ≠ 0 ∧ Function.Injective (φ.comp sU)

theorem lastClause (hDI : DescInj) (hOB : ModuliObjectBaseChange) (hLv : LevelStructureCalculus) {i : Lev D} {R : Type} [CommRing R]
    [CharZero R] {s₀ : 𝓞 k →+* R} (hok : i.Ok s₀) (S : Sh i s₀) (hA : AffPts S) :
    ∀ (T : Type) [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T) (x : Sp T ⟶ S.X) (U : S.X.Opens),
      IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S.c = S.pt s u →
      KottwitzCondition₂ D (s.comp s₀) u.X u.ι ∧ KEq u.X u.u.pol i.t := by
  intro T _ s u x U hU hxU hx
  obtain ⟨T₀, _, _, sU, e, he, hfac, hpts⟩ := hA U hU
  obtain ⟨ψ, hψ⟩ := hfac T x hxU
  obtain ⟨uU, huU⟩ := S.pt_surj sU (e ≫ S.c) (by rw [Category.assoc]; exact he)
  have KU : KottwitzCondition₂ D (sU.comp s₀) uU.X uU.ι ∧ KEq uU.X uU.u.pol i.t := by
    refine hDI k D i T₀ (sU.comp s₀) uU (level_ok_comp sU hok) fun f hf => ?_
    obtain ⟨κ, _, φ, hφf, hinj⟩ := hpts f hf
    have : CharZero κ := charZero_of_inj _ hinj
    let σ := (algebraMap κ (AlgebraicClosure κ)).comp φ
    obtain ⟨u', gA, hbc⟩ := (hOB k D T₀ (AlgebraicClosure κ) σ).1 i uU
    have hadm := adm_of_pt S sU uU e huU.symm σ u' gA hbc ((algebraMap κ _).injective.comp hinj)
    have hunit : IsUnit (((σ.comp sU).comp s₀) D.dis) := (level_ok_comp (σ.comp sU) hok).2.2
    exact ⟨AlgebraicClosure κ, inferInstance, inferInstance, σ, u', gA,
      fun h => hφf ((algebraMap κ (AlgebraicClosure κ)).injective (by rw [map_zero]; exact h)), hbc, hadm.1,
      (hLv k D _ _ i hunit).2.1 u' hadm⟩
  obtain ⟨u'', g'', hbc''⟩ := (hOB k D T₀ T ψ).1 i uU
  have hs : ψ.comp sU = s := by
    have h1 : spm (ψ.comp sU) = spm s := by
      rw [specMap_comp₁₃, ← he, ← S.pt_over s u, ← hx, hψ]; simp only [Sh.f, Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  subst hs
  have hc := (hOB k D T₀ T ψ).2.2 uU.X u''.X g'' uU.ι u''.ι hbc''.1 hbc''.2.1
  have hiso : u.Iso u'' := (S.pt_iff _ u u'').1 (by
    rw [S.pt_bc sU ψ uU u'' g'' hbc'', huU, ← Category.assoc, ← hψ, hx])
  exact kottwitz_and_kEq_of_iso hOB _ (level_ok_comp _ hok).2.2 u u'' hiso ⟨hc.1 _ (level_ok_comp sU hok).2.2 KU.1,
    hc.2 _ _ i.t uU.u.pol_isInvertible u''.u.pol_isInvertible (Cl.locIso_of_iso _ hbc''.2.2.1) KU.2⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem locallyOfFiniteType_of_qProj {R : Type} [CommRing R] {M : SmallScheme₄} (π : M ⟶ Sp R) (h : IsFiniteOverQuasiProjective π) :
    LocallyOfFiniteType π := by
  obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := h
  rw [← e]; infer_instance

theorem fromSpec_f {R : Type} [CommRing R] {X : SmallScheme₄} (f : X ⟶ Sp R) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = spm ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem affPts (hCl : FlatClosureGenericFibre) {i : Lev D} {R : Type} [CommRing R] [IsDedekindDomain R] {s₀ : 𝓞 k →+* R}
    (S : Sh i s₀) : AffPts S := by
  intro U hU
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have := S.cl
  have := S.red
  have : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  have : Flat S.f := S.flat
  have : IsNoetherianRing Γ(S.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set ρ := ((Scheme.ΓSpecIso (.of R)).inv ≫ S.f.appLE ⊤ U le_top).hom
  refine ⟨Γ(S.X, U), inferInstance, inferInstance, ρ, hU.fromSpec, fromSpec_f S.f hU, fun T _ x hx => ?_,
    fun f hf => ?_⟩
  · have H : Set.range x ⊆ Set.range hU.fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hx (show p ∈ (⊤ : (Sp T).Opens) from trivial)
    refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec x H)).hom,
      (IsOpenImmersion.lift_fac hU.fromSpec x H).symm.trans ?_⟩
    congr 1
    exact (Spec.map_preimage _).symm
  · have hinj := ((hCl R (FractionRing R)).2 S.X _ S.f (pullback.snd S.f (spm (algebraMap R (FractionRing R))))
      (pullback.fst S.f (spm (algebraMap R (FractionRing R))))
      (IsPullback.of_hasPullback S.f (spm (algebraMap R (FractionRing R))))).2.2.2 U hU
    set M := Submonoid.map ρ (nonZeroDivisors R)
    set L := Localization M
    have hf' : algebraMap Γ(S.X, U) L f ≠ 0 := fun h => hf (hinj (by rw [h, map_zero]))
    have hred : _root_.IsReduced L := isReduced_localizationPreserves M L inferInstance
    obtain ⟨J, hJ, hfJ⟩ : ∃ J : Ideal L, J.IsPrime ∧ algebraMap Γ(S.X, U) L f ∉ J := by
      by_contra hne
      push Not at hne
      exact hf' (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 hne))
    refine ⟨FractionRing (L ⧸ J), inferInstance,
      (algebraMap (L ⧸ J) _).comp ((Ideal.Quotient.mk J).comp (algebraMap Γ(S.X, U) L)), ?_, ?_⟩
    · intro h
      apply hfJ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact IsFractionRing.injective (L ⧸ J) (FractionRing (L ⧸ J)) (by rw [map_zero]; exact h)
    · rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      have hu : IsUnit (algebraMap Γ(S.X, U) L (ρ r)) :=
        IsLocalization.map_units L ⟨ρ r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr0)⟩
      exact ((hu.map (Ideal.Quotient.mk J)).map (algebraMap (L ⧸ J) (FractionRing (L ⧸ J)))).ne_zero hr

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def QProjBC : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (M : SmallScheme₄) (π : M ⟶ Sp R),
  IsFiniteOverQuasiProjective π → IsFiniteOverQuasiProjective (pullback.snd π (spm (algebraMap R R')))
def RedLoc : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (M₀ : Submonoid R)
  [IsLocalization M₀ R'] (X Y : SmallScheme₄) (f : X ⟶ Sp R) (j : Y ⟶ X) (f' : Y ⟶ Sp R'),
  IsPullback j f' f (spm (algebraMap R R')) → IsReduced X → IsReduced Y

section
variable {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (R' : Type) [CommRing R']
  [Algebra R R']

def locMod (hQ : QProjBC) : Mod i R' where
  M := pullback S.π (spm (algebraMap R R'))
  π := pullback.snd _ _
  qp := hQ R R' S.M S.π S.qp
  pt s u := pullback.lift (S.pt (s.comp (algebraMap R R')) u) (spm s) (by rw [S.pt_over, specMap_comp₁₃])
  pt_over s u := pullback.lift_snd _ _ _
  pt_surj s x hx := by
    obtain ⟨u, hu⟩ := S.pt_surj (s.comp (algebraMap R R')) (x ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hx, specMap_comp₁₃])
    exact ⟨u, pullback.hom_ext (by rw [pullback.lift_fst, hu]) (by rw [pullback.lift_snd, hx])⟩
  pt_iff s u u' := by
    rw [← S.pt_iff (s.comp (algebraMap R R'))]
    constructor
    · intro h
      have := congrArg (· ≫ pullback.fst S.π (spm (algebraMap R R'))) h
      rwa [pullback.lift_fst, pullback.lift_fst] at this
    · intro h
      exact pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, h])
        (by rw [pullback.lift_snd, pullback.lift_snd])
  pt_bc s φ u u' gA h := pullback.hom_ext
    (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← S.pt_bc (s.comp (algebraMap R R')) φ u u' gA h]; rfl)
    (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, specMap_comp₁₃])

theorem locMod_pt_fst (hQ : QProjBC) {T : Type} [CommRing T] (s : R' →+* T) (u : NaiveModuliObject₂ i T) :
    (locMod S R' hQ).pt s u ≫ pullback.fst _ _ = S.pt (s.comp (algebraMap R R')) u := pullback.lift_fst _ _ _

theorem isPullback_localization :
    IsPullback (pullback.fst S.c (pullback.fst S.π (spm (algebraMap R R'))))
      (pullback.snd S.c (pullback.fst S.π (spm (algebraMap R R'))) ≫ pullback.snd S.π (spm (algebraMap R R')))
      S.f (spm (algebraMap R R')) :=
  (IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback _ _)
end

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {i : Lev D} {R : Type} [CommRing R] [IsDomain R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (R' : Type)
  [CommRing R'] [IsDomain R'] [Algebra R R']

theorem loc_inj (M₀ : Submonoid R) [IsLocalization M₀ R'] : Function.Injective (algebraMap R R') := by
  have h0 : (0 : R) ∉ M₀ := fun h0 => by
    have := IsLocalization.map_units R' (⟨0, h0⟩ : M₀)
    exact (not_isUnit_zero : ¬ IsUnit (0 : R')) (by simpa using this)
  exact IsLocalization.injective R' (le_nonZeroDivisors_of_noZeroDivisors h0)

theorem pt_cond {A B Z : SmallScheme₄} (f : A ⟶ Z) (g : B ⟶ Z) (y : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base y) = g.base ((pullback.snd f g).base y) :=
  congrArg (fun h : pullback f g ⟶ Z => h.base y) pullback.condition

def locSh (M₀ : Submonoid R) [IsLocalization M₀ R'] (hQ : QProjBC) (hR : RedLoc) : Sh i ((algebraMap R R').comp s₀) where
  toMod := locMod S R' hQ
  X := pullback S.c (pullback.fst S.π (spm (algebraMap R R')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_localization S R') S.flat
  red := hR R R' M₀ S.X _ S.f _ _ (isPullback_localization S R') S.red
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap R R')) u (hs.comp (loc_inj R' M₀)))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap R R'))) hx).trans (locMod_pt_fst S R' hQ s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S R' hQ).pt s u) (by rw [hx]; exact (locMod_pt_fst S R' hQ s u).symm), pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap R R'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap R R'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap R R'))).base x) =
          (spm (algebraMap R R')).base ((pullback.snd S.π (spm (algebraMap R R'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap R R') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap R R'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (loc_inj R' M₀)
    change (pullback.fst S.π (spm (algebraMap R R'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap R R')))).base z, pt_cond _ _ z⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
def ShNonempty : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R), Function.Injective s₀ → i.Ok s₀ → Nonempty (Sh i s₀)
end ShimuraModelExistence

theorem shimuraModel_exists_of_nonempty (hOB : ModuliObjectBaseChange) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre) (hQ : ShimuraModelExistence.QProjBC)
    (hR : ShimuraModelExistence.RedLoc) (hE : ShimuraModelExistence.ShNonempty) : ShEx := by
  intro k _ _ D i R _ _ s₀ hs₀ hok
  have : CharZero R := ShimuraModelExistence.charZero_of_inj s₀ hs₀
  refine ⟨hE k D i R s₀ hs₀ hok, fun S => ⟨fun R' _ _ _ M₀ _ => ⟨ShimuraModelExistence.locSh S R' M₀ hQ hR, _, _,
    ShimuraModelExistence.isPullback_localization S R', pullback.condition, fun T _ s u => ShimuraModelExistence.locMod_pt_fst S R' hQ s u⟩,
    ShimuraModelExistence.lastClause hDI hOB hLv hok S (ShimuraModelExistence.affPts hCl S)⟩⟩

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem redLoc_piece {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (M₀ : Submonoid R)
    [IsLocalization M₀ R'] {X Y V : SmallScheme₄} (f : X ⟶ Sp R) (j : Y ⟶ X) (f' : Y ⟶ Sp R')
    (hpb : IsPullback j f' f (spm (algebraMap R R'))) [IsAffine V] [IsReduced V] (g : V ⟶ X) :
    IsReduced (pullback j g) := by
  have sq1 := (IsPullback.of_hasPullback j g).flip.paste_vert hpb
  let e : V ≅ Spec Γ(V, ⊤) := V.isoSpec
  let ψ := Spec.preimage (e.inv ≫ g ≫ f)
  let _ : Algebra R Γ(V, ⊤) := ψ.hom.toAlgebra
  have hψ : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(V, ⊤))) = g ≫ f := by
    rw [← Iso.eq_inv_comp]
    exact Spec.map_preimage _
  have sq2 : IsPullback e.hom (g ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R Γ(V, ⊤)))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hψ, Category.comp_id]⟩
  have sq := sq1.paste_horiz sq2
  rw [Category.comp_id] at sq
  let iso := sq.isoPullback ≪≫ pullbackSpecIso R Γ(V, ⊤) R'
  have : _root_.IsReduced (Γ(V, ⊤) ⊗[R] R') := isReduced_localizationPreserves
    (Algebra.algebraMapSubmonoid Γ(V, ⊤) M₀) (Γ(V, ⊤) ⊗[R] R') inferInstance
  exact isReduced_of_isOpenImmersion iso.hom

theorem redLoc : RedLoc := by
  intro R R' _ _ _ M₀ _ X Y f j f' hpb hX
  have hi0 : ∀ i : X.affineCover.I₀, IsReduced (pullback j (X.affineCover.f i)) := fun i => by
    have : IsAffine (X.affineCover.X i) := inferInstanceAs (IsAffine (Spec _))
    have : IsReduced (X.affineCover.X i) := isReduced_of_isOpenImmersion (X.affineCover.f i)
    exact redLoc_piece M₀ f j f' hpb (X.affineCover.f i)
  have hi : ∀ i, IsReduced ((X.affineCover.pullback₁ j).X i) := hi0
  exact IsReduced.of_openCover Y (X.affineCover.pullback₁ j)

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem qProjBC : QProjBC := by
  intro R R' _ _ _ M π hq
  obtain ⟨m, N, h, j, hf, hj, hqc, e⟩ := hq
  subst e
  set A := spm (algebraMap R R')
  have hP := ProjSpace.isPullback_map R R' m
  let h'' := hP.lift (pullback.fst (h ≫ j ≫ ProjSpace.π R m) A ≫ h ≫ j) (pullback.snd _ A)
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  let h' := pullback.lift (pullback.fst (h ≫ j ≫ ProjSpace.π R m) A ≫ h) h''
    (by rw [Category.assoc, IsPullback.lift_fst])
  have hs : h' ≫ pullback.snd j (ProjSpace.map R R' m) ≫ ProjSpace.π R' m = pullback.snd _ A := by
    simp only [h', h'', pullback.lift_snd_assoc, IsPullback.lift_snd]
  have bot : IsPullback (pullback.fst j (ProjSpace.map R R' m))
      (pullback.snd j (ProjSpace.map R R' m) ≫ ProjSpace.π R' m) (j ≫ ProjSpace.π R m) A :=
    (IsPullback.of_hasPullback _ _).paste_vert hP
  have big := IsPullback.of_hasPullback (h ≫ j ≫ ProjSpace.π R m) A
  rw [← hs] at big
  have sq : IsPullback (pullback.fst (h ≫ j ≫ ProjSpace.π R m) A) h' h (pullback.fst j (ProjSpace.map R R' m)) :=
    IsPullback.of_bot big (pullback.lift_fst _ _ _).symm bot
  exact ⟨m, _, h', pullback.snd j (ProjSpace.map R R' m), MorphismProperty.of_isPullback (P := @IsFinite) sq hf,
    inferInstance, inferInstance, hs⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

def RedSub : Prop := ∀ (Y : SmallScheme₄) (C : Set Y), IsClopen C → ∃ (Z : SmallScheme₄) (ι : Z ⟶ Y), IsClosedImmersion ι ∧
  IsReduced Z ∧ Set.range ι.base = C ∧ ∀ (Ω : Type) [Field Ω] (p : Sp Ω ⟶ Y),
    p.base (IsLocalRing.closedPoint Ω) ∈ C → ∃ z : Sp Ω ⟶ Z, z ≫ ι = p
def AdmLocus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (M : Mod i R), Function.Injective s₀ → i.Ok s₀ →
  ∃ C : Set ↥(pullback M.π (spm (algebraMap R (FractionRing R)))), IsClopen C ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : FractionRing R →+* Ω)
      (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R)))) (u : NaiveModuliObject₂ i Ω),
      p ≫ pullback.snd _ _ = spm σ → p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u →
      (p.base (IsLocalRing.closedPoint Ω) ∈ C ↔ u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀))
def GenOpen : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (M : SmallScheme₄) (π : M ⟶ Sp R)
  (C : Set ↥(pullback π (spm (algebraMap R (FractionRing R))))), IsOpen C →
  ∃ U : M.Opens, ∀ y, (pullback.fst π (spm (algebraMap R (FractionRing R)))).base y ∈ U ↔ y ∈ C

theorem of_qproj {R : Type} [CommRing R] {M : SmallScheme₄} (π : M ⟶ Sp R) (h : IsFiniteOverQuasiProjective π) : QuasiCompact π := by
  obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := h
  rw [← e]; infer_instance

theorem exists_preimage_of_genericFibre {R : Type} [CommRing R] [IsDomain R] {P X' : SmallScheme₄} {j : P ⟶ X'}
    {fS : P ⟶ Sp (FractionRing R)} {F : X' ⟶ Sp R} (hpb : IsPullback j fS F (spm (algebraMap R (FractionRing R))))
    (w : X') (hw : (F.base w).asIdeal = ⊥) : ∃ z, j.base z = w := by
  have h1 : ((spm (algebraMap R (FractionRing R))).base (IsLocalRing.closedPoint (FractionRing R))).asIdeal = ⊥ := by
    change Ideal.comap (algebraMap R (FractionRing R)) (IsLocalRing.maximalIdeal (FractionRing R)) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R _)]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := F)
    (g := spm (algebraMap R (FractionRing R))) w (IsLocalRing.closedPoint (FractionRing R))
    (PrimeSpectrum.ext (hw.trans h1.symm))
  refine ⟨hpb.isoPullback.inv.base z, ?_⟩
  rw [← hz]
  exact congrArg (fun h : pullback F (spm (algebraMap R (FractionRing R))) ⟶ X' => h.base z) hpb.isoPullback_inv_fst

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem shNonempty (hME : ModEx) (hCl : FlatClosureGenericFibre) (hN1 : RedSub) (hN2 : AdmLocus) (hN3 : GenOpen) :
    ShNonempty := by
  intro k _ _ D i R _ _ s₀ hs₀ hok
  obtain ⟨M⟩ := hME k D i R hok.1 hok.2.1
  obtain ⟨C, hC, hCadm⟩ := hN2 k D i R s₀ M hs₀ hok
  obtain ⟨Z, ι, hι, hZ, hιC, hlift⟩ := hN1 _ C hC
  have := of_qproj M.π M.qp
  have := locallyOfFiniteType_of_qProj M.π M.qp
  have hcond : (ι ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π =
      (ι ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R)))) ≫ spm (algebraMap R (FractionRing R)) := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hlift_eq : pullback.lift _ _ hcond = ι := pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨X, c, j, hc, hjc, hpb, hflat⟩ := (hCl R (FractionRing R)).1 M.M Z M.π
    (ι ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))))
    (ι ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R)))) hcond (by rw [hlift_eq]; exact hι)
  have : Flat (c ≫ M.π) := hflat
  have hred := ((hCl R (FractionRing R)).2 X Z (c ≫ M.π) _ j hpb).2.2.1 hZ
  obtain ⟨U, hU⟩ := hN3 R M.M M.π C hC.isOpen
  refine ⟨{ toMod := M, X := X, c := c, cl := hc, flat := hflat, red := hred, adm := ?_, opn := ?_ }⟩
  · intro Ω _ _ _ s u hs
    let σ : FractionRing R →+* Ω := IsFractionRing.lift hs
    have hσ : σ.comp (algebraMap R (FractionRing R)) = s := RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r
    have hsA : spm s = spm σ ≫ spm (algebraMap R (FractionRing R)) := by rw [← hσ, specMap_comp₁₃]
    constructor
    · rintro ⟨x, hx⟩
      have hw : x ≫ c ≫ M.π = spm σ ≫ spm (algebraMap R (FractionRing R)) := by
        rw [← Category.assoc, hx, M.pt_over, hsA]
      let z := hpb.lift x (spm σ) hw
      have hz1 : z ≫ j = x := hpb.lift_fst _ _ _
      have hp1 : (z ≫ ι) ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) = spm σ := by
        rw [Category.assoc]; exact hpb.lift_snd _ _ _
      have hp2 : (z ≫ ι) ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) =
          M.pt (σ.comp (algebraMap R (FractionRing R))) u := by
        rw [Category.assoc, ← hjc, ← Category.assoc, hz1, hx, hσ]
      have := (hCadm Ω σ (z ≫ ι) u hp1 hp2).1 (by rw [← hιC]; exact ⟨z.base _, rfl⟩)
      rwa [hσ] at this
    · intro hadm
      let p := pullback.lift (f := M.π) (g := spm (algebraMap R (FractionRing R))) (M.pt s u) (spm σ)
        (by rw [M.pt_over, hsA])
      have hp1 : p ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) = spm σ := pullback.lift_snd _ _ _
      have hp2 : p ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) =
          M.pt (σ.comp (algebraMap R (FractionRing R))) u := by rw [pullback.lift_fst, hσ]
      have hin := (hCadm Ω σ p u hp1 hp2).2 (by rw [hσ]; exact hadm)
      obtain ⟨z, hz⟩ := hlift Ω p hin
      exact ⟨z ≫ j, by rw [Category.assoc, hjc, ← Category.assoc, hz, pullback.lift_fst]⟩
  · refine ⟨U, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := exists_preimage_of_genericFibre (IsPullback.of_hasPullback M.π (spm (algebraMap R (FractionRing R)))) x hx
    rw [hU]
    constructor
    · intro hy
      rw [← hιC] at hy
      obtain ⟨z, rfl⟩ := hy
      exact ⟨j.base z, congrArg (fun h : Z ⟶ M.M => h.base z) hjc⟩
    · rintro ⟨w, hw⟩
      have hgen : ((c ≫ M.π).base w).asIdeal = ⊥ := by
        change (M.π.base (c.base w)).asIdeal = ⊥
        rw [hw]; exact hx
      obtain ⟨z, hz⟩ := exists_preimage_of_genericFibre hpb w hgen
      have h1 : (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base (ι.base z) ∈ U :=
        (hU _).2 (by rw [← hιC]; exact ⟨z, rfl⟩)
      have h2 : (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base (ι.base z) =
          (pullback.fst M.π (spm (algebraMap R (FractionRing R)))).base y := by
        rw [← hw, ← hz]
        exact (congrArg (fun h : Z ⟶ M.M => h.base z) hjc).symm
      rw [h2] at h1
      exact (hU y).1 h1

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem genOpen : GenOpen := by
  intro R _ _ M π C hC
  have : IsPreimmersion (spm (algebraMap R (FractionRing R))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have he := IsPreimmersion.isEmbedding (pullback.fst π (spm (algebraMap R (FractionRing R))))
  obtain ⟨t, ht, hte⟩ := he.isInducing.isOpen_iff.1 hC
  exact ⟨⟨t, ht⟩, fun y => by rw [← hte]; rfl⟩

end ShimuraModelExistence

theorem ShEx_pf2 (hME : ModEx) (hOB : ModuliObjectBaseChange) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre)
    (hN1 : ShimuraModelExistence.RedSub) (hN2 : ShimuraModelExistence.AdmLocus) : ShEx :=
  shimuraModel_exists_of_nonempty hOB hDI hLv hCl ShimuraModelExistence.qProjBC ShimuraModelExistence.redLoc
    (ShimuraModelExistence.shNonempty hME hCl hN1 hN2 ShimuraModelExistence.genOpen)

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem quot_reduced {A : Type} [CommRing A] (J : Ideal A) (h : J.IsRadical) : _root_.IsReduced (A ⧸ J) :=
  ⟨fun x ⟨n, hn⟩ => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h ⟨n, hn⟩)⟩

theorem redSub : RedSub := by
  intro Y C hC
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds Y)
  have hrange : Set.range I.subschemeι.base = C := by
    have := I.range_subschemeι
    exact this.trans (by simp [I])
  have hred : IsReduced I.subscheme := by
    have h0 : ∀ U : Y.affineOpens, IsReduced (I.subschemeCover.openCover.X U) := fun U => by
      show IsReduced (Spec (.of (Γ(Y, (U : Y.Opens)) ⧸ I.ideal U)))
      have hr : (I.ideal U).IsRadical := by
        simp only [I, Scheme.IdealSheafData.vanishingIdeal_ideal]; exact PrimeSpectrum.isRadical_vanishingIdeal _
      have : _root_.IsReduced (Γ(Y, (U : Y.Opens)) ⧸ I.ideal U) := quot_reduced _ hr
      infer_instance
    have : ∀ i : I.subschemeCover.openCover.I₀, IsReduced (I.subschemeCover.openCover.X i) := h0
    exact IsReduced.of_openCover _ I.subschemeCover.openCover
  refine ⟨I.subscheme, I.subschemeι, inferInstance, hred, hrange, fun Ω _ p hp => ?_⟩
  rw [← hrange] at hp
  obtain ⟨z0, hz0⟩ := hp
  have hsurj : Surjective (pullback.snd I.subschemeι p) := ⟨fun q => by
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := I.subschemeι) (g := p) z0
      (IsLocalRing.closedPoint Ω) hz0
    have hq : q = IsLocalRing.closedPoint Ω := PrimeSpectrum.ext (by
      have := q.isPrime
      rw [Ideal.eq_bot_of_prime q.asIdeal]
      exact (IsLocalRing.maximalIdeal_eq_bot (R := Ω)).symm)
    exact ⟨w, hw.trans hq.symm⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd I.subschemeι p)
  exact ⟨inv (pullback.snd I.subschemeι p) ≫ pullback.fst I.subschemeι p, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Polarisation
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem adm_iso (hLv : LevelStructureCalculus) {i : Lev D} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : 𝓞 k →+* Ω) (hs : IsUnit (s D.dis)) (u u' : NaiveModuliObject₂ i Ω) (h : u.Iso u') (ha : u.Adm s) : u'.Adm s := by
  obtain ⟨p, θ₁, hi₁, hl₁, hL₁, hP₁, hQ₁⟩ := ((hLv k D Ω s i hs).1 u).1 ha
  obtain ⟨θ, hi, hl, hL, hP, hQ⟩ := h
  refine ((hLv k D Ω s i hs).1 u').2 ⟨p, Hom.comp θ θ₁, ?_, fun b => ?_, ?_, fun j => ?_, fun r => ?_⟩
  · show IsIso (Hom.m θ₁ ≫ Hom.m θ); infer_instance
  · apply Hom.ext'
    have e1 := congrArg Hom.m (hl₁ b)
    have e2 := congrArg Hom.m (hl b)
    simp only [Hom.comp_m] at e1 e2 ⊢
    rw [← Category.assoc, e1, Category.assoc, e2, Category.assoc]
  · have E := LocIsoOnBase.equivalence p.X.f
    have h1 : LocIsoOnBase p.X.f (pb (Hom.m θ₁) (pb (Hom.m θ) u'.u.pol)) (pb (Hom.m θ₁) u.u.pol) :=
      LocIsoOnBase.pullback_of_comp_eq p.X.f (Hom.m θ₁) (𝟙 _) (by rw [Hom.over, Category.comp_id]) hL
    exact E.trans (Cl.locIso_of_iso _ ⟨((Scheme.Modules.pullbackComp (Hom.m θ₁) (Hom.m θ)).app _).symm⟩)
      (E.trans h1 hL₁)
  · show _ ≫ Hom.m θ₁ ≫ Hom.m θ = _
    rw [← Category.assoc, hP₁ j]
    exact (Category.assoc _ _ _).trans (congrArg _ (hP j))
  · show _ ≫ Hom.m θ₁ ≫ Hom.m θ = _
    rw [← Category.assoc, hQ₁ r]
    exact (Category.assoc _ _ _).trans (congrArg _ (hQ r))

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem ShEx_pf3 (hME : ModEx) (hOB : ModuliObjectBaseChange) (hDI : DescInj) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre)
    (hN2 : ShimuraModelExistence.AdmLocus) : ShEx :=
  ShEx_pf2 hME hOB hDI hLv hCl ShimuraModelExistence.redSub hN2

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem pt_eq {Ω : Type} [Field Ω] (q : ↥(Sp Ω)) : q = IsLocalRing.closedPoint Ω :=
  PrimeSpectrum.ext (by
    have := q.isPrime
    rw [Ideal.eq_bot_of_prime q.asIdeal]
    exact (IsLocalRing.maximalIdeal_eq_bot (R := Ω)).symm)

theorem geomPt {T : Type} [CommRing T] (q : PrimeSpectrum T) :
    ∃ (φ : T →+* AlgebraicClosure (FractionRing (T ⧸ q.asIdeal))),
      PrimeSpectrum.comap φ (IsLocalRing.closedPoint _) = q := by
  refine ⟨(algebraMap _ _).comp ((algebraMap (T ⧸ q.asIdeal) (FractionRing (T ⧸ q.asIdeal))).comp
    (Ideal.Quotient.mk _)), PrimeSpectrum.ext ?_⟩
  ext x
  change _ ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ q.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.comp_apply, RingHom.comp_apply,
    map_eq_zero, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem ptFactor {Y : SmallScheme₄} {V : Y.Opens} (hV : IsAffineOpen V) {Ω : Type} [Field Ω] (p : Sp Ω ⟶ Y)
    (hp : p.base (IsLocalRing.closedPoint Ω) ∈ V) : ∃ ψ : Γ(Y, V) →+* Ω, p = spm ψ ≫ hV.fromSpec := by
  have H : Set.range p ⊆ Set.range hV.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨q, rfl⟩; rw [pt_eq q]; exact hp
  exact ⟨(Spec.preimage (IsOpenImmersion.lift hV.fromSpec p H)).hom,
    (IsOpenImmersion.lift_fac hV.fromSpec p H).symm.trans (by congr 1; exact (Spec.map_preimage _).symm)⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

set_option maxHeartbeats 1000000 in
theorem locV (hOB : ModuliObjectBaseChange) (hAC : AdmClopen) (hLv : LevelStructureCalculus) {i : Lev D} {R : Type} [CommRing R]
    [IsDomain R] [CharZero R] {s₀ : 𝓞 k →+* R} (hok : i.Ok s₀) (M : Mod i R)
    {V : (pullback M.π (spm (algebraMap R (FractionRing R)))).Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V)] :
    ∃ CV : Set (PrimeSpectrum Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V)), IsClopen CV ∧
      (∀ q ∈ CV, ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
        (σ : FractionRing R →+* Ω) (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R))))
        (u : NaiveModuliObject₂ i Ω), p ≫ pullback.snd _ _ = spm σ ∧
        p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u ∧
        p.base (IsLocalRing.closedPoint Ω) = hV.fromSpec.base q ∧
        u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀)) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : FractionRing R →+* Ω)
        (p : Sp Ω ⟶ pullback M.π (spm (algebraMap R (FractionRing R)))) (u : NaiveModuliObject₂ i Ω),
        p ≫ pullback.snd _ _ = spm σ → p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u →
        p.base (IsLocalRing.closedPoint Ω) ∈ V →
        (u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀) ↔
          ∃ q ∈ CV, hV.fromSpec.base q = p.base (IsLocalRing.closedPoint Ω)) := by
  have hK : CharZero (FractionRing R) := charZero_of_inj _ (IsFractionRing.injective R (FractionRing R))
  set sV := ((Scheme.ΓSpecIso (.of R)).inv ≫ ((pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π).appLE ⊤ V le_top).hom
  set κ := ((Scheme.ΓSpecIso (.of (FractionRing R))).inv ≫ (pullback.snd M.π (spm (algebraMap R (FractionRing R)))).appLE ⊤ V le_top).hom
  have heV : hV.fromSpec ≫ (pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π = spm sV := fromSpec_f ((pullback.fst M.π (spm (algebraMap R (FractionRing R)))) ≫ M.π) hV
  have heK : hV.fromSpec ≫ (pullback.snd M.π (spm (algebraMap R (FractionRing R)))) = spm κ := fromSpec_f (pullback.snd M.π (spm (algebraMap R (FractionRing R)))) hV
  have hsκ : κ.comp (algebraMap R (FractionRing R)) = sV := by
    have h1 : spm (κ.comp (algebraMap R (FractionRing R))) = spm sV := by
      refine (specMap_comp₁₃ _ _).trans ?_
      rw [← heV, ← heK]
      exact (Category.assoc _ _ _).trans (congrArg _ pullback.condition.symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  obtain ⟨uV, huV⟩ := M.pt_surj sV (hV.fromSpec ≫ (pullback.fst M.π (spm (algebraMap R (FractionRing R))))) (by rw [Category.assoc]; exact heV)
  let _ : Algebra ℚ Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) := (κ.comp (algebraMap ℚ (FractionRing R))).toAlgebra
  obtain ⟨CV, hCV, hchar⟩ := hAC k D i Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) (sV.comp s₀) uV (level_ok_comp sV hok).2.2
  refine ⟨CV, hCV, fun q hq => ?_, fun Ω _ _ _ σ p u h1 h2 hp => ?_⟩
  · obtain ⟨φ, hφ⟩ := geomPt q
    have : CharZero (AlgebraicClosure (FractionRing (Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) ⧸ q.asIdeal))) :=
      charZero_of_inj (φ.comp κ) (RingHom.injective _)
    obtain ⟨u', gA, hbc⟩ := (hOB k D Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) (AlgebraicClosure (FractionRing (Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) ⧸ q.asIdeal))) φ).1 i uV
    have hring : (φ.comp κ).comp (algebraMap R (FractionRing R)) = φ.comp sV := by rw [RingHom.comp_assoc, hsκ]
    refine ⟨_, inferInstance, inferInstance, this, φ.comp κ, spm φ ≫ hV.fromSpec, u', ?_, ?_, ?_, ?_⟩
    · rw [specMap_comp₁₃ κ φ, Category.assoc, heK]
    · rw [hring, M.pt_bc sV φ uV u' gA hbc, huV, Category.assoc]
    · show hV.fromSpec.base ((spm φ).base _) = _
      exact congrArg _ hφ
    · have := (hchar _ φ u' gA hbc).2 (by rw [hφ]; exact hq)
      rw [hring]; exact this
  · obtain ⟨ψ, hψ⟩ := ptFactor hV p hp
    obtain ⟨u'', g'', hbc''⟩ := (hOB k D Γ(pullback M.π (spm (algebraMap R (FractionRing R))), V) Ω ψ).1 i uV
    have hring : ψ.comp sV = σ.comp (algebraMap R (FractionRing R)) := by
      have e1 : spm (ψ.comp sV) = spm (σ.comp (algebraMap R (FractionRing R))) := by
        calc spm (ψ.comp sV) = spm ψ ≫ spm sV := specMap_comp₁₃ _ _
          _ = spm ψ ≫ hV.fromSpec ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) ≫ M.π := by rw [heV]
          _ = p ≫ pullback.fst M.π (spm (algebraMap R (FractionRing R))) ≫ M.π := by rw [hψ, Category.assoc]
          _ = p ≫ pullback.snd M.π (spm (algebraMap R (FractionRing R))) ≫ spm (algebraMap R (FractionRing R)) := congrArg _ pullback.condition
          _ = spm σ ≫ spm (algebraMap R (FractionRing R)) := by rw [← Category.assoc, h1]
          _ = spm (σ.comp (algebraMap R (FractionRing R))) := (specMap_comp₁₃ _ _).symm
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    have hpt : M.pt (σ.comp (algebraMap R (FractionRing R))) u'' = M.pt (σ.comp (algebraMap R (FractionRing R))) u := by
      rw [← hring, M.pt_bc sV ψ uV u'' g'' hbc'', huV, ← Category.assoc, ← hψ, h2, hring]
    have hunit := (level_ok_comp (σ.comp (algebraMap R (FractionRing R))) hok).2.2
    have hiso1 : u.Iso u'' := (M.pt_iff _ u u'').1 hpt.symm
    have hiso2 : u''.Iso u := (M.pt_iff _ u'' u).1 hpt
    have hc := hchar Ω ψ u'' g'' hbc''
    have hq : hV.fromSpec.base (PrimeSpectrum.comap ψ (IsLocalRing.closedPoint Ω)) =
        p.base (IsLocalRing.closedPoint Ω) := by rw [hψ]; rfl
    constructor
    · intro ha
      have ha'' := adm_iso hLv _ hunit u u'' hiso1 ha
      rw [← hring] at ha''
      exact ⟨_, hc.1 ha'', hq⟩
    · rintro ⟨q, hqC, hqe⟩
      have hqq : q = PrimeSpectrum.comap ψ (IsLocalRing.closedPoint Ω) :=
        hV.fromSpec.isOpenEmbedding.injective (hqe.trans hq.symm)
      have ha'' := hc.2 (hqq ▸ hqC)
      have : u''.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀) := by rw [← hring]; exact ha''
      exact adm_iso hLv _ hunit u'' u hiso2 this

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem aff {X : SmallScheme₄} (V : X.affineOpens) : IsAffineOpen (V : X.Opens) := V.2

theorem admLocus (hOB : ModuliObjectBaseChange) (hAC : AdmClopen) (hLv : LevelStructureCalculus) : AdmLocus := by
  intro k _ _ D i R _ _ s₀ M hs₀ hok
  have : CharZero R := charZero_of_inj s₀ hs₀
  have := locallyOfFiniteType_of_qProj M.π M.qp
  have : IsLocallyNoetherian (pullback M.π (spm (algebraMap R (FractionRing R)))) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd M.π (spm (algebraMap R (FractionRing R))))
  let C : Set ↥(pullback M.π (spm (algebraMap R (FractionRing R)))) := {y | ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
    (σ : FractionRing R →+* Ω) (p : Sp Ω ⟶ (pullback M.π (spm (algebraMap R (FractionRing R))))) (u : NaiveModuliObject₂ i Ω),
    p ≫ pullback.snd _ _ = spm σ ∧ p ≫ pullback.fst _ _ = M.pt (σ.comp (algebraMap R (FractionRing R))) u ∧
    p.base (IsLocalRing.closedPoint Ω) = y ∧ u.Adm ((σ.comp (algebraMap R (FractionRing R))).comp s₀)}
  have hcov : ∀ y : ↥(pullback M.π (spm (algebraMap R (FractionRing R)))), ∃ V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).affineOpens, y ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := fun y => by
    have : y ∈ (⊤ : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := trivial
    rw [← iSup_affineOpens_eq_top, TopologicalSpace.Opens.mem_iSup] at this
    exact this
  have K1 : ∀ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).affineOpens), ∃ CV : Set (PrimeSpectrum Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V)), IsClopen CV ∧
      ∀ y ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens), (y ∈ C ↔ ∃ q ∈ CV, (aff V).fromSpec.base q = y) := fun V => by
    have : IsNoetherianRing Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V) := IsLocallyNoetherian.component_noetherian V
    obtain ⟨CV, hCV, h1, h2⟩ := locV hOB hAC hLv hok M (aff V)
    refine ⟨CV, hCV, fun y hy => ⟨?_, ?_⟩⟩
    · rintro ⟨Ω, _, _, _, σ, p, u, hp1, hp2, hp3, hadm⟩
      obtain ⟨q, hq, hqe⟩ := (h2 Ω σ p u hp1 hp2 (hp3 ▸ hy)).1 hadm
      exact ⟨q, hq, hqe.trans hp3⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨Ω, i1, i2, i3, σ, p, u, hp1, hp2, hp3, hadm⟩ := h1 q hq
      exact ⟨Ω, i1, i2, i3, σ, p, u, hp1, hp2, hp3, hadm⟩
  refine ⟨C, ⟨?_, ?_⟩, fun Ω _ _ _ σ p u h1 h2 => ⟨fun hC => ?_, fun hadm => ⟨Ω, inferInstance,
    inferInstance, inferInstance, σ, p, u, h1, h2, rfl, hadm⟩⟩⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV⟩ := hcov y
    obtain ⟨CV, hCV, hK⟩ := K1 V
    have hr := (aff V).range_fromSpec
    obtain ⟨q, rfl⟩ : y ∈ Set.range (aff V).fromSpec.base := by rw [hr]; exact hyV
    refine ⟨(aff V).fromSpec.base '' CVᶜ, ?_, (aff V).fromSpec.isOpenEmbedding.isOpenMap _ hCV.isClosed.isOpen_compl,
      ⟨q, fun hq => hy ((hK _ hyV).2 ⟨q, hq, rfl⟩), rfl⟩⟩
    rintro _ ⟨q', hq', rfl⟩ hC'
    have hmem : (aff V).fromSpec.base q' ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := by
      rw [← SetLike.mem_coe, ← hr]; exact ⟨q', rfl⟩
    obtain ⟨q'', hq'', he⟩ := (hK _ hmem).1 hC'
    exact hq' ((aff V).fromSpec.isOpenEmbedding.injective he ▸ hq'')
  · rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hyV⟩ := hcov y
    obtain ⟨CV, hCV, hK⟩ := K1 V
    have hr := (aff V).range_fromSpec
    obtain ⟨q, hq, hqe⟩ := (hK _ hyV).1 hy
    refine ⟨(aff V).fromSpec.base '' CV, ?_, (aff V).fromSpec.isOpenEmbedding.isOpenMap _ hCV.isOpen, ⟨q, hq, hqe⟩⟩
    rintro _ ⟨q', hq', rfl⟩
    have hmem : (aff V).fromSpec.base q' ∈ (V : ((pullback M.π (spm (algebraMap R (FractionRing R))))).Opens) := by
      rw [← SetLike.mem_coe, ← hr]; exact ⟨q', rfl⟩
    exact (hK _ hmem).2 ⟨q', hq', rfl⟩
  · obtain ⟨V, hyV⟩ := hcov (p.base (IsLocalRing.closedPoint Ω))
    have : IsNoetherianRing Γ((pullback M.π (spm (algebraMap R (FractionRing R)))), V) := IsLocallyNoetherian.component_noetherian V
    obtain ⟨CV, hCV, -, h2'⟩ := locV hOB hAC hLv hok M (aff V)
    obtain ⟨Ω', _, _, _, σ', p', u', hp1, hp2, hp3, hadm⟩ := hC
    obtain ⟨q, hq, hqe⟩ := (h2' Ω' σ' p' u' hp1 hp2 (hp3 ▸ hyV)).1 hadm
    exact (h2' Ω σ p u h1 h2 hyV).2 ⟨q, hq, hqe.trans hp3⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem shimuraModel_exists (hME : ModEx) (hOB : ModuliObjectBaseChange) (hDI : DescInj) (hAC : AdmClopen) (hLv : LevelStructureCalculus) (hCl : FlatClosureGenericFibre) :
    ShEx :=
  ShEx_pf3 hME hOB hDI hLv hCl (ShimuraModelExistence.admLocus hOB hAC hLv)

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open NumberField
noncomputable section
namespace UnitaryShimuraModels

theorem shProj_of_goodRed_of_levelStructureCalculus (hVal : Val) (hGR : GoodRed) (hEO : ExtObj) (hOB : ModuliObjectBaseChange) (hLv : LevelStructureCalculus) (hDI : DescInj)
    (hBP : PointBaseChange) : ShProj := by
  intro k _ _ D dv i O _ _ _ _ _ s₀ S _ hok hl
  haveI := S.cl
  refine hVal O S.X S.f (ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp) S.flat fun O' _ _ _ _ _ _ φ _ x hx => ?_
  obtain ⟨O'', _, _, _, ψ, _, χ, y, h1, h2, h3⟩ := ShimuraModelExistence.keyM hGR hEO hOB hLv hDI hBP S hok hl O' φ x hx
  obtain ⟨y', hy'⟩ := ShimuraModelExistence.factor_closed S.c y (spm χ ≫ x) (by rw [Category.assoc, h3])
  refine ⟨O'', inferInstance, inferInstance, inferInstance, ψ, inferInstance, χ, y', h1, ?_, ?_⟩
  · show y' ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hy', h2]
  · rw [← cancel_mono S.c, Category.assoc, hy', h3, Category.assoc]

end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
variable {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] (σ : Ω →+* Ω')

theorem alg_fact {C : Type} [CommRing C] [Algebra Ω C] [Algebra.FiniteType Ω C] [Algebra.FormallyUnramified Ω C]
    (f : C →+* Ω') (hf : f.comp (algebraMap Ω C) = σ) :
    ∃ f₀ : C →+* Ω, f₀.comp (algebraMap Ω C) = RingHom.id Ω ∧ σ.comp f₀ = f := by
  have hP : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let P := RingHom.ker f
  let A := Localization.AtPrime P
  have u1 : Algebra.FormallyUnramified C A := Algebra.FormallyUnramified.of_isLocalization P.primeCompl
  have u2 : Algebra.FormallyUnramified Ω A := Algebra.FormallyUnramified.comp Ω C A
  have e1 : Algebra.EssFiniteType C A := Algebra.EssFiniteType.of_isLocalization A P.primeCompl
  have e2 : Algebra.EssFiniteType Ω A := Algebra.EssFiniteType.comp Ω C A
  have hb := Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing Ω A
  let e := RingEquiv.ofBijective (algebraMap Ω A) hb
  let f₀ : C →+* Ω := e.symm.toRingHom.comp (algebraMap C A)
  have he : ∀ c, algebraMap Ω A (f₀ c) = algebraMap C A c := fun c => e.apply_symm_apply _
  have hu : ∀ y : P.primeCompl, IsUnit (f y) := fun y => by
    have : f y ≠ 0 := y.2
    exact this.isUnit
  let l : A →+* Ω' := IsLocalization.lift hu
  have hl : ∀ c, l (algebraMap C A c) = f c := IsLocalization.lift_eq hu
  refine ⟨f₀, ?_, ?_⟩
  · ext x
    apply hb.1
    rw [RingHom.comp_apply, he, RingHom.id_apply, ← IsScalarTower.algebraMap_apply]
  · ext c
    have h1 := hl c
    rw [← he, IsScalarTower.algebraMap_apply Ω C A, hl] at h1
    rw [← h1]
    exact (RingHom.congr_fun hf _).symm

theorem pt_factor {H : SmallScheme₄} (π : H ⟶ Sp Ω) [LocallyOfFiniteType π] [FormallyUnramified π] (x : Sp Ω' ⟶ H)
    (hx : x ≫ π = spm σ) : ∃ z : Sp Ω ⟶ H, z ≫ π = 𝟙 _ ∧ spm σ ≫ z = x := by
  let c : Sp Ω' := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨W, hW, hc, -⟩ := exists_isAffineOpen_mem_and_subset (X := H) (x := x.base c) (U := ⊤) trivial
  have hsub : Subsingleton (Sp Ω') := inferInstanceAs (Subsingleton (PrimeSpectrum Ω'))
  have H1 : Set.range x ⊆ Set.range hW.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨q, rfl⟩; rw [Subsingleton.elim q c]; exact hc
  let ρ := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ π.appLE ⊤ W le_top).hom
  have hρ : hW.fromSpec ≫ π = spm ρ := ShimuraModelExistence.fromSpec_f π hW
  let ψ : Γ(H, W) →+* Ω' := (Spec.preimage (IsOpenImmersion.lift hW.fromSpec x H1)).hom
  have hψ : x = spm ψ ≫ hW.fromSpec := (IsOpenImmersion.lift_fac hW.fromSpec x H1).symm.trans (by
    congr 1
    exact (Spec.map_preimage _).symm)
  letI : Algebra Ω Γ(H, W) := ρ.toAlgebra
  have a1 : Algebra.FiniteType Ω Γ(H, W) := by
    have : LocallyOfFiniteType (spm ρ) := by rw [← hρ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have a2 : Algebra.FormallyUnramified Ω Γ(H, W) := by
    have : FormallyUnramified (spm ρ) := by
      rw [← hρ]
      have h1 : FormallyUnramified hW.fromSpec := inferInstance
      exact MorphismProperty.comp_mem @FormallyUnramified _ _ h1 inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).1 this
  have hf : ψ.comp (algebraMap Ω Γ(H, W)) = σ := by
    have : spm (ψ.comp ρ) = spm σ := by
      rw [ShimuraModelExistence.specMap_comp₁₃, ← hρ, ← Category.assoc, ← hψ, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  obtain ⟨f₀, h1, h2⟩ := alg_fact σ ψ hf
  refine ⟨spm f₀ ≫ hW.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, hρ, ← ShimuraModelExistence.specMap_comp₁₃]
    have : f₀.comp ρ = RingHom.id Ω := h1
    rw [this]; simp [spm]
  · rw [← Category.assoc, ← ShimuraModelExistence.specMap_comp₁₃, h2, ← hψ]
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open Cardinal

theorem trdeg_le_of_gen {K K' C D' : Type} [Field K] [Field K'] [CommRing C] [IsDomain C] [CommRing D'] [IsDomain D']
    [Algebra K C] [Algebra K' D'] (σ : K →+* K') (φ : C →+* D') (hφ : Function.Injective φ)
    (hc : φ.comp (algebraMap K C) = (algebraMap K' D').comp σ) (hg : Algebra.adjoin K' (Set.range φ) = ⊤) :
    Algebra.trdeg K' D' ≤ Algebra.trdeg K C := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K C
  let s' : Set D' := φ '' s
  let A₀ := Algebra.adjoin K s
  let A₁ := Algebra.adjoin K' s'
  have hmap : ∀ a ∈ A₀, φ a ∈ A₁ := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have := RingHom.congr_fun hc r
      rw [RingHom.comp_apply, RingHom.comp_apply] at this
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  let f : A₀ →+* A₁ := (φ.comp (algebraMap A₀ C)).codRestrict A₁ fun a => hmap a.1 a.2
  have hf : Function.Injective f := fun a b h => Subtype.ext (hφ (congrArg Subtype.val h))
  have hA : Algebra.IsAlgebraic A₀ C := by
    have := hs.isAlgebraic
    rwa [Subtype.range_coe] at this
  have hA1 : ∀ c, IsAlgebraic A₁ (φ c) := fun c =>
    (hA.isAlgebraic c).ringHom_of_comp_eq f φ hf (by ext a; rfl)
  have alg : Algebra.IsAlgebraic A₁ D' := by
    refine ⟨fun d => ?_⟩
    have h1 : Algebra.adjoin K' (Set.range φ) ≤ (Subalgebra.algebraicClosure A₁ D').restrictScalars K' :=
      Algebra.adjoin_le (by rintro _ ⟨c, rfl⟩; exact hA1 c)
    rw [hg] at h1
    exact h1 (show d ∈ (⊤ : Subalgebra K' D') from trivial)
  calc Algebra.trdeg K' D' ≤ #s' := Algebra.IsAlgebraic.trdeg_le_cardinalMk K' s'
    _ ≤ #s := mk_image_le
    _ = Algebra.trdeg K C := hs.cardinalMk_eq_trdeg

theorem dim_spec {B : Type} [CommRing B] (P : PrimeSpectrum B) :
    topologicalKrullDim ↥(closure ({P} : Set (PrimeSpectrum B))) = ringKrullDim (B ⧸ P.asIdeal) := by
  have hs : closure ({P} : Set (PrimeSpectrum B)) =
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal)) := by
    rw [PrimeSpectrum.closure_singleton, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
  rw [hs, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
    Ideal.Quotient.mk_surjective).isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq).symm

theorem dim_closure {K B : Type} [Field K] [CommRing B] [Algebra K B] {X : SmallScheme₄} (f : X ⟶ Sp K)
    [LocallyOfFiniteType f] (e : Sp B ⟶ X) [IsOpenImmersion e] (he : e ≫ f = spm (algebraMap K B)) (P : Sp B) :
    topologicalKrullDim ↥(closure ({e.base P} : Set X)) =
      (Cardinal.toENat (Algebra.trdeg K (B ⧸ P.asIdeal)) : WithBot ℕ∞) := by
  have i1 : LocallyOfFiniteType (spm (algebraMap K B)) := by rw [← he]; infer_instance
  have i2 : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 i1)
  have i3 : P.asIdeal.IsPrime := P.isPrime
  have i4 : IsDomain (B ⧸ P.asIdeal) := Ideal.Quotient.isDomain _
  have h1 := toENat_trdeg_residueField_eq_topologicalKrullDim_closure f (e.base P)
  have h2 := toENat_trdeg_residueField_eq_topologicalKrullDim_closure (spm (algebraMap K B)) P
  have h3 : topologicalKrullDim ↥(closure ({P} : Set (Sp B))) = _ := dim_spec P
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType K (B ⧸ P.asIdeal)] at h3
  rw [← h3, ← h1, ← h2]
  congr 2
  let r := e.residueFieldMap P
  let a1 : Algebra K (X.residueField (e.base P)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (e.base P) trivial ≫ X.residue (e.base P)).hom.toAlgebra
  let a2 : Algebra K ((Sp B).residueField P) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (spm (algebraMap K B)).appTop ≫ (Sp B).presheaf.germ ⊤ P trivial ≫
      (Sp B).residue P).hom.toAlgebra
  have hc : (X.presheaf.germ ⊤ (e.base P) trivial ≫ X.residue (e.base P)) ≫ r =
      e.appTop ≫ (Sp B).presheaf.germ ⊤ P trivial ≫ (Sp B).residue P :=
    Scheme.Γevaluation_naturality e P
  have h5 : (spm (algebraMap K B)).appTop = f.appTop ≫ e.appTop := by rw [← he, Scheme.Hom.comp_appTop]
  have key : ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (e.base P) trivial ≫
        X.residue (e.base P)) ≫ r = (Scheme.ΓSpecIso (.of K)).inv ≫ (spm (algebraMap K B)).appTop ≫
        (Sp B).presheaf.germ ⊤ P trivial ≫ (Sp B).residue P := by
    calc _ = (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ ((X.presheaf.germ ⊤ (e.base P) trivial ≫
          X.residue (e.base P)) ≫ r) := by simp only [Category.assoc]
      _ = _ := by rw [hc, h5]; simp only [Category.assoc]
  let E : X.residueField (e.base P) ≃ₐ[K] (Sp B).residueField P :=
    AlgEquiv.ofRingEquiv (f := (asIso r).commRingCatIsoToRingEquiv) fun c => congr($key c)
  exact E.trdeg_eq
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open Cardinal

theorem dim_alg {K K' B : Type} [Field K] [Field K'] [CommRing B] [Algebra K B] [Algebra K K'] (P : Ideal (K' ⊗[K] B))
    [P.IsPrime] : Algebra.trdeg K' ((K' ⊗[K] B) ⧸ P) ≤
      Algebra.trdeg K (B ⧸ P.comap (Algebra.TensorProduct.includeRight (R := K) (A := K') (B := B)).toRingHom) := by
  let iR : B →+* K' ⊗[K] B := (Algebra.TensorProduct.includeRight (R := K) (A := K') (B := B)).toRingHom
  let p := P.comap iR
  have : p.IsPrime := Ideal.comap_isPrime _ _
  let φ : (B ⧸ p) →+* (K' ⊗[K] B) ⧸ P := Ideal.quotientMap P iR le_rfl
  refine trdeg_le_of_gen (algebraMap K K') φ (Ideal.quotientMap_injective) ?_ ?_
  · ext c
    change Ideal.Quotient.mk P (iR (algebraMap K B c)) = Ideal.Quotient.mk P (algebraMap K' _ (algebraMap K K' c))
    congr 1
    change (1 : K') ⊗ₜ[K] algebraMap K B c = (algebraMap K K' c) ⊗ₜ[K] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b h1 h2 => rw [map_add]; exact add_mem h1 h2
    | tmul c b =>
      have h1 : (c ⊗ₜ[K] b : K' ⊗[K] B) = c • iR b := by
        change _ = c • ((1 : K') ⊗ₜ[K] b)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      have h2 : Ideal.Quotient.mk P (c • iR b) = c • φ (Ideal.Quotient.mk p b) := rfl
      rw [h2]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) c

theorem krullDim_closure_baseChange_le {K K' : Type} [Field K] [Field K'] (σ : K →+* K') {X X' : SmallScheme₄} (f : X ⟶ Sp K) [LocallyOfFiniteType f]
    (f' : X' ⟶ Sp K') (j : X' ⟶ X) (hp : IsPullback j f' f (spm σ)) (ξ : X') :
    topologicalKrullDim ↥(closure ({ξ} : Set X')) ≤ topologicalKrullDim ↥(closure ({j.base ξ} : Set X)) := by
  haveI : LocallyOfFiniteType f' := MorphismProperty.of_isPullback hp ‹_›
  letI : Algebra K K' := σ.toAlgebra
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := j.base ξ) (U := ⊤) trivial
  letI : Algebra K Γ(X, U) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  have he : hU.fromSpec ≫ f = spm (algebraMap K Γ(X, U)) := ShimuraModelExistence.fromSpec_f f hU
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K K' Γ(X, U))
  let iL : Sp (K' ⊗[K] Γ(X, U)) ⟶ Sp K' := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let iR : Sp (K' ⊗[K] Γ(X, U)) ⟶ Sp Γ(X, U) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
  have w : (iR ≫ hU.fromSpec) ≫ f = iL ≫ spm σ := by
    rw [Category.assoc, he]; exact sq.w.symm
  let e' : Sp (K' ⊗[K] Γ(X, U)) ⟶ X' := hp.lift (iR ≫ hU.fromSpec) iL w
  have e1 : e' ≫ j = iR ≫ hU.fromSpec := hp.lift_fst _ _ _
  have e2 : e' ≫ f' = iL := hp.lift_snd _ _ _
  have q : IsPullback e' iR j hU.fromSpec := IsPullback.of_right (h₁₂ := f') (h₂₂ := f) (v₁₃ := spm σ)
    (by rw [e2, he]; exact sq) e1 hp.flip
  haveI : IsOpenImmersion e' := MorphismProperty.of_isPullback q.flip inferInstance
  have hx' : j.base ξ ∈ Set.range hU.fromSpec.base := by
    rw [IsAffineOpen.range_fromSpec]; exact hx
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨z, h1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := hU.fromSpec) ξ y hy.symm
  let P : Sp (K' ⊗[K] Γ(X, U)) := q.isoPullback.inv.base z
  have hP : e'.base P = ξ := by
    rw [← h1]
    have h3 : (q.isoPullback.inv ≫ e').base z = (pullback.fst j hU.fromSpec).base z := by
      rw [q.isoPullback_inv_fst]
    exact h3
  have hl : spm (algebraMap K' (K' ⊗[K] Γ(X, U))) = iL := by
    congr 2
  have d1 := dim_closure f' e' (e2.trans hl.symm) P
  have d2 := dim_closure f hU.fromSpec he (iR.base P)
  have hj : j.base ξ = hU.fromSpec.base (iR.base P) := by
    rw [← hP]
    have h3 : (e' ≫ j).base P = (iR ≫ hU.fromSpec).base P := by rw [e1]
    exact h3
  rw [hj, d2]
  conv_lhs => rw [← hP, d1]
  exact WithBot.coe_mono (OrderHomClass.mono toENat (dim_alg _))
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
