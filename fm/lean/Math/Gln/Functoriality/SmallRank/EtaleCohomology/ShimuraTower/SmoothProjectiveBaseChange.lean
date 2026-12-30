import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeBaseChange
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
attribute [local instance] MvPolynomial.gradedAlgebra

theorem isProj_baseChange {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {X : SmallScheme₃} {f : X ⟶ Sp R}
    (h : IsProj f) : IsProj (pullback.snd f (spectrumMap₂ φ)) := by
  let _ := φ.toAlgebra
  obtain ⟨M, i, hi, hf⟩ := h
  obtain ⟨Z', ι', hι', e, hpb, he⟩ := ProjSpace.exists_isClosedImmersion_isPullback_comp_eq_map
    (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))) A
  have hc : (pullback.fst f (spectrumMap₂ φ) ≫ i) ≫ 𝟙 _ ≫ ProjSpace.π R M =
      pullback.snd f (spectrumMap₂ φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    simp only [Category.id_comp, Category.assoc, hf]; exact pullback.condition
  have htop : IsPullback (pullback.fst f (spectrumMap₂ φ)) (hpb.lift _ _ hc) i (e ≫ 𝟙 _) := by
    refine IsPullback.of_bot ?_ ?_ hpb
    · simpa [hf] using IsPullback.of_hasPullback f (spectrumMap₂ φ)
    · simp
  refine ⟨M, hpb.lift _ _ hc ≫ ι', ?_, ?_⟩
  · have : IsFinite (hpb.lift _ _ hc) := MorphismProperty.of_isPullback htop hi
    infer_instance
  · simp

theorem smoothProjective_baseChange {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {X : SmallScheme₃} {f : X ⟶ Sp R} {d : ℕ}
    (h : SP d f) : SP d (pullback.snd f (spectrumMap₂ φ)) := by
  refine ⟨?_, isProj_baseChange φ h.2⟩
  have h1 := h.1
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
    (IsPullback.of_hasPullback f (spectrumMap₂ φ)) h1

end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {R A : Type} [CommRing R] [CommRing A] {X Y Z : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R}
  {f'' : Z ⟶ Sp R} {φ : R →+* A}

def sec (x : Pts f φ) : Sp A ⟶ bc f φ := pullback.lift x.1 (𝟙 _) (by simp [x.2])
@[simp] theorem sec_fst (x : Pts f φ) : sec x ≫ pullback.fst _ _ = x.1 := pullback.lift_fst _ _ _
@[simp] theorem sec_snd (x : Pts f φ) : sec x ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
def ptOf (s : Sp A ⟶ bc f φ) (hs : s ≫ pullback.snd _ _ = 𝟙 _) : Pts f φ :=
  ⟨s ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩
theorem eq_sec (s : Sp A ⟶ bc f φ) (hs : s ≫ pullback.snd _ _ = 𝟙 _) : s = sec (ptOf s hs) := by
  apply pullback.hom_ext
  · rw [sec_fst]; rfl
  · rw [sec_snd, hs]
theorem sec_inj {x y : Pts f φ} (h : sec x = sec y) : x = y :=
  Subtype.ext (by rw [← sec_fst x, h, sec_fst])
@[simp] theorem bcMap_fst (c : X ⟶ Y) (h : c ≫ f' = f) :
    bcMap φ c h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c := by
  unfold bcMap; rw [pullback.lift_fst]
@[simp] theorem bcMap_snd (c : X ⟶ Y) (h : c ≫ f' = f) :
    bcMap φ c h ≫ pullback.snd _ _ = pullback.snd _ _ := by
  unfold bcMap; rw [pullback.lift_snd, Category.comp_id]
theorem sec_map (x : Pts f φ) (c : X ⟶ Y) (h : c ≫ f' = f) : sec x ≫ bcMap φ c h = sec (x.map c h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, sec_fst, sec_fst]; rfl
  · rw [Category.assoc, bcMap_snd, sec_snd, sec_snd]
theorem bcMap_comp (c : X ⟶ Y) (c' : Y ⟶ Z) (h : c ≫ f' = f) (h' : c' ≫ f'' = f')
    (h'' : (c ≫ c') ≫ f'' = f) : bcMap φ c h ≫ bcMap φ c' h' = bcMap φ (c ≫ c') h'' := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, bcMap_fst, Category.assoc, bcMap_fst]
  · rw [Category.assoc, bcMap_snd, bcMap_snd, bcMap_snd]
theorem bcMap_id (h : 𝟙 X ≫ f = f) : bcMap φ (𝟙 X) h = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [bcMap_fst, Category.comp_id, Category.id_comp]
  · rw [bcMap_snd, Category.id_comp]
theorem bcMap_congr {c c' : X ⟶ Y} (e : c = c') (h : c ≫ f' = f) (h' : c' ≫ f' = f) :
    bcMap φ c h = bcMap φ c' h' := by subst e; rfl
end

theorem isSep_of_isProj {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} (h : IsProj f) :
    X.IsSeparated := by
  obtain ⟨M, i, hi, -⟩ := h
  have : IsSeparated i := IsSeparated.of_isAffineHom i
  refine ⟨?_⟩
  rw [show terminal.from X = i ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance

theorem closureValuationRing_toQ_injective (P : Ideal Zb) [P.IsPrime] : Function.Injective (ClosureValuationRing.toQ P) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
  rw [ClosureValuationRing.toQ, IsLocalization.lift_mk'] at ha
  have h1 := (Units.mul_left_eq_zero _).1 ha
  have hx : x = 0 := (map_eq_zero_iff _ NumberField.RingOfIntegers.coe_injective).1 h1
  simp [hx]

instance dom_OP (P : Ideal Zb) [P.IsPrime] : IsDominant (spectrumMap₂ (ClosureValuationRing.toQ P)) := by
  apply isDominant_of_of_appTop_injective
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (ClosureValuationRing.toQ P))
  have e : (spectrumMap₂ (ClosureValuationRing.toQ P)).appTop = (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (ClosureValuationRing.toQ P) ≫
      (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← h]; simp
  rw [e]
  intro a b hab
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hab
  have h2 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (ClosureValuationRing P))).hom).1
  have h3 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Qb)).inv).1
  exact h2 (closureValuationRing_toQ_injective P (h3 hab))

theorem red_unique {k : Fld} {w : HeightOneSpectrum (NumberField.RingOfIntegers k)} (v : Over k w) {X : SmallScheme₃}
    {f : X ⟶ Sp (LocalizedIntegers w)} (h : IsProj f) {x : Pts f (LocalizedIntegers.toQ w)} {z z' : Pts f v.toRes}
    (hz : v.Red x z) (hz' : v.Red x z') : z = z' := by
  obtain ⟨y, hy, h2⟩ := hz
  obtain ⟨y', hy', h2'⟩ := hz'
  have := isSep_of_isProj h
  have e : y.1 = y'.1 := ext_of_isDominant (spectrumMap₂ (ClosureValuationRing.toQ v.P)) (hy.trans hy'.symm)
  apply Subtype.ext; rw [← h2, ← h2', e]

end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology

section
variable {R A : Type} [CommRing R] [CommRing A] {X Y : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R} {φ : R →+* A}

theorem bcMap_isPullback (c : X ⟶ Y) (h : c ≫ f' = f) :
    IsPullback (pullback.fst f (spectrumMap₂ φ)) (bcMap φ c h) c (pullback.fst f' (spectrumMap₂ φ)) := by
  have hr := (IsPullback.of_hasPullback f' (spectrumMap₂ φ)).flip
  have ho : IsPullback (bcMap φ c h ≫ pullback.snd f' (spectrumMap₂ φ)) (pullback.fst f (spectrumMap₂ φ)) (spectrumMap₂ φ)
      (c ≫ f') := by
    rw [bcMap_snd, h]; exact (IsPullback.of_hasPullback f (spectrumMap₂ φ)).flip
  exact (IsPullback.of_right ho (bcMap_fst (φ := φ) c h) hr).flip

theorem finiteEtale_baseChangeMap (c : X ⟶ Y) (h : c ≫ f' = f) (hc : IsFiniteEtale c) : IsFiniteEtale (bcMap φ c h) := by
  have := hc.1; have := hc.2
  exact ⟨MorphismProperty.of_isPullback (bcMap_isPullback c h) hc.1,
    MorphismProperty.of_isPullback (bcMap_isPullback c h) hc.2⟩

theorem galMap_pos (σ : A →+* A) (hσ : σ.comp φ = φ) :
    galMap f φ σ = pullback.map _ _ _ _ (𝟙 _) (spectrumMap₂ σ) (𝟙 _) (by simp)
      (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hσ]) := by
  unfold galMap; rw [dif_pos hσ]

theorem galMap_fst (σ : A →+* A) (hσ : σ.comp φ = φ) :
    galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [galMap_pos σ hσ]; unfold pullback.map; rw [pullback.lift_fst, Category.comp_id]

theorem galMap_snd (σ : A →+* A) (hσ : σ.comp φ = φ) :
    galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ σ := by
  rw [galMap_pos σ hσ]; unfold pullback.map; rw [pullback.lift_snd]

theorem galMap_bcMap (σ : A →+* A) (hσ : σ.comp φ = φ) (c : X ⟶ Y) (h : c ≫ f' = f) :
    galMap f φ σ ≫ bcMap φ c h = bcMap φ c h ≫ galMap f' φ σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, galMap_fst σ hσ, Category.assoc, galMap_fst σ hσ,
      bcMap_fst]
  · rw [Category.assoc, bcMap_snd, galMap_snd σ hσ, Category.assoc, galMap_snd σ hσ, ← Category.assoc,
      bcMap_snd]

theorem spectrumMap_comp {A : Type} [CommRing A] (σ τ : A →+* A) : spectrumMap₂ (σ.comp τ) = spectrumMap₂ σ ≫ spectrumMap₂ τ := by
  show Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem galMap_comp (σ τ : A →+* A) (hσ : σ.comp φ = φ) (hτ : τ.comp φ = φ) :
    galMap f φ (σ.comp τ) = galMap f φ σ ≫ galMap f φ τ := by
  have hστ : (σ.comp τ).comp φ = φ := by rw [RingHom.comp_assoc, hτ, hσ]
  apply pullback.hom_ext
  · rw [galMap_fst _ hστ, Category.assoc, galMap_fst τ hτ, galMap_fst σ hσ]
  · rw [galMap_snd _ hστ, Category.assoc, galMap_snd τ hτ, ← Category.assoc, galMap_snd σ hσ,
      Category.assoc, spectrumMap_comp]

theorem galMap_id : galMap f φ (RingHom.id A) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [galMap_fst _ (by simp), Category.id_comp]
  · rw [galMap_snd _ (by simp), Category.id_comp]; show _ ≫ Spec.map _ = _
    rw [show CommRingCat.ofHom (RingHom.id A) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id]
end

theorem gal_fix {k : Fld} {g : G} (hg : g ∈ Gal k) : (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb := by
  ext x; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x x.2

theorem gal_comp_localizedIntegers_toQ {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {g : G}
    (hg : g ∈ Gal k) : (g : Qb →+* Qb).comp (LocalizedIntegers.toQ w) = LocalizedIntegers.toQ w := by
  rw [LocalizedIntegers.toQ, ← RingHom.comp_assoc, gal_fix hg]

theorem coe_mul (g h : G) : ((g * h : G) : Qb →+* Qb) = (g : Qb →+* Qb).comp (h : Qb →+* Qb) := by
  ext x; rfl

theorem coe_one : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := by ext x; rfl

section tower
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} (T : Tower C I)

abbrev GeometricLevelVariety (K : Subgroup (UnitarySimilitudeGroupType B C)) : SmallScheme₃ := bc (T.f K) (algebraMap k Qb)
abbrev yK (K : Subgroup (UnitarySimilitudeGroupType B C)) : GeometricLevelVariety T K ⟶ Sp Qb := pullback.snd _ _
def Adm (g : UnitarySimilitudeGroupType B C) (K' K : Subgroup (UnitarySimilitudeGroupType B C)) : Prop := T.sm K' ∧ T.sm K ∧ ∀ a ∈ K', g⁻¹ * a * g ∈ K
def tK (g : UnitarySimilitudeGroupType B C) (K' K : Subgroup (UnitarySimilitudeGroupType B C)) (h : Adm T g K' K) : GeometricLevelVariety T K' ⟶ GeometricLevelVariety T K :=
  bcMap _ (T.t g K' K h.1 h.2.1 h.2.2) (T.t_over g K' K h.1 h.2.1 h.2.2)

variable {T}
theorem towerTransition_comp_structureMap {g K' K} (h : Adm T g K' K) : tK T g K' K h ≫ yK T K = yK T K' := bcMap_snd _ _
theorem tK_comp_fst {g K' K} (h : Adm T g K' K) :
    tK T g K' K h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ T.t g K' K h.1 h.2.1 h.2.2 := bcMap_fst _ _
theorem finiteEtale_towerTransition {g K' K} (h : Adm T g K' K) : IsFiniteEtale (tK T g K' K h) :=
  finiteEtale_baseChangeMap _ _ (T.transition_finiteEtale₂ g K' K h.1 h.2.1 h.2.2)
theorem towerTransition_comp {g h K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) (h₃ : Adm T (g * h) K'' K) :
    tK T g K'' K' h₁ ≫ tK T h K' K h₂ = tK T (g * h) K'' K h₃ := by
  unfold tK
  rw [bcMap_comp (h'' := by rw [Category.assoc, T.t_over, T.t_over])]
  exact bcMap_congr (T.t_comp g h K'' K' K h₁.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 h₃.2.2) _ _
theorem towerTransition_eq_id_of_mem {g K} (hK : T.sm K) (hg : g ∈ K) (h : Adm T g K K) : tK T g K K h = 𝟙 _ := by
  unfold tK; rw [bcMap_congr (T.t_mem g K hK h.2.2 hg) _ (by simp), bcMap_id]
theorem smoothProjective_levelStructureMap {K} (hK : T.sm K) : SP (N - 1) (yK T K) := smoothProjective_baseChange _ (T.sp K hK)

theorem adm_one {K' K} (h' : T.sm K') (h : T.sm K) (hle : K' ≤ K) : Adm T 1 K' K :=
  ⟨h', h, fun a ha => by simpa using hle ha⟩
theorem adm_mem {g K} (h : T.sm K) (hg : g ∈ K) : Adm T g K K :=
  ⟨h, h, fun a ha => K.mul_mem (K.mul_mem (K.inv_mem hg) ha) hg⟩
theorem adm_conj {g K} (h : T.sm K) : Adm T g (K.map (MulAut.conj g).toMonoidHom) K := by
  refine ⟨T.sm_conj K g h, h, fun _ ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.1 ha
  simpa [mul_assoc] using hb
end tower
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} (T : Tower C I)

def levelSection₂ (K : Subgroup (UnitarySimilitudeGroupType B C)) (p : T.Pt) : Sp Qb ⟶ GeometricLevelVariety T K := sec (T.pt K p)
variable {T}
@[simp] theorem levelSection_comp_structureMap₂ (K : Subgroup (UnitarySimilitudeGroupType B C)) (p : T.Pt) : levelSection₂ T K p ≫ yK T K = 𝟙 _ := sec_snd _
theorem levelSection_comp_transition₂ {g K' K} (h : Adm T g K' K) (p : T.Pt) :
    levelSection₂ T K' p ≫ tK T g K' K h = levelSection₂ T K (T.act p g) := by
  unfold levelSection₂ tK; rw [sec_map]; congr 1; exact Subtype.ext (T.pt_t g K' K h.1 h.2.1 h.2.2 p)
theorem exists_eq_levelSection {K} (hK : T.sm K) (s : Sp Qb ⟶ GeometricLevelVariety T K) (hs : s ≫ yK T K = 𝟙 _) : ∃ p, s = levelSection₂ T K p := by
  obtain ⟨p, hp⟩ := T.pt_surj K hK (ptOf s hs)
  exact ⟨p, by rw [eq_sec s hs, ← hp]; rfl⟩
theorem levelSection_eq_iff₂ {K} (hK : T.sm K) (p p' : T.Pt) : levelSection₂ T K p = levelSection₂ T K p' ↔ ∃ a ∈ K, p' = T.act p a := by
  rw [← T.pt_eq K p p' hK]; exact ⟨fun h => sec_inj h, fun h => by rw [levelSection₂, levelSection₂, h]⟩
theorem act_inj {K} (hK : T.sm K) {p : T.Pt} {x y : UnitarySimilitudeGroupType B C} (h : T.act p x = T.act p y) (hxy : x⁻¹ * y ∈ K) :
    x = y := by
  have e : T.act (T.act p x) (x⁻¹ * y) = T.act p x := by rw [← T.act_mul, mul_inv_cancel_left, h]
  exact inv_mul_eq_one.1 (T.pt_free K _ _ hK hxy e)
theorem levelSection_act_of_mem₂ {K} (hK : T.sm K) (p : T.Pt) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) : levelSection₂ T K (T.act p a) = levelSection₂ T K p :=
  ((levelSection_eq_iff₂ hK _ _).2 ⟨a, ha, rfl⟩).symm

theorem card_fibre {K K₂ : Subgroup (UnitarySimilitudeGroupType B C)} (hK : T.sm K) (h2 : T.sm K₂) (hle : K₂ ≤ K)
    (p : Sp Qb ⟶ GeometricLevelVariety T K) (hp : p ≫ yK T K = 𝟙 _) :
    Nat.card {x : Sp Qb ⟶ GeometricLevelVariety T K₂ // x ≫ tK T 1 K₂ K (adm_one h2 hK hle) = p} =
      Nat.card (K ⧸ K₂.subgroupOf K) := by
  obtain ⟨P, rfl⟩ := exists_eq_levelSection hK p hp
  let F : K ⧸ K₂.subgroupOf K → {x : Sp Qb ⟶ GeometricLevelVariety T K₂ // x ≫ tK T 1 K₂ K (adm_one h2 hK hle) = levelSection₂ T K P} :=
    Quotient.lift (fun a : K => ⟨levelSection₂ T K₂ (T.act P a), by
      rw [levelSection_comp_transition₂, T.act_one, levelSection_act_of_mem₂ hK _ a.2]⟩) (by
      intro a b hab
      have hab' : (a : UnitarySimilitudeGroupType B C)⁻¹ * b ∈ K₂ := by
        have := (QuotientGroup.leftRel_apply).1 hab; simpa [Subgroup.mem_subgroupOf] using this
      apply Subtype.ext
      show levelSection₂ T K₂ (T.act P a) = levelSection₂ T K₂ (T.act P b)
      rw [show (b : UnitarySimilitudeGroupType B C) = a * ((a : UnitarySimilitudeGroupType B C)⁻¹ * b) by group, T.act_mul, levelSection_act_of_mem₂ h2 _ hab'])
  have hinj : Function.Injective F := by
    intro q q'
    induction q using Quotient.inductionOn with | h a => ?_
    induction q' using Quotient.inductionOn with | h b => ?_
    intro e
    have e' : levelSection₂ T K₂ (T.act P a) = levelSection₂ T K₂ (T.act P b) := congrArg Subtype.val e
    obtain ⟨c, hc, hcb⟩ := (levelSection_eq_iff₂ h2 _ _).1 e'
    rw [← T.act_mul] at hcb
    have hbc : (b : UnitarySimilitudeGroupType B C) = a * c := act_inj hK hcb (by
      have := K.mul_mem (K.inv_mem b.2) (K.mul_mem a.2 (hle hc)); simpa [mul_assoc] using this)
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply).2
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hbc]
    simpa using hc
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    have hxs : x ≫ yK T K₂ = 𝟙 _ := by rw [← towerTransition_comp_structureMap (adm_one h2 hK hle), ← Category.assoc, hx, levelSection_comp_structureMap₂]
    obtain ⟨Q, rfl⟩ := exists_eq_levelSection h2 x hxs
    rw [levelSection_comp_transition₂, T.act_one] at hx
    obtain ⟨a, ha, rfl⟩ := (levelSection_eq_iff₂ hK _ _).1 hx.symm
    exact ⟨Quotient.mk _ ⟨a, ha⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}

theorem levelTransition_congr {g g' K' K} (e : g = g') (h : Adm T g K' K) (h' : Adm T g' K' K) :
    tK T g K' K h = tK T g' K' K h' := by subst e; rfl
theorem levelTransition_comp_of_mul_eq {g h g'' K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) (h₃ : Adm T g'' K'' K)
    (e : g * h = g'') : tK T g K'' K' h₁ ≫ tK T h K' K h₂ = tK T g'' K'' K h₃ := by
  subst e; exact towerTransition_comp h₁ h₂ h₃
theorem adm_mul {g h K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) : Adm T (g * h) K'' K :=
  ⟨h₁.1, h₂.2.1, fun a ha => by
    have := h₂.2.2 _ (h₁.2.2 a ha); simpa [mul_assoc] using this⟩
theorem adm_of_eq {g g' K' K} (e : g = g') (h : Adm T g K' K) : Adm T g' K' K := e ▸ h
theorem adm_le {g K₁ K₂ K} (h : Adm T g K₁ K) (h₂ : T.sm K₂) (hle : K₂ ≤ K₁) : Adm T g K₂ K :=
  ⟨h₂, h.2.1, fun a ha => h.2.2 a (hle ha)⟩

variable (T) in
structure SmallLevel₂ where
  K : Subgroup (UnitarySimilitudeGroupType B C)
  sm : T.sm K
instance instPreorderLv : Preorder (SmallLevel₂ T) where
  le a b := b.K ≤ a.K
  le_refl a := le_refl a.K
  le_trans _ _ _ h h' := le_trans h' h
theorem SmallLevel₂.le_def {a b : SmallLevel₂ T} : a ≤ b ↔ b.K ≤ a.K := Iff.rfl
instance instIsDirectedOrderLv : IsDirectedOrder (SmallLevel₂ T) := ⟨fun a b => by
  obtain ⟨K', hK', hs, -⟩ := T.small_cofinal a.K b.K a.sm (T.small_isOpen_isCompact b.K b.sm).1
  exact ⟨⟨K', hs⟩, fun x hx => (hK' hx).1, fun x hx => (hK' hx).2⟩⟩

variable {l : ℕ} [Fact l.Prime] (W : Coh l) (i : ℕ)
variable (T) in
abbrev LevelCohomology₃ (K : SmallLevel₂ T) : Type := W.H (GeometricLevelVariety T K.K) i
variable (T) in
def fT (K₁ K₂ : SmallLevel₂ T) (h : K₁ ≤ K₂) : LevelCohomology₃ T W i K₁ →ₗ[ℚ_[l]] LevelCohomology₃ T W i K₂ :=
  W.pull (tK T 1 K₂.1 K₁.K (adm_one K₂.sm K₁.sm h)) i
variable (T) in
abbrev TowerCohomology₂ : Type := Module.DirectLimit (LevelCohomology₃ T W i) (fT T W i)
variable (T) in
def ofK (K : SmallLevel₂ T) : LevelCohomology₃ T W i K →ₗ[ℚ_[l]] TowerCohomology₂ T W i := Module.DirectLimit.of ℚ_[l] (SmallLevel₂ T) _ _ K

variable {W i}
theorem cohomology_directedSystem (hW : WeilCoh W) : DirectedSystem (LevelCohomology₃ T W i) (fun a b h => fT T W i a b h) where
  map_self a x := by
    simp only [fT]; rw [towerTransition_eq_id_of_mem a.sm (one_mem _) _, hW.pull_id]; rfl
  map_map a b c hab hbc x := by
    simp only [fT]; rw [← LinearMap.comp_apply, ← hW.pull_comp, levelTransition_comp_of_mul_eq _ _ _ (mul_one 1)]

theorem ofLevel_transitionMap₂ (K₁ K₂ : SmallLevel₂ T) (h : K₁ ≤ K₂) (x : LevelCohomology₃ T W i K₁) : ofK T W i K₂ (fT T W i K₁ K₂ h x) = ofK T W i K₁ x :=
  Module.DirectLimit.of_f

theorem ofLevel_pull_transition_deeper (hW : WeilCoh W) {g : UnitarySimilitudeGroupType B C} {K : Subgroup (UnitarySimilitudeGroupType B C)} (K₁ K₂ : SmallLevel₂ T) (h12 : K₁ ≤ K₂)
    (h₁ : Adm T g K₁.K K) (h₂ : Adm T g K₂.K K) (v : W.H (GeometricLevelVariety T K) i) :
    ofK T W i K₂ (W.pull (tK T g K₂.K K h₂) i v) = ofK T W i K₁ (W.pull (tK T g K₁.K K h₁) i v) := by
  rw [← ofLevel_transitionMap₂ K₁ K₂ h12]; congr 1
  simp only [fT]; rw [← LinearMap.comp_apply, ← hW.pull_comp, levelTransition_comp_of_mul_eq _ _ _ (one_mul g)]

theorem ofLevel_pull_transition_eq₂ (hW : WeilCoh W) {g : UnitarySimilitudeGroupType B C} {K : Subgroup (UnitarySimilitudeGroupType B C)} (K₁ K₂ : SmallLevel₂ T)
    (h₁ : Adm T g K₁.K K) (h₂ : Adm T g K₂.K K) (v : W.H (GeometricLevelVariety T K) i) :
    ofK T W i K₂ (W.pull (tK T g K₂.K K h₂) i v) = ofK T W i K₁ (W.pull (tK T g K₁.K K h₁) i v) := by
  obtain ⟨K₃, h13, h23⟩ := exists_ge_ge K₁ K₂
  rw [← ofLevel_pull_transition_deeper hW K₂ K₃ h23 h₂ (adm_le h₂ K₃.sm h23), ofLevel_pull_transition_deeper hW K₁ K₃ h13 h₁ (adm_le h₂ K₃.sm h23)]

def cjL (g : UnitarySimilitudeGroupType B C) (K : SmallLevel₂ T) : SmallLevel₂ T := ⟨K.K.map (MulAut.conj g).toMonoidHom, T.sm_conj K.K g K.sm⟩
theorem admissible_conjLevel₂ (g : UnitarySimilitudeGroupType B C) (K : SmallLevel₂ T) : Adm T g (cjL g K).K K.K := adm_conj K.sm

def TowerRightTranslation₂ (hW : WeilCoh W) (g : UnitarySimilitudeGroupType B C) : Module.End ℚ_[l] (TowerCohomology₂ T W i) :=
  Module.DirectLimit.lift ℚ_[l] (SmallLevel₂ T) _ _
    (fun K => ofK T W i (cjL g K) ∘ₗ W.pull (tK T g (cjL g K).K K.K (admissible_conjLevel₂ g K)) i) (by
      intro K₁ K₂ h x
      simp only [LinearMap.comp_apply, fT]
      rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, levelTransition_comp_of_mul_eq (admissible_conjLevel₂ g K₂)
        (adm_one K₂.sm K₁.sm h) (adm_of_eq (mul_one g) (adm_mul (admissible_conjLevel₂ g K₂) (adm_one K₂.sm K₁.sm h))) (mul_one g)]
      exact ofLevel_pull_transition_eq₂ hW _ _ _ _ x)

theorem towerRightTranslation_ofLevel₂ (hW : WeilCoh W) (g : UnitarySimilitudeGroupType B C) (K K' : SmallLevel₂ T) (h : Adm T g K'.K K.K) (v : LevelCohomology₃ T W i K) :
    TowerRightTranslation₂ hW g (ofK T W i K v) = ofK T W i K' (W.pull (tK T g K'.K K.K h) i v) := by
  unfold TowerRightTranslation₂
  refine (Module.DirectLimit.lift_of (R := ℚ_[l]) (ι := SmallLevel₂ T) (G := LevelCohomology₃ T W i) (f := fT T W i) _ _ v).trans ?_
  exact ofLevel_pull_transition_eq₂ hW _ _ _ _ v

theorem exists_eq_ofLevel₂ (K₀ : SmallLevel₂ T) (x : TowerCohomology₂ T W i) : ∃ K v, x = ofK T W i K v := by
  have : Nonempty (SmallLevel₂ T) := ⟨K₀⟩
  obtain ⟨K, v, h⟩ := Module.DirectLimit.exists_of x
  exact ⟨K, v, h.symm⟩

def RR (hW : WeilCoh W) (K₀ : SmallLevel₂ T) : UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] (TowerCohomology₂ T W i) where
  toFun g := TowerRightTranslation₂ hW g
  map_one' := by
    apply LinearMap.ext; intro x
    obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
    rw [towerRightTranslation_ofLevel₂ hW 1 K K (adm_mem K.sm (one_mem _)), towerTransition_eq_id_of_mem K.sm (one_mem _), hW.pull_id]; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro x
    obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
    have h₁ := admissible_conjLevel₂ h K
    have h₂ := admissible_conjLevel₂ g (cjL h K)
    rw [Module.End.mul_apply, towerRightTranslation_ofLevel₂ hW h K (cjL h K) h₁, towerRightTranslation_ofLevel₂ hW g (cjL h K) (cjL g (cjL h K)) h₂,
      towerRightTranslation_ofLevel₂ hW (g * h) K (cjL g (cjL h K)) (adm_mul h₂ h₁), ← LinearMap.comp_apply (W.pull _ i),
      ← hW.pull_comp, towerTransition_comp h₂ h₁ (adm_mul h₂ h₁)]

theorem towerRep_ofLevel₂ (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (g : UnitarySimilitudeGroupType B C) (K K' : SmallLevel₂ T) (h : Adm T g K'.K K.K)
    (v : LevelCohomology₃ T W i K) : RR hW K₀ g (ofK T W i K v) = ofK T W i K' (W.pull (tK T g K'.K K.K h) i v) :=
  towerRightTranslation_ofLevel₂ hW g K K' h v
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}

theorem isTopologicalGroup_unitarySimilitude : IsTopologicalGroup (UnitarySimilitudeGroupType B C) := by
  have : IsModuleTopology (Ad k) (Ad k ⊗[k] B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (Ad k) (Ad k ⊗[k] B)
  infer_instance

theorem finIdx {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : T.sm K) {H : Subgroup (UnitarySimilitudeGroupType B C)} (hH : IsOpen (H : Set (UnitarySimilitudeGroupType B C))) :
    Finite (K ⧸ H.subgroupOf K) := by
  have := isTopologicalGroup_unitarySimilitude (B := B) (C := C)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (T.small_isOpen_isCompact K hK).2
  apply Subgroup.quotient_finite_of_isOpen
  rw [Subgroup.coe_subgroupOf]
  exact hH.preimage continuous_subtype_val

omit [FiniteDimensional k B] in
theorem mem_map_conj_iff_inv_mul_mul_mem {g a : UnitarySimilitudeGroupType B C} {K : Subgroup (UnitarySimilitudeGroupType B C)} :
    a ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * a * g ∈ K := by
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa [mul_assoc] using hb
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩

def Sg (g : UnitarySimilitudeGroupType B C) (K' K : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C ⧸ K') := {q | q.out * g ∈ K}

theorem finite_levelCosets_of_admissible {g : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (h : Adm T g K' K) : (Sg g K' K).Finite := by
  have hH : IsOpen ((K'.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C)) :=
    (T.small_isOpen_isCompact _ (T.sm_conj K' g⁻¹ h.1)).1
  have := finIdx h.2.1 hH
  let F : Sg g K' K → K ⧸ (K'.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K :=
    fun q => QuotientGroup.mk ⟨q.1.out * g, q.2⟩
  refine Set.finite_coe_iff.1 (Finite.of_injective F ?_)
  intro q₁ q₂ e
  have e' := QuotientGroup.eq.1 e
  rw [Subgroup.mem_subgroupOf, mem_map_conj_iff_inv_mul_mul_mem] at e'
  apply Subtype.ext
  rw [← QuotientGroup.out_eq' q₁.1, ← QuotientGroup.out_eq' q₂.1]
  apply QuotientGroup.eq.2
  simpa [mul_assoc] using e'

theorem exists_deep {K' K : SmallLevel₂ T} (S : Finset (UnitarySimilitudeGroupType B C ⧸ K'.K)) :
    ∃ L : SmallLevel₂ T, L.K ≤ K.K ∧ ∀ q ∈ S, ∀ a ∈ L.K, q.out⁻¹ * a * q.out ∈ K'.K := by
  have hU : IsOpen (((⨅ q ∈ S, K'.K.map (MulAut.conj q.out).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C))) :
      Set (UnitarySimilitudeGroupType B C)) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun q _ => (T.small_isOpen_isCompact _ (T.sm_conj K'.K q.out K'.sm)).1
  obtain ⟨L, hL, hs, -⟩ := T.small_cofinal K.K _ K.sm hU
  refine ⟨⟨L, hs⟩, fun x hx => (hL hx).1, fun q hq a ha => ?_⟩
  have h1 : a ∈ (⨅ q ∈ S, K'.K.map (MulAut.conj q.out).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C)) :=
    (Subgroup.mem_inf.1 (hL ha)).2
  rw [Subgroup.mem_iInf] at h1
  have h2 := h1 q
  rw [Subgroup.mem_iInf] at h2
  exact mem_map_conj_iff_inv_mul_mul_mem.1 (h2 hq)
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem levelTransition_eq_transition_one_of_mem {g : UnitarySimilitudeGroupType B C} {L K : Subgroup (UnitarySimilitudeGroupType B C)} (hg : g ∈ K) (h : Adm T g L K) (h' : Adm T 1 L K) :
    tK T g L K h = tK T 1 L K h' := by
  rw [← levelTransition_comp_of_mul_eq h' (adm_mem h.2.1 hg) h (one_mul g), towerTransition_eq_id_of_mem h.2.1 hg, Category.comp_id]

theorem trAbs (hW : WeilCoh W) {Y Z : SmallScheme₃} (c : Y ⟶ Z) (z : Z ⟶ Sp Qb) (hc : IsFiniteEtale c) (hz : SP (N - 1) z)
    {g : UnitarySimilitudeGroupType B C} {K' K : SmallLevel₂ T} (hadm : Adm T g K'.K K.K) (eY : GeometricLevelVariety T K'.K ≅ Y) (eZ : GeometricLevelVariety T K.K ≅ Z)
    (hZ : eZ.hom ≫ z = yK T K.K) (hYZ : eY.hom ≫ c = tK T g K'.K K.K hadm ≫ eZ.hom) (u : W.H Y i) :
    ofK T W i K (W.pull eZ.hom i (W.tr c i u)) =
      ∑ q ∈ (finite_levelCosets_of_admissible hadm).toFinset, RR hW K q.out (ofK T W i K' (W.pull eY.hom i u)) := by
  obtain ⟨L, hLK, hL⟩ := exists_deep (K' := K') (K := K) (finite_levelCosets_of_admissible hadm).toFinset
  have hq : ∀ q : (finite_levelCosets_of_admissible hadm).toFinset, Adm T q.1.out L.K K'.K := fun q => ⟨L.sm, K'.sm, hL q.1 q.2⟩
  have hb : Adm T 1 L.K K.K := adm_one L.sm K.sm hLK
  have hSg : ∀ q : (finite_levelCosets_of_admissible hadm).toFinset, q.1.out * g ∈ K.K := fun q => by
    have := q.2; rw [Set.Finite.mem_toFinset] at this; exact this
  have key := hW.pull_tr z c (tK T 1 L.K K.K hb ≫ eZ.hom) (finite_levelCosets_of_admissible hadm).toFinset
    (fun q => tK T q.1.out L.K K'.K (hq q) ≫ eY.hom) (N - 1) hz
    (by rw [Category.assoc, hZ, towerTransition_comp_structureMap]; exact smoothProjective_levelStructureMap L.sm) hc
    (fun q => by
      rw [Category.assoc, hYZ, ← Category.assoc, towerTransition_comp (hq q) hadm (adm_mul (hq q) hadm),
        levelTransition_eq_transition_one_of_mem (hSg q) _ hb])
    (fun p x hp hx => by
      have hp' : p ≫ yK T L.K = 𝟙 _ := by simp only [Category.assoc] at hp; rwa [hZ, towerTransition_comp_structureMap] at hp
      obtain ⟨P, rfl⟩ := exists_eq_levelSection L.sm p hp'
      have hx' : (x ≫ eY.inv) ≫ tK T g K'.K K.K hadm = levelSection₂ T L.K P ≫ tK T 1 L.K K.K hb := by
        rw [← cancel_mono eZ.hom]; simp only [Category.assoc]; rw [← hYZ, eY.inv_hom_id_assoc, hx]
      have hxs : (x ≫ eY.inv) ≫ yK T K'.K = 𝟙 _ := by
        rw [← towerTransition_comp_structureMap hadm, ← Category.assoc, hx', Category.assoc, towerTransition_comp_structureMap, levelSection_comp_structureMap₂]
      obtain ⟨Q, hQ⟩ := exists_eq_levelSection K'.sm _ hxs
      rw [hQ, levelSection_comp_transition₂, levelSection_comp_transition₂, T.act_one] at hx'
      obtain ⟨a, ha, haQ⟩ := (levelSection_eq_iff₂ K.sm _ _).1 hx'.symm
      have hQ' : Q = T.act P (a * g⁻¹) := by rw [T.act_mul, ← haQ, ← T.act_mul, mul_inv_cancel, T.act_one]
      have hxQ : x = levelSection₂ T K'.K Q ≫ eY.hom := by rw [← hQ, Category.assoc, eY.inv_hom_id, Category.comp_id]
      obtain ⟨⟨k', hk'⟩, hk'e⟩ := QuotientGroup.mk_out_eq_mul K'.K (a * g⁻¹)
      have hmem : ((QuotientGroup.mk (a * g⁻¹) : UnitarySimilitudeGroupType B C ⧸ K'.K)) ∈ (finite_levelCosets_of_admissible hadm).toFinset := by
        rw [Set.Finite.mem_toFinset]; show _ * g ∈ K.K
        rw [hk'e]
        have := K.sm |> fun _ => K.K.mul_mem ha (hadm.2.2 k' hk')
        simpa [mul_assoc] using this
      refine ⟨⟨_, hmem⟩, ?_, ?_⟩
      · show levelSection₂ T L.K P ≫ tK T _ L.K K'.K _ ≫ eY.hom = x
        rw [← Category.assoc, levelSection_comp_transition₂, hxQ, hk'e, T.act_mul, levelSection_act_of_mem₂ K'.sm _ hk', hQ']
      · rintro ⟨q, hqS⟩ hq2
        have hq3 : levelSection₂ T K'.K (T.act P q.out) = levelSection₂ T K'.K Q := by
          rw [← cancel_mono eY.hom, ← hxQ, ← hq2, ← Category.assoc, levelSection_comp_transition₂]
        obtain ⟨k'', hk'', hk''e⟩ := (levelSection_eq_iff₂ K'.sm _ _).1 hq3
        rw [← T.act_mul, hQ'] at hk''e
        have hsm := (cjL g K).sm
        have e2 : a * g⁻¹ = q.out * k'' := act_inj hsm hk''e (by
          rw [show (cjL g K).K = K.K.map (MulAut.conj g).toMonoidHom from rfl, mem_map_conj_iff_inv_mul_mul_mem]
          have h1 : q.out * g ∈ K.K := by rw [Set.Finite.mem_toFinset] at hqS; exact hqS
          have := K.K.mul_mem (K.K.inv_mem ha) (K.K.mul_mem h1 (hadm.2.2 k'' hk''))
          simpa [mul_assoc] using this)
        apply Subtype.ext
        show q = QuotientGroup.mk (a * g⁻¹)
        rw [e2, ← QuotientGroup.out_eq' q]
        exact (QuotientGroup.eq.2 (by simpa using hk'')).symm) i
  have e1 := LinearMap.congr_fun key u
  rw [hW.pull_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e1
  rw [← ofLevel_transitionMap₂ K L hLK, fT, levelTransition_congr rfl (adm_one L.sm K.sm hLK) hb, e1, LinearMap.sum_apply, map_sum,
    ← Finset.sum_coe_sort (finite_levelCosets_of_admissible hadm).toFinset]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [towerRep_ofLevel₂ hW K q.1.out K' L (hq q), hW.pull_comp, LinearMap.comp_apply]
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem trK (hW : WeilCoh W) {K' K : SmallLevel₂ T} (h : Adm T 1 K'.K K.K) (v : LevelCohomology₃ T W i K') :
    ofK T W i K (W.tr (tK T 1 K'.K K.K h) i v) =
      ∑ q ∈ (finite_levelCosets_of_admissible h).toFinset, RR hW K q.out (ofK T W i K' v) := by
  have := trAbs hW (tK T 1 K'.K K.K h) (yK T K.K) (finiteEtale_towerTransition h) (smoothProjective_levelStructureMap K.sm) h (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (i := i) v
  simpa [hW.pull_id] using this

theorem ofLevel_mem_fixedVectors₂ (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) (v : LevelCohomology₃ T W i K) :
    ofK T W i K v ∈ subgroupFixedVectors K.K (RR hW K₀) := by
  rw [subgroupFixedVectors, Representation.mem_invariants]
  intro a
  show RR hW K₀ a.1 (ofK T W i K v) = _
  rw [towerRep_ofLevel₂ hW K₀ a.1 K K (adm_mem K.sm a.2), towerTransition_eq_id_of_mem K.sm a.2, hW.pull_id]; rfl

theorem mem_fix_iff (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) (x : TowerCohomology₂ T W i) :
    x ∈ subgroupFixedVectors K.K (RR hW K₀) ↔ ∀ a ∈ K.K, RR hW K₀ a x = x := by
  rw [subgroupFixedVectors, Representation.mem_invariants]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩

theorem RR_independent_of_level (hW : WeilCoh W) (K₀ K₁ : SmallLevel₂ T) (g : UnitarySimilitudeGroupType B C) : RR hW K₀ (W := W) (i := i) g = RR hW K₁ g := rfl

theorem fix_range (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) (x : TowerCohomology₂ T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀)) :
    ∃ v, x = ofK T W i K v := by
  obtain ⟨K₁, y, rfl⟩ := exists_eq_ofLevel₂ K x
  obtain ⟨K₂, h12, hK2⟩ := exists_ge_ge K₁ K
  have h : Adm T 1 K₂.K K.K := adm_one K₂.sm K.sm hK2
  have e := trK hW h (fT T W i K₁ K₂ h12 y)
  rw [ofLevel_transitionMap₂] at e
  have hfix := (mem_fix_iff hW K₀ K _).1 hx
  have hs : ∀ q ∈ (finite_levelCosets_of_admissible h).toFinset, RR hW K q.out (ofK T W i K₁ y) = ofK T W i K₁ y := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    have : q.out ∈ K.K := by simpa [Sg] using hq
    exact hfix _ this
  rw [Finset.sum_congr rfl hs, Finset.sum_const] at e
  have hne : ((finite_levelCosets_of_admissible h).toFinset.card : ℚ_[l]) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨QuotientGroup.mk 1, ?_⟩
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨k₂, hk₂⟩, he⟩ := QuotientGroup.mk_out_eq_mul K₂.K (1 : UnitarySimilitudeGroupType B C)
    show _ * 1 ∈ K.K
    rw [he]; simpa using hK2 hk₂
  refine ⟨((finite_levelCosets_of_admissible h).toFinset.card : ℚ_[l])⁻¹ • W.tr (tK T 1 K₂.K K.K h) i (fT T W i K₁ K₂ h12 y), ?_⟩
  rw [map_smul, e, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem pull_inj (hW : WeilCoh W) {K K₂ : SmallLevel₂ T} (h : Adm T 1 K₂.K K.K) :
    Function.Injective (W.pull (tK T 1 K₂.K K.K h) i) := by
  have hle : K₂.K ≤ K.K := fun a ha => by simpa using h.2.2 a ha
  have := finIdx K.sm (T.small_isOpen_isCompact _ K₂.sm).1 (H := K₂.K)
  have hm := hW.tr_pull (yK T K.K) (tK T 1 K₂.K K.K h) (N - 1) (Nat.card (K.K ⧸ K₂.K.subgroupOf K.K))
    (smoothProjective_levelStructureMap K.sm) (finiteEtale_towerTransition h) (fun p hp => card_fibre K.sm K₂.sm hle p hp) i
  have hne : (Nat.card (K.K ⧸ K₂.K.subgroupOf K.K) : ℚ_[l]) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  intro a b e
  have ha := LinearMap.congr_fun hm a
  have hb := LinearMap.congr_fun hm b
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at ha hb
  rw [e, hb] at ha
  exact smul_right_injective _ hne ha.symm

theorem ofLevel_injective₂ (hW : WeilCoh W) (K : SmallLevel₂ T) : Function.Injective (ofK T W i K) := by
  have := cohomology_directedSystem (T := T) (W := W) (i := i) hW
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨K₂, h12, hz⟩ := Module.DirectLimit.of.zero_exact hv
  exact pull_inj hW (adm_one K₂.sm K.sm h12) (by rw [map_zero]; exact hz)
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology

theorem galMap_bcMap' {R A : Type} [CommRing R] [CommRing A] {X Y : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R}
    {φ : R →+* A} (σ : A →+* A) (c : X ⟶ Y) (h : c ≫ f' = f) :
    galMap f φ σ ≫ bcMap φ c h = bcMap φ c h ≫ galMap f' φ σ := by
  by_cases hσ : σ.comp φ = φ
  · exact galMap_bcMap σ hσ c h
  · unfold galMap; rw [dif_neg hσ, dif_neg hσ, Category.id_comp, Category.comp_id]

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem gal_pull_levelTransition (hW : WeilCoh W) (g : G) {g' : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (h : Adm T g' K' K)
    (v : W.H (GeometricLevelVariety T K) i) : W.gal (T.f K') (algebraMap k Qb) i g (W.pull (tK T g' K' K h) i v) =
      W.pull (tK T g' K' K h) i (W.gal (T.f K) (algebraMap k Qb) i g v) := by
  unfold Coh.gal; rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hW.pull_comp, ← hW.pull_comp]
  unfold tK; rw [galMap_bcMap']

def rho (hW : WeilCoh W) (g : G) : Module.End ℚ_[l] (TowerCohomology₂ T W i) :=
  Module.DirectLimit.lift ℚ_[l] (SmallLevel₂ T) _ _
    (fun K => ofK T W i K ∘ₗ W.gal (T.f K.K) (algebraMap k Qb) i g) (by
      intro K₁ K₂ h x
      simp only [LinearMap.comp_apply, fT]
      rw [gal_pull_levelTransition hW]; exact ofLevel_transitionMap₂ K₁ K₂ h _)

theorem towerGaloisAction_ofLevel (hW : WeilCoh W) (g : G) (K : SmallLevel₂ T) (v : LevelCohomology₃ T W i K) :
    rho hW g (ofK T W i K v) = ofK T W i K (W.gal (T.f K.K) (algebraMap k Qb) i g v) := by
  unfold rho
  exact Module.DirectLimit.lift_of (R := ℚ_[l]) (ι := SmallLevel₂ T) (G := LevelCohomology₃ T W i) (f := fT T W i) _ _ v

theorem rho_one (hW : WeilCoh W) (K₀ : SmallLevel₂ T) : rho hW (T := T) (W := W) (i := i) 1 = 1 := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
  rw [towerGaloisAction_ofLevel, Coh.gal, coe_one, galMap_id, hW.pull_id]; rfl

theorem rho_mul (hW : WeilCoh W) (K₀ : SmallLevel₂ T) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    rho hW (T := T) (W := W) (i := i) (a * b) = rho hW a * rho hW b := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
  rw [Module.End.mul_apply, towerGaloisAction_ofLevel, towerGaloisAction_ofLevel, towerGaloisAction_ofLevel, Coh.gal, Coh.gal, Coh.gal, coe_mul,
    galMap_comp _ _ (gal_fix ha) (gal_fix hb), hW.pull_comp, LinearMap.comp_apply]

theorem rho_comm (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (g : G) (a : UnitarySimilitudeGroupType B C) :
    rho hW (T := T) (W := W) (i := i) g * RR hW K₀ a = RR hW K₀ a * rho hW g := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
  rw [Module.End.mul_apply, Module.End.mul_apply, towerRep_ofLevel₂ hW K₀ a K (cjL a K) (admissible_conjLevel₂ a K), towerGaloisAction_ofLevel,
    towerGaloisAction_ofLevel, towerRep_ofLevel₂ hW K₀ a K (cjL a K) (admissible_conjLevel₂ a K), gal_pull_levelTransition hW]

def ThK (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) : LevelCohomology₃ T W i K ≃ₗ[ℚ_[l]] subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i)) :=
  LinearEquiv.ofBijective ((ofK T W i K).codRestrict _ (ofLevel_mem_fixedVectors₂ hW K₀ K))
    ⟨fun a b e => ofLevel_injective₂ hW K (congrArg Subtype.val e), fun x => by
      obtain ⟨v, hv⟩ := fix_range hW K₀ K x.1 x.2
      exact ⟨v, Subtype.ext hv.symm⟩⟩

@[simp] theorem levelToFixedVectors_apply (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) (v : LevelCohomology₃ T W i K) :
    (ThK hW K₀ K v : TowerCohomology₂ T W i) = ofK T W i K v := rfl

theorem fd (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) : Module.Finite ℚ_[l] (subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i))) := by
  have := (hW.fin (yK T K.K) (N - 1) (smoothProjective_levelStructureMap K.sm)).1 i
  exact Module.Finite.equiv (ThK hW K₀ K)

theorem top (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (hi : 2 * (N - 1) < i) : Subsingleton (TowerCohomology₂ T W i) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel₂ K₀ x
  obtain ⟨K', v', rfl⟩ := exists_eq_ofLevel₂ K₀ y
  have h1 := (hW.fin (yK T K.K) (N - 1) (smoothProjective_levelStructureMap K.sm)).2 i hi
  have h2 := (hW.fin (yK T K'.K) (N - 1) (smoothProjective_levelStructureMap K'.sm)).2 i hi
  rw [Subsingleton.elim v 0, Subsingleton.elim v' 0, map_zero, map_zero]

theorem cont (hW : WeilCoh W) (K₀ K : SmallLevel₂ T) (x : TowerCohomology₂ T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀))
    (u : Module.Dual ℚ_[l] (TowerCohomology₂ T W i)) : ContinuousOn (fun g => u (rho hW g x)) (Gal k) := by
  obtain ⟨v, rfl⟩ := fix_range hW K₀ K x hx
  simp only [towerGaloisAction_ofLevel]
  exact hW.cont k (T.f K.K) (N - 1) i (T.sp K.K K.sm) v (u ∘ₗ ofK T W i K)
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology

section gen
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {S Y : SmallScheme₃} {fS : S ⟶ Sp k}
  {g : Y ⟶ Sp (LocalizedIntegers w)} {jj : S ⟶ Y}

theorem spectrumMap_comp_localizedIntegers : spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) = spectrumMap₂ (LocalizedIntegers.toQ w) := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem isPullback_geometricGenericFibre (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) :
    IsPullback (pullback.fst fS (spectrumMap₂ (algebraMap k Qb)) ≫ jj) (pullback.snd fS (spectrumMap₂ (algebraMap k Qb))) g
      (spectrumMap₂ (LocalizedIntegers.toQ w)) := by
  rw [← spectrumMap_comp_localizedIntegers]; exact (IsPullback.of_hasPullback _ _).paste_horiz h

def isoGen (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) : bc fS (algebraMap k Qb) ≅ bc g (LocalizedIntegers.toQ w) :=
  (isPullback_geometricGenericFibre h).isoPullback

@[simp] theorem isoGen_fst (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) :
    (isoGen h).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jj := (isPullback_geometricGenericFibre h).isoPullback_hom_fst
@[simp] theorem isoGen_snd (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) :
    (isoGen h).hom ≫ pullback.snd _ _ = pullback.snd _ _ := (isPullback_geometricGenericFibre h).isoPullback_hom_snd

theorem isoGen_gal (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) {σ : G} (hσ : σ ∈ Gal k) :
    (isoGen h).hom ≫ galMap g (LocalizedIntegers.toQ w) σ = galMap fS (algebraMap k Qb) σ ≫ (isoGen h).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, galMap_fst _ (gal_comp_localizedIntegers_toQ hσ), isoGen_fst, Category.assoc, isoGen_fst,
      ← Category.assoc, galMap_fst _ (gal_fix hσ)]
  · rw [Category.assoc, galMap_snd _ (gal_comp_localizedIntegers_toQ hσ), ← Category.assoc, isoGen_snd, Category.assoc,
      isoGen_snd, galMap_snd _ (gal_fix hσ)]
end gen

section lin
variable {l : ℕ} [Fact l.Prime] {W : Coh l}

def pullEq (hW : WeilCoh W) {X Y : SmallScheme₃} (e : X ≅ Y) (i : ℕ) : W.H Y i ≃ₗ[ℚ_[l]] W.H X i :=
  LinearEquiv.ofLinear (W.pull e.hom i) (W.pull e.inv i)
    (by rw [← hW.pull_comp, e.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, e.inv_hom_id, hW.pull_id])

theorem subquotient_transfer_of_injective {V H : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup H] [Module ℚ_[l] H]
    (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (σ : G → Module.End ℚ_[l] H) (U : Submodule ℚ_[l] V)
    (Ψ : H ≃ₗ[ℚ_[l]] U) (hint : ∀ g ∈ Hs, ∀ x, ρ g (Ψ x) = Ψ (σ g x)) {n : ℕ} (r : Rep n (Ql l)) :
    IsSubquotientOfBaseChange Hs ρ U r → SubQ Hs σ r := by
  rintro ⟨A, π, hA, hπ, hst⟩
  let L : TensorProduct ℚ_[l] (Ql l) H →ₗ[Ql l] TensorProduct ℚ_[l] (Ql l) V :=
    (U.subtype ∘ₗ Ψ.toLinearMap).baseChange (Ql l)
  have hL : ∀ g ∈ Hs, ∀ x, L ((σ g).baseChange (Ql l) x) = (ρ g).baseChange (Ql l) (L x) := by
    intro g hg x
    have e : (U.subtype ∘ₗ Ψ.toLinearMap) ∘ₗ σ g = ρ g ∘ₗ (U.subtype ∘ₗ Ψ.toLinearMap) := by
      ext y; simp [hint g hg y]
    simp only [L]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp,
      LinearMap.comp_apply]
  have hrange : ∀ a ∈ A, ∃ x, L x = a := by
    intro a ha
    obtain ⟨y, hy⟩ := hA ha
    refine ⟨Ψ.symm.toLinearMap.baseChange (Ql l) y, ?_⟩
    rw [← hy]; simp only [L]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.comp_assoc]
    congr 2; ext z; simp
  refine ⟨A.comap L, π ∘ₗ L.restrict (fun x hx => hx), ?_, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := hπ y
    obtain ⟨x, hx⟩ := hrange a a.2
    refine ⟨⟨x, show L x ∈ A by rw [hx]; exact a.2⟩, ?_⟩
    simp only [LinearMap.comp_apply]; congr 1; exact Subtype.ext hx
  · intro g hg x
    obtain ⟨h', e'⟩ := hst g hg ⟨L x, x.2⟩
    refine ⟨show L _ ∈ A by rw [hL g hg]; exact h', ?_⟩
    show π ⟨L _, _⟩ = (r g).val.mulVec (π ⟨L x, x.2⟩)
    rw [← e']; congr 1; exact Subtype.ext (hL g hg x)
end lin
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

def eKM (M : Model T E₀ K.K ψ) : GeometricLevelVariety T K.K ≅ bc M.f (LocalizedIntegers.toQ w) := isoGen M.pb

def Th (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) :
    W.H (bc M.f (LocalizedIntegers.toQ w)) i ≃ₗ[ℚ_[l]] subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i)) :=
  (pullEq hW (eKM M) i).trans (ThK hW K₀ K)

theorem Th_apply (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M u : TowerCohomology₂ T W i) = ofK T W i K (W.pull (eKM M).hom i u) := rfl

theorem Th_gal (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {σ : G} (hσ : σ ∈ Gal k)
    (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    rho hW σ (Th hW K₀ M u : TowerCohomology₂ T W i) = Th hW K₀ M (W.gal M.f (LocalizedIntegers.toQ w) i σ u) := by
  rw [Th_apply, Th_apply, towerGaloisAction_ofLevel, Coh.gal, Coh.gal]
  congr 1
  rw [← LinearMap.comp_apply (W.pull _ i) (W.pull _ i), ← hW.pull_comp,
    ← LinearMap.comp_apply (W.pull (eKM M).hom i), ← hW.pull_comp, eKM, isoGen_gal _ hσ]

theorem unr' (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    {g : G} (hg : g ∈ Ine v.P ⊓ Gal k) (x : TowerCohomology₂ T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀)) : rho hW g x = x := by
  obtain ⟨u, hu⟩ := (Th hW K₀ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₀ M u : TowerCohomology₂ T W i) := by rw [hu]
  rw [hx', Th_gal hW K₀ M (Subgroup.mem_inf.1 hg).2, hW.unr k w v M.f (N - 1) i M.sp hl g hg]; rfl

theorem cris' (hW : WeilCoh W) (hC : W.Cris) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (v : Over k w) {n : ℕ}
    (r : Rep n (Ol l)) (hl : (l : Zb) ∈ v.P) (hr : IsRep (loc k v.P) r)
    (hs : IsSubquotientOfBaseChange (loc k v.P) (rho hW (T := T) (W := W) (i := i)) (subgroupFixedVectors K.K (RR hW K₀)) (gen r)) :
    CrisBox (N - 1) k v.P r := by
  refine hC k w v M.f (N - 1) i n r M.sp hl hr ?_
  exact subquotient_transfer_of_injective _ _ _ _ (Th hW K₀ M) (fun g hg u => Th_gal hW K₀ M (Subgroup.mem_inf.1 hg).2 u) _ hs
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology

theorem isoGen_bcMap {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {S S' X X' : SmallScheme₃}
    {fS : S ⟶ Sp k} {fS' : S' ⟶ Sp k} {f : X ⟶ Sp (LocalizedIntegers w)} {g' : X' ⟶ Sp (LocalizedIntegers w)} {jj : S ⟶ X}
    {jj' : S' ⟶ X'} (h : IsPullback jj fS f (spectrumMap₂ (LocalizedIntegers.toK w))) (h' : IsPullback jj' fS' g' (spectrumMap₂ (LocalizedIntegers.toK w)))
    (cc : X' ⟶ X) (hcc : cc ≫ f = g') (t : S' ⟶ S) (ht : t ≫ fS = fS') (e : jj' ≫ cc = t ≫ jj) :
    (isoGen h').hom ≫ bcMap (LocalizedIntegers.toQ w) cc hcc = bcMap (algebraMap k Qb) t ht ≫ (isoGen h).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, ← Category.assoc, isoGen_fst, Category.assoc, e, Category.assoc,
      isoGen_fst]
    rw [← Category.assoc (bcMap _ t ht), bcMap_fst, Category.assoc]
  · rw [Category.assoc, bcMap_snd, isoGen_snd, Category.assoc, isoGen_snd, bcMap_snd]

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

structure HeckeCorrespondenceData (M : Model T E₀ K.K ψ) (g : UnitarySimilitudeGroupType B C) (K' : SmallLevel₂ T) (hle : Adm T 1 K'.K K.K)
    (hadm : Adm T g K'.K K.K) where
  c : IntegralCorrespondence M.f
  j' : T.S K'.K ⟶ c.C
  pb : IsPullback j' (T.f K'.K) c.g (spectrumMap₂ (LocalizedIntegers.toK w))
  h2 : j' ≫ c.c₂ = T.t 1 K'.K K.K hle.1 hle.2.1 hle.2.2 ≫ M.j
  h1 : j' ≫ c.c₁ = T.t g K'.K K.K hadm.1 hadm.2.1 hadm.2.2 ≫ M.j

theorem HeckeCorrespondenceData.genericIso_comp_snd_eq_transition_one {M : Model T E₀ K.K ψ} {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : HeckeCorrespondenceData M g K' hle hadm) :
    (isoGen D.pb).hom ≫ bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂ = tK T 1 K'.K K.K hle ≫ (eKM M).hom :=
  isoGen_bcMap M.pb D.pb _ _ _ _ D.h2
theorem HeckeCorrespondenceData.genericIso_comp_fst_eq_transition {M : Model T E₀ K.K ψ} {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : HeckeCorrespondenceData M g K' hle hadm) :
    (isoGen D.pb).hom ≫ bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁ = tK T g K'.K K.K hadm ≫ (eKM M).hom :=
  isoGen_bcMap M.pb D.pb _ _ _ _ D.h1

theorem HeckeCorrespondenceData.fe1 {M : Model T E₀ K.K ψ} {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : HeckeCorrespondenceData M g K' hle hadm) : IsFiniteEtale (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) := by
  have e : bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁ = (isoGen D.pb).inv ≫ tK T g K'.K K.K hadm ≫ (eKM M).hom := by
    rw [← D.genericIso_comp_fst_eq_transition, Iso.inv_hom_id_assoc]
  have := (finiteEtale_towerTransition hadm).1; have := (finiteEtale_towerTransition hadm).2
  rw [e]; exact ⟨inferInstance, inferInstance⟩

theorem op_formula (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T}
    (hadm : Adm T g K'.K K.K) (hle : Adm T 1 K'.K K.K) (D : HeckeCorrespondenceData M g K' hle hadm) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M (W.op D.c i u) : TowerCohomology₂ T W i) =
      ∑ q ∈ (finite_levelCosets_of_admissible hle).toFinset, RR hW K₀ (q.out * g) (Th hW K₀ M u : TowerCohomology₂ T W i) := by
  rw [Th_apply, Coh.op, LinearMap.comp_apply]
  rw [trAbs hW (bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂) (pullback.snd _ _) D.c.fe (smoothProjective_baseChange _ M.sp) hle
    (isoGen D.pb) (eKM M) (isoGen_snd _) D.genericIso_comp_snd_eq_transition_one]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, D.genericIso_comp_fst_eq_transition, hW.pull_comp, LinearMap.comp_apply,
    ← towerRep_ofLevel₂ hW K g K K' hadm, map_mul, Module.End.mul_apply]; rfl

theorem transposeCorrespondence_eq_sum_cosets (hW : WeilCoh W) (K₀ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T}
    (hadm : Adm T g K'.K K.K) (hle : Adm T 1 K'.K K.K) (D : HeckeCorrespondenceData M g K' hle hadm) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M (W.tr (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) i (W.pull (bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂) i u)) :
      TowerCohomology₂ T W i) = ∑ q ∈ (finite_levelCosets_of_admissible hadm).toFinset, RR hW K₀ q.out (Th hW K₀ M u : TowerCohomology₂ T W i) := by
  rw [Th_apply]
  rw [trAbs hW (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) (pullback.snd _ _) D.fe1 (smoothProjective_baseChange _ M.sp) hadm
    (isoGen D.pb) (eKM M) (isoGen_snd _) D.genericIso_comp_fst_eq_transition]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, D.genericIso_comp_snd_eq_transition_one, hW.pull_comp, LinearMap.comp_apply,
    show W.pull (tK T 1 K'.K K.K hle) i = fT T W i K K' (fun a ha => by simpa using hle.2.2 a ha) from rfl,
    ofLevel_transitionMap₂]; rfl
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K : Subgroup (UnitarySimilitudeGroupType B C)}

def HeckeSupportCosets₂ (φ : UnitarySimilitudeGroupType B C → ℤ) (h : HFn K φ) : Finset (UnitarySimilitudeGroupType B C ⧸ K) := h.2.toFinset
theorem mem_Fs {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (δ : UnitarySimilitudeGroupType B C ⧸ K) : δ ∈ HeckeSupportCosets₂ φ h ↔ φ δ.out ≠ 0 := by
  rw [HeckeSupportCosets₂, Set.Finite.mem_toFinset]; rfl

theorem heckeAction_apply_eq_sum_supportCosets {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (ρ : UnitarySimilitudeGroupType B C →* Module.End ℚ_[l] V) {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (x : V) :
    hk K ρ φ x = ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • ρ δ.out x := by
  unfold hk
  rw [finsum_eq_sum_of_support_subset _ (s := HeckeSupportCosets₂ φ h) ?_, LinearMap.sum_apply]
  · rfl
  · intro δ hδ
    rw [Function.mem_support] at hδ
    rw [Finset.mem_coe, mem_Fs]
    intro h0; exact hδ (by rw [h0, zero_smul])

theorem out_smul (a : UnitarySimilitudeGroupType B C) (δ : UnitarySimilitudeGroupType B C ⧸ K) : ∃ c ∈ K, (a • δ).out = a * δ.out * c := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (a * δ.out)
  refine ⟨c, hc, ?_⟩
  have : a • δ = ((a * δ.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  rw [this, e]

theorem phi_smul {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (δ : UnitarySimilitudeGroupType B C ⧸ K) :
    φ (a • δ).out = φ δ.out := by
  obtain ⟨c, hc, e⟩ := out_smul a δ
  rw [e, (h.1 c hc _).2, (h.1 a ha _).1]

theorem avg {M : Type} [AddCommGroup M] {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (f : UnitarySimilitudeGroupType B C → M)
    (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) :
    ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • f (a * δ.out) = ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • f δ.out := by
  refine Finset.sum_nbij' (a • ·) (a⁻¹ • ·) ?_ ?_ ?_ ?_ ?_
  · intro δ hδ; rw [mem_Fs] at *; rwa [phi_smul h ha]
  · intro δ hδ; rw [mem_Fs] at *; rwa [phi_smul h (K.inv_mem ha)]
  · intro δ _; exact inv_smul_smul a δ
  · intro δ _; exact smul_inv_smul a δ
  · intro δ _
    obtain ⟨c, hc, e⟩ := out_smul a δ
    rw [phi_smul h ha, e, hf _ c hc]

theorem fwd {M : Type} [AddCommGroup M] {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (f : UnitarySimilitudeGroupType B C → M)
    (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) {K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (S : Finset (UnitarySimilitudeGroupType B C ⧸ K₀))
    (hS : ∀ q ∈ S, q.out ∈ K) :
    ∑ q ∈ S, ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • f (q.out * δ.out) = S.card • ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • f δ.out := by
  rw [Finset.sum_congr rfl fun q hq => avg h f hf (hS q hq), Finset.sum_const]

theorem exists_level_le_forall_conj_mem (K : SmallLevel₂ T) (X : Finset (UnitarySimilitudeGroupType B C)) :
    ∃ L : SmallLevel₂ T, L.K ≤ K.K ∧ ∀ x ∈ X, ∀ a ∈ L.K, x⁻¹ * a * x ∈ K.K := by
  have hU : IsOpen (((⨅ x ∈ X, K.K.map (MulAut.conj x).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C))) :
      Set (UnitarySimilitudeGroupType B C)) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => (T.small_isOpen_isCompact _ (T.sm_conj K.K x K.sm)).1
  obtain ⟨L, hL, hs, -⟩ := T.small_cofinal K.K _ K.sm hU
  refine ⟨⟨L, hs⟩, fun x hx => (hL hx).1, fun x hx a ha => ?_⟩
  have h1 : a ∈ (⨅ x ∈ X, K.K.map (MulAut.conj x).toMonoidHom : Subgroup (UnitarySimilitudeGroupType B C)) :=
    (Subgroup.mem_inf.1 (hL ha)).2
  rw [Subgroup.mem_iInf] at h1
  have h2 := h1 x
  rw [Subgroup.mem_iInf] at h2
  exact mem_map_conj_iff_inv_mul_mul_mem.1 (h2 hx)

theorem mem_S1 {K₀ K : Subgroup (UnitarySimilitudeGroupType B C)} {h : Adm T 1 K₀ K} {q : UnitarySimilitudeGroupType B C ⧸ K₀}
    (hq : q ∈ (finite_levelCosets_of_admissible h).toFinset) : q.out ∈ K := by
  rw [Set.Finite.mem_toFinset] at hq; simpa [Sg] using hq
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

structure HeckeCorrespondenceFamily (M : Model T E₀ K.K ψ) (φ : UnitarySimilitudeGroupType B C → ℤ) (h : HFn K.K φ) where
  K₀ : SmallLevel₂ T
  le : Adm T 1 K₀.K K.K
  adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out K₀.K K.K
  D : ∀ δ : HeckeSupportCosets₂ φ h, HeckeCorrespondenceData M δ.1.out K₀ le (adm δ.1 δ.2)

theorem nonempty_heckeCorrespondenceFamily (M : Model T E₀ K.K ψ) (φ : UnitarySimilitudeGroupType B C → ℤ) (h : HFn K.K φ) : Nonempty (HeckeCorrespondenceFamily M φ h) := by
  obtain ⟨L, hLK, hL⟩ := exists_level_le_forall_conj_mem K ((HeckeSupportCosets₂ φ h).image Quotient.out)
  have adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out L.K K.K :=
    fun δ hδ => ⟨L.sm, K.sm, hL _ (Finset.mem_image_of_mem _ hδ)⟩
  refine ⟨⟨L, adm_one L.sm K.sm hLK, adm, fun δ => Classical.choice ?_⟩⟩
  obtain ⟨c, j', hpb, h2, h1⟩ := M.corr δ.1.out L.K L.sm K.sm (adm_one L.sm K.sm hLK).2.2 (adm δ.1 δ.2).2.2
  exact ⟨⟨c, j', hpb, h2, h1⟩⟩

theorem correspondence_eq_card_smul_heckeAction (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ}
    (H : HeckeCorrespondenceFamily M φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomology₂ T W i) =
      (finite_levelCosets_of_admissible H.le).toFinset.card • hk K.K (RR hW K₁) φ (Th hW K₁ M u : TowerCohomology₂ T W i) := by
  set x : TowerCohomology₂ T W i := (Th hW K₁ M u : TowerCohomology₂ T W i)
  have hx : ∀ c ∈ K.K, RR hW K₁ c x = x := (mem_fix_iff hW K₁ K x).1 (Th hW K₁ M u).2
  have e1 : ∀ δ : HeckeSupportCosets₂ φ h, (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomology₂ T W i) =
      ∑ q ∈ (finite_levelCosets_of_admissible H.le).toFinset, RR hW K₁ (q.out * δ.1.out) x :=
    fun δ => op_formula hW K₁ M (H.adm δ.1 δ.2) H.le (H.D δ) u
  simp_rw [e1, Finset.smul_sum]
  rw [Finset.sum_comm, heckeAction_apply_eq_sum_supportCosets]
  rw [Finset.sum_congr rfl fun q _ => (Finset.sum_coe_sort (HeckeSupportCosets₂ φ h)
    (fun δ => φ δ.out • RR hW K₁ (q.out * δ.out) x))]
  exact fwd h (fun y => RR hW K₁ y x) (fun y c hc => by rw [map_mul, Module.End.mul_apply, hx c hc]) _
    (fun q hq => mem_S1 (T := T) (h := H.le) hq)
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

def ptJ {S Y : SmallScheme₃} {fS : S ⟶ Sp k} {g : Y ⟶ Sp (LocalizedIntegers w)} {jj : S ⟶ Y} (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w)))
    (x : Pts fS (algebraMap k Qb)) : Pts g (LocalizedIntegers.toQ w) :=
  ⟨x.1 ≫ jj, by rw [Category.assoc, h.w, ← Category.assoc, x.2, spectrumMap_comp_localizedIntegers]⟩

theorem genericFibrePoint_injective {S Y : SmallScheme₃} {fS : S ⟶ Sp k} {g : Y ⟶ Sp (LocalizedIntegers w)} {jj : S ⟶ Y}
    (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) {x x' : Pts fS (algebraMap k Qb)} (e : ptJ h x = ptJ h x') :
    x = x' := Subtype.ext (h.hom_ext (congrArg Subtype.val e) (by rw [x.2, x'.2]))

theorem exists_eq_genericFibrePoint {S Y : SmallScheme₃} {fS : S ⟶ Sp k} {g : Y ⟶ Sp (LocalizedIntegers w)} {jj : S ⟶ Y}
    (h : IsPullback jj fS g (spectrumMap₂ (LocalizedIntegers.toK w))) (y : Pts g (LocalizedIntegers.toQ w)) : ∃ x, y = ptJ h x := by
  refine ⟨⟨h.lift y.1 (spectrumMap₂ (algebraMap k Qb)) (by rw [y.2, spectrumMap_comp_localizedIntegers]), h.lift_snd _ _ _⟩, ?_⟩
  exact Subtype.ext (h.lift_fst _ _ _).symm

theorem red_K (M : Model T E₀ K.K ψ) (v : Over k w) (p : T.Pt) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K.K) :
    M.red v (T.act p a) = M.red v p := by
  have e : T.pt K.K (T.act p a) = T.pt K.K p := ((T.pt_eq K.K p _ K.sm).2 ⟨a, ha, rfl⟩).symm
  exact red_unique v M.sp.2 (M.red_spec v (T.act p a) (ptJ M.pb (T.pt K.K p)) (by rw [← e]; rfl))
    (M.red_spec v p (ptJ M.pb (T.pt K.K p)) rfl)

theorem red_genericFibrePoint_iff (M : Model T E₀ K.K ψ) (v : Over k w) (p : T.Pt) (z : Pts M.f v.toRes) :
    v.Red (ptJ M.pb (T.pt K.K p)) z ↔ z = M.red v p :=
  ⟨fun hz => red_unique v M.sp.2 hz (M.red_spec v p _ rfl),
    fun hz => hz ▸ M.red_spec v p _ rfl⟩

theorem genericFibrePoint_map_snd {M : Model T E₀ K.K ψ} {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : HeckeCorrespondenceData M g K' hle hadm) (p : T.Pt) : (ptJ D.pb (T.pt K'.K p)).map D.c.c₂ D.c.h₂ = ptJ M.pb (T.pt K.K p) := by
  apply Subtype.ext
  show (T.pt K'.K p).1 ≫ D.j' ≫ D.c.c₂ = (T.pt K.K p).1 ≫ M.j
  rw [D.h2, ← Category.assoc, T.pt_t, T.act_one]

theorem genericFibrePoint_map_fst {M : Model T E₀ K.K ψ} {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : HeckeCorrespondenceData M g K' hle hadm) (p : T.Pt) : (ptJ D.pb (T.pt K'.K p)).map D.c.c₁ D.c.h₁ = ptJ M.pb (T.pt K.K (T.act p g)) := by
  apply Subtype.ext
  show (T.pt K'.K p).1 ≫ D.j' ≫ D.c.c₁ = (T.pt K.K (T.act p g)).1 ≫ M.j
  rw [D.h1, ← Category.assoc, T.pt_t]

set_option maxHeartbeats 1000000 in
theorem cnt_eq (M : Model T E₀ K.K ψ) (v : Over k w) {g : UnitarySimilitudeGroupType B C} {K' : SmallLevel₂ T} (hadm : Adm T g K'.K K.K)
    (hle : Adm T 1 K'.K K.K) (D : HeckeCorrespondenceData M g K' hle hadm) (p : T.Pt) (Tp : Pts M.f v.toRes → Prop) :
    D.c.cnt v (ptJ M.pb (T.pt K.K p)) Tp =
      ((finite_levelCosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g))))).card := by
  unfold IntegralCorrespondence.cnt
  rw [← Nat.card_eq_finsetCard]
  symm
  have hS : ∀ q ∈ (finite_levelCosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g)))),
      q.out ∈ K.K ∧ Tp (M.red v (T.act p (q.out * g))) := fun q hq => by
    rw [Finset.mem_filter] at hq; exact ⟨mem_S1 (T := T) (h := hle) hq.1, hq.2⟩
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨ptJ D.pb (T.pt K'.K (T.act p q.1.out)), ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [genericFibrePoint_map_snd D]
    congr 1; exact ((T.pt_eq K.K p _ K.sm).2 ⟨_, (hS q.1 q.2).1, rfl⟩).symm
  · refine ⟨M.red v (T.act p (q.1.out * g)), ?_, (hS q.1 q.2).2⟩
    rw [genericFibrePoint_map_fst D, red_genericFibrePoint_iff, ← T.act_mul]
  · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ e
    have e' := genericFibrePoint_injective D.pb (congrArg Subtype.val e)
    obtain ⟨c, hc, hce⟩ := (T.pt_eq K'.K _ _ K'.sm).1 e'
    rw [← T.act_mul] at hce
    have hcK : c ∈ K.K := by simpa using hle.2.2 c hc
    have hq : q₂.out = q₁.out * c := act_inj K.sm hce
      (K.K.mul_mem (K.K.inv_mem (hS q₂ h₂).1) (K.K.mul_mem (hS q₁ h₁).1 hcK))
    apply Subtype.ext
    show q₁ = q₂
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    apply QuotientGroup.eq.2
    rw [hq]; simpa using hc
  · rintro ⟨y, hy2, z, hz, hTz⟩
    obtain ⟨x', rfl⟩ := exists_eq_genericFibrePoint D.pb y
    obtain ⟨P, rfl⟩ := T.pt_surj K'.K K'.sm x'
    rw [genericFibrePoint_map_snd D] at hy2
    have hy3 : T.pt K.K p = T.pt K.K P := (genericFibrePoint_injective M.pb hy2).symm
    obtain ⟨a, ha, hPa⟩ := (T.pt_eq K.K p P K.sm).1 hy3
    subst hPa
    rw [genericFibrePoint_map_fst D, red_genericFibrePoint_iff] at hz
    obtain ⟨⟨c₀, hc₀⟩, hce⟩ := QuotientGroup.mk_out_eq_mul K'.K a
    have hc₀K : c₀ ∈ K.K := by simpa using hle.2.2 c₀ hc₀
    have hmem : (QuotientGroup.mk a : UnitarySimilitudeGroupType B C ⧸ K'.K) ∈
        (finite_levelCosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g)))) := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨show _ * 1 ∈ K.K by rw [hce, mul_one]; exact K.K.mul_mem ha hc₀K, ?_⟩
      rw [hce, show a * c₀ * g = a * g * (g⁻¹ * c₀ * g) by group, T.act_mul, red_K M v _ (hadm.2.2 c₀ hc₀),
        T.act_mul, ← hz]
      exact hTz
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    show ptJ D.pb (T.pt K'.K (T.act p (QuotientGroup.mk a : UnitarySimilitudeGroupType B C ⧸ K'.K).out)) = _
    rw [hce, T.act_mul]
    congr 1; exact ((T.pt_eq K'.K _ _ K'.sm).2 ⟨c₀, hc₀, rfl⟩).symm
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

theorem S1_ne {K₀ K : SmallLevel₂ T} (h : Adm T 1 K₀.K K.K) : ((finite_levelCosets_of_admissible h).toFinset.card : ℚ_[l]) ≠ 0 := by
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨QuotientGroup.mk 1, ?_⟩
  rw [Set.Finite.mem_toFinset]
  obtain ⟨⟨k₂, hk₂⟩, he⟩ := QuotientGroup.mk_out_eq_mul K₀.K (1 : UnitarySimilitudeGroupType B C)
  show _ * 1 ∈ K.K
  rw [he]; simpa using h.2.2 k₂ hk₂

theorem heckeAction_mem_towerFixedVectors (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ}
    (H : HeckeCorrespondenceFamily M φ h) (x : TowerCohomology₂ T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) :
    hk K.K (RR hW K₁) φ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) := by
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomology₂ T W i) := by rw [hu]
  have e := correspondence_eq_card_smul_heckeAction hW K₁ M H u
  rw [← hx', ← Nat.cast_smul_eq_nsmul ℚ_[l]] at e
  have hne := S1_ne (l := l) H.le
  have e2 : hk K.K (RR hW K₁) φ x = ((finite_levelCosets_of_admissible H.le).toFinset.card : ℚ_[l])⁻¹ •
      ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomology₂ T W i) := by
    rw [e, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun δ _ =>
    zsmul_mem (Th hW K₁ M (W.op (H.D δ).c i u)).2 _)

theorem rho_stable (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (τ : G) (x : TowerCohomology₂ T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) :
    rho hW τ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) := by
  rw [mem_fix_iff] at *
  intro a ha
  have := LinearMap.congr_fun (rho_comm hW K₁ τ a) x
  rw [Module.End.mul_apply, Module.End.mul_apply, hx a ha] at this
  exact this.symm

theorem finite_cohomology_baseChange_model (hW : WeilCoh W) (M : Model T E₀ K.K ψ) : Module.Finite ℚ_[l] (W.H (bc M.f (LocalizedIntegers.toQ w)) i) :=
  (hW.fin (pullback.snd _ _) (N - 1) (smoothProjective_baseChange _ M.sp)).1 i

theorem card_mul_trace_heckeAction_galois (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ}
    (H : HeckeCorrespondenceFamily M φ h) {τ : G} (hτ : τ ∈ Gal k) :
    ((finite_levelCosets_of_admissible H.le).toFinset.card : ℚ_[l]) *
        trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW τ) =
      ∑ δ : HeckeSupportCosets₂ φ h, (φ δ.1.out : ℚ_[l]) *
        LinearMap.trace ℚ_[l] _ (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i τ) := by
  set A : Module.End ℚ_[l] (TowerCohomology₂ T W i) := hk K.K (RR hW K₁) φ * rho hW τ with hA
  have hst : ∀ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)), A x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) :=
    fun x hx => by
      rw [hA, Module.End.mul_apply]; exact heckeAction_mem_towerFixedVectors hW K₁ M H _ (rho_stable hW K₁ τ x hx)
  have := finite_cohomology_baseChange_model (i := i) hW M
  have := fd (i := i) hW K₁ K
  rw [trOn, dif_pos hst]
  set Bop : Module.End ℚ_[l] (W.H (bc M.f (LocalizedIntegers.toQ w)) i) :=
    ∑ δ : HeckeSupportCosets₂ φ h, (φ δ.1.out : ℚ_[l]) • (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i τ) with hB
  have key : (Th hW K₁ M).conj Bop = ((finite_levelCosets_of_admissible H.le).toFinset.card : ℚ_[l]) • A.restrict hst := by
    apply LinearMap.ext; intro x
    obtain ⟨u, rfl⟩ := (Th hW K₁ M).surjective x
    apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show (Th hW K₁ M (Bop u) : TowerCohomology₂ T W i) = ((finite_levelCosets_of_admissible H.le).toFinset.card : ℚ_[l]) •
      A (Th hW K₁ M u : TowerCohomology₂ T W i)
    rw [hA, Module.End.mul_apply, Th_gal hW K₁ M hτ, Nat.cast_smul_eq_nsmul, ← correspondence_eq_card_smul_heckeAction hW K₁ M H]
    simp only [hB, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
      Submodule.coe_sum, Int.cast_smul_eq_zsmul]
    exact Finset.sum_congr rfl fun δ _ => by rw [map_zsmul]; rfl
  have e := congrArg (LinearMap.trace ℚ_[l] _) key
  rw [LinearMap.trace_conj', map_smul, smul_eq_mul] at e
  rw [← e, hB, map_sum]
  exact Finset.sum_congr rfl fun δ _ => by rw [map_smul, smul_eq_mul]
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology

theorem sum_fin {R : Type} [Field R] [CharZero R] {Z ι : Type} [Fintype ι] (a : ι → ℤ) (c : ι → Z → ℕ)
    (inner : Z → ℤ) (n : ℕ) (hn : n ≠ 0) (hfin : ∀ δ, {z | c δ z ≠ 0}.Finite)
    (hrel : ∀ z, ∑ δ, a δ * (c δ z : ℤ) = n * inner z) :
    ∑ δ, (a δ : R) * ∑ᶠ z, (c δ z : R) = (n : R) * ((∑ᶠ z, inner z : ℤ) : R) := by
  set S : Finset Z := Finset.univ.biUnion fun δ => (hfin δ).toFinset with hS
  have hc : ∀ δ, (∑ᶠ z, (c δ z : R)) = ∑ z ∈ S, (c δ z : R) := fun δ => by
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    rw [Function.mem_support, Nat.cast_ne_zero] at hz
    simp only [hS, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨δ, by simp, hz⟩
  have hi : (∑ᶠ z, inner z) = ∑ z ∈ S, inner z := by
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    rw [Function.mem_support] at hz
    by_contra hzS
    have hz0 : ∀ δ, c δ z = 0 := fun δ => by
      by_contra hne
      exact hzS (by
        simp only [hS, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨δ, by simp, hne⟩)
    have := hrel z
    simp only [hz0, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact hn (by exact_mod_cast h)
    · exact hz h
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm, hi]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have := congrArg (Int.cast : ℤ → R) (hrel z)
  push_cast at this
  exact this

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

theorem cnt_sum (M : Model T E₀ K.K ψ) (v : Over k w) {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ} (H : HeckeCorrespondenceFamily M φ h)
    (p : T.Pt) (Tp : Pts M.f v.toRes → Prop) :
    ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out * (((H.D δ).c.cnt v (ptJ M.pb (T.pt K.K p)) Tp : ℕ) : ℤ) =
      ((finite_levelCosets_of_admissible H.le).toFinset.card : ℤ) *
        ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K.K, if Tp (M.red v (T.act p δ.out)) then φ δ.out else 0 := by
  let f : UnitarySimilitudeGroupType B C → ℤ := fun y => if Tp (M.red v (T.act p y)) then 1 else 0
  have hf : ∀ y, ∀ c ∈ K.K, f (y * c) = f y := fun y c hc => by
    simp only [f]; rw [T.act_mul, red_K M v _ hc]
  have e1 : ∀ δ : HeckeSupportCosets₂ φ h, (((H.D δ).c.cnt v (ptJ M.pb (T.pt K.K p)) Tp : ℕ) : ℤ) =
      ∑ q ∈ (finite_levelCosets_of_admissible H.le).toFinset, f (q.out * δ.1.out) := fun δ => by
    rw [cnt_eq M v (H.adm δ.1 δ.2) H.le (H.D δ) p Tp, Finset.card_filter]; push_cast; rfl
  have e2 : (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K.K, if Tp (M.red v (T.act p δ.out)) then φ δ.out else 0) =
      ∑ δ ∈ HeckeSupportCosets₂ φ h, φ δ.out • f δ.out := by
    rw [finsum_eq_sum_of_support_subset _ (s := HeckeSupportCosets₂ φ h)]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [f]; split_ifs <;> simp
    · intro δ hδ
      rw [Function.mem_support] at hδ
      rw [Finset.mem_coe, mem_Fs]
      intro h0; exact hδ (by simp [h0])
  have h3 := fwd h f hf (finite_levelCosets_of_admissible H.le).toFinset (fun q hq => mem_S1 (T := T) (h := H.le) hq)
  rw [nsmul_eq_mul] at h3
  rw [e2, ← h3]
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_coe_sort (HeckeSupportCosets₂ φ h) (fun δ => φ δ.out • f (q.out * δ.out))]
  rfl

theorem lefschetz_alternating_trace_eventually (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (v : Over k w) {φ : UnitarySimilitudeGroupType B C → ℤ}
    (h : HFn K.K φ) {σ : G} (hl : (l : Zb) ∉ v.P) (hσ : IsFrob k v.P σ) :
    ∀ᶠ r in atTop, ∑ i ∈ Finset.range (2 * (N - 1) + 1), (-1) ^ i *
      trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW (σ⁻¹ ^ r)) =
        (M.fix v φ r : ℚ_[l]) := by
  obtain ⟨H⟩ := nonempty_heckeCorrespondenceFamily M φ h
  let s : Pts M.f v.toRes → Pts M.f (LocalizedIntegers.toQ w) := fun z => ptJ M.pb (T.pt K.K (M.red_surj v z).choose)
  have hs : ∀ z, v.Red (s z) z := fun z => (red_genericFibrePoint_iff M v _ z).2 (M.red_surj v z).choose_spec.symm
  have ev := fun δ : HeckeSupportCosets₂ φ h => hW.lefschetzWeights k w v M.f (N - 1) (H.D δ).c s σ M.sp hl hσ hs
  filter_upwards [Filter.eventually_all.2 ev] with r hr
  have hτ : σ⁻¹ ^ r ∈ Gal k := Subgroup.pow_mem _ (Subgroup.inv_mem _ hσ.1) r
  apply mul_left_cancel₀ (S1_ne (l := l) H.le)
  have hn : (finite_levelCosets_of_admissible H.le).toFinset.card ≠ 0 := fun h0 => S1_ne (l := l) H.le (by simp [h0])
  have key := sum_fin (R := ℚ_[l]) (fun δ : HeckeSupportCosets₂ φ h => φ δ.1.out)
    (fun δ z => (H.D δ).c.cnt v (s z) (fun z' => v.Fr r z' z))
    (fun z => ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K.K, if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0)
    _ hn (fun δ => (hr δ).1)
    (fun z => cnt_sum M v H (M.red_surj v z).choose (fun z' => v.Fr r z' z))
  rw [show (M.fix v φ r : ℤ) = ∑ᶠ z, ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K.K,
      if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0 from rfl, ← key]
  simp_rw [← (fun δ => (hr δ).2)]
  rw [Finset.mul_sum]
  have e3 : ∀ i ∈ Finset.range (2 * (N - 1) + 1), ((finite_levelCosets_of_admissible H.le).toFinset.card : ℚ_[l]) * ((-1) ^ i *
      trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW (σ⁻¹ ^ r))) =
      ∑ δ : HeckeSupportCosets₂ φ h, (φ δ.1.out : ℚ_[l]) * ((-1) ^ i *
        LinearMap.trace ℚ_[l] _ (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i (σ⁻¹ ^ r))) := fun i _ => by
    rw [mul_left_comm, card_mul_trace_heckeAction_galois hW K₁ M H hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [Finset.sum_congr rfl e3, Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => by rw [Finset.mul_sum]
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K K₀ : Subgroup (UnitarySimilitudeGroupType B C)}

def pi (K : Subgroup (UnitarySimilitudeGroupType B C)) (q : UnitarySimilitudeGroupType B C ⧸ K₀) : UnitarySimilitudeGroupType B C ⧸ K := ((q.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K)
def dd (K : Subgroup (UnitarySimilitudeGroupType B C)) (q : UnitarySimilitudeGroupType B C ⧸ K₀) : UnitarySimilitudeGroupType B C ⧸ K := ((q.out⁻¹ : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K)

theorem out_mul_invCoset_out_mem (q : UnitarySimilitudeGroupType B C ⧸ K₀) : q.out * (dd K q).out ∈ K := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ : UnitarySimilitudeGroupType B C)
  rw [dd, e]; simpa using hc

theorem eq_invCoset_of_out_mul_out_mem {q : UnitarySimilitudeGroupType B C ⧸ K₀} {δ : UnitarySimilitudeGroupType B C ⧸ K} (h : q.out * δ.out ∈ K) : δ = dd K q := by
  rw [dd, ← QuotientGroup.out_eq' δ]
  apply QuotientGroup.eq.2
  have := K.inv_mem h
  simpa [mul_inv_rev] using this

theorem heckeFunction_invCoset_out {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (q : UnitarySimilitudeGroupType B C ⧸ K₀) : φ (dd K q).out = φ q.out⁻¹ := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ : UnitarySimilitudeGroupType B C)
  rw [dd, e]; exact (h.1 c hc _).2

theorem phi_pi {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K φ) (q : UnitarySimilitudeGroupType B C ⧸ K₀) : φ (pi K q).out⁻¹ = φ q.out⁻¹ := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out : UnitarySimilitudeGroupType B C)
  rw [pi, e, mul_inv_rev]; exact (h.1 _ (K.inv_mem hc) _).1

theorem F_pi {M : Type} (f : UnitarySimilitudeGroupType B C → M) (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) (q : UnitarySimilitudeGroupType B C ⧸ K₀) :
    f (pi K q).out = f q.out := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out : UnitarySimilitudeGroupType B C)
  rw [pi, e]; exact hf _ _ hc

theorem pi_mk (hle : K₀ ≤ K) (y : UnitarySimilitudeGroupType B C) : pi K ((y : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀) = (y : UnitarySimilitudeGroupType B C ⧸ K) := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ y
  rw [pi, e]
  apply QuotientGroup.eq.2
  simpa using K.inv_mem (hle hc)

theorem card_fib (hle : K₀ ≤ K) (S₁ Q : Finset (UnitarySimilitudeGroupType B C ⧸ K₀)) (hS : ∀ q, q ∈ S₁ ↔ q.out ∈ K)
    (ε : UnitarySimilitudeGroupType B C ⧸ K) (hQ : ∀ q, pi K q = ε → q ∈ Q) :
    (Q.filter (fun q => pi K q = ε)).card = S₁.card := by
  symm
  refine Finset.card_nbij' (fun q' => ((ε.out * q'.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀))
    (fun q => ((ε.out⁻¹ * q.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀)) ?_ ?_ ?_ ?_
  · intro q' hq'
    have hq'K := (hS q').1 hq'
    have hp : pi K ((ε.out * q'.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀) = ε := by
      rw [pi_mk hle, ← QuotientGroup.out_eq' ε]
      apply QuotientGroup.eq.2
      simpa using K.inv_mem hq'K |> fun x => by simpa using K.inv_mem x
    rw [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hQ _ hp, hp⟩
  · intro q hq
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hq
    have h1 : ε.out⁻¹ * q.out ∈ K := by
      have := hq.2
      rw [pi, ← QuotientGroup.out_eq' ε] at this
      have := QuotientGroup.eq.1 this
      simpa using K.inv_mem this
    rw [Finset.mem_coe, hS]
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out⁻¹ * q.out)
    rw [e]; exact K.mul_mem h1 (hle hc)
  · intro q' _
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out * q'.out)
    show ((ε.out⁻¹ * (((ε.out * q'.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀)).out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀) = q'
    rw [e, ← QuotientGroup.out_eq' q']
    apply QuotientGroup.eq.2
    simpa [mul_assoc] using K₀.inv_mem hc |> fun x => by simpa using K₀.inv_mem x
  · intro q _
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out⁻¹ * q.out)
    show ((ε.out * (((ε.out⁻¹ * q.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀)).out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K₀) = q
    rw [e]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.2
    simpa [mul_assoc] using K₀.inv_mem hc
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K K₀ : SmallLevel₂ T}

def InverseSupportCosets₂ {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ} (adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out K₀.K K.K) :
    Finset (UnitarySimilitudeGroupType B C ⧸ K₀.K) :=
  (Finset.univ : Finset (HeckeSupportCosets₂ φ h)).biUnion fun δ => (finite_levelCosets_of_admissible (adm δ.1 δ.2)).toFinset

theorem mem_inverseSupportCosets_iff {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ} (adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out K₀.K K.K)
    (q : UnitarySimilitudeGroupType B C ⧸ K₀.K) : q ∈ InverseSupportCosets₂ adm ↔ φ q.out⁻¹ ≠ 0 := by
  simp only [InverseSupportCosets₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨δ, hδ⟩
    have e := eq_invCoset_of_out_mul_out_mem (K := K.K) (δ := δ.1) (q := q) hδ
    rw [← heckeFunction_invCoset_out h q, ← e]
    exact (mem_Fs h _).1 δ.2
  · intro hq
    exact ⟨⟨dd K.K q, (mem_Fs h _).2 (by rwa [heckeFunction_invCoset_out h])⟩, out_mul_invCoset_out_mem q⟩

theorem heckeFunction_comp_inv₂ {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K.K φ) : HFn K.K (fun g => φ g⁻¹) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · simp only [mul_inv_rev]; exact (h.1 _ (K.K.inv_mem ha) _).2
  · simp only [mul_inv_rev]; exact (h.1 _ (K.K.inv_mem ha) _).1
  · obtain ⟨L, hLK, hL⟩ := exists_level_le_forall_conj_mem K ((HeckeSupportCosets₂ φ h).image Quotient.out)
    have adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out L.K K.K :=
      fun δ hδ => ⟨L.sm, K.sm, hL _ (Finset.mem_image_of_mem _ hδ)⟩
    refine (((InverseSupportCosets₂ adm).image (pi K.K)).finite_toSet).subset fun ε hε => ?_
    rw [Finset.coe_image]
    refine ⟨((ε.out : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ L.K), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_inverseSupportCosets_iff, ← phi_pi h, pi_mk hLK, QuotientGroup.out_eq']
      exact hε
    · rw [pi_mk hLK, QuotientGroup.out_eq']

theorem transp {M : Type} [AddCommGroup M] {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ}
    (adm : ∀ δ ∈ HeckeSupportCosets₂ φ h, Adm T δ.out K₀.K K.K) (hle : Adm T 1 K₀.K K.K) (f : UnitarySimilitudeGroupType B C → M)
    (hf : ∀ y, ∀ c ∈ K.K, f (y * c) = f y) :
    ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • ∑ q ∈ (finite_levelCosets_of_admissible (adm δ.1 δ.2)).toFinset, f q.out =
      (finite_levelCosets_of_admissible hle).toFinset.card • ∑ ε ∈ HeckeSupportCosets₂ (fun g => φ g⁻¹) (heckeFunction_comp_inv₂ h), φ ε.out⁻¹ • f ε.out := by
  have hK : K₀.K ≤ K.K := fun a ha => by simpa using hle.2.2 a ha
  have e1 : ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • ∑ q ∈ (finite_levelCosets_of_admissible (adm δ.1 δ.2)).toFinset, f q.out =
      ∑ q ∈ InverseSupportCosets₂ adm, φ q.out⁻¹ • f q.out := by
    rw [InverseSupportCosets₂, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Set.Finite.mem_toFinset] at hq
      have e := eq_invCoset_of_out_mul_out_mem (K := K.K) (δ := δ.1) (q := q) hq
      rw [← heckeFunction_invCoset_out h q, ← e]
    · intro δ₁ _ δ₂ _ hne
      refine Finset.disjoint_left.2 fun q h₁ h₂ => hne ?_
      rw [Set.Finite.mem_toFinset] at h₁ h₂
      exact Subtype.ext ((eq_invCoset_of_out_mul_out_mem (K := K.K) h₁).trans (eq_invCoset_of_out_mul_out_mem (K := K.K) h₂).symm)
  have e2 : ∑ q ∈ InverseSupportCosets₂ adm, φ q.out⁻¹ • f q.out =
      ∑ q ∈ InverseSupportCosets₂ adm, (fun ε : UnitarySimilitudeGroupType B C ⧸ K.K => φ ε.out⁻¹ • f ε.out) (pi K.K q) :=
    Finset.sum_congr rfl fun q _ => by simp only [phi_pi h q, F_pi f hf q]
  have hm : ∀ q ∈ InverseSupportCosets₂ adm, pi K.K q ∈ HeckeSupportCosets₂ (fun g => φ g⁻¹) (heckeFunction_comp_inv₂ h) := fun q hq => by
    rw [mem_Fs]; show φ (pi K.K q).out⁻¹ ≠ 0
    rw [phi_pi h]; exact (mem_inverseSupportCosets_iff adm q).1 hq
  rw [e1, e2, ← Finset.sum_fiberwise_of_maps_to hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε hε => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ ε.out⁻¹ • f ε.out) (fun q hq => by
    rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const]
  congr 1
  exact card_fib hK _ _ (fun q => by
    rw [Set.Finite.mem_toFinset]; show q.out * 1 ∈ K.K ↔ _; rw [mul_one])
    ε (fun q hq => by
      rw [mem_inverseSupportCosets_iff, ← phi_pi h, hq]; exact (mem_Fs (heckeFunction_comp_inv₂ h) ε).1 hε)

variable [NeZero N] {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {w : Pl k} {ψ : Spl B N w}

theorem transposeCorrespondence_eq_card_smul_heckeAction_inv (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {φ : UnitarySimilitudeGroupType B C → ℤ} {h : HFn K.K φ}
    (H : HeckeCorrespondenceFamily M φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • (Th hW K₁ M (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) i
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) i u)) : TowerCohomology₂ T W i) =
      (finite_levelCosets_of_admissible H.le).toFinset.card • hk K.K (RR hW K₁) (fun g => φ g⁻¹) (Th hW K₁ M u : TowerCohomology₂ T W i) := by
  set x : TowerCohomology₂ T W i := (Th hW K₁ M u : TowerCohomology₂ T W i)
  have hx : ∀ c ∈ K.K, RR hW K₁ c x = x := (mem_fix_iff hW K₁ K x).1 (Th hW K₁ M u).2
  have e1 : ∀ δ : HeckeSupportCosets₂ φ h, (Th hW K₁ M (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) i
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) i u)) : TowerCohomology₂ T W i) =
      ∑ q ∈ (finite_levelCosets_of_admissible (H.adm δ.1 δ.2)).toFinset, RR hW K₁ q.out x :=
    fun δ => transposeCorrespondence_eq_sum_cosets hW K₁ M (H.adm δ.1 δ.2) H.le (H.D δ) u
  simp_rw [e1]
  rw [heckeAction_apply_eq_sum_supportCosets _ (heckeFunction_comp_inv₂ h)]
  exact transp H.adm H.le (fun y => RR hW K₁ y x)
    (fun y c hc => by rw [map_mul, Module.End.mul_apply, hx c hc])
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : SmallLevel₂ T} {w : Pl k} {ψ : Spl B N w}

theorem coe_Th_sum (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) {ι : Type} [Fintype ι] (a : ι → ℤ)
    (y : ι → W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₁ M (∑ δ, a δ • y δ) : TowerCohomology₂ T W i) = ∑ δ, a δ • (Th hW K₁ M (y δ) : TowerCohomology₂ T W i) := by
  rw [map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun δ _ => by rw [map_zsmul]; rfl

theorem eq_zero_of_card {V : Type} [AddCommGroup V] [Module ℚ_[l] V] {K₀ K : SmallLevel₂ T}
    (hle : Adm T 1 K₀.K K.K) (x : V) (h : (finite_levelCosets_of_admissible hle).toFinset.card • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at h
  exact (smul_eq_zero.1 h).resolve_left (S1_ne hle)

theorem heckeAction_eq_zero_of_lt_middleDegree (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    (hA : M.Aff) {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K.K φ) (hK : M.Kills v φ) (hi : i < N - 1) (x : TowerCohomology₂ T W i)
    (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) : hk K.K (RR hW K₁) φ x = 0 := by
  obtain ⟨H⟩ := nonempty_heckeCorrespondenceFamily M φ h
  obtain ⟨U, hU, hUo⟩ := hA v
  have hz := hW.conc k w v M.f (N - 1) U (HeckeSupportCosets₂ φ h) (fun δ => (H.D δ).c) (fun δ => φ δ.1.out) M.sp hl hU
    (fun x z z' hxz hzU => by
      obtain ⟨x₀, rfl⟩ := exists_eq_genericFibrePoint M.pb x
      obtain ⟨p, rfl⟩ := T.pt_surj K.K K.sm x₀
      have hzp : z = M.red v p := (red_genericFibrePoint_iff M v p z).1 hxz
      subst hzp
      rw [cnt_sum M v H p (· = z'), hK p (hUo p hzU) z', mul_zero]) i hi
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomology₂ T W i) := by rw [hu]
  have e := correspondence_eq_card_smul_heckeAction hW K₁ M H u
  rw [← hx', ← coe_Th_sum] at e
  have e0 : ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • W.op (H.D δ).c i u = 0 := by
    have := LinearMap.congr_fun hz u
    simpa [LinearMap.sum_apply] using this
  rw [e0, map_zero] at e
  exact eq_zero_of_card (l := l) H.le _ e.symm

theorem adj_abs {X Y : SmallScheme₃} (b : ∀ {X : SmallScheme₃} (_ : X ⟶ Sp Qb) (i j : ℕ), W.H X i →ₗ[ℚ_[l]] W.H X j →ₗ[ℚ_[l]] ℚ_[l])
    (f : Y ⟶ Sp Qb) (a₁ a₂ : X ⟶ Y) (i j : ℕ) (e : a₁ ≫ f = a₂ ≫ f)
    (h1 : ∀ x y, b f i j x (W.tr a₁ j y) = b (a₁ ≫ f) i j (W.pull a₁ i x) y)
    (h2 : ∀ x y, b f i j (W.tr a₂ i x) y = b (a₂ ≫ f) i j x (W.pull a₂ j y))
    (u : W.H Y i) (y : W.H Y j) :
    b f i j (W.tr a₂ i (W.pull a₁ i u)) y = b f i j u (W.tr a₁ j (W.pull a₂ j y)) := by
  rw [h1, h2, e]

theorem adj_sum {A A' : Type} [AddCommGroup A] [Module ℚ_[l] A] [AddCommGroup A'] [Module ℚ_[l] A']
    (bb : A →ₗ[ℚ_[l]] A' →ₗ[ℚ_[l]] ℚ_[l]) {ι : Type} [Fintype ι] (a : ι → ℤ) (P : ι → A) (Q : ι → A')
    (u : A) (y : A') (h : ∀ δ, bb (P δ) y = bb u (Q δ)) (h0 : ∑ δ, a δ • Q δ = 0) :
    bb (∑ δ, a δ • P δ) y = 0 := by
  have e4 := congrArg (bb u) h0
  rw [map_sum, map_zero] at e4
  simp only [map_zsmul] at e4
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, h]
  exact e4

set_option maxHeartbeats 1000000 in
theorem heckeAction_eq_zero_of_middleDegree_lt (hW : WeilCoh W) (K₁ : SmallLevel₂ T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    (hA : M.Aff) {φ : UnitarySimilitudeGroupType B C → ℤ} (h : HFn K.K φ) (hK' : M.Kills v (fun g => φ g⁻¹))
    (hi : N - 1 < i) (hi2 : i ≤ 2 * (N - 1)) (x : TowerCohomology₂ T W i)
    (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) : hk K.K (RR hW K₁) φ x = 0 := by
  obtain ⟨H⟩ := nonempty_heckeCorrespondenceFamily M φ h
  obtain ⟨b, hb1, hb2⟩ := hW.pd (N - 1)
  have hf : SP (N - 1) (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) := smoothProjective_baseChange _ M.sp
  obtain ⟨j, hij⟩ : ∃ j, i + j = 2 * (N - 1) := ⟨2 * (N - 1) - i, by omega⟩
  have hj : j < N - 1 := by omega
  have hadj : ∀ (δ : HeckeSupportCosets₂ φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) (y : W.H (bc M.f (LocalizedIntegers.toQ w)) j),
      b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j (W.op (H.D δ).c i u) y =
      b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j u
        (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) j
          (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) j y)) := by
    intro δ u y
    have e : bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁ ≫ pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w)) =
        bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂ ≫ pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w)) := by
      rw [bcMap_snd, bcMap_snd]
    exact adj_abs b _ _ _ i j e (hb2 _ _ i j hf (H.D δ).fe1 hij).2 (hb2 _ _ i j hf (H.D δ).c.fe hij).1 u y
  have hT : ∀ y : W.H (bc M.f (LocalizedIntegers.toQ w)) j, ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out •
      W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) j
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) j y) = 0 := by
    intro y
    have e := transposeCorrespondence_eq_card_smul_heckeAction_inv (i := j) hW K₁ M H y
    rw [heckeAction_eq_zero_of_lt_middleDegree hW K₁ M v hl hA (heckeFunction_comp_inv₂ h) hK' hj _ (Th hW K₁ M y).2, smul_zero, ← coe_Th_sum] at e
    exact (Th hW K₁ M).injective (Subtype.ext (by rw [e, map_zero]; rfl))
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomology₂ T W i) := by rw [hu]
  have e0 : ∑ δ : HeckeSupportCosets₂ φ h, φ δ.1.out • W.op (H.D δ).c i u = 0 := by
    refine hb1 _ i j hf hij _ fun y => ?_
    exact adj_sum (b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j) (fun δ : HeckeSupportCosets₂ φ h => φ δ.1.out)
      (fun δ => W.op (H.D δ).c i u) _ u y (fun δ => hadj δ u y) (hT y)
  have e := correspondence_eq_card_smul_heckeAction hW K₁ M H u
  rw [← hx', ← coe_Th_sum, e0, map_zero] at e
  exact eq_zero_of_card (l := l) H.le _ e.symm
end UnitarySimilitudeShimura.ShimuraTowerCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
open ShimuraTowerCohomology

theorem stA : StA := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C I T l _ W hW hC ⟨K₀, hK₀⟩
  let L₀ : SmallLevel₂ T := ⟨K₀, hK₀⟩
  refine ⟨{
    V := fun i => ModuleCat.of ℚ_[l] (TowerCohomology₂ T W i)
    R := fun i => RR hW L₀
    ρ := fun i => rho hW
    hom := fun i => ⟨fun a ha b hb => rho_mul hW L₀ ha hb, rho_one hW L₀⟩
    comm := fun i g _ a => rho_comm hW L₀ g a
    fd := fun i K hK => ShimuraTowerCohomology.fd hW L₀ ⟨K, hK⟩
    top := fun i hi => ShimuraTowerCohomology.top hW L₀ hi
    cont := fun i K hK x hx u => ShimuraTowerCohomology.cont hW L₀ ⟨K, hK⟩ x hx u
    unr := fun K w ψ M v hK hl i g hg x hx => unr' (K := ⟨K, hK⟩) hW L₀ M v hl hg x hx
    towerLefschetz := fun K w ψ M v φ σ hK hl hφ hσ => lefschetz_alternating_trace_eventually (K := ⟨K, hK⟩) hW L₀ M v hφ hl hσ
    conc := fun K w ψ M v φ hK hl hA hφ h1 h2 i hi x hx => by
      rcases lt_or_gt_of_ne hi with h | h
      · exact heckeAction_eq_zero_of_lt_middleDegree (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h1 h x hx
      · by_cases h3 : i ≤ 2 * (N - 1)
        · exact heckeAction_eq_zero_of_middleDegree_lt (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h2 h h3 x hx
        · have := ShimuraTowerCohomology.top (N := N) hW (i := i) L₀ (not_le.1 h3)
          exact Subsingleton.elim _ _
    cris := fun K w ψ M v i n r hK hl hr hs => cris' (K := ⟨K, hK⟩) hW hC L₀ M v r hl hr hs }⟩
end UnitarySimilitudeShimura
end
end
