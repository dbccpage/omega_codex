import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace TopCorrLegsMono

section pts
variable {T : Type} [CommRing T] {g : ℕ} {A B C : AbS T g} {S : SmallScheme₄} {t : S ⟶ Sp T}

theorem pt_two (φ : Hom A B) (φ' : Hom A C) (θ : Hom B C) (h : Hom.comp θ φ = φ') (n : ℕ) (x : A.Pt t) (a : B.Pt t)
    (b : C.Pt t) (ha : Hom.app φ t x = n • a) (hb : Hom.app φ' t x = n • b) : Hom.app (n • θ) t a = n • b := by
  rw [Hom.app_nsmul, ← map_nsmul, ← ha, ← Hom.comp_app, h, hb]

theorem pt_one {U : AbS T g} (φ : Hom A U) (φ' : Hom B U) (ψ : Hom U A) (ψ' : Hom U B) (θ : Hom A B)
    (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id A) (h₂ : Hom.comp ψ' φ' = N • Hom.id B)
    (a : A.Pt t) (b : B.Pt t) (u : U.Pt t) (ha : Hom.app φ t a = n • u) (hb : Hom.app φ' t b = n • u) :
    Hom.app (N • θ) t a = N • b := by
  have e₁ : N • a = Hom.app ψ t (Hom.app φ t a) := by rw [← Hom.comp_app, h₁, Hom.app_nsmul_id]
  have e₂ : N • b = Hom.app ψ' t (Hom.app φ' t b) := by rw [← Hom.comp_app, h₂, Hom.app_nsmul_id]
  rw [Hom.app_nsmul, ← map_nsmul, e₁, e₂, ha, hb, ← Hom.comp_app, h]

end pts

theorem exists_ring {T R : Type} [CommRing T] [CommRing R] (m : Sp T ⟶ Sp R) : ∃ s : R →+* T, spm s = m :=
  ⟨(Spec.preimage m).hom, Spec.map_preimage m⟩

variable {c : Cx} {T : Type} [CommRing T]

theorem lvl_two {u a b : NaiveModuliObject₃ c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X} {θ : Hom a.X b.X} (h : Hom.comp θ φ = φ') (n : ℕ)
    (hφ : Lvl n u a φ) (hφ' : Lvl n u b φ') : Lvl n a b (n • θ) :=
  ⟨fun j => pt_two φ φ' θ h n _ _ _ (hφ.1 j) (hφ'.1 j), fun s => pt_two φ φ' θ h n _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem lvl_one {u a b : NaiveModuliObject₃ c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X} {ψ : Hom u.X a.X} {ψ' : Hom u.X b.X}
    {θ : Hom a.X b.X} (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id a.X)
    (h₂ : Hom.comp ψ' φ' = N • Hom.id b.X) (hφ : Lvl n a u φ) (hφ' : Lvl n b u φ') : Lvl N a b (N • θ) :=
  ⟨fun j => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.1 j) (hφ'.1 j),
    fun s => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem naiveBaseChange_id_self [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (A : c.At s x u) :
    IsBaseChangeUpToBundles (RingHom.id T) u u (𝟙 _) := by
  refine ((hO c).2.2.2.2.1 T s x x u u (Hom.id _) 0 A A (inferInstanceAs (IsIso (𝟙 u.X.A))) (fun b => ?_) ?_ ?_).2
  · rw [Hom.comp_id, Hom.id_comp]
  · intro S t x y
    simp
  · exact ⟨fun j => Hom.app_nsmul_id _ _ _, fun s => Hom.app_nsmul_id _ _ _⟩

theorem rep_tr {w : c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme₂ c w j} [IsNoetherianRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {a b a' b' : NaiveModuliObject₃ c.i T}
    {φ : Hom a.X b.X} {φ' : Hom a'.X b'.X} {ga : a'.X.A ⟶ a.X.A} {gb : b'.X.A ⟶ b.X.A} (h : J.Rep s z a b φ)
    (ha : IsBaseChangeUpToBundles (RingHom.id T) a a' ga) (hb : IsBaseChangeUpToBundles (RingHom.id T) b b' gb) (e : Hom.m φ' ≫ gb = ga ≫ Hom.m φ) :
    J.Rep s z a' b' φ' := by
  have h' := J.bc (RingHom.id T) a' b' φ' ga gb h ha hb e
  have e' : spm (RingHom.id T) = 𝟙 _ := by simp [spm]
  rwa [e', Category.id_comp, RingHom.id_comp] at h'

theorem isLinearWithQuasiInverse_id (X : AbelianSchemeWithAction₂ c.D.O T c.D.g) : IsLinearWithQuasiInverse (Hom.id X.X) :=
  ⟨fun b => by rw [Hom.comp_id, Hom.id_comp], Hom.id X.X, 1, one_pos, by rw [Hom.comp_id, one_smul]⟩

theorem isUnitAtPlace_one₂ (hK : LocalIsogenyCalculus₂) (w : c.D.I) (T : Type) [CommRing T] [IsNoetherianRing T] : c.L.IsUnitAtPlace₂ w 1 :=
  ((hK.dv _ _ c.L c.D.g T).1 w).1

theorem pol_at [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (A : c.At s x u) :
    IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t :=
  ((hO c).2.2.2.1 T s x u A).2.2

section kit
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) {w : c.D.I}
include hK

theorem isLinearWithQuasiInverse_of_isogenyAtPlace {X Y : AbelianSchemeWithAction₂ c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {r : ℕ}
    {f : Hom X.X Y.X} (h : c.L.AtW w r cX cY f) : IsLinearWithQuasiInverse f :=
  ((hK.atPlace₃ _ _ c.L c.D.g T w X Y Y cX cY cY).2 r f h).1

theorem dividesAt_trans₂ {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h₁ : IsLinearWithQuasiInverse f₁) (h₂ : IsLinearWithQuasiInverse f₂) (h₃ : IsOrderLinearHom X.i Y₃.i f₃) (a : c.L.DividesAtPlace₂ w f₁ f₂) (b : c.L.DividesAtPlace₂ w f₂ f₃) : c.L.DividesAtPlace₂ w f₁ f₃ := by
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w
  exact (H X Y₁ Y₃ f₁ f₃ h₁ h₃).1.2 fun A _ _ x hx =>
    (H X Y₂ Y₃ f₂ f₃ h₂ h₃).1.1 b A x ((H X Y₁ Y₂ f₁ f₂ h₁ h₂.1).1.1 a A x hx)

theorem dividesAt_of_comp_eq {X Y₁ Y₂ : AbelianSchemeWithAction₂ c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ρ : Hom Y₁.X Y₂.X)
    (h : Hom.comp ρ f₁ = f₂) : c.L.DividesAtPlace₂ w f₁ f₂ :=
  ⟨1, ρ, isUnitAtPlace_one₂ hK w T, by rw [map_one, ← h]; exact Hom.comp_id _⟩

theorem eqv_zero {X Y₁ Y₂ : AbelianSchemeWithAction₂ c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : IsLinearWithQuasiInverse f₁) (h₂ : IsLinearWithQuasiInverse f₂)
    (a : c.L.DividesAtPlace₂ w f₁ (Hom.id X.X)) (b : c.L.DividesAtPlace₂ w f₂ (Hom.id X.X)) : c.L.Eqv w f₁ f₂ :=
  ⟨dividesAt_trans₂ hK h₁ (isLinearWithQuasiInverse_id X) h₂.1 a (dividesAt_of_comp_eq (Y₁ := X) hK f₂ (Hom.comp_id _)),
    dividesAt_trans₂ hK h₂ (isLinearWithQuasiInverse_id X) h₁.1 b (dividesAt_of_comp_eq (Y₁ := X) hK f₁ (Hom.comp_id _))⟩

theorem isLinearWithQuasiInverse_mul (w : c.D.I) (X : AbelianSchemeWithAction₂ c.D.O T c.D.g) (cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (r : ℕ) : IsLinearWithQuasiInverse (c.L.mul X r) :=
  isLinearWithQuasiInverse_of_isogenyAtPlace hK ((hK.atPlace₃ _ _ c.L c.D.g T w X X X cX cX cX).1 r)

theorem dividesAt_id_of_type_four [IsLocalRing T] {X Y : AbelianSchemeWithAction₂ c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom X.X Y.X} (ty : c.L.IsHeckeTypeIsogeny w 4 cX cY f) : c.L.DividesAtPlace₂ w f (Hom.id X.X) :=
  ((hK.dg _ _ c.L c.D.g T w X Y Y f (isLinearWithQuasiInverse_of_isogenyAtPlace hK ty.toAtW)).2.2.2.2.1).1 ty.dg

variable (hH : Height)
include hH

theorem degree_mul_two_eq_eight [IsLocalRing T] (X : AbelianSchemeWithAction₂ c.D.O T c.D.g) (cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) : c.L.HasDegreeAtPlace w (c.L.mul X 2) 8 := by
  have h₁ : c.L.HasDegreeAtPlace w (c.L.mul X 1) 4 := hH _ _ c.L c.D.g T w X c.D.g_pos c.D.rk
  have q := isLinearWithQuasiInverse_mul hK w X cX 1
  have h := (hK.dg _ _ c.L c.D.g T w X X X (c.L.mul X 1) q).2.2.1 (c.L.mul X 1) 4 4 q h₁ h₁
  have e : Hom.comp (c.L.mul X 1) (c.L.mul X 1) = c.L.mul X 2 := by
    rw [SplitPlaceIdempotents₂.mul, SplitPlaceIdempotents₂.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.id_comp, smul_smul, pow_two, pow_one]
  rwa [e] at h

theorem quasi [IsLocalRing T] {X Y : AbelianSchemeWithAction₂ c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom X.X Y.X} (ty : c.L.IsHeckeTypeIsogeny w 4 cX cY f) : ∃ ψ : Hom Y.X X.X, Hom.comp ψ f = c.L.mul X 2 ∧
      Hom.comp f ψ = c.L.mul Y 2 ∧ c.L.AtW w 1 cY cX ψ ∧ c.L.Eqv w ψ (c.L.mul Y 2) := by
  obtain ⟨ψ, hψ⟩ := ty.qi
  have hq := isLinearWithQuasiInverse_of_isogenyAtPlace hK ty.toAtW
  have ha := ((hK.atPlace₃ _ _ c.L c.D.g T w X Y X cX cY cX).2 1 f ty.toAtW).2.2.2.2.2.1 ψ hψ
  have hq' := isLinearWithQuasiInverse_of_isogenyAtPlace hK ha
  have hc := ((hK.dv _ _ c.L c.D.g T).2.2.2.1 X Y f ψ (c.L.l ^ (2 * 1)) (pow_pos c.L.prime.pos _) hq.1 hψ).2
  refine ⟨ψ, hψ, hc, ha, ?_⟩
  have dv : c.L.DividesAtPlace₂ w ψ (c.L.mul Y 2) := dividesAt_of_comp_eq hK f hc
  obtain ⟨d, hd⟩ := (hK.dg _ _ c.L c.D.g T w Y X X ψ hq').1
  have h0 : c.L.HasDegreeAtPlace w f 0 := ty.dg
  have hs := (hK.dg _ _ c.L c.D.g T w X Y X f hq).2.2.1 ψ 0 d hq' h0 hd
  rw [hψ] at hs
  have e8 := (hK.dg _ _ c.L c.D.g T w X X X (c.L.mul X 2) (isLinearWithQuasiInverse_mul hK w X cX 2)).2.1 _ _ hs (degree_mul_two_eq_eight hK hH X cX)
  have e8' : d = 8 := by omega
  subst e8'
  exact ⟨dv, ((hK.dg _ _ c.L c.D.g T w Y X Y ψ hq').2.2.2.1 _ 8 8 (isLinearWithQuasiInverse_mul hK w Y cY 2) hd
    (degree_mul_two_eq_eight hK hH Y cY) dv).2 rfl⟩

variable (hO : ObjAt) {j : ℕ} [IsLocalRing T]
include hO

omit hH in
theorem leg_two {J : HeckeCorrespondenceScheme₂ c w 4} {s : c.O₀ →+* T} {z z' : Sp T ⟶ J.C} {u a b : NaiveModuliObject₃ c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X}
    (h : J.Rep s z u a φ) (h' : J.Rep s z' u b φ') : z = z' := by
  have A := J.at₂ h
  have B := J.at₁ h
  have B' := J.at₁ h'
  obtain ⟨ty, lv⟩ := J.typ h
  obtain ⟨ty', lv'⟩ := J.typ h'
  have q := isLinearWithQuasiInverse_of_isogenyAtPlace hK ty.toAtW
  have q' := isLinearWithQuasiInverse_of_isogenyAtPlace hK ty'.toAtW
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hK.fw _ _ c.L c.D.g T w 1 c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (pcl u) (pcl a) (pcl b) φ φ' c.ht
    (pol_at hO B) (pol_at hO B')).2 ty.toAtW ty'.toAtW
      (Or.inl (eqv_zero hK q q' (dividesAt_id_of_type_four hK ty) (dividesAt_id_of_type_four hK ty')))
  have lvv := lvl_two tc (c.L.l ^ 1) (by rwa [pow_one]) (by rwa [pow_one])
  obtain ⟨-, nb⟩ := (hO c).2.2.2.2.1 T s _ _ a b θ 1 B B' ti tl tm lvv
  exact (J.eq_iff h (rep_tr h' (naiveBaseChange_id_self hO A) nb (by rw [Category.id_comp, ← tc]; rfl))).2 rfl

theorem leg_one {J : HeckeCorrespondenceScheme₂ c w 4} {s : c.O₀ →+* T} {z z' : Sp T ⟶ J.C} {u a b : NaiveModuliObject₃ c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X}
    (h : J.Rep s z a u φ) (h' : J.Rep s z' b u φ') : z = z' := by
  have A := J.at₁ h
  have B := J.at₂ h
  have B' := J.at₂ h'
  obtain ⟨ty, lv⟩ := J.typ h
  obtain ⟨ty', lv'⟩ := J.typ h'
  obtain ⟨ψ, e₁, e₂, ha, hv⟩ := quasi hK hH ty
  obtain ⟨ψ', e₁', e₂', ha', hv'⟩ := quasi hK hH ty'
  have q := isLinearWithQuasiInverse_of_isogenyAtPlace hK ha
  have q' := isLinearWithQuasiInverse_of_isogenyAtPlace hK ha'
  have qm := isLinearWithQuasiInverse_mul hK w (underlyingSchemeWithAction u) (pcl u) 2
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hK.fw _ _ c.L c.D.g T w 1 c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (pcl u) (pcl a) (pcl b) ψ ψ' c.ht
    (pol_at hO B) (pol_at hO B')).2 ha ha'
      (Or.inl ⟨dividesAt_trans₂ hK q qm q'.1 hv.1 hv'.2, dividesAt_trans₂ hK q' qm q.1 hv'.1 hv.2⟩)
  have lvv := lvl_one tc (c.L.l ^ 2) c.L.l e₁ e₁' lv lv'
  obtain ⟨-, nb⟩ := (hO c).2.2.2.2.1 T s _ _ a b θ 2 B B' ti tl tm lvv
  have ec : Hom.comp φ' θ = φ := ((hK.dv _ _ c.L c.D.g T).2.2.2.2.1 (underlyingSchemeWithAction u) (underlyingSchemeWithAction a) (underlyingSchemeWithAction u) ψ _ _ q).1 (by
    rw [Hom.comp_assoc, tc]; exact e₂'.trans e₂.symm)
  exact (J.eq_iff h (rep_tr h' nb (naiveBaseChange_id_self hO A) (by rw [Category.comp_id, ← ec]; rfl))).2 rfl

end kit

theorem mono_legs (hK : LocalIsogenyCalculus₂) (hH : Height) (hO : ObjAt) (hc : HeckeCorrLegsProper) {w : c.D.I} (J : HeckeCorrespondenceScheme₂ c w 4) : Mono J.c₁ ∧ Mono J.c₂ := by
  obtain ⟨p₁, p₂⟩ := hc c w 4 J
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.D.g c.S.f
  have : IsLocallyNoetherian c.S.X := LocallyOfFiniteType.isLocallyNoetherian c.S.f
  refine ⟨etCount.1 _ _ J.c₁ fun T _ _ _ z z' e => ?_, etCount.1 _ _ J.c₂ fun T _ _ _ z z' e => ?_⟩
  · obtain ⟨s, hs⟩ := exists_ring ((z ≫ J.c₁) ≫ c.S.f)
    have a₂ : (z ≫ J.c₂) ≫ c.S.f = spm s := by rw [hs, Category.assoc, Category.assoc, J.ov]
    have b₂ : (z' ≫ J.c₂) ≫ c.S.f = spm s := by rw [hs, e, Category.assoc, Category.assoc, J.ov]
    obtain ⟨u, U⟩ := (hO c).1 T s _ hs.symm
    obtain ⟨a, A⟩ := (hO c).1 T s _ a₂
    obtain ⟨b, B⟩ := (hO c).1 T s _ b₂
    obtain ⟨φ, h⟩ := J.ex s z a u A U
    obtain ⟨φ', h'⟩ := J.ex s z' b u B (e ▸ U)
    exact leg_one hK hH hO h h'
  · obtain ⟨s, hs⟩ := exists_ring ((z ≫ J.c₂) ≫ c.S.f)
    have a₁ : (z ≫ J.c₁) ≫ c.S.f = spm s := by rw [hs, Category.assoc, Category.assoc, J.ov]
    have b₁ : (z' ≫ J.c₁) ≫ c.S.f = spm s := by rw [hs, e, Category.assoc, Category.assoc, J.ov]
    obtain ⟨u, U⟩ := (hO c).1 T s _ hs.symm
    obtain ⟨a, A⟩ := (hO c).1 T s _ a₁
    obtain ⟨b, B⟩ := (hO c).1 T s _ b₁
    obtain ⟨φ, h⟩ := J.ex s z u a U A
    obtain ⟨φ', h'⟩ := J.ex s z' u b (e ▸ U) B
    exact leg_two hK hO h h'

end TopCorrLegsMono
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace TopCorrIsoOfDense

theorem exists_central {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {l : ℕ} (h : DegOne v l) :
    ∃ δ : LocalGL4 v, δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 4 := by
  have hv := h.2
  have h0 : (l : DefiniteUnitaryGroup.Ew E v) ≠ 0 := by
    intro e
    rw [e, map_zero] at hv
    exact WithZero.coe_ne_zero (Eq.symm hv)
  have hI : ∀ a b, Valued.v ((1 : LocalGL4 v).val a b) ≤ 1 := fun a b => by
    by_cases e : a = b <;> simp [e]
  have hI' : ∀ a b, Valued.v ((1 : LocalGL4 v)⁻¹.val a b) ≤ 1 := by simpa using hI
  refine ⟨Units.map (Matrix.scalar (Fin 4)).toMonoidHom (Units.mk0 _ h0), 1, ⟨hI, hI'⟩, 1, ⟨hI, hI'⟩, _, hv, ?_⟩
  show Matrix.scalar (Fin 4) (l : DefiniteUnitaryGroup.Ew E v) = (1 : Matrix _ _ _) * Matrix.diagonal _ * 1
  rw [mul_one, one_mul, Matrix.scalar_apply]
  congr 1
  funext a
  exact (if_pos a.2).symm

theorem iso_of_dense {X C : SmallScheme₄} (a : C ⟶ X) [IsClosedImmersion a] [IsReduced X] (P : X → Prop)
    (hd : ∀ x, ∃ y, y ⤳ x ∧ P y) (h : ∀ y, P y → y ∈ Set.range a) : IsIso a := by
  have hs : Surjective a := ⟨fun x => by
    obtain ⟨y, hy, hP⟩ := hd x
    exact hy.mem_closed a.isClosedEmbedding.isClosed_range (h y hP)⟩
  exact isIso_of_isClosedImmersion_of_surjective a

theorem exists_geom {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R) (y : X) (hy : (f.base y).asIdeal = ⊥) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : R →+* Ω) (x : Sp Ω ⟶ X), x ≫ f = spm s ∧ Function.Injective s ∧
      y ∈ Set.range x := by
  let κ := X.residueField y
  let Ω := AlgebraicClosure κ
  let x : Sp Ω ⟶ X := spm (algebraMap κ Ω) ≫ X.fromSpecResidueField y
  have hx : ∀ q, x q = y := fun q => by
    simp only [x, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  obtain ⟨s, hs⟩ := TopCorrLegsMono.exists_ring (x ≫ f)
  let q : ↥(Sp Ω) := closedPoint Ω
  refine ⟨Ω, inferInstance, inferInstance, s, x, hs.symm, ?_, ⟨q, hx _⟩⟩
  have h₁ : (x ≫ f) q = f y := by
    rw [Scheme.Hom.comp_apply]
    exact congrArg f (hx _)
  rw [← hs] at h₁
  have e : (spm s q).asIdeal = RingHom.ker s := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := Ω)]
    rfl
  rw [RingHom.injective_iff_ker_eq_bot, ← e, h₁]
  exact hy

section
variable {c : Cx} {w : c.D.I} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem eq_of_markedPoint_of_level {s : c.O₀ →+* Ω} (hs : IsUnit ((s.comp c.s₀) c.D.dis)) {p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {u : NaiveModuliObject₃ c.i Ω}
    {x y : Sp Ω ⟶ c.S.X} (hp : IsImageAtLevel₃ c.i p u) (A : c.At s x u) (h : c.IsImageOfInfiniteLevelPoint s p y) : y = x := by
  obtain ⟨u', L, A'⟩ := h
  have hi : u'.Iso u := ((Done.levelStructureCalculus_holds₃ c.k c.D Ω (s.comp c.s₀) c.i hs).2.2 p p u' u L hp).2
    ⟨1, one_mem _, (Done.relCalc c.k c.D Ω (s.comp c.s₀)).1 p⟩
  have : Mono c.S.c := by have := c.S.cl; infer_instance
  rw [← cancel_mono c.S.c]
  exact A'.trans (((c.S.pt_iff s u' u).2 hi).trans A.symm)

theorem pt_in (hP : HeckeCorrGeometricPoints) (hO : ObjAt) (J : HeckeCorrespondenceScheme₂ c w 4) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
    (lw : LocalDataAtPlace₂ c.D c.L w v) (s : c.O₀ →+* Ω) (hi : Function.Injective s) (x : Sp Ω ⟶ c.S.X) (hx : x ≫ c.S.f = spm s) :
    (∃ z, z ≫ J.c₁ = x) ∧ ∃ z, z ≫ J.c₂ = x := by
  obtain ⟨u, A⟩ := (hO c).1 Ω s x hx
  have hu : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  have ad : u.Adm (s.comp c.s₀) := (c.S.adm s u hi).1 ⟨x, A⟩
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds₃ c.k c.D Ω (s.comp c.s₀) c.i hu).1 u).1 ad
  obtain ⟨δ, hδ⟩ := exists_central lw.deg
  have H := hP c w 4 J E v lw Ω s (by norm_num) le_rfl hi δ hδ
  obtain ⟨p', r⟩ := Done.act c.k c.D Ω (s.comp c.s₀) p (lw.inc δ) hu
  obtain ⟨p'', r'⟩ := Done.act c.k c.D Ω (s.comp c.s₀) p (lw.inc δ)⁻¹ hu
  have r'' : Rel (lw.inc δ) p'' p := by
    have := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.1 _ _ _ r'
    rwa [inv_inv] at this
  obtain ⟨z, hz, -⟩ := H.1 p p' r
  obtain ⟨z', hz', -⟩ := H.1 p'' p r''
  exact ⟨⟨z', eq_of_markedPoint_of_level hu hp A (H.2.1 z' p'' p hz').2⟩, ⟨z, eq_of_markedPoint_of_level hu hp A (H.2.1 z p p' hz).1⟩⟩

end
end TopCorrIsoOfDense

theorem heckeCorrTopLegsIso_of_proper (hP : HeckeCorrGeometricPoints) (hc : HeckeCorrLegsProper) (hO : ObjAt) (hK : LocalIsogenyCalculus₂) (hH : Height) : HeckeCorrTopLegsIso := by
  intro c w J E _ _ v lw
  obtain ⟨m₁, m₂⟩ := TopCorrLegsMono.mono_legs hK hH hO hc J
  obtain ⟨p₁, p₂⟩ := hc c w 4 J
  have i₁ : IsClosedImmersion J.c₁ := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨p₁, m₁⟩
  have i₂ : IsClosedImmersion J.c₂ := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨p₂, m₂⟩
  have : IsReduced c.S.X := c.S.red
  have : Flat c.S.f := c.S.flat
  have hd := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 c.S.X _ c.S.f _ _
    (IsPullback.of_hasPullback c.S.f (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1
  have key : ∀ y : c.S.X, (c.S.f.base y).asIdeal = ⊥ → y ∈ Set.range J.c₁ ∧ y ∈ Set.range J.c₂ := fun y hy => by
    obtain ⟨Ω, _, _, s, x, hx, hi, q, rfl⟩ := TopCorrIsoOfDense.exists_geom c.S.f y hy
    have : CharZero Ω := charZero_of_injective_ringHom hi
    obtain ⟨⟨z₁, e₁⟩, z₂, e₂⟩ := TopCorrIsoOfDense.pt_in hP hO J lw s hi x hx
    exact ⟨⟨z₁ q, by rw [← e₁, Scheme.Hom.comp_apply]⟩, ⟨z₂ q, by rw [← e₂, Scheme.Hom.comp_apply]⟩⟩
  exact ⟨TopCorrIsoOfDense.iso_of_dense J.c₁ _ hd fun y h => (key y h).1, TopCorrIsoOfDense.iso_of_dense J.c₂ _ hd fun y h => (key y h).2⟩

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace IdempotentKernelIdeal
open TopCorrLegsMono

section ob
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)

theorem e_idem (w : W) : ∃ b : O, (1 - L.e w) ^ 1 * L.e w = (L.l : O) * b := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have hd : (L.l : O) ∣ ∑ w' ∈ Finset.univ.erase w, L.e w * L.e w' := Finset.dvd_sum fun w' h => by
    obtain ⟨b', e⟩ := L.e_orth w w' (Finset.ne_of_mem_erase h).symm
    exact ⟨b', e⟩
  obtain ⟨B, hB⟩ := hd
  have h1 : L.e w * ∑ w', L.e w' = L.e w * L.e w + ∑ w' ∈ Finset.univ.erase w, L.e w * L.e w' := by
    rw [Finset.mul_sum, Finset.add_sum_erase _ (fun w' => L.e w * L.e w') (Finset.mem_univ w)]
  rw [hb, hB] at h1
  exact ⟨B - b * L.e w, by linear_combination h1⟩

variable {R : Type} [CommRing R] {g : ℕ} {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem act_mul (X : AbelianSchemeWithAction₂ O R g) (a b : O) (x : X.X.Pt t) : orderActionOnPoints X.i a (orderActionOnPoints X.i b x) = orderActionOnPoints X.i (a * b) x := by
  show Hom.app (End.h (X.i a)) t (Hom.app (End.h (X.i b)) t x) = Hom.app (End.h (X.i (a * b))) t x
  rw [map_mul]
  exact (Hom.comp_app _ _ t x).symm

theorem act_nat (X : AbelianSchemeWithAction₂ O R g) (n : ℕ) (x : X.X.Pt t) : orderActionOnPoints X.i (n : O) x = n • x := by
  show Hom.app (End.h (X.i (n : O))) t x = n • x
  rw [map_natCast, ← nsmul_one n]
  exact Hom.app_nsmul_id n t x

theorem act_zero (X : AbelianSchemeWithAction₂ O R g) (a : O) : orderActionOnPoints X.i a (0 : X.X.Pt t) = 0 :=
  map_zero (Hom.app (End.h (X.i a)) t)

theorem primary_idempotent_act_of_torsion (X : AbelianSchemeWithAction₂ O R g) (w : W) (x : X.X.Pt t) (h : L.l • x = 0) : L.IsPrimaryPoint₂ X w (orderActionOnPoints X.i (L.e w) x) := by
  obtain ⟨b, hb⟩ := e_idem L w
  have h0 : orderActionOnPoints X.i ((L.l : O) * b) x = 0 := by
    rw [mul_comm, ← act_mul, act_nat, h, act_zero]
  refine ⟨1, ?_, ?_⟩
  · rw [pow_one, ← act_nat X, act_mul, mul_comm, ← act_mul, act_nat, h, act_zero]
  · rw [act_mul, hb, h0]
end ob

variable {c : Cx} {T : Type} [CommRing T]

abbrev restrictToPlace₂ (w : c.D.I) {X : AbelianSchemeWithAction₂ c.D.O T c.D.g} {Y : AbS T c.D.g} (φ : Hom X.X Y) : Hom X.X Y :=
  Hom.comp φ (End.h (X.i (c.L.e w)))

theorem linear_restrictToPlace {w : c.D.I} {X Y : AbelianSchemeWithAction₂ c.D.O T c.D.g} {φ : Hom X.X Y.X} (h : IsOrderLinearHom X.i Y.i φ) :
    IsOrderLinearHom X.i Y.i (restrictToPlace₂ (c := c) w φ) := fun b => by
  have e : Hom.comp (End.h (X.i (c.L.e w))) (End.h (X.i b)) = Hom.comp (End.h (X.i b)) (End.h (X.i (c.L.e w))) := by
    show X.i (c.L.e w) * X.i b = X.i b * X.i (c.L.e w)
    rw [← map_mul, ← map_mul, mul_comm]
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, h b, Hom.comp_assoc]

section kit
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) {w : c.D.I} {X X' Y : AbelianSchemeWithAction₂ c.D.O T c.D.g}
include hK

theorem dividesAt_of_kills {F : Hom X.X X'.X} {φ : Hom X.X Y.X} (hF : IsLinearWithQuasiInverse F) (hφ : IsOrderLinearHom X.i Y.i φ)
    (h : Kills F (restrictToPlace₂ (c := c) w φ)) : c.L.DividesAtPlace₂ w F φ := by
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w X X' Y F (restrictToPlace₂ (c := c) w φ) hF (linear_restrictToPlace hφ)
  obtain ⟨b, ρ, hb, e⟩ := H.1.2 fun A _ _ x hx => ⟨h A x hx.1, hx.2⟩
  have U := (hK.dv _ _ c.L c.D.g T).1 w
  refine ⟨c.L.e w * b, ρ, U.2.2.1 _ _ U.2.1 hb, ?_⟩
  rw [← e, Hom.comp_assoc]
  congr 1
  rw [map_mul]
  rfl

theorem kills_of_dividesAt {F : Hom X.X X'.X} {V : Hom X'.X X.X} {φ : Hom X.X Y.X} (hF : IsLinearWithQuasiInverse F) (hφ : IsOrderLinearHom X.i Y.i φ)
    (hV : Hom.comp V F = c.L.mul X 1) (h : c.L.DividesAtPlace₂ w F φ) : Kills F (restrictToPlace₂ (c := c) w φ) := by
  intro A _ _ x hx
  have hl : c.L.l • x = 0 := by
    have e := Hom.comp_app V F _ x
    rw [hV, hx, map_zero, SplitPlaceIdempotents₂.mul, Hom.app_nsmul_id, pow_one] at e
    exact e
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w X X' Y F φ hF hφ
  have hy : Hom.app F _ (orderActionOnPoints X.i (c.L.e w) x) = 0 := by
    have e := congrArg (fun q => Hom.app q _ x) (hF.1 (c.L.e w))
    simp only [Hom.comp_app] at e
    rw [e, hx, map_zero]
  rw [Hom.comp_app]
  exact (H.1.1 h A _ ⟨hy, primary_idempotent_act_of_torsion c.L X w x hl⟩).1
end kit

section rep
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) (hO : ObjAt) {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j)
include hK hO

theorem rep_ex (hl : (c.L.l : T) = 0) (s : c.O₀ →+* T) (z : Sp T ⟶ J.C) (hz : (z ≫ J.c₂) ≫ c.S.f = spm s) :
    ∃ (u u' : NaiveModuliObject₃ c.i T) (φ : Hom u.X u'.X) (X' : AbelianSchemeWithAction₂ c.D.O T c.D.g) (_ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X'), J.Rep s z u u' φ := by
  have h₁ : (z ≫ J.c₁) ≫ c.S.f = spm s := by rw [← hz, Category.assoc, Category.assoc, J.ov]
  obtain ⟨u, U⟩ := (hO c).1 T s _ hz
  obtain ⟨u', U'⟩ := (hO c).1 T s _ h₁
  obtain ⟨φ, R⟩ := J.ex s z u u' U U'
  obtain ⟨X', ⟨τ⟩⟩ := (hK.tw _ _ c.L c.D.g T hl).1 1 (underlyingSchemeWithAction u)
  exact ⟨u, u', φ, X', τ, R⟩

theorem kill_ideal (hl : (c.L.l : T) = 0) {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X}
    (R : J.Rep s z u u' φ) {X' : AbelianSchemeWithAction₂ c.D.O T c.D.g} (τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X') :
    ∃ I : Ideal T, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A) (v v' : NaiveModuliObject₃ c.i A) (φ' : Hom v.X v'.X)
      (Y' : AbelianSchemeWithAction₂ c.D.O A c.D.g) (τ' : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction v) Y'), J.Rep (σ.comp s) (spm σ ≫ z) v v' φ' →
      (Kills τ'.F (restrictToPlace₂ (c := c) (X := underlyingSchemeWithAction v) w φ') ↔ I ≤ RingHom.ker σ) := by
  obtain ⟨hi, -⟩ := _root_.UnitaryShimuraModels.isogOf_holds T c.D.g u.X X'.X τ.F τ.V (c.L.l ^ 1) (pow_pos c.L.prime.pos _) τ.VF
  obtain ⟨I, hI⟩ := (killsKernelIsClosed_holds₂ T c.D.g u.X X'.X u'.X τ.F (restrictToPlace₂ (c := c) (X := underlyingSchemeWithAction u) w φ)).1 hi
  refine ⟨I, fun A _ _ σ v v' φ' Y' τ' R' => ?_⟩
  have hlA : (c.L.l : A) = 0 := by rw [← map_natCast σ, hl, map_zero]
  obtain ⟨g, hg⟩ := ((hO c).2.2.1 T A s σ _ u v (J.at₂ R)).1 (by
    have := J.at₂ R'
    rwa [Category.assoc] at this)
  obtain ⟨g', hg'⟩ := ((hO c).2.2.1 T A s σ _ u' v' (J.at₁ R)).1 (by
    have := J.at₁ R'
    rwa [Category.assoc] at this)
  obtain ⟨φ₂, e⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hg.1 hg'.1 φ
  obtain rfl : φ₂ = φ' := (J.eq_iff (J.bc σ v v' φ₂ g g' R hg hg' e) R').1 rfl
  obtain ⟨X'', a', hX⟩ := (hK.bc _ _ c.L c.D.g T A σ).1 X'
  have ob : IsActionBaseChange₂ σ (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) g := ⟨hg.1, hg.2.1⟩
  obtain ⟨e', he, -, hF, -⟩ := ((hK.bc _ _ c.L c.D.g T A σ).2 (underlyingSchemeWithAction u) X' X' (underlyingSchemeWithAction v) X'' X'' g a' a' ob hX hX).2.1 hl 1 τ Y' τ'
  refine hI A σ v.X Y'.X v'.X g e' g' τ'.F _ hg.1 he.bc hg'.1 hF ?_
  simp only [Hom.comp_m, Category.assoc, e]
  rw [← Category.assoc, hg.2.1, Category.assoc]
end rep

def KillsFrobeniusKernel {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) (z : Sp T ⟶ J.C) : Prop :=
  ∀ (s : c.O₀ →+* T) (u u' : NaiveModuliObject₃ c.i T) (φ : Hom u.X u'.X), J.Rep s z u u' φ → ∀ (X' : AbelianSchemeWithAction₂ c.D.O T c.D.g)
    (τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X'), Kills τ.F (restrictToPlace₂ (c := c) (X := underlyingSchemeWithAction u) w φ)

theorem ring_inj {A B : Type} [CommRing A] [CommRing B] {s s' : A →+* B} (e : spm s = spm s') : s = s' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem s_uniq (hO : ObjAt) {w : c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme₂ c w j} {z : Sp T ⟶ J.C} {s s' : c.O₀ →+* T} {u u' v v' : NaiveModuliObject₃ c.i T}
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (R : J.Rep s z u u' φ) (R' : J.Rep s' z v v' φ') : s = s' :=
  ring_inj (((hO c).2.1 T s _ u (J.at₂ R)).symm.trans ((hO c).2.1 T s' _ v (J.at₂ R')))

section kq
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) (hO : ObjAt) {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j)
include hK hO

theorem killsFrobeniusKernel_of_twist (hl : (c.L.l : T) = 0) {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X}
    (R : J.Rep s z u u' φ) {X' : AbelianSchemeWithAction₂ c.D.O T c.D.g} (τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X')
    (h : Kills τ.F (restrictToPlace₂ (c := c) (X := underlyingSchemeWithAction u) w φ)) : KillsFrobeniusKernel J z := by
  obtain ⟨I, hI⟩ := kill_ideal hK hO J hl R τ
  have e : ∀ {s' : c.O₀ →+* T} {v v' : NaiveModuliObject₃ c.i T} {φ' : Hom v.X v'.X}, J.Rep s' z v v' φ' →
      J.Rep ((RingHom.id T).comp s') (spm (RingHom.id T) ≫ z) v v' φ' := fun R' => by
    rwa [AbS.specMap_id₁₀, Category.id_comp, RingHom.id_comp]
  intro s' v v' φ' R' Y' τ'
  obtain rfl := s_uniq hO R R'
  exact (hI T (RingHom.id T) v v' φ' Y' τ' (e R')).2 ((hI T (RingHom.id T) u u' φ X' τ (e R)).1 h)

theorem exists_ideal_killsFrobeniusKernel_iff (hl : (c.L.l : T) = 0) (s : c.O₀ →+* T) (z : Sp T ⟶ J.C) (hz : (z ≫ J.c₂) ≫ c.S.f = spm s) :
    ∃ I : Ideal T, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), KillsFrobeniusKernel J (spm σ ≫ z) ↔ I ≤ RingHom.ker σ := by
  obtain ⟨u, u', φ, X', τ, R⟩ := rep_ex hK hO J hl s z hz
  obtain ⟨I, hI⟩ := kill_ideal hK hO J hl R τ
  refine ⟨I, fun A _ _ σ => ?_⟩
  have hlA : (c.L.l : A) = 0 := by rw [← map_natCast σ, hl, map_zero]
  have hzA : ((spm σ ≫ z) ≫ J.c₂) ≫ c.S.f = spm (σ.comp s) := by
    rw [AbS.specMap_comp₂₈, ← hz]
    simp only [Category.assoc]
  obtain ⟨v, v', φ', Y', τ', R'⟩ := rep_ex hK hO J hlA _ _ hzA
  refine ⟨fun h => (hI A σ v v' φ' Y' τ' R').1 (h _ v v' φ' R' Y' τ'), fun h s' b b' ψ R₂ Z τ₂ => ?_⟩
  obtain rfl := s_uniq hO R' R₂
  exact (hI A σ b b' ψ Z τ₂ R₂).2 h
end kq
end IdempotentKernelIdeal
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
