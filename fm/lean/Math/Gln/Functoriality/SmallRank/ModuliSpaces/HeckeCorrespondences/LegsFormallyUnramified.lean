import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.IsogenyKernelSquareZero
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
open CategoryTheory Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrLegLiftUnique
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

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

section basic
variable {c : Cx} {T : Type} [CommRing T]

theorem lvl_two {u a b : NaiveModuliObject₃ c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X} {θ : Hom a.X b.X} (h : Hom.comp θ φ = φ') (n : ℕ)
    (hφ : Lvl n u a φ) (hφ' : Lvl n u b φ') : Lvl n a b (n • θ) :=
  ⟨fun j => pt_two φ φ' θ h n _ _ _ (hφ.1 j) (hφ'.1 j), fun s => pt_two φ φ' θ h n _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem lvl_one {u a b : NaiveModuliObject₃ c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X} {ψ : Hom u.X a.X} {ψ' : Hom u.X b.X}
    {θ : Hom a.X b.X} (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id a.X)
    (h₂ : Hom.comp ψ' φ' = N • Hom.id b.X) (hφ : Lvl n a u φ) (hφ' : Lvl n b u φ') : Lvl N a b (N • θ) :=
  ⟨fun j => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.1 j) (hφ'.1 j),
    fun s => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem naiveBaseChange_id_of_at [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (A : c.At s x u) :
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

theorem isLinearWithQuasiInverse_of_atPlace [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) {w : c.D.I} {X Y : AbelianSchemeWithAction₂ c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A}
    {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {r : ℕ} {f : Hom X.X Y.X} (h : c.L.AtW w r cX cY f) : IsLinearWithQuasiInverse f :=
  ((hK.atPlace₃ _ _ c.L _ T w X Y Y cX cY cY).2 r f h).1
end basic

variable {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T}
  {I : Ideal T}

theorem red_obj (oa : ObjAt) (I : Ideal T) {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (h : c.At s x u) :
    ∃ (v : NaiveModuliObject₃ c.i (T ⧸ I)) (g : v.X.A ⟶ u.X.A), IsBaseChangeUpToBundles (Ideal.Quotient.mk I) u v g ∧
      c.At ((Ideal.Quotient.mk I).comp s) (spm (Ideal.Quotient.mk I) ≫ x) v := by
  have hf : (spm (Ideal.Quotient.mk I) ≫ x) ≫ c.S.f = spm ((Ideal.Quotient.mk I).comp s) := by
    rw [Category.assoc, (oa c).2.1 T s x u h, ← AbS.specMap_comp₂₈]
  obtain ⟨v, hv⟩ := (oa c).1 _ _ _ hf
  obtain ⟨g, hg⟩ := ((oa c).2.2.1 T _ s _ x u v h).1 hv
  exact ⟨v, g, hg, hv⟩

theorem same_hom {y y' : Sp T ⟶ J.C} {a b a' b' : NaiveModuliObject₃ c.i T} {φ : Hom a.X b.X} {φ' : Hom a'.X b'.X}
    (R : J.Rep s y a b φ) (R' : J.Rep s y' a' b' φ') (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y')
    {v v' : NaiveModuliObject₃ c.i (T ⧸ I)} {g : v.X.A ⟶ a.X.A} {g₂ : v.X.A ⟶ a'.X.A} {h : v'.X.A ⟶ b.X.A} {h₂ : v'.X.A ⟶ b'.X.A}
    (ng : IsBaseChangeUpToBundles (Ideal.Quotient.mk I) a v g) (ng₂ : IsBaseChangeUpToBundles (Ideal.Quotient.mk I) a' v g₂)
    (nh : IsBaseChangeUpToBundles (Ideal.Quotient.mk I) b v' h) (nh₂ : IsBaseChangeUpToBundles (Ideal.Quotient.mk I) b' v' h₂) :
    ∃ φ₀ : Hom v.X v'.X, Hom.m φ₀ ≫ h = g ≫ Hom.m φ ∧ Hom.m φ₀ ≫ h₂ = g₂ ≫ Hom.m φ' ∧
      J.Rep ((Ideal.Quotient.mk I).comp s) (spm (Ideal.Quotient.mk I) ≫ y) v v' φ₀ := by
  obtain ⟨φ₀, e⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ng.1 nh.1 φ
  obtain ⟨φ₁, e'⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ng₂.1 nh₂.1 φ'
  have R₀ := J.bc (Ideal.Quotient.mk I) v v' φ₀ g h R ng nh e
  have R₁ := J.bc (Ideal.Quotient.mk I) v v' φ₁ g₂ h₂ R' ng₂ nh₂ e'
  obtain rfl := (J.eq_iff R₀ R₁).1 hm
  exact ⟨φ₀, e, e', R₀⟩

theorem unit_pow (hl : IsUnit (c.L.l : T)) : IsUnit ((c.L.l ^ (2 * 1) : ℕ) : T) := by
  rw [Nat.cast_pow]
  exact hl.pow _

theorem l_pos : 0 < c.L.l ^ (2 * 1) := pow_pos c.L.prime.pos _

theorem leg_two (oa : ObjAt) (kt : LocalIsogenyCalculus₂) (hI : I * I = ⊥) (hl : IsUnit (c.L.l : T)) {y y' : Sp T ⟶ J.C}
    (hf : (y ≫ J.c₂) ≫ c.S.f = spm s) (h2 : y ≫ J.c₂ = y' ≫ J.c₂)
    (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y') : y = y' := by
  have f₁ : (y ≫ J.c₁) ≫ c.S.f = spm s := by rw [Category.assoc, J.ov, ← Category.assoc]; exact hf
  have f₂ : (y' ≫ J.c₁) ≫ c.S.f = spm s := by rw [Category.assoc, J.ov, ← Category.assoc, ← h2]; exact hf
  obtain ⟨a, ha⟩ := (oa c).1 T s _ hf
  obtain ⟨b, hb⟩ := (oa c).1 T s _ f₁
  obtain ⟨b', hb'⟩ := (oa c).1 T s _ f₂
  obtain ⟨φ, R⟩ := J.ex s y a b ha hb
  obtain ⟨φ', R'⟩ := J.ex s y' a b' (h2 ▸ ha) hb'
  obtain ⟨v, g, ng, -⟩ := red_obj oa I ha
  obtain ⟨v', h, nh, av⟩ := red_obj oa I hb
  obtain ⟨h₂, nh₂⟩ := ((oa c).2.2.1 T _ s _ _ b' v' hb').1 (by
    rw [← Category.assoc, ← hm, Category.assoc]; exact av)
  obtain ⟨φ₀, e₁, e₂, -⟩ := same_hom J R R' hm ng ng nh nh₂
  obtain ⟨A, Lv₁, -⟩ := J.atPlace₃ R
  obtain ⟨A', Lv₂, -⟩ := J.atPlace₃ R'
  obtain ⟨ψ, hψ⟩ := A.qi
  obtain ⟨ψ', hψ'⟩ := A'.qi
  have eq := SpecializationFactorization.eqv_mod kt.dv c.L w hI ng.1 nh.1 nh₂.1 e₁ e₂ (M := c.L.l ^ (2 * 1)) l_pos (unit_pow hl)
    (isLinearWithQuasiInverse_of_atPlace kt A) (isLinearWithQuasiInverse_of_atPlace kt A') ψ hψ ψ' hψ'
  have Pb := ((oa c).2.2.2.1 T s _ b hb).2.2
  have Pb' := ((oa c).2.2.2.1 T s _ b' hb').2.2
  obtain ⟨θ, iθ, lθ, mθ, cθ⟩ := (kt.fw _ _ c.L _ T w 1 c.i.t (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (underlyingSchemeWithAction b') (pcl a) (pcl b) (pcl b') φ φ' c.ht
    Pb Pb').2 A A' (Or.inl eq)
  have lv := lvl_two cθ c.L.l Lv₁ Lv₂
  obtain ⟨-, nθ⟩ := (oa c).2.2.2.2.1 T s _ _ b b' θ 1 hb hb' iθ lθ mθ (by rwa [pow_one])
  have R'' : J.Rep s y' a b φ := rep_tr R' (naiveBaseChange_id_of_at oa (h2 ▸ ha)) nθ (by rw [Category.id_comp, ← cθ]; rfl)
  exact (J.eq_iff R R'').2 rfl

theorem leg_one (oa : ObjAt) (kt : LocalIsogenyCalculus₂) (hI : I * I = ⊥) (hl : IsUnit (c.L.l : T)) {y y' : Sp T ⟶ J.C}
    (hf : (y ≫ J.c₁) ≫ c.S.f = spm s) (h1 : y ≫ J.c₁ = y' ≫ J.c₁)
    (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y') : y = y' := by
  have f₁ : (y ≫ J.c₂) ≫ c.S.f = spm s := by rw [Category.assoc, ← J.ov, ← Category.assoc]; exact hf
  have f₂ : (y' ≫ J.c₂) ≫ c.S.f = spm s := by rw [Category.assoc, ← J.ov, ← Category.assoc, ← h1]; exact hf
  obtain ⟨a, ha⟩ := (oa c).1 T s _ f₁
  obtain ⟨a', ha'⟩ := (oa c).1 T s _ f₂
  obtain ⟨b, hb⟩ := (oa c).1 T s _ hf
  obtain ⟨φ, R⟩ := J.ex s y a b ha hb
  obtain ⟨φ', R'⟩ := J.ex s y' a' b ha' (h1 ▸ hb)
  obtain ⟨v, g, ng, av⟩ := red_obj oa I ha
  obtain ⟨v', h, nh, -⟩ := red_obj oa I hb
  obtain ⟨g₂, ng₂⟩ := ((oa c).2.2.1 T _ s _ _ a' v ha').1 (by
    rw [← Category.assoc, ← hm, Category.assoc]; exact av)
  obtain ⟨φ₀, e₁, e₂, R₀⟩ := same_hom J R R' hm ng ng₂ nh nh
  obtain ⟨A, Lv₁, -⟩ := J.atPlace₃ R
  obtain ⟨A', Lv₂, -⟩ := J.atPlace₃ R'
  obtain ⟨A₀, -, -⟩ := J.atPlace₃ R₀
  obtain ⟨ψ, hψ⟩ := A.qi
  obtain ⟨ψ', hψ'⟩ := A'.qi
  have d₄ := (kt.dv _ _ c.L c.D.g T).2.2.2.1
  obtain ⟨qψ, kψ⟩ := d₄ (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) φ ψ _ l_pos (isLinearWithQuasiInverse_of_atPlace kt A).1 hψ
  obtain ⟨qψ', kψ'⟩ := d₄ (underlyingSchemeWithAction a') (underlyingSchemeWithAction b) φ' ψ' _ l_pos (isLinearWithQuasiInverse_of_atPlace kt A').1 hψ'
  obtain ⟨ψ₀, i₁⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nh.1 ng.1 ψ
  obtain ⟨ψ₁, i₂⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nh.1 ng₂.1 ψ'
  have c₁ : Hom.comp ψ₀ φ₀ = c.L.l ^ (2 * 1) • Hom.id v.X := _root_.UnitaryShimuraModels.IntegralPointsContraction.hom_ext_of_baseChange₂ ng.1 (by
    rw [Hom.comp_m, Category.assoc, i₁, ← Category.assoc, e₁, Category.assoc, ← Hom.comp_m, hψ,
      _root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm ng.1])
  have c₂ : Hom.comp ψ₁ φ₀ = c.L.l ^ (2 * 1) • Hom.id v.X := _root_.UnitaryShimuraModels.IntegralPointsContraction.hom_ext_of_baseChange₂ ng₂.1 (by
    rw [Hom.comp_m, Category.assoc, i₂, ← Category.assoc, e₂, Category.assoc, ← Hom.comp_m, hψ',
      _root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm ng₂.1])
  obtain rfl : ψ₀ = ψ₁ := (((kt.dv _ _ c.L _ _).2.2.2.2.1 (underlyingSchemeWithAction v) (underlyingSchemeWithAction v') (underlyingSchemeWithAction v) φ₀ ψ₀ ψ₁ (isLinearWithQuasiInverse_of_atPlace kt A₀)).1
    (c₁.trans c₂.symm))
  have eq := SpecializationFactorization.eqv_mod kt.dv c.L w hI nh.1 ng.1 ng₂.1 i₁ i₂ (M := c.L.l ^ (2 * 1)) l_pos (unit_pow hl)
    qψ qψ' φ kψ φ' kψ'
  have B := ((kt.atPlace₃ _ _ c.L _ T w (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (underlyingSchemeWithAction b) (pcl a) (pcl b) (pcl b)).2 1 φ A).2.2.2.2.2.1 ψ hψ
  have B' := ((kt.atPlace₃ _ _ c.L _ T w (underlyingSchemeWithAction a') (underlyingSchemeWithAction b) (underlyingSchemeWithAction b) (pcl a') (pcl b) (pcl b)).2 1 φ' A').2.2.2.2.2.1 ψ' hψ'
  have Pa := ((oa c).2.2.2.1 T s _ a ha).2.2
  have Pa' := ((oa c).2.2.2.1 T s _ a' ha').2.2
  obtain ⟨θ, iθ, lθ, mθ, cθ⟩ := (kt.fw _ _ c.L _ T w 1 c.i.t (underlyingSchemeWithAction b) (underlyingSchemeWithAction a) (underlyingSchemeWithAction a') (pcl b) (pcl a) (pcl a') ψ ψ' c.ht
    Pa Pa').2 B B' (Or.inl eq)
  have lv := lvl_one cθ (c.L.l ^ (2 * 1)) c.L.l hψ hψ' Lv₁ Lv₂
  obtain ⟨-, nθ⟩ := (oa c).2.2.2.2.1 T s _ _ a a' θ (2 * 1) ha ha' iθ lθ mθ lv
  have cc : Hom.comp φ' θ = φ := ((kt.dv _ _ c.L _ T).2.2.2.2.1 (underlyingSchemeWithAction b) (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) ψ (Hom.comp φ' θ) φ qψ).1 (by
    rw [Hom.comp_assoc, cθ, kψ', kψ])
  have R'' : J.Rep s y' a b φ := rep_tr R' nθ (naiveBaseChange_id_of_at oa hb) (by
    rw [Category.comp_id, ← cc]; rfl)
  exact (J.eq_iff R R'').2 rfl
end MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrLegLiftUnique
