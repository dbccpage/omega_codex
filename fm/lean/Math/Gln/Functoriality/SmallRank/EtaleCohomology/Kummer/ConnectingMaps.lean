import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.GaloisExtensionSpec
section
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
open CochainComplex in
theorem kap_shift_desc (S : ShortComplex (CochainComplex A ℤ)) (m : ℤ) :
    (mappingCone.shiftIso S.f m).hom ≫ mappingCone.descShortComplex (S.map (CategoryTheory.shiftFunctor _ m)) =
      (mappingCone.descShortComplex S)⟦m⟧' := by
  rw [← Iso.eq_inv_comp]
  ext p
  simp [mappingCone.ext_from_iff _ (p + 1) _ rfl, mappingCone.shiftIso, HomComplex.Cochain.shift_v']
  exact ⟨mappingCone.inl_v_descShortComplex_f (S.map (CategoryTheory.shiftFunctor _ m)) _ _ _,
    mappingCone.inr_f_descShortComplex_f (S.map (CategoryTheory.shiftFunctor _ m)) p⟩
variable [HasDerivedCategory A] [HasDerivedCategory B]
open DerivedCategory in
theorem kap_δ_shift {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) (m : ℤ)
    (hS' : (S.map (shiftFunctor _ m)).ShortExact) :
    triangleOfSESδ hS' ≫ ((Q.commShiftIso m).hom.app S.X₁)⟦(1 : ℤ)⟧' = m.negOnePow • (Q.commShiftIso m).hom.app S.X₃ ≫
      (triangleOfSESδ hS)⟦m⟧' ≫ (shiftFunctorComm _ 1 m).hom.app _ := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  have h3 := (CochainComplex.mappingCone.shiftTriangleIso S.f m).hom.comm₃
  dsimp [CochainComplex.mappingCone.shiftTriangleIso] at h3
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h3
  rw [← cancel_epi (Q.map (CochainComplex.mappingCone.descShortComplex (S.map (shiftFunctor _ m)))),
    ← cancel_epi (Q.map (CochainComplex.mappingCone.shiftIso S.f m).hom)]
  erw [descShortComplex_triangleOfSESδ_assoc]
  rw [← Q.map_comp_assoc, ← Q.map_comp_assoc, kap_shift_desc]
  erw [← h3]
  rw [Linear.comp_units_smul, Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc,
    descShortComplex_triangleOfSESδ]
  rw [Functor.map_units_smul, Linear.units_smul_comp, Q.map_comp, Functor.map_shiftFunctorComm_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.commShiftIso_hom_naturality_assoc, Functor.map_comp]
  simp [← Functor.map_comp]
omit [HasDerivedCategory A] [HasDerivedCategory B] in
structure kap_Dat (A : Type*) [Category* A] [Abelian A] where
  P : A ⥤ A
  R : A ⥤ A
  [aP : P.Additive]
  [aQ : R.Additive]
  a : ∀ F, F ⟶ P.obj F
  q : ∀ F, P.obj F ⟶ R.obj F
  c : ∀ F, F ⟶ R.obj F
  an : ∀ {F G} (f : F ⟶ G), a F ≫ P.map f = f ≫ a G
  qn : ∀ {F G} (f : F ⟶ G), q F ≫ R.map f = P.map f ≫ q G
  cn : ∀ {F G} (f : F ⟶ G), c F ≫ R.map f = f ≫ c G
  w : ∀ F, a F ≫ q F = 0
  ex : ∀ F, (ShortComplex.mk (a F) (q F) (w F)).ShortExact
attribute [instance] kap_Dat.aP kap_Dat.aQ
namespace kap_Dat
open DerivedCategory
variable (d : kap_Dat A) (d' : kap_Dat B)
abbrev MiddleComplexFunctor := d.P.mapHomologicalComplex (ComplexShape.up ℤ)
abbrev QuotientComplexFunctor := d.R.mapHomologicalComplex (ComplexShape.up ℤ)
@[simps] def aC (K : CochainComplex A ℤ) : K ⟶ d.MiddleComplexFunctor.obj K where
  f i := d.a (K.X i)
  comm' i j _ := d.an _
@[simps] def qC (K : CochainComplex A ℤ) : d.MiddleComplexFunctor.obj K ⟶ d.QuotientComplexFunctor.obj K where
  f i := d.q (K.X i)
  comm' i j _ := d.qn _
@[simps] def cC (K : CochainComplex A ℤ) : K ⟶ d.QuotientComplexFunctor.obj K where
  f i := d.c (K.X i)
  comm' i j _ := d.cn _
@[simps] def S (K : CochainComplex A ℤ) : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (d.aC K) (d.qC K) (by ext i; exact d.w _)
omit [HasDerivedCategory A] in
theorem hS (K : CochainComplex A ℤ) : (d.S K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => d.ex (K.X i)
def δ (K : CochainComplex A ℤ) : Q.obj K ⟶ (Q.obj K)⟦(1 : ℤ)⟧ := Q.map (d.cC K) ≫ triangleOfSESδ (d.hS K)
theorem δ_nat {K L : CochainComplex A ℤ} (f : K ⟶ L) : Q.map f ≫ d.δ L = d.δ K ≫ (Q.map f)⟦(1 : ℤ)⟧' := by
  have := triangleOfSESδ_naturality (d.hS K) (d.hS L)
    { τ₁ := f, τ₂ := d.MiddleComplexFunctor.map f, τ₃ := d.QuotientComplexFunctor.map f
      comm₁₂ := by ext i; exact (d.an _).symm
      comm₂₃ := by ext i; exact (d.qn _).symm }
  dsimp at this
  have e : d.cC K ≫ d.QuotientComplexFunctor.map f = f ≫ d.cC L := by ext i; exact d.cn _
  rw [δ, δ, Category.assoc, this, ← Q.map_comp_assoc, ← Q.map_comp_assoc, e]
def κN : 𝟭 (DerivedCategory A) ⟶ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (Q ⋙ 𝟭 _)
    (Q ⋙ shiftFunctor _ (1 : ℤ)) _ _ { app := d.δ, naturality := fun _ _ f => d.δ_nat f }
def κ (K : DerivedCategory A) : K ⟶ K⟦(1 : ℤ)⟧ := d.κN.app K
theorem κ_nat {K L : DerivedCategory A} (f : K ⟶ L) : f ≫ d.κ L = d.κ K ≫ f⟦(1 : ℤ)⟧' := d.κN.naturality f
theorem κ_Q (K : CochainComplex A ℤ) : d.κ (Q.obj K) = d.δ K := by
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  simp
theorem κ_shift (K : DerivedCategory A) (m : ℤ) :
    d.κ (K⟦m⟧) = m.negOnePow • (d.κ K)⟦m⟧' ≫ (shiftFunctorComm _ 1 m).hom.app K := by
  obtain ⟨K₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Q : _ ⥤ DerivedCategory A)) K
  rw [← cancel_epi (e.hom⟦m⟧'), κ_nat, Linear.comp_units_smul, ← Functor.map_comp_assoc, κ_nat,
    Functor.map_comp_assoc]
  erw [(shiftFunctorComm _ 1 m).hom.naturality]
  dsimp only [Functor.comp_map]
  rw [← Category.assoc, ← Linear.units_smul_comp]
  congr 1
  have hS' : ((d.S K₀).map (shiftFunctor _ m)).ShortExact := (d.hS K₀).map_of_exact _
  have h1 := kap_δ_shift (d.hS K₀) m hS'
  have h2 := triangleOfSESδ_naturality (d.hS (K₀⟦m⟧)) hS'
    { τ₁ := 𝟙 _, τ₂ := (d.MiddleComplexFunctor.commShiftIso m).hom.app K₀, τ₃ := (d.QuotientComplexFunctor.commShiftIso m).hom.app K₀
      comm₁₂ := by ext i; simp [Functor.mapHomologicalComplex_commShiftIso_eq]
      comm₂₃ := by ext i; simp [Functor.mapHomologicalComplex_commShiftIso_eq] }
  dsimp at h1 h2
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h2
  have e : d.cC (K₀⟦m⟧) ≫ (d.QuotientComplexFunctor.commShiftIso m).hom.app K₀ = (d.cC K₀)⟦m⟧' := by
    ext i; simp [Functor.mapHomologicalComplex_commShiftIso_eq]
  rw [← cancel_epi ((Q.commShiftIso m).hom.app K₀)]
  erw [κ_nat, κ_Q, κ_Q]
  rw [δ, δ, h2, Category.assoc, Category.assoc, h1,
    ← Q.map_comp_assoc, e]
  simp
theorem κ_comp {K L : DerivedCategory A} {m : ℤ} (φ : ShiftedHom L K m) :
    φ.comp (d.κ K : ShiftedHom K K (1 : ℤ)) (add_comm 1 m) = m.negOnePow • ShiftedHom.comp (d.κ L : ShiftedHom L L (1 : ℤ)) φ rfl := by
  dsimp only [ShiftedHom.comp]
  rw [← Category.assoc (d.κ L), ← κ_nat, κ_shift, shiftFunctorComm_eq _ 1 m (m + 1) (add_comm 1 m)]
  simp [smul_smul]
theorem κ_zero (r : ∀ F, d.P.obj F ⟶ F) (rn : ∀ {F G} (f : F ⟶ G), r F ≫ f = d.P.map f ≫ r G)
    (h : ∀ F, d.a F ≫ r F = 𝟙 F) (K : DerivedCategory A) : d.κ K = 0 := by
  obtain ⟨K₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Q : _ ⥤ DerivedCategory A)) K
  rw [← cancel_epi e.hom, κ_nat, κ_Q, δ]
  let r' : d.MiddleComplexFunctor.obj K₀ ⟶ K₀ := { f i := r _, comm' i j _ := rn _ }
  have e1 : d.aC K₀ ≫ r' = 𝟙 _ := by ext i; exact h _
  have : Mono (triangleOfSES (d.hS K₀)).mor₁ :=
    (SplitMono.mk (f := Q.map (d.aC K₀)) (Q.map r') (by rw [← Q.map_comp, e1, Q.map_id])).mono
  have h0 : triangleOfSESδ (d.hS K₀) = 0 :=
    Triangle.mor₃_eq_zero_of_mono₁ _ (triangleOfSES_distinguished (d.hS K₀)) this
  simp [h0]
theorem κ_smul (c' : ∀ F, F ⟶ d.R.obj F) (cn') (k : ℕ) (h : ∀ F, d.c F = k • c' F) (K : DerivedCategory A) :
    d.κ K = k • κ { d with c := c', cn := cn' } K := by
  obtain ⟨K₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Q : _ ⥤ DerivedCategory A)) K
  rw [← cancel_epi e.hom, Preadditive.comp_nsmul, κ_nat, κ_nat, κ_Q, κ_Q, δ, δ]
  have : d.cC K₀ = k • cC { d with c := c', cn := cn' } K₀ := by ext i; exact h _
  rw [this, Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.nsmul_comp]
variable (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
theorem κ_map (θ : ∀ F, G.obj (d.P.obj F) ⟶ d'.P.obj (G.obj F)) (η : ∀ F, G.obj (d.R.obj F) ⟶ d'.R.obj (G.obj F))
    (θn : ∀ {F F'} (f : F ⟶ F'), θ F ≫ d'.P.map (G.map f) = G.map (d.P.map f) ≫ θ F')
    (ηn : ∀ {F F'} (f : F ⟶ F'), η F ≫ d'.R.map (G.map f) = G.map (d.R.map f) ≫ η F')
    (ha : ∀ F, G.map (d.a F) ≫ θ F = d'.a _) (hq : ∀ F, G.map (d.q F) ≫ η F = θ F ≫ d'.q _)
    (hc : ∀ F, G.map (d.c F) ≫ η F = d'.c _) (K : DerivedCategory A) :
    ShiftedHom.map (d.κ K : ShiftedHom K K (1 : ℤ)) G.mapDerivedCategory = d'.κ (G.mapDerivedCategory.obj K) := by
  obtain ⟨K₀, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (Q : _ ⥤ DerivedCategory A)) K
  dsimp only [ShiftedHom.map]
  rw [← cancel_epi (G.mapDerivedCategory.map e.hom), κ_nat, ← Functor.map_comp_assoc, κ_nat,
    Functor.map_comp_assoc, Functor.commShiftIso_hom_naturality, ← Category.assoc]
  congr 1
  have h1 := map_triangleOfSESδ G (d.hS K₀)
  let η' : (G.mapHomologicalComplex _).obj (d.QuotientComplexFunctor.obj K₀) ⟶ d'.QuotientComplexFunctor.obj ((G.mapHomologicalComplex _).obj K₀) :=
    { f i := η _, comm' i j _ := ηn _ }
  have h2 := triangleOfSESδ_naturality ((d.hS K₀).map_of_exact (G.mapHomologicalComplex _))
    (d'.hS ((G.mapHomologicalComplex _).obj K₀))
    { τ₁ := 𝟙 _, τ₂ := { f i := θ _, comm' i j _ := θn _ }, τ₃ := η'
      comm₁₂ := by ext i; exact (Category.id_comp _).trans (ha _).symm
      comm₂₃ := by ext i; exact (hq _).symm }
  dsimp at h1 h2
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h2
  have e : (G.mapHomologicalComplex _).map (d.cC K₀) ≫ η' = d'.cC _ := by ext i; exact hc _
  rw [← cancel_epi (G.mapDerivedCategoryFactors.inv.app K₀)]
  erw [κ_nat, κ_Q, κ_Q]
  rw [δ, δ, Functor.map_comp, h1, h2, ← e]
  simp [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
omit [HasDerivedCategory B] in
theorem κ_single (F : A) : d.κ ((singleFunctor A 0).obj F) = (singleFunctor A 0).map (d.c F) ≫ (d.ex F).singleδ := by
  let s := HomologicalComplex.single A (ComplexShape.up ℤ) 0
  have hS' := (d.ex F).map_of_exact s
  have h1 : (d.ex F).singleδ = triangleOfSESδ hS' := by
    dsimp [ShortComplex.ShortExact.singleδ]
    skip
  have key : ∀ (T : A ⥤ A) [T.Additive] (x : ∀ F, F ⟶ T.obj F) (xn : ∀ {F G} (f : F ⟶ G), x F ≫ T.map f = f ≫ x G)
      (y : s.obj F ⟶ (T.mapHomologicalComplex _).obj (s.obj F)), y.f 0 = x _ →
      s.map (x F) ≫ (HomologicalComplex.singleMapHomologicalComplex T _ 0).inv.app F = y := by
    intro T _ x xn y hy
    apply HomologicalComplex.from_single_hom_ext
    simp [s, hy, HomologicalComplex.single_map_f_self, xn]
  have h2 := triangleOfSESδ_naturality hS' (d.hS (s.obj F))
    { τ₁ := 𝟙 _, τ₂ := (HomologicalComplex.singleMapHomologicalComplex d.P _ 0).inv.app F
      τ₃ := (HomologicalComplex.singleMapHomologicalComplex d.R _ 0).inv.app F
      comm₁₂ := (Category.id_comp _).trans (key d.P d.a d.an _ rfl).symm
      comm₂₃ := by
        apply HomologicalComplex.from_single_hom_ext
        simp [s, HomologicalComplex.single_map_f_self, d.qn] }
  dsimp at h2
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h2
  rw [h1, h2]
  erw [d.κ_Q (s.obj F)]
  rw [δ, ← key d.R d.c d.cn (d.cC _) rfl, Q.map_comp, Category.assoc]
  rfl
end kap_Dat
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
set_option linter.unusedVariables false
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
structure kap_Pre (A : Type*) [Category* A] [Abelian A] where
  P : A ⥤ A
  [aP : P.Additive]
  a : ∀ F, F ⟶ P.obj F
  an : ∀ {F G} (f : F ⟶ G), a F ≫ P.map f = f ≫ a G
  mono : ∀ F, Mono (a F)
  u : ∀ F, P.obj F ⟶ P.obj F
  un : ∀ {F G} (f : F ⟶ G), u F ≫ P.map f = P.map f ≫ u G
  w : ∀ F, a F ≫ u F = 0
  ex : ∀ F, (ShortComplex.mk (a F) (u F) (w F)).Exact
  fac : ∀ F, a F ≫ cokernel.π (u F) = 0
attribute [instance] kap_Pre.aP kap_Pre.mono
namespace kap_Pre
variable (p : kap_Pre A) (p' : kap_Pre B)
def R : A ⥤ A where
  obj F := cokernel (p.a F)
  map f := cokernel.map _ _ f (p.P.map f) (p.an f)
  map_id F := by ext; simp
  map_comp f g := by ext; simp
def q (F : A) : p.P.obj F ⟶ p.R.obj F := cokernel.π _
instance (F : A) : Epi (p.q F) := inferInstanceAs (Epi (cokernel.π _))
@[reassoc] theorem qn {F G : A} (f : F ⟶ G) : p.q F ≫ p.R.map f = p.P.map f ≫ p.q G := cokernel.π_desc _ _ _
instance : p.R.Additive where
  map_add {F G f g} := by
    rw [← cancel_epi (p.q F), Preadditive.comp_add, qn, qn, qn, Functor.map_add, Preadditive.add_comp]
def t (F : A) : p.R.obj F ⟶ p.P.obj F := cokernel.desc _ (p.u F) (p.w F)
@[reassoc] theorem q_t (F : A) : p.q F ≫ p.t F = p.u F := cokernel.π_desc _ _ _
instance (F : A) : Mono (p.t F) := (ShortComplex.exact_iff_mono_cokernel_desc _).1 (p.ex F)
def c (F : A) : F ⟶ p.R.obj F := Abelian.monoLift (p.t F) (p.a F) (by
  have : p.u F ≫ cokernel.π (p.t F) = 0 := by rw [← q_t, Category.assoc, cokernel.condition, comp_zero]
  rw [← cokernel.π_desc _ _ this, ← Category.assoc, p.fac, zero_comp])
@[reassoc] theorem c_t (F : A) : p.c F ≫ p.t F = p.a F := Abelian.monoLift_comp _ _ _
@[reassoc] theorem tn {F G : A} (f : F ⟶ G) : p.t F ≫ p.P.map f = p.R.map f ≫ p.t G := by
  rw [← cancel_epi (p.q F), q_t_assoc, qn_assoc, q_t, p.un]
theorem cn {F G : A} (f : F ⟶ G) : p.c F ≫ p.R.map f = f ≫ p.c G := by
  rw [← cancel_mono (p.t G), Category.assoc, ← tn, c_t_assoc, Category.assoc, c_t, p.an]
theorem a_q (F : A) : p.a F ≫ p.q F = 0 := cokernel.condition _
theorem shortExact_functorial_sequence (F : A) : (ShortComplex.mk (p.a F) (p.q F) (p.a_q F)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
def dat : kap_Dat A :=
  { P := p.P, R := p.R, a := p.a, q := p.q, c := p.c, an := p.an, qn := p.qn, cn := p.cn, w := p.a_q, ex := p.shortExact_functorial_sequence }
variable [HasDerivedCategory A] [HasDerivedCategory B]
def κ (K : DerivedCategory A) : ShiftedHom K K (1 : ℤ) := p.dat.κ K
theorem κ_comp {K L : DerivedCategory A} {m : ℤ} (φ : ShiftedHom L K m) :
    φ.comp (p.κ K) (add_comm 1 m) = m.negOnePow • (p.κ L).comp φ rfl := p.dat.κ_comp φ
theorem κ_zero (r : ∀ F, p.P.obj F ⟶ F) (rn : ∀ {F G} (f : F ⟶ G), r F ≫ f = p.P.map f ≫ r G)
    (h : ∀ F, p.a F ≫ r F = 𝟙 F) (K : DerivedCategory A) : p.κ K = 0 := p.dat.κ_zero r rn h K
theorem κ_single (F : A) : p.κ ((DerivedCategory.singleFunctor A 0).obj F) =
    (DerivedCategory.singleFunctor A 0).map (p.c F) ≫ (p.shortExact_functorial_sequence F).singleδ := p.dat.κ_single F
theorem κ_smul (u' un' w' ex' fac') (k : ℕ) (v : ∀ F, p.P.obj F ⟶ p.P.obj F) (h₁ : ∀ F, u' F = p.u F ≫ v F)
    (h₂ : ∀ F, p.a F ≫ v F = k • p.a F) (K : DerivedCategory A) :
    p.κ K = k • κ { p with u := u', un := un', w := w', ex := ex', fac := fac' } K := by
  let p₁ : kap_Pre A := { p with u := u', un := un', w := w', ex := ex', fac := fac' }
  refine p.dat.κ_smul p₁.c p₁.cn k (fun F => ?_) K
  obtain ⟨t, c, hm, h1, h2, h3⟩ : ∃ (t : p.R.obj F ⟶ p.P.obj F) (c : F ⟶ p.R.obj F), Mono t ∧ p.q F ≫ t = u' F ∧
    c ≫ t = p.a F ∧ c = p₁.c F := ⟨p₁.t F, p₁.c F, inferInstanceAs (Mono (p₁.t F)), p₁.q_t F, p₁.c_t F, rfl⟩
  have e : t = p.t F ≫ v F := by rw [← cancel_epi (p.q F), q_t_assoc, ← h₁, h1]
  have : p.c F = k • c := by rw [← cancel_mono t, Preadditive.nsmul_comp, h2, e, c_t_assoc, h₂]
  exact this.trans (congrArg (k • ·) h3)
theorem κ_map (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (θ : ∀ F, G.obj (p.P.obj F) ⟶ p'.P.obj (G.obj F))
    (θn : ∀ {F F'} (f : F ⟶ F'), θ F ≫ p'.P.map (G.map f) = G.map (p.P.map f) ≫ θ F')
    (ha : ∀ F, G.map (p.a F) ≫ θ F = p'.a _) (hu : ∀ F, G.map (p.u F) ≫ θ F = θ F ≫ p'.u _)
    (K : DerivedCategory A) : (p.κ K).map G.mapDerivedCategory = p'.κ (G.mapDerivedCategory.obj K) := by
  have H : ∀ F, ∃ η : G.obj (p.R.obj F) ⟶ p'.R.obj (G.obj F), G.map (p.q F) ≫ η = θ F ≫ p'.q _ := fun F =>
    ⟨_, (isColimitOfHasCokernelOfPreservesColimit G (p.a F)).fac
      (CokernelCofork.ofπ (θ F ≫ p'.q _) (by rw [← Category.assoc, ha, a_q])) WalkingParallelPair.one⟩
  choose η hη using H
  refine p.dat.κ_map p'.dat G θ η θn (fun {F F'} f => ?_) ha hη (fun F => ?_) K
  · show η F ≫ p'.R.map (G.map f) = G.map (p.R.map f) ≫ η F'
    rw [← cancel_epi (G.map (p.q F)), reassoc_of% hη, qn, reassoc_of% θn, ← G.map_comp_assoc, qn, G.map_comp_assoc, hη]
  · show G.map (p.c F) ≫ η F = p'.c _
    have : η F ≫ p'.t _ = G.map (p.t F) ≫ θ F := by
      rw [← cancel_epi (G.map (p.q F)), reassoc_of% hη, q_t, ← G.map_comp_assoc, q_t, hu]
    rw [← cancel_mono (p'.t _), Category.assoc, this, ← G.map_comp_assoc, c_t, c_t, ha]
end kap_Pre
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' Y₁ Y₁' Y₂ Y₂' : SmallScheme₂}
structure kap_T (π : Y' ⟶ Y) (K L : D Λ Y) where
  M : D Λ Y'
  κ : DerivedArrowOver π 0 M K
  ε : DerivedArrowOver π 0 M L
  a : DerivedArrowOver (𝟙 Y) 0 L K
  hκ : κ.IsCartesianOfDegree
  hε : ε.IsPush
  ha : ε.comp a π 0 = κ
def kap_T.triv (K : D Λ Y) : kap_T (𝟙 Y) K K :=
  ⟨K, DerivedArrowOver.id K, DerivedArrowOver.id K, DerivedArrowOver.id K, DerivedArrowOver.id_isCartesianOfDegree K, (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree K), DerivedArrowOver.id_comp _⟩
namespace kap_T
theorem z0 : (0 : ℤ) + 0 = 0 := rfl
variable {π : Y' ⟶ Y} {π₁ : Y₁' ⟶ Y₁} {π₂ : Y₂' ⟶ Y₂} {K L : D Λ Y} {K₁ L₁ : D Λ Y₁} {K₂ L₂ : D Λ Y₂}
  {g : Y₁ ⟶ Y} {g' : Y₁' ⟶ Y'}
def Rel (T₁ : kap_T π₁ K₁ L₁) (T : kap_T π K L) (g' : Y₁' ⟶ Y') (x : DerivedArrowOver g 0 K₁ K) (y : DerivedArrowOver g 0 L₁ L) : Prop :=
  ∃ (h : g' ≫ π = π₁ ≫ g) (τ : DerivedArrowOver g' 0 T₁.M T.M), τ.comp T.κ (π₁ ≫ g) 0 = T₁.κ.comp x (π₁ ≫ g) 0 ∧
    T₁.ε.comp y (π₁ ≫ g) 0 = τ.comp T.ε (π₁ ≫ g) 0
variable (T₂ : kap_T π₂ K₂ L₂) (T₁ : kap_T π₁ K₁ L₁) (T : kap_T π K L)
theorem exists_rel (h : g' ≫ π = π₁ ≫ g) (x : DerivedArrowOver g 0 K₁ K) : ∃ y, Rel T₁ T g' x y := by
  obtain ⟨τ, hτ⟩ := (T.hκ.bij g' _ h 0 0 rfl T₁.M).2 (T₁.κ.comp x (π₁ ≫ g) 0)
  obtain ⟨y, hy⟩ := (T₁.hε.bij g _ rfl 0 0 rfl L).2 (τ.comp T.ε (π₁ ≫ g) 0)
  exact ⟨y, h, τ, hτ, hy⟩
variable {T₂ T₁ T}
theorem Rel.unique {x : DerivedArrowOver g 0 K₁ K} {y y' : DerivedArrowOver g 0 L₁ L} (h : Rel T₁ T g' x y) (h' : Rel T₁ T g' x y') : y = y' := by
  obtain ⟨h, τ, a, b⟩ := h
  obtain ⟨_, τ', a', b'⟩ := h'
  obtain rfl : τ = τ' := (T.hκ.bij g' _ h 0 0 rfl T₁.M).1 (a.trans a'.symm)
  exact (T₁.hε.bij g _ rfl 0 0 rfl L).1 (b.trans b'.symm)
theorem Rel.comp {x : DerivedArrowOver g 0 K₁ K} {y : DerivedArrowOver g 0 L₁ L} {f : Y₂ ⟶ Y₁} {f' : Y₂' ⟶ Y₁'} {x₁ : DerivedArrowOver f 0 K₂ K₁}
    {y₁ : DerivedArrowOver f 0 L₂ L₁} (h₁ : Rel T₂ T₁ f' x₁ y₁) (h : Rel T₁ T g' x y) {fg : Y₂ ⟶ Y} (e : f ≫ g = fg)
    {fg' : Y₂' ⟶ Y'} (e' : f' ≫ g' = fg') : Rel T₂ T fg' (x₁.comp x fg 0) (y₁.comp y fg 0) := by
  obtain ⟨h, τ, a, b⟩ := h
  obtain ⟨h₁, τ₁, a₁, b₁⟩ := h₁
  subst e e'
  have w : (f' ≫ g') ≫ π = π₂ ≫ f ≫ g := by rw [Category.assoc, h, reassoc_of% h₁]
  have w' : (π₂ ≫ f) ≫ g = π₂ ≫ f ≫ g := Category.assoc _ _ _
  refine ⟨w, τ₁.comp τ _ 0, ?_, ?_⟩
  · rw [DerivedArrowOver.comp_assoc τ₁ τ T.κ rfl h w z0 z0 z0, a, ← DerivedArrowOver.comp_assoc τ₁ T₁.κ x h₁ rfl w' z0 z0 z0, a₁,
      DerivedArrowOver.comp_assoc T₂.κ x₁ x rfl rfl w' z0 z0 z0]
  · rw [DerivedArrowOver.comp_assoc τ₁ τ T.ε rfl h w z0 z0 z0, ← b, ← DerivedArrowOver.comp_assoc τ₁ T₁.ε y h₁ rfl w' z0 z0 z0, ← b₁,
      DerivedArrowOver.comp_assoc T₂.ε y₁ y rfl rfl w' z0 z0 z0]
theorem Rel.unit {x : DerivedArrowOver g 0 K₁ K} {y : DerivedArrowOver g 0 L₁ L} (h : Rel T₁ T g' x y) : y.comp T.a g 0 = T₁.a.comp x g 0 := by
  obtain ⟨h, τ, a, b⟩ := h
  apply (T₁.hε.bij g _ rfl 0 0 rfl K).1
  dsimp only
  rw [← DerivedArrowOver.comp_assoc T₁.ε y T.a rfl (Category.comp_id _) (Category.comp_id _) z0 z0 z0, b,
    DerivedArrowOver.comp_assoc τ T.ε T.a h (Category.comp_id _) (Category.comp_id _) z0 z0 z0, T.ha, a,
    ← DerivedArrowOver.comp_assoc T₁.ε T₁.a x (Category.comp_id _) (Category.id_comp _) rfl z0 z0 z0, T₁.ha]
theorem rel_mk {x : DerivedArrowOver g 0 K₁ K} {y : DerivedArrowOver g 0 L₁ L} {w : Y₁' ⟶ Y} (h : g' ≫ π = w) (h' : π₁ ≫ g = w)
    (τ : DerivedArrowOver g' 0 T₁.M T.M) (a : τ.comp T.κ w 0 = T₁.κ.comp x w 0) (b : T₁.ε.comp y w 0 = τ.comp T.ε w 0) :
    Rel T₁ T g' x y := by
  subst h'; exact ⟨h, τ, a, b⟩
theorem Rel.out {x : DerivedArrowOver g 0 K₁ K} {y : DerivedArrowOver g 0 L₁ L} (H : Rel T₁ T g' x y) {w : Y₁' ⟶ Y} (h' : π₁ ≫ g = w) :
    ∃ (h : g' ≫ π = w) (τ : DerivedArrowOver g' 0 T₁.M T.M), τ.comp T.κ w 0 = T₁.κ.comp x w 0 ∧
      T₁.ε.comp y w 0 = τ.comp T.ε w 0 := by
  subst h'; exact H
theorem rel_triv (x : DerivedArrowOver g 0 K₁ K) : Rel (triv K₁) (triv K) g x x :=
  rel_mk (Category.comp_id _) (Category.id_comp _) x ((DerivedArrowOver.comp_id x).trans (DerivedArrowOver.id_comp x).symm)
    ((DerivedArrowOver.id_comp x).trans (DerivedArrowOver.comp_id x).symm)
theorem rel_id : Rel T T (𝟙 _) (DerivedArrowOver.id K) (DerivedArrowOver.id L) :=
  rel_mk (Category.id_comp _) (Category.comp_id _) (DerivedArrowOver.id _) ((DerivedArrowOver.id_comp _).trans (DerivedArrowOver.comp_id _).symm)
    ((DerivedArrowOver.comp_id _).trans (DerivedArrowOver.id_comp _).symm)
theorem Rel.out_triv {r : Y₁ ⟶ Y'} {x : DerivedArrowOver g 0 K₁ K} {y : DerivedArrowOver g 0 K₁ L} (H : Rel (triv K₁) T r x y) :
    ∃ (h : r ≫ π = g) (τ : DerivedArrowOver r 0 K₁ T.M), τ.comp T.κ g 0 = x ∧ y = τ.comp T.ε g 0 := by
  obtain ⟨h, τ, a, b⟩ := H.out (Category.id_comp g)
  exact ⟨h, τ, a.trans (DerivedArrowOver.id_comp x), (DerivedArrowOver.id_comp _).symm.trans b⟩
theorem ev_bij {Ω : Type} [Field Ω] [IsAlgClosed Ω] [IsFinite π] (hK : Bdd K) {x : Sp Ω ⟶ Y} {K₁ L₁ : D Λ (Sp Ω)}
    {ξ : DerivedArrowOver x 0 K₁ K} {χ : DerivedArrowOver x 0 L₁ L} (hξ : ξ.IsCartesianOfDegree) (hχ : χ.IsCartesianOfDegree)
    (e : {r : Sp Ω ⟶ Y' // r ≫ π = x} → DerivedArrowOver (𝟙 _) 0 K₁ L₁) (he : ∀ r, Rel (triv K₁) T r.1 ξ ((e r).comp χ x 0)) (n : ℤ) :
    Function.Bijective fun (y : EtaleHypercohomology L₁ n) r => (e r).act y n := by
  have sq := IsPullback.of_hasPullback π x
  obtain ⟨φ', hφ⟩ := exists_isBC sq T.ε (DerivedArrowOver.cartesianArrow _ T.M) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ
  have h1 := (baseChangeAlong_integral π x φ' T.ε _ χ hφ (T.hκ.bdd hK) T.hε).acyc n n (zero_add n)
  have h2 := (HH_finite_scheme_bijective_points (pullback.snd π x) ((derivedEtalePullback Λ (pullback.fst π x)).obj T.M) n).2
  let E : {r : Sp Ω ⟶ Y' // r ≫ π = x} ≃ {s : Sp Ω ⟶ pullback π x // s ≫ pullback.snd π x = 𝟙 _} :=
    { toFun r := ⟨pullback.lift r.1 (𝟙 _) (by simpa using r.2), pullback.lift_snd _ _ _⟩
      invFun s := ⟨s.1 ≫ pullback.fst π x, by rw [Category.assoc, sq.w, reassoc_of% s.2]⟩
      left_inv r := Subtype.ext (pullback.lift_fst _ _ _)
      right_inv s := Subtype.ext (by
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · exact (pullback.lift_snd _ _ _).trans s.2.symm) }
  have key : ∀ r, ∃ i : DerivedArrowOver (𝟙 _) 0 K₁ ((derivedEtalePullback Λ (E r).1).obj ((derivedEtalePullback Λ (pullback.fst π x)).obj T.M)), i.Acyc ∧
      ∀ y, (e r).act y n = i.act ((DerivedArrowOver.cartesianArrow (E r).1 _).act (φ'.act y n (zero_add n)) n (zero_add n)) n (zero_add n) := by
    intro r
    obtain ⟨h, τ, a', b'⟩ := (he r).out_triv
    have hr : (E r).1 ≫ pullback.fst π x = r.1 := pullback.lift_fst _ _ _
    have hs := (E r).2
    have hw : (E r).1 ≫ pullback.fst π x ≫ π = x := by rw [reassoc_of% hr, h]
    have hc := (DerivedArrowOver.cart_isCartesianOfDegree (E r).1 _).comp (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst π x) T.M) hr (add_zero 0)
    obtain ⟨i, hi⟩ := (hc.bij (𝟙 _) r.1 (Category.id_comp _) 0 0 rfl K₁).2 τ
    dsimp only at hi
    have hτ : τ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp h (add_zero 0) (a' ▸ hξ) T.hκ
    refine ⟨i, ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hi ▸ hτ) hc)).acyc, fun y => ?_⟩
    rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (E r).1 _) φ' y hs _ _ (add_zero 0),
      DerivedArrowOver.act_act i _ y (Category.id_comp _) _ _ (add_zero 0)]
    congr 1
    apply (hχ.bij (𝟙 _) x (Category.id_comp _) 0 0 rfl K₁).1
    dsimp only
    rw [b', ← hi, DerivedArrowOver.comp_assoc i _ T.ε (Category.id_comp _) h h z0 z0 z0,
      DerivedArrowOver.comp_assoc i _ χ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) z0 z0 z0,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (E r).1 _) _ T.ε hr rfl h z0 z0 z0,
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow (E r).1 _) φ' χ hs sq.w.symm (Category.id_comp _) z0 z0 z0, hφ.w]
  choose i hi hi' using key
  constructor
  · intro y y' h
    refine h1.1 (h2.1 (funext fun s => ?_))
    obtain ⟨r, rfl⟩ := E.surjective s
    exact (hi r n n (zero_add n)).1 ((hi' r y).symm.trans ((congrFun h r).trans (hi' r y')))
  · intro b
    choose b' hb' using fun r => (hi r n n (zero_add n)).2 (b r)
    obtain ⟨c, hc⟩ := h2.2 (E.piCongrLeft (fun s => EtaleHypercohomology ((derivedEtalePullback Λ s.1).obj ((derivedEtalePullback Λ (pullback.fst π x)).obj T.M)) n) b')
    obtain ⟨y, rfl⟩ := h1.2 c
    refine ⟨y, funext fun r => (hi' r y).trans (Eq.trans ?_ (hb' r))⟩
    exact congrArg (fun c => (i r).act c n (zero_add n)) ((congrFun hc (E r)).trans 
      (Equiv.piCongrLeft_apply_apply (fun s : {s : Sp Ω ⟶ pullback π x // s ≫ pullback.snd π x = 𝟙 _} =>
        EtaleHypercohomology ((derivedEtalePullback Λ s.1).obj ((derivedEtalePullback Λ (pullback.fst π x)).obj T.M)) n) E b' r))
end kap_T
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' Y₁ Y₁' : SmallScheme₂}
theorem kap_comb {C : Type*} [Category* C] [Abelian C] (Γ : C ⥤ ModuleCat.{0} Λ) [Γ.Additive] [Γ.Faithful] {G L : C}
    (a : G ⟶ L) (s u : L ⟶ L) (hu : u = s - 𝟙 L) {R : Type} (e : R → (L ⟶ G)) (nx : R → R) (idx : R → Λ) (r₀ : R)
    (h₁ : ∀ r, idx (nx r) = idx r + 1) (h₂ : ∀ P : R → Prop, P r₀ → (∀ r, P r → P (nx r)) → ∀ r, P r)
    (ha : ∀ r, a ≫ e r = 𝟙 G) (hs : ∀ r, s ≫ e r = e (nx r))
    (hb : Function.Bijective fun (y : Γ.obj L) r => Γ.map (e r) y) (w : a ≫ u = 0) :
    (ShortComplex.mk a u w).Exact ∧ ∀ {Z : C} (z : L ⟶ Z), u ≫ z = 0 → a ≫ z = 0 := by
  have ea : ∀ r b, Γ.map (e r) (Γ.map a b) = b := fun r b => by
    rw [← ConcreteCategory.comp_apply, ← Γ.map_comp, ha, Γ.map_id]; rfl
  have eu : ∀ r y, Γ.map (e r) (Γ.map u y) = Γ.map (e (nx r)) y - Γ.map (e r) y := fun r y => by
    rw [← ConcreteCategory.comp_apply, ← Γ.map_comp, hu, Preadditive.sub_comp, hs, Category.id_comp, Γ.map_sub]; rfl
  refine ⟨Functor.reflects_exact_of_faithful Γ _ ((ShortComplex.moduleCat_exact_iff _).2 fun y hy => ?_), fun z hz => ?_⟩
  · replace hy : Γ.map u y = 0 := hy
    refine ⟨Γ.map (e r₀) y, hb.1 (funext fun r => (ea r _).trans ?_)⟩
    refine h₂ (fun r => Γ.map (e r₀) y = Γ.map (e r) y) rfl (fun r hr => hr.trans ?_) r
    have := eu r y
    rw [hy, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  · apply Γ.map_injective
    ext b
    obtain ⟨y, hy⟩ := hb.2 fun r => idx r • b
    have : Γ.map a b = Γ.map u y := hb.1 (funext fun r => by
      have := fun r => congrFun hy r
      dsimp only at this ⊢
      rw [ea, eu, this, this, h₁, add_smul, one_smul, add_sub_cancel_left])
    have h3 : Γ.map (a ≫ z) b = Γ.map (u ≫ z) y := by
      rw [Γ.map_comp, Γ.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, this]
    rw [hz, Γ.map_zero] at h3
    rw [Γ.map_zero]; exact h3
abbrev kap_S {F G : Sh Λ X} (a : F ⟶ G) : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj G) ((singleTerm₂ Λ X).obj F) := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)
section
variable {f : X ⟶ Y} {F F' F'' : Sh Λ X} {G G' : Sh Λ Y}
theorem ofSh_comp_sheafArrow (x : (pb Λ f).obj G' ⟶ F) (a : G ⟶ G') :
    (DerivedArrowOver.ofSh x).comp (kap_S a) f 0 = DerivedArrowOver.ofSh ((pb Λ f).map a ≫ x) := by
  have h := congr_app (pbComp_id_right Λ f (Category.comp_id f)) G
  rw [kap_S, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.comp_id f), Functor.map_comp, Category.assoc]
  congr 1
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, h]
  simp
theorem sheafArrow_comp_ofSh (a : F ⟶ F') (x : (pb Λ f).obj G ⟶ F) : (kap_S a).comp (DerivedArrowOver.ofSh x) f 0 = DerivedArrowOver.ofSh (x ≫ a) := by
  have h := congr_app (pbComp_id_left Λ f (Category.id_comp f)) G
  rw [kap_S, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.id_comp f)]
  congr 1
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, h]
  simp
theorem sheafArrow_comp (a : F ⟶ F') (b : F' ⟶ F'') : (kap_S b).comp (kap_S a) (𝟙 X) 0 = kap_S (a ≫ b) := by
  rw [show kap_S a = _ from DerivedArrowOver.ofD_degreeZero_single_map a, sheafArrow_comp_ofSh, kap_S, DerivedArrowOver.ofD_degreeZero_single_map, Category.assoc]
theorem sheafArrow_id : kap_S (𝟙 F) = DerivedArrowOver.id _ := by rw [kap_S, CategoryTheory.Functor.map_id]; rfl
theorem sheafArrow_bijective : Function.Bijective (kap_S : (F ⟶ F') → _) := by
  have : (kap_S : (F ⟶ F') → _) = DerivedArrowOver.ofSh ∘ fun a => ((etalePullbackIdIso Λ X).app F).hom ≫ a := funext fun a => DerivedArrowOver.ofD_degreeZero_single_map a
  rw [this]
  exact DerivedArrowOver.ofSh_bij.comp (Iso.homFromEquiv _).symm.bijective
theorem sheafArrow_sub (a b : F ⟶ F') : kap_S (a - b) = kap_S a - kap_S b := by
  rw [eq_sub_iff_add_eq, kap_S, kap_S, kap_S, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, ← DerivedArrowOver.ofSh_add, ← Preadditive.comp_add,
    sub_add_cancel]
end
abbrev kap_K (f : X ⟶ Y) (G : Sh Λ Y) : DerivedArrowOver f 0 ((singleTerm₂ Λ X).obj ((pb Λ f).obj G)) ((singleTerm₂ Λ Y).obj G) := DerivedArrowOver.ofSh (𝟙 _)
theorem kapK_isCartesianOfDegree (f : X ⟶ Y) (G : Sh Λ Y) : (kap_K f G).IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
variable (Λ) in
def kap_P (π : Y' ⟶ Y) : Sh Λ Y ⥤ Sh Λ Y := pb Λ π ⋙ push Λ π
instance (π : Y' ⟶ Y) : (kap_P Λ π).Additive := inferInstanceAs (pb Λ π ⋙ push Λ π).Additive
def kap_a (π : Y' ⟶ Y) (F : Sh Λ Y) : F ⟶ (kap_P Λ π).obj F := (etalePullbackPushAdj Λ π).unit.app F
def kap_e (π : Y' ⟶ Y) (F : Sh Λ Y) : (pb Λ π).obj ((kap_P Λ π).obj F) ⟶ (pb Λ π).obj F := (etalePullbackPushAdj Λ π).counit.app _
theorem pushPull_unit_naturality (π : Y' ⟶ Y) {F G : Sh Λ Y} (f : F ⟶ G) : kap_a π F ≫ (kap_P Λ π).map f = f ≫ kap_a π G :=
  ((etalePullbackPushAdj Λ π).unit.naturality f).symm
theorem pushPull_counit_naturality (π : Y' ⟶ Y) {F G : Sh Λ Y} (f : F ⟶ G) :
    (pb Λ π).map ((kap_P Λ π).map f) ≫ kap_e π G = kap_e π F ≫ (pb Λ π).map f := (etalePullbackPushAdj Λ π).counit.naturality ((pb Λ π).map f)
theorem kap_ae (π : Y' ⟶ Y) (F : Sh Λ Y) : (pb Λ π).map (kap_a π F) ≫ kap_e π F = 𝟙 _ :=
  (etalePullbackPushAdj Λ π).left_triangle_components F
def kap_tw (π : Y' ⟶ Y) [IsIntegralHom π] (F : Sh Λ Y) : kap_T π ((singleTerm₂ Λ Y).obj F) ((singleTerm₂ Λ Y).obj ((kap_P Λ π).obj F)) where
  M := (singleTerm₂ Λ Y').obj ((pb Λ π).obj F)
  κ := kap_K π F
  ε := DerivedArrowOver.ofSh (kap_e π F)
  a := kap_S (kap_a π F)
  hκ := kapK_isCartesianOfDegree π F
  hε := DerivedArrowOver.counit_isPush ((pb Λ π).obj F)
  ha := by rw [ofSh_comp_sheafArrow, kap_ae]
theorem kap_rel_map (π : Y' ⟶ Y) [IsIntegralHom π] {F G : Sh Λ Y} (f : F ⟶ G) :
    kap_T.Rel (kap_tw π G) (kap_tw π F) (𝟙 _) (kap_S f) (kap_S ((kap_P Λ π).map f)) := by
  refine kap_T.rel_mk (Category.id_comp π) (Category.comp_id π) (kap_S ((pb Λ π).map f)) ?_ ?_
  · exact (sheafArrow_comp_ofSh _ _).trans (((congrArg DerivedArrowOver.ofSh (by simp))).trans (ofSh_comp_sheafArrow _ _).symm)
  · exact (ofSh_comp_sheafArrow _ _).trans ((congrArg DerivedArrowOver.ofSh (pushPull_counit_naturality π f)).trans (sheafArrow_comp_ofSh _ _).symm)
variable {π : Y' ⟶ Y} [IsIntegralHom π]
theorem kap_exists_s (σ : Y' ⟶ Y') (h : σ ≫ π = π) (F : Sh Λ Y) :
    ∃ s, kap_T.Rel (kap_tw π F) (kap_tw π F) σ (DerivedArrowOver.id _) (kap_S s) := by
  obtain ⟨y, hy⟩ := kap_T.exists_rel (kap_tw π F) (kap_tw π F) (h.trans (Category.comp_id π).symm) (DerivedArrowOver.id _)
  obtain ⟨s, rfl⟩ := sheafArrow_bijective.2 y
  exact ⟨s, hy⟩
def kap_s (σ : Y' ⟶ Y') (h : σ ≫ π = π) (F : Sh Λ Y) : (kap_P Λ π).obj F ⟶ (kap_P Λ π).obj F := (kap_exists_s σ h F).choose
theorem kap_rel_s (σ : Y' ⟶ Y') (h : σ ≫ π = π) (F : Sh Λ Y) :
    kap_T.Rel (kap_tw π F) (kap_tw π F) σ (DerivedArrowOver.id _) (kap_S (kap_s σ h F)) := (kap_exists_s σ h F).choose_spec
theorem pushPull_endomorphism_naturality (σ : Y' ⟶ Y') (h : σ ≫ π = π) {F G : Sh Λ Y} (f : F ⟶ G) :
    kap_s σ h F ≫ (kap_P Λ π).map f = (kap_P Λ π).map f ≫ kap_s σ h G := by
  have h1 := (kap_rel_map π f).comp (kap_rel_s σ h F) (Category.id_comp _) (Category.id_comp σ)
  have h2 := (kap_rel_s σ h G).comp (kap_rel_map π f) (Category.id_comp _) (Category.comp_id σ)
  rw [DerivedArrowOver.comp_id, sheafArrow_comp] at h1
  rw [DerivedArrowOver.id_comp, sheafArrow_comp] at h2
  exact sheafArrow_bijective.1 (h1.unique h2)
theorem kap_as (σ : Y' ⟶ Y') (h : σ ≫ π = π) (F : Sh Λ Y) : kap_a π F ≫ kap_s σ h F = kap_a π F :=
  sheafArrow_bijective.1 ((sheafArrow_comp _ _).symm.trans ((kap_rel_s σ h F).unit.trans (DerivedArrowOver.comp_id _)))
theorem kap_s_comp (σ σ' σ'' : Y' ⟶ Y') (h h' h'') (e : σ ≫ σ' = σ'') (F : Sh Λ Y) :
    kap_s (π := π) σ'' h'' F = kap_s σ' h' F ≫ kap_s σ h F := by
  have h1 := (kap_rel_s σ h F).comp (kap_rel_s σ' h' F) (Category.id_comp _) e
  rw [DerivedArrowOver.comp_id, sheafArrow_comp] at h1
  exact sheafArrow_bijective.1 ((kap_rel_s σ'' h'' F).unique h1)
theorem kap_s_id (h) (F : Sh Λ Y) : kap_s (π := π) (𝟙 _) h F = 𝟙 _ :=
  sheafArrow_bijective.1 (((kap_rel_s _ h F).unique kap_T.rel_id).trans sheafArrow_id.symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' Y₁ Y₁' : SmallScheme₂}
def kap_Fib (Λ : Type) [CommRing Λ] (π : Y' ⟶ Y) (σ : Y' ⟶ Y') (w : σ ≫ π = π) : Prop := ∀ x : GPt Y,
  ∃ (idx : {r // r ≫ π = x.x} → Λ) (r₀ : {r // r ≫ π = x.x}),
    (∀ r, idx ⟨r.1 ≫ σ, by rw [Category.assoc, w, r.2]⟩ = idx r + 1) ∧ ∀ P : {r // r ≫ π = x.x} → Prop, P r₀ →
      (∀ r, P r → P ⟨r.1 ≫ σ, by rw [Category.assoc, w, r.2]⟩) → ∀ r, P r
variable {π : Y' ⟶ Y} [IsFinite π] {σ : Y' ⟶ Y'} (w : σ ≫ π = π)
def kap_u (F : Sh Λ Y) : (kap_P Λ π).obj F ⟶ (kap_P Λ π).obj F := kap_s σ w F - 𝟙 _
theorem pushPull_unit_comp_eq_zero (F : Sh Λ Y) : kap_a π F ≫ kap_u w F = 0 := by
  rw [kap_u, Preadditive.comp_sub, kap_as, Category.comp_id, sub_self]
theorem pushPull_operator_naturality {F G : Sh Λ Y} (f : F ⟶ G) : kap_u w F ≫ (kap_P Λ π).map f = (kap_P Λ π).map f ≫ kap_u w G := by
  rw [kap_u, kap_u, Preadditive.comp_sub, Preadditive.sub_comp, pushPull_endomorphism_naturality, Category.comp_id, Category.id_comp]
theorem kap_exists_ev {x : X ⟶ Y} (r : X ⟶ Y') (h : r ≫ π = x) (F : Sh Λ Y) :
    ∃ e : (pb Λ x).obj ((kap_P Λ π).obj F) ⟶ (pb Λ x).obj F, kap_T.Rel (kap_T.triv _) (kap_tw π F) r (kap_K x F) (DerivedArrowOver.ofSh e) := by
  obtain ⟨y, hy⟩ := kap_T.exists_rel (kap_T.triv _) (kap_tw π F) (h.trans (Category.id_comp x).symm) (kap_K x F)
  obtain ⟨e, rfl⟩ := DerivedArrowOver.ofSh_bij.2 y
  exact ⟨e, hy⟩
theorem kap_ev_a {x : X ⟶ Y} {r : X ⟶ Y'} {F : Sh Λ Y} {e : (pb Λ x).obj ((kap_P Λ π).obj F) ⟶ (pb Λ x).obj F}
    (h : kap_T.Rel (kap_T.triv _) (kap_tw π F) r (kap_K x F) (DerivedArrowOver.ofSh e)) : (pb Λ x).map (kap_a π F) ≫ e = 𝟙 _ :=
  DerivedArrowOver.ofSh_bij.1 ((ofSh_comp_sheafArrow _ _).symm.trans (h.unit.trans (DerivedArrowOver.id_comp _)))
theorem kap_ev_s {x : X ⟶ Y} {r : X ⟶ Y'} {F : Sh Λ Y} {e e' : (pb Λ x).obj ((kap_P Λ π).obj F) ⟶ (pb Λ x).obj F}
    (h : kap_T.Rel (kap_T.triv _) (kap_tw π F) r (kap_K x F) (DerivedArrowOver.ofSh e))
    (h' : kap_T.Rel (kap_T.triv _) (kap_tw π F) (r ≫ σ) (kap_K x F) (DerivedArrowOver.ofSh e')) : (pb Λ x).map (kap_s σ w F) ≫ e = e' := by
  have := h.comp (kap_rel_s σ w F) (Category.comp_id x) rfl
  rw [DerivedArrowOver.comp_id, ofSh_comp_sheafArrow] at this
  exact DerivedArrowOver.ofSh_bij.1 (this.unique h')
theorem kap_stalk (hf : kap_Fib Λ π σ w) (F : Sh Λ Y) (x : GPt Y) : Mono ((pb Λ x.x).map (kap_a π F)) ∧
    ((ShortComplex.mk _ _ (pushPull_unit_comp_eq_zero w F)).map (pb Λ x.x)).Exact ∧
    (pb Λ x.x).map (kap_a π F ≫ cokernel.π (kap_u w F)) = 0 := by
  obtain ⟨idx, r₀, h₁, h₂⟩ := hf x
  choose e he using fun r : {r // r ≫ π = x.x} => kap_exists_ev r.1 r.2 F
  have := cst_isEquivalence (Λ := Λ) (Ω := x.Ω)
  have := (cstAdj Λ (Sp x.Ω)).isEquivalence_right_of_isEquivalence_left
  have : (Γ' Λ (Sp x.Ω)).Additive := Functor.additive_of_preserves_binary_products _
  have hb := kap_T.ev_bij (T := kap_tw π F) (bounded_single₂ F) (kapK_isCartesianOfDegree x.x F) (kapK_isCartesianOfDegree x.x ((kap_P Λ π).obj F))
    (fun r => kap_S (e r)) (fun r => by rw [sheafArrow_comp_ofSh, Category.id_comp]; exact he r) 0
  have hb' : Function.Bijective fun (y : (Γ' Λ (Sp x.Ω)).obj ((pb Λ x.x).obj ((kap_P Λ π).obj F))) r =>
      (Γ' Λ (Sp x.Ω)).map (e r) y := by
    rw [← Function.Bijective.of_comp_iff _ (h0Equiv _).bijective]
    have := (Function.Bijective.piMap fun _ : {r // r ≫ π = x.x} => (h0Equiv ((pb Λ x.x).obj F)).bijective).comp hb
    convert this using 1
    funext y r
    exact (h0Equiv_map (e r) y).symm
  obtain ⟨a, b⟩ := kap_comb (Γ' Λ (Sp x.Ω)) ((pb Λ x.x).map (kap_a π F)) ((pb Λ x.x).map (kap_s σ w F))
    ((pb Λ x.x).map (kap_u w F)) (by rw [kap_u, Functor.map_sub, CategoryTheory.Functor.map_id]) e _ idx r₀ h₁ h₂
    (fun r => kap_ev_a (he r)) (fun r => kap_ev_s w (he r) (he ⟨r.1 ≫ σ, by rw [Category.assoc, w, r.2]⟩)) hb'
    (by rw [← Functor.map_comp, pushPull_unit_comp_eq_zero, Functor.map_zero])
  refine ⟨(SplitMono.mk _ (kap_ev_a (he r₀))).mono, a, ?_⟩
  rw [Functor.map_comp]
  exact b _ (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
def kap_pre (hf : kap_Fib Λ π σ w) : kap_Pre (Sh Λ Y) where
  P := kap_P Λ π
  a := kap_a π
  an := pushPull_unit_naturality π
  mono F := mono_of_small _ fun x _ => (kap_stalk w hf F x).1
  u := kap_u w
  un := pushPull_operator_naturality w
  w := pushPull_unit_comp_eq_zero w
  ex F := exact_of_small _ fun x _ => (kap_stalk w hf F x).2.1
  fac F := sh_ext_small _ _ fun x _ => (kap_stalk w hf F x).2.2.trans (Functor.map_zero _ _ _).symm
def kap_op (hf : kap_Fib Λ π σ w) (K : D Λ Y) : DerivedArrowOver (𝟙 Y) 1 K K := DerivedArrowOver.ofD ((kap_pre w hf).κ K)
variable (hf : kap_Fib Λ π σ w) {π₁ : Y₁' ⟶ Y₁} [IsFinite π₁] {σ₁ : Y₁' ⟶ Y₁'} (w₁ : σ₁ ≫ π₁ = π₁) (hf₁ : kap_Fib Λ π₁ σ₁ w₁)
theorem kap_op_map {g : Y₁ ⟶ Y} {g' : Y₁' ⟶ Y'} (h : g' ≫ π = π₁ ≫ g) (hσ : g' ≫ σ = σ₁ ≫ g') (K : D Λ Y) :
    ((kap_pre w hf).κ K).map (derivedEtalePullback Λ g) = (kap_pre w₁ hf₁).κ ((derivedEtalePullback Λ g).obj K) := by
  have H : ∀ F : Sh Λ Y, ∃ θ : (pb Λ g).obj ((kap_P Λ π).obj F) ⟶ (kap_P Λ π₁).obj ((pb Λ g).obj F),
      kap_T.Rel (kap_tw π₁ _) (kap_tw π F) g' (kap_K g F) (DerivedArrowOver.ofSh θ) := fun F => by
    obtain ⟨y, hy⟩ := kap_T.exists_rel (kap_tw π₁ _) (kap_tw π F) h (kap_K g F)
    obtain ⟨e, rfl⟩ := DerivedArrowOver.ofSh_bij.2 y
    exact ⟨e, hy⟩
  choose θ hθ using H
  have n1 : ∀ {F F' : Sh Λ Y} (f : F ⟶ F'),
      θ F ≫ (kap_P Λ π₁).map ((pb Λ g).map f) = (pb Λ g).map ((kap_P Λ π).map f) ≫ θ F' := fun {F F'} f => by
    have h1 := (kap_rel_map π₁ ((pb Λ g).map f)).comp (hθ F) (Category.id_comp _) (Category.id_comp _)
    have h2 := (hθ F').comp (kap_rel_map π f) (Category.comp_id _) (Category.comp_id _)
    rw [sheafArrow_comp_ofSh, sheafArrow_comp_ofSh, Category.id_comp] at h1
    rw [ofSh_comp_sheafArrow, ofSh_comp_sheafArrow, Category.comp_id] at h2
    exact DerivedArrowOver.ofSh_bij.1 (h1.unique h2)
  have n2 : ∀ F : Sh Λ Y, (pb Λ g).map (kap_a π F) ≫ θ F = kap_a π₁ _ := fun F =>
    (DerivedArrowOver.ofSh_bij.1 ((ofSh_comp_sheafArrow _ _).symm.trans ((hθ F).unit.trans (sheafArrow_comp_ofSh _ _)))).trans (Category.id_comp _)
  have n3 : ∀ F : Sh Λ Y, (pb Λ g).map (kap_u w F) ≫ θ F = θ F ≫ kap_u w₁ _ := fun F => by
    have h1 := (kap_rel_s σ₁ w₁ _).comp (hθ F) (Category.id_comp _) hσ.symm
    have h2 := (hθ F).comp (kap_rel_s σ w F) (Category.comp_id _) rfl
    rw [sheafArrow_comp_ofSh, DerivedArrowOver.id_comp] at h1
    rw [ofSh_comp_sheafArrow, DerivedArrowOver.comp_id] at h2
    rw [kap_u, kap_u, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, DerivedArrowOver.ofSh_bij.1 (h1.unique h2),
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact (kap_pre w hf).κ_map (kap_pre w₁ hf₁) (pb Λ g) θ n1 n2 n3 K
theorem kap_op_nat {g : Y₁ ⟶ Y} {g' : Y₁' ⟶ Y'} (h : g' ≫ π = π₁ ≫ g) (hσ : g' ≫ σ = σ₁ ≫ g') {m : ℤ} {K' : D Λ Y₁}
    {K : D Λ Y} (φ : DerivedArrowOver g m K' K) :
    (kap_op w₁ hf₁ K').comp φ g (m + 1) = m.negOnePow • φ.comp (kap_op w hf K) g (m + 1) := by
  have h1 := DerivedArrowOver.ofD_comp_hom ((kap_pre w₁ hf₁).κ K') φ (add_comm 1 m)
  have h2 := DerivedArrowOver.comp_ofD_hom φ ((kap_pre w hf).κ K) rfl
  rw [kap_op_map w hf w₁ hf₁ h hσ] at h2
  rw [kap_Pre.κ_comp, ← h2] at h1
  exact h1
theorem kap_op_zero (r : Y ⟶ Y') (h : r ≫ π = 𝟙 Y) (K : D Λ Y) : kap_op w hf K = 0 := by
  have H : ∀ F : Sh Λ Y, ∃ e : (kap_P Λ π).obj F ⟶ F, kap_T.Rel (kap_T.triv _) (kap_tw π F) r (DerivedArrowOver.id _) (kap_S e) := fun F => by
    obtain ⟨y, hy⟩ := kap_T.exists_rel (kap_T.triv _) (kap_tw π F) (h.trans (Category.id_comp _).symm) (DerivedArrowOver.id _)
    obtain ⟨e, rfl⟩ := sheafArrow_bijective.2 y
    exact ⟨e, hy⟩
  choose e he using H
  have n1 : ∀ {F G : Sh Λ Y} (f : F ⟶ G), e F ≫ f = (kap_P Λ π).map f ≫ e G := fun {F G} f => by
    have h1 := (kap_T.rel_triv (kap_S f)).comp (he F) (Category.id_comp _) (Category.id_comp _)
    have h2 := (he G).comp (kap_rel_map π f) (Category.comp_id _) (Category.comp_id _)
    rw [sheafArrow_comp, DerivedArrowOver.comp_id] at h1
    rw [sheafArrow_comp, DerivedArrowOver.id_comp] at h2
    exact sheafArrow_bijective.1 (h1.unique h2)
  have n2 : ∀ F : Sh Λ Y, kap_a π F ≫ e F = 𝟙 F := fun F =>
    sheafArrow_bijective.1 ((sheafArrow_comp _ _).symm.trans ((he F).unit.trans ((DerivedArrowOver.id_comp _).trans sheafArrow_id.symm)))
  rw [kap_op, (kap_pre w hf).κ_zero e n1 n2 K]
  exact map_zero (DerivedArrowOver.ofDEquiv K K 1)
theorem kap_op_smul {σ' : Y' ⟶ Y'} (w' : σ' ≫ π = π) (hf' : kap_Fib Λ π σ' w') (k : ℕ)
    (h : ∀ F : Sh Λ Y, ∃ v, kap_u w' F = kap_u w F ≫ v ∧ kap_a π F ≫ v = k • kap_a π F) (K : D Λ Y) :
    (k : Λ) • kap_op w' hf' K = kap_op w hf K := by
  choose v h₁ h₂ using h
  have : (kap_pre w hf).κ K = k • (kap_pre w' hf').κ K :=
    (kap_pre w hf).κ_smul (kap_u w') (pushPull_operator_naturality w') (pushPull_unit_comp_eq_zero w') (kap_pre w' hf').ex (kap_pre w' hf').fac k v h₁ h₂ K
  rw [kap_op, kap_op, this, Nat.cast_smul_eq_nsmul]
  exact (map_nsmul (DerivedArrowOver.ofDEquiv K K 1) k _).symm
theorem kapOp_single_eq_connecting_comp (F : Sh Λ Y) : kap_op w hf ((singleTerm₂ Λ Y).obj F) =
    (Tri.ofSES ((kap_pre w hf).shortExact_functorial_sequence F)).c.comp (kap_S ((kap_pre w hf).c F)) (𝟙 Y) 1 := by
  refine Eq.trans ?_ (DerivedArrowOver.ofD_comp _ _ (add_zero 1)).symm
  rw [kap_op, kap_Pre.κ_single, ShiftedHom.mk₀_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂} {π : Y' ⟶ Y} [IsFinite π] {σ : Y' ⟶ Y'} (w : σ ≫ π = π)
  (M : ModuleCat.{0} Λ)
theorem kap_cst_push : ∃ ε : DerivedArrowOver π 0 ((singleTerm₂ Λ Y').obj ((cst Λ Y').obj M)) ((singleTerm₂ Λ Y).obj ((kap_P Λ π).obj ((cst Λ Y).obj M))),
    ε.IsPush ∧ ε.comp (kap_S (kap_a π _)) π 0 = DerivedArrowOver.cst π M := by
  have h1 : (kap_S ((constantSheafPullbackIso Λ π).hom.app M)).IsPush :=
    (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
  have h2 : (DerivedArrowOver.ofSh (kap_e π ((cst Λ Y).obj M))).IsPush := (kap_tw π ((cst Λ Y).obj M)).hε
  have h3 := h1.comp h2 (Category.id_comp π) (add_zero 0)
  refine ⟨_, h3, ?_⟩
  rw [DerivedArrowOver.comp_assoc _ _ _ _ (Category.comp_id π) (Category.comp_id π) _ (add_zero 0) (add_zero 0), ofSh_comp_sheafArrow, kap_ae]
  exact (sheafArrow_comp_ofSh _ _).trans (congrArg DerivedArrowOver.ofSh (Category.id_comp _))
theorem kap_cst_act (n : ℤ) : ∃ i : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((kap_P Λ π).obj ((cst Λ Y).obj M))) n →ₗ[Λ]
    EtaleHypercohomology ((singleTerm₂ Λ Y').obj ((cst Λ Y').obj M)) n, Function.Bijective i ∧
    ∀ c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) n, i ((kap_S (kap_a π _)).comp c (𝟙 Y) n) = (DerivedArrowOver.cst π M).act c n := by
  obtain ⟨ε, h2, h3⟩ := kap_cst_push (π := π) M
  refine ⟨ε.actLinearMap n n (zero_add n), h2.acyc n n (zero_add n), fun c => ?_⟩
  rw [← h3, ← DerivedArrowOver.act_act ε (kap_S (kap_a π _)) c (Category.comp_id π) (zero_add n) (zero_add n) (add_zero 0), DerivedArrowOver.act_id_map]
  rfl
theorem kap_h0 [ConnectedSpace Y'] (y : one Λ Y ⟶ (kap_P Λ π).obj ((cst Λ Y).obj M)) : ∃ b, b ≫ kap_a π _ = y := by
  obtain ⟨i, hi, hi'⟩ := kap_cst_act (π := π) M 0
  obtain ⟨p⟩ : Nonempty Y' := inferInstance
  obtain ⟨b, hb⟩ := sheafArrow_bijective.2 ((lcEquiv Y M).symm (LocallyConstant.const Y (lcEquiv Y' M (i (kap_S y)) p)))
  refine ⟨b, sheafArrow_bijective.1 (hi.1 ((lcEquiv Y' M).injective ?_))⟩
  ext x
  rw [← sheafArrow_comp, hi', lcEquiv_act, hb, LinearEquiv.apply_symm_apply]
  exact (lcEquiv Y' M (i (kap_S y))).apply_eq_of_preconnectedSpace _ _
variable (hf : kap_Fib Λ π σ w)
theorem kap_op_act (F : Sh Λ Y) (β : one Λ Y ⟶ F) : (kap_op w hf _).act (kap_S β) 1 =
    (Tri.ofSES ((kap_pre w hf).shortExact_functorial_sequence F)).c.comp (kap_S (β ≫ (kap_pre w hf).c F)) (𝟙 Y) 1 := by
  rw [DerivedArrowOver.act_id_map, kapOp_single_eq_connecting_comp, ← sheafArrow_comp]
  exact DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 1)
    (add_zero 0) (add_zero 1)
theorem kap_op_inj [ConnectedSpace Y'] :
    Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 0 => (kap_op w hf _).act c 1 := by
  refine (injective_iff_map_eq_zero ((kap_op w hf ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M))).actLinearMap 0 1)).2 fun b hb => ?_
  obtain ⟨β, rfl⟩ := sheafArrow_bijective.2 b
  obtain ⟨y, hy⟩ := Tri.ex₃ _ 0 1 (add_zero 1) _ _ ((kap_op_act w hf _ β).symm.trans hb)
  obtain ⟨η, rfl⟩ := sheafArrow_bijective.2 y
  have h1 : η ≫ (kap_pre w hf).q _ = β ≫ (kap_pre w hf).c _ := sheafArrow_bijective.1 ((sheafArrow_comp _ _).symm.trans hy)
  obtain ⟨β', hβ⟩ : ∃ β', β' ≫ (kap_pre w hf).a _ = η := kap_h0 M η
  have h2 : β ≫ (kap_pre w hf).a _ = 0 := by
    rw [← kap_Pre.c_t, ← reassoc_of% h1, ← hβ, Category.assoc, reassoc_of% kap_Pre.a_q, zero_comp, comp_zero]
  rw [zero_of_comp_mono _ h2, ← sub_self (0 : one Λ Y ⟶ _), sheafArrow_sub, sub_self]
theorem kap_op_ker [ConnectedSpace Y'] (c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 1) (hc : (DerivedArrowOver.cst π M).act c 1 = 0) :
    ∃ b : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 0, (kap_op w hf _).act b 1 = c := by
  obtain ⟨i, hi, hi'⟩ := kap_cst_act (π := π) M 1
  have h0 := hi.1 ((hi' c).trans (hc.trans (map_zero i).symm))
  obtain ⟨y, hy⟩ := Tri.ex₁ (Tri.ofSES ((kap_pre w hf).shortExact_functorial_sequence ((cst Λ Y).obj M))) 0 1 (add_zero 1) _ c h0
  obtain ⟨ω, rfl⟩ := sheafArrow_bijective.2 y
  obtain ⟨β, hβ⟩ : ∃ β, β ≫ (kap_pre w hf).a _ = ω ≫ (kap_pre w hf).t _ := kap_h0 M _
  refine ⟨kap_S β, (kap_op_act w hf _ β).trans (Eq.trans ?_ hy)⟩
  have : β ≫ (kap_pre w hf).c _ = ω := by rw [← cancel_mono ((kap_pre w hf).t _), Category.assoc, kap_Pre.c_t, hβ]
  rw [this]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem exists_sub_eq_of_sum_eq_zero {R M : Type} [Fintype R] [DecidableEq R] [AddCommGroup M] (nx : R → R) (hn : Function.Injective nx)
    (r₀ : R) (h₂ : ∀ P : R → Prop, P r₀ → (∀ r, P r → P (nx r)) → ∀ r, P r) (y : R → M) (hy : ∑ r, y r = 0) :
    ∃ z : R → M, ∀ r, z (nx r) - z r = y r := by
  let u : (R → M) →+ (R → M) := AddMonoidHom.mk' (fun z r => z (nx r) - z r) (fun a b => by
    funext r; simp only [Pi.add_apply]; abel)
  have key : ∀ r, ∀ m : M, Pi.single r m - Pi.single r₀ m ∈ u.range := by
    refine h₂ _ (fun m => by rw [sub_self]; exact zero_mem _) (fun r hr m => ?_)
    have h1 : (Pi.single r m - Pi.single (nx r) m : R → M) ∈ u.range := ⟨Pi.single (nx r) m, by
      funext r'
      show (Pi.single (nx r) m : R → M) (nx r') - (Pi.single (nx r) m : R → M) r' = _
      simp only [Pi.sub_apply, Pi.single_apply, hn.eq_iff]⟩
    have := sub_mem (hr m) h1
    convert this using 1; abel
  have h3 := sum_mem (S := u.range) (t := Finset.univ) fun r _ => key r (y r)
  have h4 : ∑ r, (Pi.single r (y r) - Pi.single r₀ (y r) : R → M) = y := by
    funext r'
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
    by_cases h : r' = r₀ <;> simp [h, hy]
  rw [h4] at h3
  obtain ⟨z, hz⟩ := h3
  exact ⟨z, fun r => congrFun hz r⟩
theorem exact_and_epi_of_comp_eq_norm {C : Type*} [Category* C] [Abelian C] (Γ : C ⥤ ModuleCat.{0} Λ) [Γ.Additive] [Γ.Faithful] {G L : C}
    (a : G ⟶ L) (u N : L ⟶ L) {R : Type} [Fintype R] (e : R → (L ⟶ G)) (nx : R → R) (hn : Function.Injective nx)
    (r₀ : R) (h₂ : ∀ P : R → Prop, P r₀ → (∀ r, P r → P (nx r)) → ∀ r, P r)
    (ha : ∀ r, a ≫ e r = 𝟙 G) (hu : ∀ r, u ≫ e r = e (nx r) - e r) (hN : ∀ r, N ≫ e r = ∑ r', e r')
    (hb : Function.Bijective fun (y : Γ.obj L) r => Γ.map (e r) y) :
    (∀ w, (ShortComplex.mk a u w).Exact) ∧ N ≫ u = 0 ∧ ∀ τ : L ⟶ G, τ ≫ a = N →
      Epi τ ∧ u ≫ τ = 0 ∧ ∀ w, (ShortComplex.mk u τ w).Exact := by
  classical
  have ea : ∀ r b, Γ.map (e r) (Γ.map a b) = b := fun r b => by
    rw [← ConcreteCategory.comp_apply, ← Γ.map_comp, ha, Γ.map_id]; rfl
  have eu : ∀ r y, Γ.map (e r) (Γ.map u y) = Γ.map (e (nx r)) y - Γ.map (e r) y := fun r y => by
    rw [← ConcreteCategory.comp_apply, ← Γ.map_comp, hu, Γ.map_sub]; rfl
  refine ⟨fun w => Functor.reflects_exact_of_faithful Γ _ ((ShortComplex.moduleCat_exact_iff _).2 fun y hy => ?_),
    ?_, fun τ hτ => ?_⟩
  · replace hy : Γ.map u y = 0 := hy
    refine ⟨Γ.map (e r₀) y, hb.1 (funext fun r => (ea r _).trans ?_)⟩
    refine h₂ (fun r => Γ.map (e r₀) y = Γ.map (e r) y) rfl (fun r hr => hr.trans ?_) r
    have := eu r y
    rw [hy, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  · apply Γ.map_injective
    ext y
    refine hb.1 (funext fun r => ?_)
    have : (N ≫ u) ≫ e r = 0 ≫ e r := by
      rw [Category.assoc, hu, Preadditive.comp_sub, hN, hN, sub_self, zero_comp]
    have := congrArg (fun f => Γ.map f y) this
    simp only [Γ.map_comp (N ≫ u), Γ.map_comp 0, ConcreteCategory.comp_apply] at this
    exact this
  · have h : τ = ∑ r, e r := by rw [← hN r₀, ← hτ, Category.assoc, ha, Category.comp_id]
    have eτ : ∀ y, Γ.map τ y = ∑ r, Γ.map (e r) y := fun y => by
      rw [h, Γ.map_sum]
      show (∑ r, Γ.map (e r)).hom y = _
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine ⟨Γ.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun b => ?_), ?_,
      fun w => Functor.reflects_exact_of_faithful Γ _ ((ShortComplex.moduleCat_exact_iff _).2 fun y hy => ?_)⟩
    · obtain ⟨y, hy⟩ := hb.2 (Pi.single r₀ b)
      refine ⟨y, (eτ y).trans ?_⟩
      have := fun r => congrFun hy r
      dsimp only at this
      simp only [this]
      simp
    · rw [h, Preadditive.comp_sum]
      simp only [hu, Finset.sum_sub_distrib]
      rw [(Finite.injective_iff_bijective.1 hn).sum_comp e, sub_self]
    · replace hy : Γ.map τ y = 0 := hy
      obtain ⟨z, hz⟩ := exists_sub_eq_of_sum_eq_zero nx hn r₀ h₂ (fun r => Γ.map (e r) y) ((eτ y).symm.trans hy)
      obtain ⟨z, rfl⟩ := hb.2 z
      exact ⟨z, hb.1 (funext fun r => (eu r z).trans (hz r))⟩
theorem exists_shortExact_pair_factor {C : Type*} [Category* C] [Abelian C] {G L : C} (a : G ⟶ L) (u : L ⟶ L) (τ : L ⟶ G) [Mono a] [Epi τ]
    {w w'} (h : (ShortComplex.mk a u w).Exact) (h' : (ShortComplex.mk u τ w').Exact) :
    ∃ (R : C) (q : L ⟶ R) (t : R ⟶ L) (w₁ : a ≫ q = 0) (w₂ : t ≫ τ = 0),
      (ShortComplex.mk a q w₁).ShortExact ∧ (ShortComplex.mk t τ w₂).ShortExact := by
  have hm : Mono (cokernel.desc a u w) := (ShortComplex.exact_iff_mono_cokernel_desc _).1 h
  have e : cokernel.π a ≫ cokernel.desc a u w = u := cokernel.π_desc _ _ _
  have w₂ : cokernel.desc a u w ≫ τ = 0 := by rw [← cancel_epi (cokernel.π a), reassoc_of% e, w', comp_zero]
  refine ⟨_, cokernel.π a, cokernel.desc a u w, cokernel.condition _, w₂,
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }, { exact := ?_ }⟩
  let φ : ShortComplex.mk u τ w' ⟶ ShortComplex.mk _ τ w₂ :=
    { τ₁ := cokernel.π a, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := by simp, comm₂₃ := by simp }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h'
section
variable {π : Y' ⟶ Y} [IsFinite π] {σ : Y' ⟶ Y'} [IsIso σ] (w : σ ≫ π = π) {G : Type} [Fintype G]
  (s : G → (Y' ⟶ Y')) (hs : ∀ g, s g ≫ π = π)
def geomFibresTorsor : Prop := ∀ x : GPt Y, ∃ r₀ : {r // r ≫ π = x.x},
    (∀ r : {r // r ≫ π = x.x}, Function.Bijective fun g =>
      (⟨r.1 ≫ s g, by rw [Category.assoc, hs, r.2]⟩ : {r // r ≫ π = x.x})) ∧
    ∀ P : {r // r ≫ π = x.x} → Prop, P r₀ →
      (∀ r, P r → P ⟨r.1 ≫ σ, by rw [Category.assoc, w, r.2]⟩) → ∀ r, P r
theorem stalk_exact_and_epi_kapU (hf : geomFibresTorsor w s hs) (F : Sh Λ Y) (x : GPt Y) : Mono ((pb Λ x.x).map (kap_a π F)) ∧
    (∀ w', (ShortComplex.mk ((pb Λ x.x).map (kap_a π F)) ((pb Λ x.x).map (kap_u w F)) w').Exact) ∧
    (pb Λ x.x).map (∑ g, kap_s (s g) (hs g) F) ≫ (pb Λ x.x).map (kap_u w F) = 0 ∧
    ∀ τ, τ ≫ (pb Λ x.x).map (kap_a π F) = (pb Λ x.x).map (∑ g, kap_s (s g) (hs g) F) →
      Epi τ ∧ (pb Λ x.x).map (kap_u w F) ≫ τ = 0 ∧ ∀ w', (ShortComplex.mk ((pb Λ x.x).map (kap_u w F)) τ w').Exact := by
  classical
  obtain ⟨r₀, h₁, h₂⟩ := hf x
  have : Fintype {r // r ≫ π = x.x} := Fintype.ofSurjective _ (h₁ r₀).2
  choose e he using fun r : {r // r ≫ π = x.x} => kap_exists_ev r.1 r.2 F
  have := cst_isEquivalence (Λ := Λ) (Ω := x.Ω)
  have := (cstAdj Λ (Sp x.Ω)).isEquivalence_right_of_isEquivalence_left
  have : (Γ' Λ (Sp x.Ω)).Additive := Functor.additive_of_preserves_binary_products _
  have hb := kap_T.ev_bij (T := kap_tw π F) (bounded_single₂ F) (kapK_isCartesianOfDegree x.x F) (kapK_isCartesianOfDegree x.x ((kap_P Λ π).obj F))
    (fun r => kap_S (e r)) (fun r => by rw [sheafArrow_comp_ofSh, Category.id_comp]; exact he r) 0
  have hb' : Function.Bijective fun (y : (Γ' Λ (Sp x.Ω)).obj ((pb Λ x.x).obj ((kap_P Λ π).obj F))) r =>
      (Γ' Λ (Sp x.Ω)).map (e r) y := by
    rw [← Function.Bijective.of_comp_iff _ (h0Equiv _).bijective]
    have := (Function.Bijective.piMap fun _ : {r // r ≫ π = x.x} => (h0Equiv ((pb Λ x.x).obj F)).bijective).comp hb
    convert this using 1
    funext y r
    exact (h0Equiv_map (e r) y).symm
  refine ⟨(SplitMono.mk _ (kap_ev_a (he r₀))).mono, exact_and_epi_of_comp_eq_norm (Γ' Λ (Sp x.Ω)) _ _ _ e _ (fun r r' h => ?_) r₀ h₂
    (fun r => kap_ev_a (he r)) (fun r => ?_) (fun r => ?_) hb'⟩
  · exact Subtype.ext ((cancel_mono σ).1 (congrArg Subtype.val h))
  · rw [kap_u, Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Category.id_comp,
      kap_ev_s w (he r) (he ⟨r.1 ≫ σ, by rw [Category.assoc, w, r.2]⟩)]
  · rw [Functor.map_sum, Preadditive.sum_comp, ← (h₁ r).sum_comp e]
    exact Finset.sum_congr rfl fun g _ =>
      kap_ev_s (hs g) (he r) (he ⟨r.1 ≫ s g, by rw [Category.assoc, hs, r.2]⟩)
theorem exists_shortExact_pair_comp_eq_sum (hf : geomFibresTorsor w s hs) (F : Sh Λ Y) :
    ∃ (τ : (kap_P Λ π).obj F ⟶ F) (R : Sh Λ Y) (q : _ ⟶ R) (t : R ⟶ _) (w₁ : kap_a π F ≫ q = 0) (w₂ : t ≫ τ = 0),
      τ ≫ kap_a π F = ∑ g, kap_s (s g) (hs g) F ∧
      (ShortComplex.mk _ q w₁).ShortExact ∧ (ShortComplex.mk t τ w₂).ShortExact := by
  have H := stalk_exact_and_epi_kapU w s hs hf F
  have hm : Mono (kap_a π F) := mono_of_small _ fun x _ => (H x).1
  have h1 : (ShortComplex.mk _ _ (pushPull_unit_comp_eq_zero w F)).Exact := exact_of_small _ fun x _ => (H x).2.1 _
  have h2 : (∑ g, kap_s (s g) (hs g) F) ≫ kap_u w F = 0 := sh_ext_small _ _ fun x _ => by
    rw [Functor.map_comp, (H x).2.2.1, Functor.map_zero]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ≫ kap_a π F = ∑ g, kap_s (s g) (hs g) F := ⟨h1.lift _ h2, h1.lift_f _ h2⟩
  have H' := fun x : GPt Y => (H x).2.2.2 ((pb Λ x.x).map τ) (by rw [← Functor.map_comp, hτ])
  have he : Epi τ := epi_of_small _ fun x _ => (H' x).1
  have h3 : kap_u w F ≫ τ = 0 := sh_ext_small _ _ fun x _ => by
    rw [Functor.map_comp, (H' x).2.1, Functor.map_zero]
  have h4 : (ShortComplex.mk _ _ h3).Exact := exact_of_small _ fun x _ => (H' x).2.2 _
  obtain ⟨R, q, t, w₁, w₂, a, b⟩ := exists_shortExact_pair_factor _ _ _ h1 h4
  exact ⟨τ, R, q, t, w₁, w₂, hτ, a, b⟩
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section gal
variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
theorem spm_algEquiv_mul (g h : L ≃ₐ[E] L) :
    specMapOfRingHom₂ (g : L →+* L) ≫ specMapOfRingHom₂ (h : L →+* L) = specMapOfRingHom₂ ((g * h : L ≃ₐ[E] L) : L →+* L) :=
  (spm_comp_eq_comp_spm (h : L →+* L) (g : L →+* L)).symm
theorem specMap_one₂ : specMapOfRingHom₂ ((1 : L ≃ₐ[E] L) : L →+* L) = 𝟙 (Sp L) := Spec.map_id _
instance isIso_spm_algEquiv (g : L ≃ₐ[E] L) : IsIso (specMapOfRingHom₂ (g : L →+* L)) :=
  ⟨specMapOfRingHom₂ ((g⁻¹ : L ≃ₐ[E] L) : L →+* L), by rw [spm_algEquiv_mul, mul_inv_cancel, specMap_one₂],
    by rw [spm_algEquiv_mul, inv_mul_cancel, specMap_one₂]⟩
theorem geomFibresTorsor_of_generator (σ : L ≃ₐ[E] L) (hσ : ∀ g, ∃ n : ℕ, σ ^ n = g) :
    geomFibresTorsor (π := specMapOfRingHom₂ (algebraMap E L)) (galois_spm_algEquiv_comp_spm_algebraMap σ) (fun g : L ≃ₐ[E] L => specMapOfRingHom₂ (g : L →+* L)) galois_spm_algEquiv_comp_spm_algebraMap := by
  intro x
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of E ⟶ CommRingCat.of x.Ω, Spec.map φ = x.x := ⟨_, Spec.map_preimage _⟩
  let _ : Algebra E x.Ω := φ.hom.toAlgebra
  have A : ∀ r : {r // r ≫ specMapOfRingHom₂ (algebraMap E L) = x.x}, ∃ a : L →ₐ[E] x.Ω, specMapOfRingHom₂ (a : L →+* x.Ω) = r.1 := fun r => by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of L ⟶ CommRingCat.of x.Ω, Spec.map ψ = r.1 := ⟨_, Spec.map_preimage _⟩
    have : CommRingCat.ofHom (algebraMap E L) ≫ ψ = φ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, hφ]; exact r.2
    exact ⟨{ ψ.hom with commutes' := fun c => congrArg (fun f => f.hom c) this }, hψ⟩
  have B : ∀ r : {r // r ≫ specMapOfRingHom₂ (algebraMap E L) = x.x}, Function.Bijective fun g : L ≃ₐ[E] L =>
      (⟨r.1 ≫ specMapOfRingHom₂ (g : L →+* L), by rw [Category.assoc, galois_spm_algEquiv_comp_spm_algebraMap, r.2]⟩ : {r // r ≫ specMapOfRingHom₂ (algebraMap E L) = x.x}) := by
    intro r
    obtain ⟨a, ha⟩ := A r
    refine ⟨fun g g' h => ?_, fun r' => ?_⟩
    · have h1 : r.1 ≫ specMapOfRingHom₂ (g : L →+* L) = r.1 ≫ specMapOfRingHom₂ (g' : L →+* L) := congrArg Subtype.val h
      rw [← ha, ← spm_comp_eq_comp_spm, ← spm_comp_eq_comp_spm] at h1
      have h2 := Spec.map_injective h1
      ext y
      exact a.injective (congrArg (fun f => f.hom y) h2)
    · obtain ⟨b, hb⟩ := A r'
      obtain ⟨g, hg⟩ := exists_algEquiv_eq_comp_of_normal a b
      refine ⟨g, Subtype.ext ?_⟩
      show r.1 ≫ _ = _
      rw [← ha, ← hb, ← spm_comp_eq_comp_spm, hg]; rfl
  let a₀ : L →ₐ[E] x.Ω := IsAlgClosed.lift
  let r₀ : {r // r ≫ specMapOfRingHom₂ (algebraMap E L) = x.x} := ⟨specMapOfRingHom₂ (a₀ : L →+* x.Ω), by
    rw [← spm_comp_eq_comp_spm, ← hφ, a₀.comp_algebraMap]; rfl⟩
  refine ⟨r₀, B, fun P h₀ h₁ r => ?_⟩
  obtain ⟨g, rfl⟩ := (B r₀).2 r
  obtain ⟨n, rfl⟩ := hσ g
  induction n with
  | zero =>
    convert h₀
    exact Subtype.ext (by rw [pow_zero]; exact (congrArg (r₀.1 ≫ ·) specMap_one₂).trans (Category.comp_id _))
  | succ n ih =>
    convert h₁ _ ih using 1
    exact Subtype.ext (by dsimp only; rw [Category.assoc, spm_algEquiv_mul, pow_succ])
end gal
variable {Λ : Type} [CommRing Λ] {X Y Y' : SmallScheme₂}
theorem hm_act_zero {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 := (φ.actLinearMap n k h).map_zero
theorem kapS_sum_act {G : Type} (S : Finset G) {F F' : Sh Λ X} (a : G → (F ⟶ F')) (n : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) :
    (kap_S (∑ g ∈ S, a g)).act c n = ∑ g ∈ S, (kap_S (a g)).act c n := by
  classical
  have ad : ∀ b b' : F ⟶ F', (kap_S (b + b')).act c n = (kap_S b).act c n + (kap_S b').act c n := fun b b' => by
    have := sheafArrow_sub (b + b') b'
    rw [add_sub_cancel_right, eq_sub_iff_add_eq] at this
    rw [← this, DerivedArrowOver.add_act]
  induction S using Finset.induction_on with
  | empty =>
    have := ad 0 0
    rw [add_zero] at this
    rw [Finset.sum_empty, Finset.sum_empty]; exact left_eq_add.1 this
  | insert g S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ad, ih]
section
variable {π : Y' ⟶ Y} [IsFinite π] {σ : Y' ⟶ Y'} [IsIso σ] (w : σ ≫ π = π) {G : Type} [Fintype G]
  (s : G → (Y' ⟶ Y')) (hs : ∀ g, s g ≫ π = π)
theorem cohomology_two_eq_zero_of_res_eq_zero_of_norm_surjective (hf : geomFibresTorsor w s hs) (F : Sh Λ Y) {M : D Λ Y'} (κ : DerivedArrowOver π 0 M ((singleTerm₂ Λ Y).obj F)) (hκ : κ.IsCartesianOfDegree)
    (ρ : ∀ g, DerivedArrowOver (s g) 0 M M) (hρ : ∀ g, (ρ g).comp κ π 0 (hs g) = κ) (h1 : Subsingleton (EtaleHypercohomology M 1))
    (hi : Function.Injective fun z : EtaleHypercohomology _ 0 => κ.act z 0)
    (hn : ∀ z : EtaleHypercohomology _ 0, ∃ y : EtaleHypercohomology M 0, ∑ g, (ρ g).act y 0 = κ.act z 0)
    (c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj F) 2) (hc : κ.act c 2 = 0) : c = 0 := by
  have z0 := kap_T.z0
  have iπ := Category.id_comp π
  have iπ' := Category.comp_id π
  obtain ⟨τ, R, q, t, w₁, w₂, hτ, S₁, S₂⟩ := exists_shortExact_pair_comp_eq_sum w s hs hf F
  let T := kap_tw π F
  obtain ⟨i, hi'⟩ := (T.hκ.bij (𝟙 Y') π iπ 0 0 rfl M).2 κ
  replace hi' : i.comp T.κ π 0 = κ := hi'
  have ic : i.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp iπ z0 (hi' ▸ hκ) T.hκ
  let ε := i.comp T.ε π 0
  have hε : ε.Acyc := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree i).2 ic).comp T.hε iπ z0).acyc
  have ha : ε.comp (kap_S (kap_a π F)) π 0 = κ := by
    rw [DerivedArrowOver.comp_assoc i T.ε _ iπ iπ' iπ' z0 z0 z0, ← hi']; exact congrArg (i.comp · π 0) T.ha
  have hg : ∀ g, ε.comp (kap_S (kap_s (s g) (hs g) F)) π 0 = (ρ g).comp ε π 0 (hs g) := fun g => by
    obtain ⟨h, θ, a, b⟩ := (kap_rel_s (s g) (hs g) F).out iπ'
    rw [DerivedArrowOver.comp_id] at a
    have e : i.comp θ (s g) 0 = (ρ g).comp i (s g) 0 := by
      apply (T.hκ.bij (s g) π h 0 0 rfl M).1
      dsimp only
      rw [DerivedArrowOver.comp_assoc i θ _ (Category.id_comp _) h h z0 z0 z0, a,
        DerivedArrowOver.comp_assoc (ρ g) i _ (Category.comp_id _) iπ h z0 z0 z0, hi', hρ]
    rw [DerivedArrowOver.comp_assoc i T.ε _ iπ iπ' iπ' z0 z0 z0, b, ← DerivedArrowOver.comp_assoc i θ _ (Category.id_comp _) h h z0 z0 z0, e,
      DerivedArrowOver.comp_assoc (ρ g) i _ (Category.comp_id _) iπ h z0 z0 z0]
  have aa : ∀ (n : ℤ) (x : EtaleHypercohomology _ n), ε.act ((kap_S (kap_a π F)).act x n) n = κ.act x n := fun n x => by
    rw [DerivedArrowOver.act_act ε _ x iπ' (zero_add n) (zero_add n) z0, ha]
  have c1 : (kap_S (kap_a π F)).act c 2 = 0 := (hε 2 2 (zero_add _)).1 (by
    dsimp only; rw [aa, hc, hm_act_zero])
  rw [DerivedArrowOver.act_id_map] at c1
  obtain ⟨y, rfl⟩ := (Tri.ofSES S₁).ex₁ 1 2 rfl _ c c1
  have := (hε 1 1 (zero_add _)).1.subsingleton
  obtain ⟨z, rfl⟩ := (Tri.ofSES S₂).ex₁ 0 1 rfl _ y (Subsingleton.elim _ _)
  obtain ⟨p, hp⟩ := hn z
  obtain ⟨p, rfl⟩ := (hε 0 0 z0).2 p
  have hz : (kap_S τ).act p 0 = z := hi (by
    dsimp only at hp ⊢
    rw [← aa, DerivedArrowOver.act_act _ _ p (Category.id_comp _) z0 z0 z0, sheafArrow_comp, hτ, kapS_sum_act, ← hp]
    refine (map_sum (ε.actLinearMap 0 0) _ _).trans (Finset.sum_congr rfl fun g _ => ?_)
    show ε.act _ 0 = _
    rw [DerivedArrowOver.act_act ε _ p iπ' z0 z0 z0, hg, DerivedArrowOver.act_act _ ε p (hs g) z0 z0 z0])
  rw [DerivedArrowOver.act_id_map] at hz
  have i1 := Category.id_comp (𝟙 Y)
  have : (Tri.ofSES S₂).c.comp z (𝟙 Y) 1 = 0 := by
    rw [← hz]
    refine (DerivedArrowOver.comp_assoc (Tri.ofSES S₂).c (Tri.ofSES S₂).b p i1 i1 i1 (add_zero 1) z0 (add_zero 1)).symm.trans ?_
    rw [Tri.c_b, DerivedArrowOver.zero_comp]
  rw [this, DerivedArrowOver.comp_zero]
end
end EtaleCohomologyTheory
end
end
