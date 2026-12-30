import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietorisSquare
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FibreCoefficients
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.BarComplexPushforward
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]

section assoc
variable {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem asR (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {ef efg} {fg} (h₂ : f ≫ g = fg) {h₁ h₃ k₁ k₂} :
    (α.comp φ ef 0 h₁ k₁).comp ψ efg 0 h₃ k₂ =
      α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ _ _ _
theorem asL (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) {fg efg} {ef} (h₁ : e ≫ f = ef) {h₂ h₃ k₁ k₂} :
    α.comp (φ.comp ψ fg 0 h₂ k₁) efg 0 h₃ k₂ =
      (α.comp φ ef 0 h₁).comp ψ efg 0 (by rw [← h₃, ← h₂, ← h₁]; simp) :=
  (DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ _ _ _ _).symm
end assoc

variable {Xb X Xb' X' S S' V V' Wc : SmallScheme₂} {j : X ⟶ Xb} [IsOpenImmersion j] {j' : X' ⟶ Xb'} {c : X' ⟶ X} {cb : Xb' ⟶ Xb}
  {ε : S ⟶ Xb} {ε' : S' ⟶ Xb'} {jV : V ⟶ S} {eV : V ⟶ X} {jV' : V' ⟶ S'} {eV' : V' ⟶ X'}
  {P₀ : D Λ X} {Qt Q : D Λ Xb} {e₁ : DerivedArrowOver j 0 P₀ Qt} {ρ : DerivedArrowOver j 0 P₀ Q} {a : DerivedArrowOver (𝟙 Xb) 0 Q Qt}
  {P₁ : D Λ V} {χ₀ : DerivedArrowOver eV 0 P₁ P₀} {N : D Λ S} {NV : D Λ V} {cN : DerivedArrowOver jV 0 NV N} {b : DerivedArrowOver (𝟙 V) 0 NV P₁} {w : DerivedArrowOver ε 0 N Qt}

theorem two_id (he₁ : e₁.IsExt0) (sq : IsPullback jV eV ε j) (ha : ρ.comp a j 0 = e₁)
    (hw : cN.comp w (jV ≫ ε) 0 = (b.comp χ₀ eV 0).comp e₁ (jV ≫ ε) 0 sq.w.symm)
    {M : D Λ S} {MV : D Λ V} {cM : DerivedArrowOver jV 0 MV M} (hcM : cM.IsCartesianOfDegree) {pu : DerivedArrowOver (𝟙 S) 0 M N} {pl : DerivedArrowOver (𝟙 V) 0 MV NV}
    (hpl : cM.comp pu jV 0 = pl.comp cN jV 0) {cl : DerivedArrowOver (𝟙 V) 0 MV (done Λ V)} {τ₁ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₁}
    (h2 : pl.comp b (𝟙 _) 0 = cl.comp τ₁ (𝟙 _) 0) {τ₀ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₀}
    (hτ : τ₁.comp χ₀ eV 0 = (DerivedArrowOver.u eV).comp τ₀ eV 0) {J : D Λ Xb} {e : DerivedArrowOver j 0 (done Λ X) J} {κ : DerivedArrowOver (𝟙 Xb) 0 J Q}
    (hκ : τ₀.comp ρ j 0 = e.comp κ j 0) {x : DerivedArrowOver ε 0 M J}
    (hx : cM.comp x (jV ≫ ε) 0 = (cl.comp (DerivedArrowOver.u eV) eV 0).comp e (jV ≫ ε) 0 sq.w.symm) :
    pu.comp w ε 0 = x.comp (κ.comp a (𝟙 _) 0) ε 0 := by
  apply (he₁.bijective_cartesian_comp_of_ext0 sq cM hcM 0 (jV ≫ ε) rfl).1
  dsimp only
  have l : cM.comp (pu.comp w ε 0) (jV ≫ ε) 0 =
      ((cl.comp (DerivedArrowOver.u eV) eV 0).comp τ₀ eV 0).comp e₁ (jV ≫ ε) 0 sq.w.symm := by
    rw [asL cM pu w (Category.comp_id _), hpl, asR pl cN w rfl, hw, asL pl _ e₁ (Category.id_comp eV),
      asL pl b χ₀ (Category.id_comp _), h2, asR cl τ₁ χ₀ (Category.id_comp _), hτ,
      asL cl (DerivedArrowOver.u eV) τ₀ (Category.id_comp _)]
  have r : cM.comp (x.comp (κ.comp a (𝟙 _) 0) ε 0) (jV ≫ ε) 0 =
      ((cl.comp (DerivedArrowOver.u eV) eV 0).comp τ₀ eV 0).comp e₁ (jV ≫ ε) 0 sq.w.symm := by
    rw [asL cM x _ rfl, hx, asR _ e _ (Category.comp_id j), asL e κ a (Category.comp_id j), ← hκ,
      asR τ₀ ρ a (Category.comp_id j), ha, asL _ τ₀ e₁ (Category.comp_id eV)]
  exact l.trans r.symm

theorem one_id (he₁ : e₁.IsExt0) (sq : IsPullback jV eV ε j) (sq' : IsPullback jV' eV' ε' j')
    (sqc : IsPullback j' c cb j) (ha : ρ.comp a j 0 = e₁)
    (hw : cN.comp w (jV ≫ ε) 0 = (b.comp χ₀ eV 0).comp e₁ (jV ≫ ε) 0 sq.w.symm)
    {f : S' ⟶ S} (hf : f ≫ ε = ε' ≫ cb) {r' : V' ⟶ V} (hr' : r' ≫ jV = jV' ≫ f) (hre : r' ≫ eV = eV' ≫ c)
    {cV : Wc ⟶ V} {gV : Wc ⟶ X'} (hg : gV ≫ c = cV ≫ eV) {r : V' ⟶ Wc} (hr : r ≫ cV = r') (hrg : r ≫ gV = eV')
    {M : D Λ S'} {MV : D Λ V'} {cM : DerivedArrowOver jV' 0 MV M} (hcM : cM.IsCartesianOfDegree) {ι : DerivedArrowOver f 0 M N} {iV : DerivedArrowOver r' 0 MV NV}
    (hiV : iV.comp cN (jV' ≫ f) 0 hr' = cM.comp ι (jV' ≫ f) 0) {cl : DerivedArrowOver (𝟙 V') 0 MV (done Λ V')}
    {φ₁ : DerivedArrowOver cV 0 (done Λ Wc) P₁} (h1 : iV.comp b r' 0 = (cl.comp (DerivedArrowOver.u r) r 0).comp φ₁ r' 0 hr)
    {φ₀ : DerivedArrowOver c 0 (done Λ X') P₀} (hBC : φ₁.comp χ₀ (gV ≫ c) 0 hg.symm = (DerivedArrowOver.u gV).comp φ₀ (gV ≫ c) 0)
    {J' : D Λ Xb'} {e' : DerivedArrowOver j' 0 (done Λ X') J'} {ψ : DerivedArrowOver cb 0 J' Q}
    (hψ : e'.comp ψ (j' ≫ cb) 0 = φ₀.comp ρ (j' ≫ cb) 0 sqc.w.symm) {x : DerivedArrowOver ε' 0 M J'}
    (hx : cM.comp x (jV' ≫ ε') 0 = (cl.comp (DerivedArrowOver.u eV') eV' 0).comp e' (jV' ≫ ε') 0 sq'.w.symm) :
    ι.comp w (ε' ≫ cb) 0 hf = x.comp (ψ.comp a cb 0) (ε' ≫ cb) 0 := by
  have big : IsPullback jV' (eV' ≫ c) (ε' ≫ cb) j := (sq'.flip.paste_horiz sqc.flip).flip
  apply (he₁.bijective_cartesian_comp_of_ext0 big cM hcM 0 (jV' ≫ ε' ≫ cb) rfl).1
  dsimp only
  have l : cM.comp (ι.comp w (ε' ≫ cb) 0 hf) (jV' ≫ ε' ≫ cb) 0 =
      ((cl.comp (DerivedArrowOver.u eV') eV' 0).comp φ₀ (eV' ≫ c) 0).comp e₁ (jV' ≫ ε' ≫ cb) 0 big.w.symm := by
    have hu : (DerivedArrowOver.u (Λ := Λ) r).comp (DerivedArrowOver.u gV) eV' 0 hrg = DerivedArrowOver.u eV' := DerivedArrowOver.cst_comp _ hrg
    rw [asL cM ι w rfl, ← hiV, asR iV cN w rfl, hw, asL iV _ e₁ hre,
      asL iV b χ₀ (Category.comp_id _), h1, asR _ φ₁ χ₀ hg.symm, hBC, asL _ (DerivedArrowOver.u gV) φ₀ hrg,
      asR cl (DerivedArrowOver.u r) (DerivedArrowOver.u gV) hrg, hu]
  have r : cM.comp (x.comp (ψ.comp a cb 0) (ε' ≫ cb) 0) (jV' ≫ ε' ≫ cb) 0 =
      ((cl.comp (DerivedArrowOver.u eV') eV' 0).comp φ₀ (eV' ≫ c) 0).comp e₁ (jV' ≫ ε' ≫ cb) 0 big.w.symm := by
    rw [asL cM x _ rfl, hx, asR _ e' _ rfl, asL e' ψ a rfl, hψ,
      asR φ₀ ρ a (Category.comp_id j), ha, asL _ φ₀ e₁ rfl]
  exact l.trans r.symm

theorem isCartesianOfDegree_comp_of_open_point (he₁ : e₁.IsExt0) (sq : IsPullback jV eV ε j) (hχ : χ₀.IsCartesianOfDegree)
    (hw : cN.comp w (jV ≫ ε) 0 = (b.comp χ₀ eV 0).comp e₁ (jV ≫ ε) 0 sq.w.symm)
    {Z : SmallScheme₂} {x : Z ⟶ V} {t : Z ⟶ S} (hx : x ≫ jV = t) {NZ : D Λ Z} {tr : DerivedArrowOver x 0 NZ NV} {ct : DerivedArrowOver t 0 NZ N}
    (htr : tr.comp cN t 0 = ct) (hb : (tr.comp b x 0).IsCartesianOfDegree) : (ct.comp w (t ≫ ε) 0).IsCartesianOfDegree := by
  rw [← htr, asR tr cN w rfl, hw, asL tr _ e₁ rfl, asL tr b χ₀ (Category.comp_id _)]
  exact (hb.comp hχ _ _).comp he₁.1 _ _

theorem fin_H {f : S' ⟶ S} (hf : f ≫ ε = ε' ≫ cb) {M : D Λ S} {M' : D Λ S'} {J : D Λ Xb} {J' : D Λ Xb'}
    {ι : DerivedArrowOver f 0 M' N} {x' : DerivedArrowOver ε' 0 M' J'} {ψ : DerivedArrowOver cb 0 J' Q} {pu : DerivedArrowOver (𝟙 S) 0 M N} {x : DerivedArrowOver ε 0 M J}
    {κ : DerivedArrowOver (𝟙 Xb) 0 J Q} (h1 : ι.comp w (ε' ≫ cb) 0 hf = x'.comp (ψ.comp a cb 0) (ε' ≫ cb) 0)
    (h2 : pu.comp w ε 0 = x.comp (κ.comp a (𝟙 _) 0) ε 0) (hι : ι.Acyc) (hw : w.Acyc) (hx' : x'.Acyc) (hψ : ψ.Acyc)
    (k : ℤ) (z : EtaleHypercohomology Q k) : ∃ y : EtaleHypercohomology N k, ι.act y k = x'.act (ψ.act z k) k ∧ pu.act y k = x.act (κ.act z k) k := by
  obtain ⟨y, hy⟩ := (hι k k (zero_add k)).2 (x'.act (ψ.act z k) k)
  obtain ⟨zt, rfl⟩ := (hw k k (zero_add k)).2 y
  have e1 : ι.act (w.act zt k) k = x'.act (ψ.act (a.act zt k) k) k := by
    rw [DerivedArrowOver.act_act (d := 0) ι w zt hf (zero_add _) (zero_add _) (zero_add _), h1,
      DerivedArrowOver.act_act (d := 0) ψ a zt (Category.comp_id _) (zero_add _) (zero_add _) (zero_add _),
      DerivedArrowOver.act_act (d := 0) x' _ zt rfl (zero_add _) (zero_add _) (zero_add _)]
  have e2 : a.act zt k = z :=
    (hψ k k (zero_add k)).1 ((hx' k k (zero_add k)).1 (e1.symm.trans hy))
  refine ⟨w.act zt k, hy, ?_⟩
  rw [← e2, DerivedArrowOver.act_act (d := 0) pu w zt (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _), h2,
    DerivedArrowOver.act_act (d := 0) κ a zt (Category.comp_id _) (zero_add _) (zero_add _) (zero_add _),
    DerivedArrowOver.act_act (d := 0) x _ zt (Category.comp_id _) (zero_add _) (zero_add _) (zero_add _)]
end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.FibreMapContinuity UniformisedCohomology.FibreSectionCover UniformisedCohomology.FibrePointLifting UniformisedCohomology.TautologicalSectionClass UniformisedCohomology.OffGraphOpen
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

def CompositeIsPushforwardArrow : Prop := ∀ {P₁ : EtaleCohomologyTheory.D Λ (PreimageEtaleScheme A).left} {φ₁ : DerivedArrowOver (cE (m := m) (A := A)).left 0 (done Λ _) P₁}
  {η : done Λ (VpE m A).left ⟶ (derivedEtalePullback Λ (cE (m := m) (A := A)).left).obj P₁} (_ : IsEtaleShriek η)
  (_ : DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _) (_ : OffDiag (𝟙 _) η φ₁)
  (b : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) P₁)
  (_ : DerivedArrowOver.viaEta η ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cE (m := m) (A := A)).left (eh (PreimageEtaleScheme A)) (eh (VpE m A))
    (e_w _)).comp b (cE (m := m) (A := A)).left 0) = sV hH hP hO hφ)
  (iV : DerivedArrowOver (rE hφ) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A'))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A'))) ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))))
  (_ : iV.comp (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _) (eh (PreimageEtaleScheme A') ≫ spc φ) 0 (rp_comp_jV hφ) =
    (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A')) _).comp (iotaArrow φ (M hH hP hO A') (FibreMapContinuity.loc hH hP hO hφ)) (eh (PreimageEtaleScheme A') ≫ spc φ) 0),
  iV.comp b (rE hφ) 0 = ((cls hH hP hO A').comp (DerivedArrowOver.u (fibreRestrictionEtale hφ)) (fibreRestrictionEtale hφ) 0).comp φ₁ (rE hφ) 0 (fibreRestrictionEtale_comp_cE hφ)

def EbC : Prop := ∀ {P₁ : EtaleCohomologyTheory.D Λ (PreimageEtaleScheme A).left} {φ₁ : DerivedArrowOver (cE (m := m) (A := A)).left 0 (done Λ _) P₁}
  {η : done Λ (VpE m A).left ⟶ (derivedEtalePullback Λ (cE (m := m) (A := A)).left).obj P₁} (_ : IsEtaleShriek η) (_ : φ₁.IsPush)
  (_ : DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _) (_ : OffDiag (𝟙 _) η φ₁)
  (b : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) P₁)
  (_ : DerivedArrowOver.viaEta η ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cE (m := m) (A := A)).left (eh (PreimageEtaleScheme A)) (eh (VpE m A))
    (e_w _)).comp b (cE (m := m) (A := A)).left 0) = sV hH hP hO hφ)
  (t : A.T) (x : Sp ℂ ⟶ (PreimageEtaleScheme A).left) (hx : x ≫ eh (PreimageEtaleScheme A) = evalPoint t),
  ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) x (eh (PreimageEtaleScheme A)) (evalPoint t) hx).comp b x 0).IsCartesianOfDegree

def eE {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) : (PreimageEtaleScheme A).left ⟶ U.X := eV A
def gE (m : U'.Mor U) (A : CompactAnalyticModel U) : (VpE m A).left ⟶ U'.X := gV m A
theorem sqE {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) : IsPullback (eh (PreimageEtaleScheme A)) (eE A) A.ε U.j := OpenPartExtension.sq A
theorem sqG : IsPullback (gE m A) (cE (m := m) (A := A)).left m.c (eE A) := (sqV m A).flip
theorem restrictionMap_comp_etaleStructure : rE hφ ≫ eh (PreimageEtaleScheme A) = eh (PreimageEtaleScheme A') ≫ spc φ := rp_comp_jV hφ
theorem restrictionMap_comp_eq_comp_cover : rE hφ ≫ eE A = eE A' ≫ m.c := rp_comp_eV hφ
theorem fibreRestrictionEtale_comp : fibreRestrictionEtale hφ ≫ gE m A = eE A' := rr_comp_gV hφ
instance : IsFinite (cE (m := m) (A := A)).left := inferInstanceAs (IsFinite (cV m A))
instance : Etale (cE (m := m) (A := A)).left := inferInstanceAs (Etale (cV m A))
theorem extE {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) : (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _).comp (ext hH hP hO A) (eh (PreimageEtaleScheme A) ≫ A.ε) 0 =
    (DerivedArrowOver.comp (cls hH hP hO A) (DerivedArrowOver.u (eE A)) (eE A) 0 (Category.id_comp _)).comp U.e (eh (PreimageEtaleScheme A) ≫ A.ε) 0 (sqE A).w.symm :=
  ext_spec hH hP hO A

theorem isZero_Mp (t : A.T) (ht : ¬ ∃ x s, (bar hH hP hO A).u x s = t) :
    IsZero ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) := by
  have h1 : (PushedLocalHomeomorph hH hP hO hφ).q ⁻¹' {t} = ∅ := by
    ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro he; exact ht (he ▸ mem_img hH hP hO hφ e.2)
  have h2 := (isZero_pb_iff_isZero_stalk (evalPoint t) (P Λ (PushedLocalHomeomorph hH hP hO hφ))).2 (FreeSheafStalks.stalk_isZero (Λ := Λ) _ h1)
  exact ((singleTerm₂ Λ _).map_isZero h2).of_iso (((pb Λ (evalPoint t)).mapDerivedCategorySingleFunctor 0).app _)

theorem w_acyc (hCA : ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) {P₀ : EtaleCohomologyTheory.D Λ U.X}
    (hP₀ : Bdd P₀) {Qt : EtaleCohomologyTheory.D Λ U.Xb} {e₁ : DerivedArrowOver U.j 0 P₀ Qt} (he₁ : e₁.IsExt0) {N : EtaleCohomologyTheory.D Λ (SpecContinuousFunctions A.T)} (hN : Bdd N)
    (w : DerivedArrowOver A.ε 0 N Qt) (hz : ∀ t, (¬ ∃ x s, (bar hH hP hO A).u x s = t) → IsZero ((derivedEtalePullback Λ (evalPoint t)).obj N))
    (hin : ∀ (t : A.T) (x : Sp ℂ ⟶ (PreimageEtaleScheme A).left), x ≫ eh (PreimageEtaleScheme A) = evalPoint t →
      ((DerivedArrowOver.cartesianArrow (evalPoint t) N).comp w (evalPoint t ≫ A.ε) 0).IsCartesianOfDegree) : w.Acyc := by
  have hQ : Bdd Qt := he₁.bdd_c3 hP₀
  have key : ∀ t, ((DerivedArrowOver.cartesianArrow (evalPoint t) N).comp w (evalPoint t ≫ A.ε) 0).IsCartesianOfDegree := fun t => by
    by_cases ht : ∃ x s, (bar hH hP hO A).u x s = t
    · obtain ⟨y, hy⟩ := (mem_im hH hP hO A t).1 ht
      exact hin t ((sqE A).lift (evalPoint t) y hy) ((sqE A).lift_fst _ _ _)
    · rw [cart_comp_isCartesianOfDegree_iff_isIso]
      have h0 := he₁.2 ⟨ℂ, evalPoint t ≫ A.ε⟩ fun h => ht ((mem_im hH hP hO A t).2 (ExtensionAcyclicity.lift_of_range A h))
      have h1 : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj ((derivedEtalePullback Λ A.ε).obj Qt)) := h0.of_iso ((derivedPullbackCompIso Λ (evalPoint t) A.ε _ rfl).app Qt)
      have h2 : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj (N⟦(0 : ℤ)⟧)) :=
        (hz t ht).of_iso ((derivedEtalePullback Λ (evalPoint t)).mapIso ((shiftFunctorZero _ ℤ).app _))
      exact ⟨⟨h2.to_ _, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
  obtain ⟨a', ha'⟩ := (DerivedArrowOver.cart_isCartesianOfDegree A.ε Qt).bij (𝟙 _) A.ε (Category.id_comp _) 0 0 rfl N |>.2 w
  have hc : CartesianAtClosedPoints a' := fun t => by
    have := key t
    rw [← ha', ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (add_zero 0)
      (add_zero 0)] at this
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := closedPointIsoCriterion₂ A.T 0 _ _ a' hN ((DerivedArrowOver.cart_isCartesianOfDegree A.ε Qt).bdd hQ) hc
  have h2 := hCA U.Xb U.f U.pf A.T A.ε A.an Qt hQ
  rw [← ha']
  exact h1.comp h2 _ _
end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.FibreMapContinuity UniformisedCohomology.FibreSectionCover UniformisedCohomology.FibrePointLifting UniformisedCohomology.TautologicalSectionClass UniformisedCohomology.OffGraphOpen
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

theorem ex_w (h1 : CompositeIsPushforwardArrow hH hP hO hφ) (h2 : EbC hH hP hO hφ)
    (hCA : ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ)
    {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} (hm : m.IsTrace ψ κ) :
    ∃ (Qt : EtaleCohomologyTheory.D Λ U.Xb) (a : DerivedArrowOver (𝟙 U.Xb) 0 Q Qt) (w : DerivedArrowOver A.ε 0 (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) Qt), w.Acyc ∧
      (iotaArrow φ (M hH hP hO A') (FibreMapContinuity.loc hH hP hO hφ)).comp w (A'.ε ≫ m.cb) 0 hφ =
        (ext hH hP hO A').comp (ψ.comp a m.cb 0) (A'.ε ≫ m.cb) 0 ∧
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (pu hH hP hO hφ))).comp w A.ε 0 = (ext hH hP hO A).comp (κ.comp a (𝟙 _) 0) A.ε 0 := by
  obtain ⟨-, P₀, φ₀, τ₀, ρ, hφ₀, htr, hρ, hψ, hκ⟩ := hm
  obtain ⟨Qt, e₁, he₁, -⟩ := exists_isExt0 U.j P₀
  obtain ⟨a, ha⟩ := (he₁.bijective_cartesian_comp_of_ext0 (show IsPullback U.j (𝟙 U.X) (𝟙 U.Xb) U.j from IsPullback.of_vert_isIso ⟨by simp⟩)
    ρ hρ 0 U.j (Category.comp_id _)).2 e₁
  obtain ⟨φ₁, τ₁, η, hBC, hpush, hη, hw₁, ho, hτ, hτ'⟩ := CoverTraceBaseChange.cov (sqG (m := m) (A := A)) hφ₀ htr
  obtain ⟨b, hb⟩ := TraceTestObjects.ex_b hη (DerivedArrowOver.tr_isCartesianOfDegree (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cE (m := m) (A := A)).left (eh (PreimageEtaleScheme A))
    (eh (VpE m A)) (e_w _)) (sV hH hP hO hφ)
  obtain ⟨w, hw, -⟩ := he₁.bij (sqE A) (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0
    (b.comp (DerivedArrowOver.cartesianArrow (eE A) P₀) (eE A) 0)
  obtain ⟨iV, hiV⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh (PreimageEtaleScheme A)) (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))).bij (rE hφ) (eh (PreimageEtaleScheme A') ≫ spc φ) (restrictionMap_comp_etaleStructure hφ)
    0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A')) _).comp (iotaArrow φ (M hH hP hO A') (FibreMapContinuity.loc hH hP hO hφ))
      (eh (PreimageEtaleScheme A') ≫ spc φ) 0)
  obtain ⟨pl, hpl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh (PreimageEtaleScheme A)) (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))).bij (𝟙 _) (eh (PreimageEtaleScheme A)) (Category.id_comp _)
    0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (pu hH hP hO hφ))) (eh (PreimageEtaleScheme A)) 0
      (Category.comp_id _))
  refine ⟨Qt, a, w, ?_, ?_, ?_⟩
  · refine w_acyc hH hP hO hCA closedPointIsoCriterion₂ (hφ₀.bdd (bounded_single₂ _)) he₁ (bounded_single₂ _) w (isZero_Mp hH hP hO hφ) fun t x hx => ?_
    exact isCartesianOfDegree_comp_of_open_point he₁ (sqE A) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hw hx (DerivedArrowOver.tr_comp_cart_eq_cart _ _ _ _ hx) (h2 hη hpush hw₁ ho b hb t x hx)
  · exact one_id he₁ (sqE A) (sqE A') m.sq ha hw hφ (restrictionMap_comp_etaleStructure hφ) (restrictionMap_comp_eq_comp_cover hφ) hBC.sq.w (fibreRestrictionEtale_comp_cE hφ) (fibreRestrictionEtale_comp hφ)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) hiV (h1 hη hw₁ ho b hb iV hiV) hBC.w hψ (extE hH hP hO A')
  · exact two_id he₁ (sqE A) ha hw (DerivedArrowOver.cart_isCartesianOfDegree _ _) hpl.symm
      (two_gen (pu hH hP hO hφ) (cE (m := m) (A := A)) hη τ₁ hτ' b (sV hH hP hO hφ) hb (cls hH hP hO A)
        (H_M hH hP hO hφ) pl hpl.symm) hτ hκ (extE hH hP hO A)

theorem main_cmp (h1 : CompositeIsPushforwardArrow hH hP hO hφ) (h2 : EbC hH hP hO hφ) (hPt : StPt Λ)
    (hCA : ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) (hI : StIota Λ)
    {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} (hm : m.IsTrace ψ κ) (k : ℤ) (z : EtaleHypercohomology Q k) :
    ∃ y : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) k,
      (iotaArrow φ (M hH hP hO A') (FibreMapContinuity.loc hH hP hO hφ)).act y k = (ext hH hP hO A').act (ψ.act z k) k ∧
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (pu hH hP hO hφ))).act y k = (ext hH hP hO A).act (κ.act z k) k := by
  obtain ⟨Qt, a, w, hw, e1, e2⟩ := ex_w hH hP hO hφ h1 h2 hCA closedPointIsoCriterion₂ hm
  exact fin_H hφ e1 e2 (hI _ _ _ _ _) hw (ExtensionAcyclicity.ext_acyc hH hP hO A' hPt hCA closedPointIsoCriterion₂) hm.1.acyc k z
end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace LocallySymmetricDeRham
namespace SheetInclusionTrace
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem sheet {c : X ⟶ Y} {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}
    (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ)
    {T X' : SmallScheme₂} {g : T ⟶ Y} {g' : X' ⟶ X} {c' : X' ⟶ T} {P' : D Λ T} {φ' : DerivedArrowOver c' 0 (done Λ X') P'}
    {χ : DerivedArrowOver g 0 P' P} (hBC : IsBC φ' φ (DerivedArrowOver.u g') χ) (a : T ⟶ X') (ha : a ≫ c' = 𝟙 T) (hag : (a ≫ g') ≫ c = g) :
    ∃ ι : DerivedArrowOver (𝟙 T) 0 P' (done Λ T),
      ((DerivedArrowOver.u a).comp φ' (𝟙 T) 0 ha).comp ι (𝟙 T) 0 = DerivedArrowOver.id _ ∧
      (∀ (a₂ : T ⟶ X') (h₂ : a₂ ≫ c' = 𝟙 T), (∀ x : GPt T, x.x ≫ a ≠ x.x ≫ a₂) →
        ((DerivedArrowOver.u a₂).comp φ' (𝟙 T) 0 h₂).comp ι (𝟙 T) 0 = 0) ∧
      (∀ {L₀ : D Λ T} {K₀ : D Λ X} (ψ' : DerivedArrowOver (𝟙 T) 0 L₀ P') (ψ : DerivedArrowOver c 0 K₀ P) (s : DerivedArrowOver (a ≫ g') 0 L₀ K₀),
        s.comp ψ g 0 hag = ψ'.comp χ g 0 →
        (ψ'.comp ι (𝟙 T) 0).comp (DerivedArrowOver.u (a ≫ g')) (a ≫ g') 0 = s.comp (DerivedArrowOver.viaEta η ψ) (a ≫ g') 0) := by
  have sq := hBC.sq
  have hbc : ∀ {a₂ : T ⟶ X'} (_ : a₂ ≫ c' = 𝟙 T), (a₂ ≫ g') ≫ c = g := by
    intro a₂ h₂
    rw [Category.assoc, sq.w, ← Category.assoc, h₂, Category.id_comp]
  obtain ⟨ι, p1, p2⟩ := exists_pullback_unit_diagonal_offDiagonal hag η χ (DerivedArrowOver.u (a ≫ g')) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hs : ∀ {a₂ : T ⟶ X'} (h₂ : a₂ ≫ c' = 𝟙 T), (DerivedArrowOver.u (a₂ ≫ g')).comp φ g 0 (hbc h₂) =
      ((DerivedArrowOver.u a₂).comp φ' (𝟙 T) 0 h₂).comp χ g 0 := by
    intro a₂ h₂
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u a₂) φ' χ h₂ sq.w.symm (Category.id_comp g) (add_zero 0) (add_zero 0) (add_zero 0),
      hBC.w, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u a₂) (DerivedArrowOver.u g') φ rfl rfl (hbc h₂) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.cst_comp]
  refine ⟨ι, ?_, ?_, fun ψ' ψ s H => p1 ψ' ψ s H⟩
  · apply tr_cancel (Category.id_comp (a ≫ g')) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a ≫ g') _)
    rw [p1 _ φ _ (hs ha), w, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  · intro a₂ h₂ hx
    refine p2 _ (a₂ ≫ g') (hbc h₂) (DerivedArrowOver.u (a₂ ≫ g')) o ?_ (hs h₂)
    intro x e
    refine hx x (sq.hom_ext ?_ ?_)
    · simpa [Category.assoc] using e
    · simp [Category.assoc, ha, h₂]

theorem scal (w : EtaleHypercohomology (done Λ (Sp ℂ)) 0) : ∃ r : Λ, w = r • DerivedArrowOver.id _ := by
  let x₀ : Sp ℂ := IsLocalRing.closedPoint ℂ
  refine ⟨lcEquiv (Sp ℂ) (ModuleCat.of Λ Λ) w x₀, (lcEquiv (Sp ℂ) (ModuleCat.of Λ Λ)).injective ?_⟩
  ext y
  have hy : y = x₀ := Subsingleton.elim _ _
  subst hy
  rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id]
  exact (mul_one _).symm

variable {L₀ P' : D Λ (Sp ℂ)}

theorem bijective_act_degree_zero (β : DerivedArrowOver (𝟙 _) 0 L₀ P') {S : Type} [Fintype S]
    (π : S → DerivedArrowOver (𝟙 _) 0 (done Λ _) P') (ι : S → EtaleHypercohomology P' 0)
    (d1 : ∀ a, (π a).comp (ι a) (𝟙 _) 0 = DerivedArrowOver.id _)
    (d2 : ∀ a a', a ≠ a' → (π a').comp (ι a) (𝟙 _) 0 = 0)
    (hinj : ∀ v v' : EtaleHypercohomology P' 0, (∀ a, (π a).act v 0 = (π a).act v' 0) → v = v')
    {M : Type*} [AddCommGroup M] [Module Λ M] (ν : EtaleHypercohomology L₀ 0 ≃ₗ[Λ] M) (e : S → M)
    (hν : ∀ a, ν (β.comp (ι a) (𝟙 _) 0) = e a)
    (he : Function.Bijective fun r : S → Λ => ∑ a, r a • e a) :
    Function.Bijective fun v : EtaleHypercohomology P' 0 => β.act v 0 := by
  classical
  let Φ : (S → Λ) → EtaleHypercohomology P' 0 := fun r => ∑ a, r a • ι a
  have lin : ∀ {K : D Λ (Sp ℂ)} (α : DerivedArrowOver (𝟙 _) 0 K P') (r : S → Λ),
      α.act (Φ r) 0 = ∑ a, r a • α.comp (ι a) (𝟙 _) 0 := by
    intro K α r
    have e1 : α.act (Φ r) 0 = (α.actLinearMap 0 0 (add_zero 0)) (Φ r) := rfl
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    exact congrArg (r a • ·) (DerivedArrowOver.act_id_map α _ (add_zero 0))
  have hΦ : Function.Surjective Φ := by
    intro v
    choose r hr using fun a => scal ((π a).act v 0)
    refine ⟨r, hinj _ _ fun b => ?_⟩
    rw [lin, Finset.sum_eq_single b (fun a _ hab => by rw [d2 a b hab, smul_zero])
      (fun h => (h (Finset.mem_univ b)).elim), d1, hr]
  have hβ : ∀ r, ν (β.act (Φ r) 0) = ∑ a, r a • e a := by
    intro r
    rw [lin, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hν]
  refine ⟨fun v v' h => ?_, fun y => ?_⟩
  · obtain ⟨r, rfl⟩ := hΦ v
    obtain ⟨r', rfl⟩ := hΦ v'
    have h' : β.act (Φ r) 0 = β.act (Φ r') 0 := h
    refine congrArg Φ (he.1 ?_)
    show ∑ a, r a • e a = ∑ a, r' a • e a
    rw [← hβ, ← hβ, h']
  · obtain ⟨r, hr⟩ := he.2 (ν y)
    exact ⟨Φ r, ν.injective ((hβ r).trans hr)⟩
end SheetInclusionTrace
end LocallySymmetricDeRham
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace LocallySymmetricDeRham
namespace PushforwardClosedPointIso
set_option linter.unusedSectionVars false
open UniformisedCohomology BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover FibrePointLifting TautologicalSectionClass SheetInclusionTrace

section gen
variable {Λ : Type} [CommRing Λ]

theorem basis_bij {E S : Type} [Fintype S] (σ : S → E) (hi : Function.Injective σ) (W : Set E) (hW : Set.range σ = W)
    (e : S → Finsupp.supported Λ Λ W) (he : ∀ a, (e a : E →₀ Λ) = Finsupp.single (σ a) 1) :
    Function.Bijective fun r : S → Λ => ∑ a, r a • e a := by
  classical
  have val : ∀ (r : S → Λ) (x : E), ((∑ a, r a • e a : Finsupp.supported Λ Λ W) : E →₀ Λ) x =
      ∑ a, r a * (if σ a = x then 1 else 0) := by
    intro r x
    rw [Submodule.coe_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Submodule.coe_smul, he, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  have val₂ : ∀ (r : S → Λ) (b : S), ((∑ a, r a • e a : Finsupp.supported Λ Λ W) : E →₀ Λ) (σ b) = r b := by
    intro r b
    rw [val, Finset.sum_eq_single b (fun a _ hab => by rw [if_neg (fun h => hab (hi h)), mul_zero])
      (fun h => (h (Finset.mem_univ b)).elim), if_pos rfl, mul_one]
  refine ⟨fun r r' h => funext fun b => ?_, fun y => ⟨fun a => (y : E →₀ Λ) (σ a), Subtype.ext (Finsupp.ext fun x => ?_)⟩⟩
  · have h' : (∑ a, r a • e a) = ∑ a, r' a • e a := h
    rw [← val₂ r b, ← val₂ r' b, h']
  · by_cases hx : x ∈ Set.range σ
    · obtain ⟨b, rfl⟩ := hx
      exact val₂ _ b
    · have h0 : (y : E →₀ Λ) x = 0 := by
        by_contra h0
        exact hx (hW ▸ (Finsupp.mem_supported _ _).1 y.2 (Finsupp.mem_support_iff.2 h0))
      show ((∑ a, (y : E →₀ Λ) (σ a) • e a : Finsupp.supported Λ Λ W) : E →₀ Λ) x = _
      rw [val, h0]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun e => hx ⟨a, e⟩), mul_zero]

theorem van_sh (F : Sh Λ (Sp ℂ)) (n : ℤ) (hn : n ≠ 0) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact subsingleton_HH_single_of_neg F n h
  · exact subsingleton_HH_of_isIntegralHom (𝟙 (Sp ℂ)) _ (bounded_single₂ _) n h

theorem van_pt {X : SmallScheme₂} (x : Sp ℂ ⟶ X) (F : Sh Λ X) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ X).obj F)) n) := by
  obtain ⟨t, ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ X).obj F)).bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).2
    (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F)))
  simp only at ht
  have hc : t.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp x) (add_zero 0)
    (by rw [ht]; exact (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have := van_sh ((pb Λ x).obj F) n hn
  exact ((DerivedArrowOver.isCartesianOfDegree_iff_acyc t).1 hc n n (zero_add n)).1.subsingleton

theorem tr_tr {X T₁ T₂ T₃ : SmallScheme₂} (K : EtaleCohomologyTheory.D Λ X) (b₁ : T₁ ⟶ T₂) (b₂ : T₂ ⟶ T₃) (a₃ : T₃ ⟶ X) (a₂ : T₂ ⟶ X) (a₁ : T₁ ⟶ X)
    (h₂ : b₂ ≫ a₃ = a₂) (h₁ : b₁ ≫ a₂ = a₁) (b : T₁ ⟶ T₃) (hb : b₁ ≫ b₂ = b) (h : b ≫ a₃ = a₁) :
    (DerivedArrowOver.tr K b₁ a₂ a₁ h₁).comp (DerivedArrowOver.tr K b₂ a₃ a₂ h₂) b 0 hb = DerivedArrowOver.tr K b a₃ a₁ h := by
  apply tr_cancel h (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree a₃ K)
  rw [DerivedArrowOver.comp_assoc _ _ (DerivedArrowOver.cartesianArrow a₃ K) hb h₂ h (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.tr_comp_cart_eq_cart,
    DerivedArrowOver.tr_comp_cart_eq_cart]
end gen

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

omit hφ in
theorem point_index_eq_of_comp_eq (v : CPt (VpE m A)) (t : A.T) (h : v.1 ≫ eh (VpE m A) = evalPoint t) : v.tp = t :=
  A.an.inj _ _ (congrArg (· ≫ A.ε) (v.complexPoint_comp_eq_evalPoint.symm.trans h))

omit hφ in
theorem sig_inj (v₁ v₂ : CPt (VpE m A)) (h₁ : v₁.1 ≫ eh (VpE m A) = v₂.1 ≫ eh (VpE m A))
    (h : sig hH hP hO (A' := A') v₁ = sig hH hP hO (A' := A') v₂) : v₁.1 = v₂.1 := by
  refine hom_ext m A h₁ ?_
  have h2 : (sig hH hP hO (A' := A') v₁).1 = (sig hH hP hO (A' := A') v₂).1 := congrArg Subtype.val h
  have s1 := sig_spec hH hP hO (A' := A') v₁
  have s2 := sig_spec hH hP hO (A' := A') v₂
  rw [h2] at s1
  exact (cancel_mono U'.j).1 (s1.symm.trans s2)

include hφ in
theorem sig_surj (e : (M hH hP hO A').E) (t : A.T) (hq : φ e.1 = t) (x : Sp ℂ ⟶ pullback A.ε U.j) (hx : x ≫ preimageOpenImmersion A = evalPoint t) :
    ∃ (p : Sp ℂ ⟶ PulledBackCover m A) (h : p ≫ cV m A = x) (h' : p ≫ eh (VpE m A) = evalPoint t), sig hH hP hO (A' := A') ⟨p, t, h'⟩ = e := by
  obtain ⟨y, hy⟩ := (mem_im hH hP hO A' e.1).1 e.2
  let x' : Sp ℂ ⟶ pullback A'.ε U'.j := (sq A').lift (evalPoint e.1) y hy
  have h1 : x' ≫ preimageOpenImmersion A' = evalPoint e.1 := (sq A').lift_fst _ _ _
  have h2 : x' ≫ eV A' = y := (sq A').lift_snd _ _ _
  have hc : (x' ≫ rr hφ) ≫ cV m A = x := by
    apply (cancel_mono (preimageOpenImmersion A)).1
    have hrj : rr hφ ≫ cV m A ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ := by rw [← Category.assoc, auxMap_comp_coverMap, rp_comp_jV]
    rw [Category.assoc, Category.assoc, hrj, ← Category.assoc, h1, evc_comp_spc, hq, hx]
  have hg : (x' ≫ rr hφ) ≫ gV m A = y := by rw [Category.assoc, rr_comp_gV, h2]
  have h' : (x' ≫ rr hφ) ≫ eh (VpE m A) = evalPoint t := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ preimageOpenImmersion A) hc).trans hx)
  refine ⟨x' ≫ rr hφ, hc, h', Subtype.ext ?_⟩
  exact sig_eq hH hP hO _ e.1 (hy.trans (congrArg (· ≫ U'.j) hg.symm))

variable {P₁ : EtaleCohomologyTheory.D Λ (pullback A.ε U.j)} {φ₁ : DerivedArrowOver (cV m A) 0 (done Λ (PulledBackCover m A)) P₁}
  {η : done Λ (PulledBackCover m A) ⟶ (derivedEtalePullback Λ (cV m A)).obj P₁}

set_option maxHeartbeats 1000000 in
theorem core (hp : φ₁.IsPush) (w : DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _) (o : OffDiag (𝟙 _) η φ₁)
    (b : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (preimageOpenImmersion A)).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) P₁)
    (hb : DerivedArrowOver.viaEta η ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cV m A) (preimageOpenImmersion A) (eh (VpE m A)) rfl).comp b (cV m A) 0) =
      sV hH hP hO hφ)
    (x : Sp ℂ ⟶ pullback A.ε U.j) (t : A.T) (hx : x ≫ preimageOpenImmersion A = evalPoint t) :
    ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) x (preimageOpenImmersion A) (evalPoint t) hx).comp b x 0).IsCartesianOfDegree := by
  classical
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x P₁).bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) x (preimageOpenImmersion A) (evalPoint t) hx).comp b x 0)
  simp only at hβ
  suffices hc : β.IsCartesianOfDegree by
    rw [← hβ]
    exact hc.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have sq₀ := IsPullback.of_hasPullback (cV m A) x
  let g' : pullback (cV m A) x ⟶ PulledBackCover m A := pullback.fst _ _
  let c' : pullback (cV m A) x ⟶ Sp ℂ := pullback.snd _ _
  have iF : IsFinite c' := MorphismProperty.of_isPullback (P := @IsFinite) sq₀ inferInstance
  have iE : Etale c' := MorphismProperty.of_isPullback (P := @Etale) sq₀ inferInstance
  obtain ⟨φ', hBC⟩ := exists_isBC sq₀ φ₁ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow x P₁) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp' : φ'.IsPush := baseChangeAlong_integral (cV m A) x φ' φ₁ _ _ hBC (bounded_single₂ _) hp
  have hac := hp'.acyc
  obtain ⟨-, -, hpt⟩ := finite_discrete_existsUnique_section c'
  let S := {a : Sp ℂ ⟶ pullback (cV m A) x // a ≫ c' = 𝟙 _}
  have hfin : Finite S := (HH_finite_scheme_bijective_points c' (done Λ _) 0).1
  letI : Fintype S := Fintype.ofFinite S
  have cov : ∀ q, ∃! a : S, q ∈ Set.range a.1 := by
    intro q
    obtain ⟨a, h1, h2⟩ := hpt q
    refine ⟨a, ⟨_, h1⟩, fun a' hq => h2 a' ?_⟩
    obtain ⟨z, hz⟩ := hq
    have : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [← this]; exact hz
  have hag : ∀ a : S, (a.1 ≫ g') ≫ cV m A = x := fun a => by
    rw [Category.assoc, sq₀.w, ← Category.assoc, a.2, Category.id_comp]
  choose ι d1 d2 d3 using fun a : S => SheetInclusionTrace.sheet w o hBC a.1 a.2 (hag a)
  have hpt' : ∀ a : S, (a.1 ≫ g') ≫ eh (VpE m A) = evalPoint t := fun a =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ preimageOpenImmersion A) (hag a)).trans hx)
  let v : S → CPt (VpE m A) := fun a => ⟨a.1 ≫ g', t, hpt' a⟩
  let σ : S → (PushedLocalHomeomorph hH hP hO hφ).E := fun a => sig hH hP hO (A' := A') (v a)
  have hσt : ∀ a, (PushedLocalHomeomorph hH hP hO hφ).q (σ a) = t := fun a =>
    (sig_phi hH hP hO hφ (v a)).trans (point_index_eq_of_comp_eq (v a) t (hpt' a))
  obtain ⟨ν, hν⟩ := ClosedPointValue.ex_val (Λ := Λ) (PushedLocalHomeomorph hH hP hO hφ) t
  let e : S → Fib (Λ := Λ) (PushedLocalHomeomorph hH hP hO hφ) t := fun a => ⟨Finsupp.single (σ a) 1, by
    refine (Finsupp.mem_supported _ _).2 fun z hz => ?_
    have hz' : z = σ a := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finset.mem_coe.1 hz))
    rw [hz']; exact hσt a⟩
  have hi : Function.Injective σ := fun a₁ a₂ h => Subtype.ext (sq₀.hom_ext
    (sig_inj hH hP hO (v a₁) (v a₂) ((hpt' a₁).trans (hpt' a₂).symm) h) (a₁.2.trans a₂.2.symm))
  have hW : Set.range σ = (PushedLocalHomeomorph hH hP hO hφ).q ⁻¹' {t} := by
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨a, rfl⟩
      exact hσt a
    · obtain ⟨p, hc, h', hs⟩ := sig_surj hH hP hO hφ z t hz x hx
      let a : S := ⟨sq₀.lift p (𝟙 _) (by rw [hc, Category.id_comp]), sq₀.lift_snd _ _ _⟩
      have ha : a.1 ≫ g' = p := sq₀.lift_fst _ _ _
      have gen : ∀ (p' : Sp ℂ ⟶ PulledBackCover m A) (h : p' ≫ eh (VpE m A) = evalPoint t), p' = p →
          sig hH hP hO (A' := A') ⟨p', t, h⟩ = z := by
        intro p' h e'; subst e'; exact hs
      exact ⟨a, gen _ (hpt' a) ha⟩
  have key : ∀ a : S, β.comp (ι a) (𝟙 _) 0 =
      (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (a.1 ≫ g') (eh (VpE m A)) (evalPoint t) (hpt' a)).act (sV hH hP hO hφ) 0 := by
    intro a
    apply tr_cancel (Category.id_comp (a.1 ≫ g')) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a.1 ≫ g') (ModuleCat.of Λ Λ))
    have H : (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (a.1 ≫ g') (eh (VpE m A)) (evalPoint t) (hpt' a)).comp
        ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cV m A) (preimageOpenImmersion A) (eh (VpE m A)) rfl).comp b (cV m A) 0) x 0 (hag a) =
        β.comp (DerivedArrowOver.cartesianArrow x P₁) x 0 := by
      have e1 := tr_tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (a.1 ≫ g') (cV m A) (preimageOpenImmersion A) (eh (VpE m A)) (evalPoint t) rfl (hpt' a) x (hag a) hx
      rw [hβ, ← DerivedArrowOver.comp_assoc _ _ b (hag a) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
      exact congrArg (fun z => DerivedArrowOver.comp z b x 0 (Category.comp_id x)) e1
    rw [d3 a β _ _ H, hb]
    exact (DerivedArrowOver.act_comp_u _ _ (add_zero 0)).symm
  refine (DerivedArrowOver.isCartesianOfDegree_iff_acyc β).2 fun n k hk => ?_
  obtain rfl : k = n := by omega
  by_cases hn : k = 0
  · subst hn
    refine SheetInclusionTrace.bijective_act_degree_zero β (fun a : S => (DerivedArrowOver.u a.1).comp φ' (𝟙 _) 0 a.2) ι d1 ?_ ?_ ν e ?_
      (basis_bij σ hi _ hW e fun _ => rfl)
    · intro a a' haa
      exact d2 a a'.1 a'.2 (geomPoint_comp_ne_of_disjoint_sections (fun a : S => a.1) cov haa.symm)
    · intro v₁ v₂ h
      refine eq_of_act_eq_on_sheets hac (fun a : S => a.1) (fun a => a.2) cov 0 v₁ v₂ fun a => ?_
      rw [DerivedArrowOver.act_act _ _ v₁ a.2 (zero_add 0) (zero_add 0) (add_zero 0),
        DerivedArrowOver.act_act _ _ v₂ a.2 (zero_add 0) (zero_add 0) (add_zero 0)]
      exact h a
    · intro a
      refine Subtype.ext ?_
      rw [key]
      exact hν (VpE m A) (a.1 ≫ g') (hpt' a) ⟨fV hH hP hO hφ, good_f hH hP hO hφ⟩
  · have s1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ x).obj P₁) k) := by
      have s0 : Subsingleton (EtaleHypercohomology (done Λ (pullback (cV m A) x)) k) := by
        rcases lt_or_gt_of_ne hn with h | h
        · exact subsingleton_HH_single_of_neg _ k h
        · exact subsingleton_HH_of_isIntegralHom c' _ (bounded_single₂ _) k h
      exact (hac k k (zero_add k)).1.subsingleton
    have s2 := van_pt (Λ := Λ) (evalPoint t) (P Λ (PushedLocalHomeomorph hH hP hO hφ)) k hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
end PushforwardClosedPointIso
end LocallySymmetricDeRham
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.BarComplexPushforward UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison UniformisedCohomology.FibreMapContinuity

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
  (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

include hφ in
theorem cov : Cov (B h A) (B h A') φ m.π where
  comm x s := phi_u h.hH hφ x s
  fin := m.finiteFibres₂
  fre := U.un.fre
  fib := bar_fib h.hH h.hP h.hO A
  fib' := bar_fib h.hH h.hP h.hO A'

abbrev XX : AcyclicResolutionData Λ A.T n :=
  PushedBarComplex U'.un.fre (bar_fib h.hH h.hP h.hO A') (stGermEx Λ) h.hSum (cov h hφ) (fun s hs m hm => h.ho.1 A.T s hs m hm)

abbrev mT : (XX h hφ).Map (hd h A) := mapToBaseBarComplex _ _ _ _ _ _ (bar_con h A)

abbrev mI : AcyclicResolutionData.MapOver Λ φ (XX h hφ) (hd h A') := mapOverToCoverBarComplex _ _ _ _ _ _ (bar_con h A')

abbrev chH : ∀ k, (cx h A').V k →ₗ[Λ] (cx h A).V k := chT (cov h hφ) h.hIota (bar_con h A) (bar_con h A')

theorem chainPush_eq_chainsMap_pushRep (k : ℕ) (v : (cx h A').V k) : (cx h A).ψ k (chH h hφ k v) =
    (groupHomology.chainsMap (MonoidHom.id G) (pushRep Λ m.π)).f k ((cx h A').ψ k v) :=
  chainTrace_eq_chainsMap_pushRep (cov h hφ) h.hIota (fun s hs hh => h.ho.2.2.2 A.T A'.T φ s hs hh) (bar_con h A) (bar_con h A') k v

abbrev actionOnImageToBase (mm : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedCoverImage (cov h hφ))) mm) : EtaleHypercohomology (LocalHomeoSheafComplex Λ (B h A).im) mm :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (aT (cov h hφ)))).act c mm (zero_add _)

abbrev iotaActionOnImage (mm : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedCoverImage (cov h hφ))) mm) : EtaleHypercohomology (LocalHomeoSheafComplex Λ (B h A').im) mm :=
  (iotaArrow φ (B h A').im (loc_im (cov h hφ))).act c mm (zero_add _)

theorem eps_map {T : Type} [TopologicalSpace T] {X Y : AcyclicResolutionData Λ T n} (g : X.Map Y)
    (w : EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P 0)) n) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map g.a)).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map X.ε)).act w n) n =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map Y.ε)).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (g.f 0))).act w n) n := by
  rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _),
    DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _),
    DerivedArrowOver.ofD₀_comp, DerivedArrowOver.ofD₀_comp, ← Functor.map_comp, ← Functor.map_comp, g.wε]

theorem eps_over {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] {φ : C(T', T)} {X : AcyclicResolutionData Λ T n}
    {Y : AcyclicResolutionData Λ T' n} (g : AcyclicResolutionData.MapOver Λ φ X Y) (w : EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P 0)) n) :
    g.a.act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map X.ε)).act w n) n =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map Y.ε)).act ((g.f 0).act w n) n := by
  rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.comp_id _) (zero_add _) (zero_add _) (zero_add _),
    DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (Category.id_comp _) (zero_add _) (zero_add _) (zero_add _), g.wε]

theorem cohomologyDegreeCast_shriek {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} (hψ : ψ.IsPush) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) {a b : ℤ} (e : a = b)
    (y : EtaleHypercohomology U'.J a) : cohomologyDegreeCast U.J e (m.shriekPushforward₂ hψ κ a y) = m.shriekPushforward₂ hψ κ b (cohomologyDegreeCast U'.J e y) := by
  subst e; rfl

theorem shriek_act₂ {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} (hψ : ψ.IsPush) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (a : ℤ)
    (w : EtaleHypercohomology Q a) : m.shriekPushforward₂ hψ κ a (ψ.act w a (zero_add a)) = κ.act w a (zero_add a) := by
  have e : (LinearEquiv.ofBijective (ψ.actLinearMap a a (zero_add a)) (hψ.acyc a a (zero_add a))).symm
      (ψ.act w a (zero_add a)) = w := (LinearEquiv.symm_apply_eq _).2 rfl
  show κ.act ((LinearEquiv.ofBijective (ψ.actLinearMap a a (zero_add a)) (hψ.acyc a a (zero_add a))).symm _) a (zero_add a) = _
  rw [e]

end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
set_option profiler true
set_option profiler.threshold 3000
open UniformisedCohomology UniformisedCohomology.BarComplexPushforward UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison UniformisedCohomology.FibreMapContinuity

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
  (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

theorem step0 (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedCoverImage (cov h hφ))) n) :
    I0 h A ((Q0 h A).symm (actionOnImageToBase h hφ _ c)) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) 0
      (I0 h A' ((Q0 h A').symm (iotaActionOnImage h hφ _ c))) := by
  obtain ⟨w, hw⟩ := ((h.hHA n).2.1 A.T A.cd A.hcd (XX h hφ)).1 c
  have hc : c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (XX h hφ).ε)).act w n := hw.symm
  have h1 : actionOnImageToBase h hφ n c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A).ε)).act
      ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((mT h hφ).f 0))).act w n) n :=
    (congrArg (actionOnImageToBase h hφ n) hc).trans (eps_map (mT h hφ) w)
  have h2 : iotaActionOnImage h hφ n c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (hd h A').ε)).act
      (((mI h hφ).f 0).act w n) n :=
    (congrArg (iotaActionOnImage h hφ n) hc).trans (eps_over (mI h hφ) w)
  have h3 : (Q0 h A).symm (actionOnImageToBase h hφ n c) = Submodule.Quotient.mk
      ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((mT h hφ).f 0))).act w n) := (LinearEquiv.symm_apply_eq _).2 h1
  have h4 : (Q0 h A').symm (iotaActionOnImage h hφ n c) = Submodule.Quotient.mk (((mI h hφ).f 0).act w n) :=
    (LinearEquiv.symm_apply_eq _).2 h2
  rw [h3, h4]
  have e3 : chH h hφ 0 (((mI h hφ).f 0).act w n (zero_add _)) =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((mT h hφ).f 0))).act w n (zero_add _) :=
    chainTrace_iotaArrow_act (cov h hφ) h.hIota (bar_con h A) (bar_con h A') 0 w
  have := InhomogeneousChainModel.Cx.cokerEquivHomologyZero_naturality (cx h A') (cx h A) (pushRep Λ m.π) (chH h hφ) (chainPush_eq_chainsMap_pushRep h hφ) (((mI h hφ).f 0).act w n)
  refine Eq.trans ?_ this
  exact congrArg (fun z => (cx h A).cokerEquivHomologyZero (Submodule.Quotient.mk z)) e3.symm

end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.BarComplexPushforward UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarTraceCompatibility UniformisedCohomology.BarComplexPullback UniformisedCohomology.PullbackOnChains UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison UniformisedCohomology.FibreMapContinuity

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
  (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

theorem step1 (k : ℕ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedCoverImage (cov h hφ))) (n - (k + 1))) :
    I1 h A k (augmentedComparisonMap h A.T (hB A) (hd h A) k (actionOnImageToBase h hφ _ c)) =
      groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) (k + 1)
        (I1 h A' k (augmentedComparisonMap h A'.T (hB A') (hd h A') k (iotaActionOnImage h hφ _ c))) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (augmentedComparisonMap h A.T (hB A) (XX h hφ) k c)
  obtain ⟨hx1, e1⟩ := (h.hHA n).2.2.choose_spec.1 A.T (hB A) (XX h hφ) (hd h A) (mT h hφ) k c x hx.symm
  obtain ⟨hx2, e2⟩ := (h.hHA n).2.2.choose_spec.2 A.T A'.T (hB A) (hB A') φ (XX h hφ) (hd h A') (mI h hφ) k c x hx.symm
  have e1' : augmentedComparisonMap h A.T (hB A) (hd h A) k (actionOnImageToBase h hφ _ c) = Submodule.Quotient.mk ⟨_, hx1⟩ := e1
  have e2' : augmentedComparisonMap h A'.T (hB A') (hd h A') k (iotaActionOnImage h hφ _ c) = Submodule.Quotient.mk ⟨_, hx2⟩ := e2
  rw [e1', e2']
  have e3 : chH h hφ (k + 1) ((mI h hφ).f (k + 1) |>.act x.1 n (zero_add _)) =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((mT h hφ).f (k + 1)))).act x.1 n (zero_add _) :=
    chainTrace_iotaArrow_act (cov h hφ) h.hIota (bar_con h A) (bar_con h A') (k + 1) x.1
  have hx3 : chH h hφ (k + 1) ((mI h hφ).f (k + 1) |>.act x.1 n (zero_add _)) ∈ LinearMap.ker ((cx h A).δ k) := by
    rw [e3]; exact hx1
  have := InhomogeneousChainModel.Cx.hIso_nat (cx h A') (cx h A) (pushRep Λ m.π) (chH h hφ) (chainPush_eq_chainsMap_pushRep h hφ) k ⟨_, hx2⟩ hx3
  refine Eq.trans ?_ this
  exact congrArg (fun z => (cx h A).hIso k (Submodule.Quotient.mk z)) (Subtype.ext e3.symm)

end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
set_option linter.unusedSectionVars false
open UniformisedCohomology UniformisedCohomology.BarComplexPushforward UniformisedCohomology.FiniteFibreCoverPushForward UniformisedCohomology.BarComplexFibres UniformisedCohomology.OpenPartExtension UniformisedCohomology.BarChainComplex UniformisedCohomology.BarCohomologyComparison UniformisedCohomology.FibreMapContinuity
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n)

theorem cmp' {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
    (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) (h1 : CompositeIsPushforwardArrow h.hH h.hP h.hO hφ) (h2 : EbC h.hH h.hP h.hO hφ)
    {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} (hm : m.IsTrace ψ κ) (k : ℤ) (y : EtaleHypercohomology U'.J k) :
    ∃ c, E1 h A' k y = iotaActionOnImage h hφ k c ∧ E1 h A k (m.shriekPushforward₂ hm.1 κ k y) = actionOnImageToBase h hφ k c := by
  obtain ⟨z, rfl⟩ := (hm.1.acyc k k (zero_add k)).2 y
  obtain ⟨c, e1, e2⟩ := main_cmp h.hH h.hP h.hO hφ h1 h2 h.hPt h.hCA h.closedPointIsoCriterion₂ h.hIota hm k z
  refine ⟨c, e1.symm, ?_⟩
  exact (congrArg (E1 h A k) (shriek_act₂ hm.1 κ k z)).trans e2.symm

theorem step1' {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
    (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb) (k : ℕ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (PushedCoverImage (cov h hφ))) (n - (k + 1)))
    (a' : EtaleHypercohomology (LocalHomeoSheafComplex Λ (B h A').im) (n - (k + 1))) (a : EtaleHypercohomology (LocalHomeoSheafComplex Λ (B h A).im) (n - (k + 1)))
    (e1 : a' = iotaActionOnImage h hφ _ c) (e2 : a = actionOnImageToBase h hφ _ c) :
    I1 h A k (augmentedComparisonMap h A.T (hB A) (hd h A) k a) =
      groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) (k + 1)
        (I1 h A' k (augmentedComparisonMap h A'.T (hB A') (hd h A') k a')) := by
  subst e1 e2
  exact step1 h hφ k c

theorem stHcTr_of (H : ∀ {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U} {φ : C(A'.T, A.T)}
    (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb), CompositeIsPushforwardArrow h.hH h.hP h.hO hφ ∧ EbC h.hH h.hP h.hO hφ) : StHcTr h := by
  intro U' U m Q ψ κ hm k y
  obtain ⟨φ, hφ⟩ := ex_phi m (an h U') (an h U) h.hFun
  cases k with
  | zero =>
    have t : ∀ (V : UniformisationData₃ Λ G D) z, θ h V 0 z = I0 h (an h V) ((Q0 h (an h V)).symm (E1 h (an h V) n (cohomologyDegreeCast V.J (by simp) z))) :=
      fun _ _ => rfl
    rw [t, t, cohomologyDegreeCast_shriek]
    obtain ⟨c, e1, e2⟩ := cmp' h hφ (H hφ).1 (H hφ).2 hm n (cohomologyDegreeCast U'.J (by simp) y)
    rw [e1, e2]
    exact step0 h hφ c
  | succ k =>
    have t : ∀ (V : UniformisationData₃ Λ G D) z, θ h V (k + 1) z = I1 h (an h V) k (augmentedComparisonMap h (an h V).T (hB (an h V)) (hd h (an h V)) k
        (E1 h (an h V) _ (cohomologyDegreeCast V.J (by push_cast; ring) z))) := fun _ _ => rfl
    rw [t, t, cohomologyDegreeCast_shriek]
    obtain ⟨c, e1, e2⟩ := cmp' h hφ (H hφ).1 (H hφ).2 hm (n - (k + 1)) (cohomologyDegreeCast U'.J (by push_cast; ring) y)
    exact step1' h hφ k c _ _ e1 e2
end CoverTraceComparison
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCompactification
namespace CoverTraceComparison
theorem stHcTr {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
    (h : UniformisedCohomology.BarChainComplex.Hy Λ G D n) : UniformisedCohomology.StHcTr h :=
  stHcTr_of h fun hφ =>
    ⟨fun hη w o b hb iV hiV => UniformisedCohomology.TraceValueComparison.one_M h.hH h.hP h.hO hφ hη w o b hb iV hiV,
      fun _ hp w o b hb t x hx => LocallySymmetricDeRham.PushforwardClosedPointIso.core h.hH h.hP h.hO hφ hp w o b hb x t hx⟩
end CoverTraceComparison
end UniformisedCompactification
end
end
