import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section one
variable {F : Type} [Field F] [NumberField F]
def CondLe (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (e : ℕ) : Prop :=
  ∃ (ϖ : (v.adicCompletion F)ˣ) (ψ : RamanujanSelberg.G F f.n → ℂ), RamanujanSelberg.Unif v ϖ ∧ ψ ∈ SatakeSpan f.φ ∧ ψ ≠ 0 ∧
    ∀ g ∈ RamanujanSelberg.KO v f.n, (∀ i j : Fin f.n, i.val + 1 = f.n →
      Valued.v (g.val i j - if j = i then 1 else 0) ≤ Valued.v (ϖ.val ^ e)) → ∀ h, ψ (h * RamanujanSelberg.finitePlaceEmbedding v g) = ψ h
def weilDeligneArtinConductor (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : ℕ := sInf {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ),
  LocalCorrespondence.LF.deg Φ = -1 ∧ (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
    ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))}
def aExp (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) : ℕ :=
  sInf {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, HasFiniteLocalParameter r v f.φ V → weilDeligneArtinConductor ε V = c}
def HasFormInfinitesimalCharacter (f : RamanujanSelberg.Form F) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop := ∃ ψ ∈ SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.HasInfinitesimalCharacter τ ψ l
def formInfinitesimalCharacter (f : RamanujanSelberg.Form F) (τ : F →+* ℂ) : Multiset ℂ := if h : ∃ l, HasFormInfinitesimalCharacter f τ l then h.choose else 0
def cond (f : RamanujanSelberg.Form F) : ℝ := (∏ᶠ v, RamanujanSelberg.q v ^ aExp f v) * ∏ τ, ((formInfinitesimalCharacter f τ).map fun z => 1 + ‖z‖).prod
def IsNormalizedForm (f : RamanujanSelberg.Form F) : Prop := Sph f.φ ∧ ∑ τ, (formInfinitesimalCharacter f τ).sum = 0
def IsFin (η : Fam F) (p E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ Φ, IsGeometricFrobeniusFamily Φ → ∀ s : ℂ, 1 < s.re →
  ∃ x, HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) x ∧ E s = p s * x
def FinOrd (E : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * (1 + |s.im|) ^ N
def IsRankinSelbergFamily (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form F) (η : Fam F) : Prop :=
  ∃ φ ψ ψ', OfForm r f φ ∧ OfForm r g ψ ∧ Dual ψ ψ' ∧ IsTensorFamily₃ φ ψ' η
def Tw (f g : RamanujanSelberg.Form F) (t : ℝ) : Prop := EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I * m))
def δ (f g : RamanujanSelberg.Form F) : ℕ := if Pair.Near f g then 1 else 0
def ExpLe (θ : ℝ) (φ : Fam F) : Prop :=
  (∀ v, ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD (lf v) (d i)) (t : Fin k → ℝ), (∀ i, (V i).IsEssentiallyDiscreteParameter 0 ∧ |t i| ≤ θ) ∧
    WD.IsSum V (fun i => (t i : ℂ)) (φ.fin v)) ∧
  (∀ w hw, ∀ c ∈ φ.re w hw, |c.2| ≤ θ) ∧ ∀ w hw, ∀ c ∈ φ.co w hw, |c.2.re| ≤ θ
end one

def ConductorInfCharCompat : Prop := AllF fun F _ _ => ∀ f : RamanujanSelberg.Form F, Sph f.φ → (∀ v, aExp f v = 0 ↔ Unr v f.φ) ∧ (∀ τ, ∃! l, HasFormInfinitesimalCharacter f τ l) ∧
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, OfForm r f φ → ∀ w hw, formInfinitesimalCharacter f w.embedding = (φ.co w hw).map (fun c => c.2 + (c.1 : ℂ) / 2) ∧
    formInfinitesimalCharacter f (ComplexEmbedding.conjugate w.embedding) = (φ.co w hw).map fun c => c.2 - (c.1 : ℂ) / 2
def LocalComponentsExistUnique₂ : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ f : RamanujanSelberg.Form F, Sph f.φ → (∀ v, (∃ σ, Loc v f.φ σ ∧ σ.Generic) ∧
  ∀ σ σ', Loc v f.φ σ → Loc v f.φ σ' → σ.Iso σ') ∧ (∀ v, Unr v f.φ ↔ ∃ σ, Loc v f.φ σ ∧ (r _ _ σ).Unr) ∧
  ∀ φ, OfForm r f φ → ∃ h : f.n = φ.n, ∀ v (V : WD (lf v) f.n), HasFiniteLocalParameter r v f.φ V ↔ (h ▸ V : WD (lf v) φ.n).Iso (φ.fin v)
def CondEps : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (f : RamanujanSelberg.Form F) φ v (D : LocalCorrespondence.Ms (lf v)) Φ (c : ℤ), OfForm r f φ →
  LocalCorrespondence.LF.deg Φ = -1 → (∀ m : ℤ, (∀ y : (lf v).K, ‖y‖ ≤ (RamanujanSelberg.q v) ^ m → D.ψ y = 1) ↔ m ≤ c) →
  ∃ b : ℂ, ∀ s, (φ.fin v).eps ε Φ D.ψ s = b * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((aExp f v + f.n * c) * s))
def Newform : Prop := AllF fun F _ _ => ∀ (f : RamanujanSelberg.Form F) v e, Sph f.φ → (CondLe f v e ↔ aExp f v ≤ e)
def LevCond : Prop := ∀ n : ℕ, ∃ C : ℕ, AllL fun _ ε r => ∀ (x : LocalCorrespondence.LF) (σ : LocalCorrespondence.Irr x n) (l : ℕ), σ.Generic →
  (∃ y : σ.V, y ≠ 0 ∧ ∀ g : x.G n, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → σ.π g y = y) →
  weilDeligneArtinConductor ε (r x n σ) ≤ C * (l + 1)
def TensorConductorInequality : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (n m : ℕ) (V : WD x n) (V' : WD x m) (U : WD x (n * m)),
  V.IsTensorProductWD V' U → weilDeligneArtinConductor ε U ≤ m * weilDeligneArtinConductor ε V + n * weilDeligneArtinConductor ε V' ∧ n * weilDeligneArtinConductor ε V' ≤ weilDeligneArtinConductor ε U + n * (m * weilDeligneArtinConductor ε V) ∧ (V.Unr → weilDeligneArtinConductor ε U = n * weilDeligneArtinConductor ε V')
def CondDeep : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (n m e : ℕ) (V : WD x n) (V' : WD x m) (U : WD x (n * m)),
  n.Prime → m < n → 2 ≤ e → V.Irr → (∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ V.tr * LocalCorrespondence.LF.nrm z = V.tr) → weilDeligneArtinConductor ε V = n * e →
  (∀ (χ : WD x 1) (T : WD x (n * 1)), weilDeligneArtinConductor ε χ ≤ e → V.IsTensorProductWD χ T → weilDeligneArtinConductor ε T = n * e) → V.IsTensorProductWD V' U →
  n * m * e ≤ weilDeligneArtinConductor ε U ∧ n * weilDeligneArtinConductor ε V' ≤ weilDeligneArtinConductor ε U ∧ U.inv = ⊥
def AllK (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], P F
def StrongMultiplicityOne₆ : Prop := AllF fun F _ _ => ∀ S S' : RamanujanSelberg.RealIsobaricSum F, (∀ i, Sph (S.f i).φ) → (∀ i, Sph (S'.f i).φ) →
  EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S') → ∃ e : Fin S.r ≃ Fin S'.r, ∀ i, S'.x (e i) = S.x i ∧ Pair.Near (S.f i) (S'.f (e i))
def MuellerSpehFixedFormBound : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (f : RamanujanSelberg.Form F) φ, Sph f.φ → OfForm r f φ →
  ∃ θ < (1 / 2 : ℝ), ExpLe θ φ
def MuellerSpehBound : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ (f : RamanujanSelberg.Form F) φ, Sph f.φ → OfForm r f φ →
  ExpLe (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) φ
def Ca : Prop := AllL fun _ _ r => ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) φ,
  Polarised f → Odd f.n → OfForm r f φ → (∀ v, (φ.fin v).IsTemperedParameter) ∧
    ∀ w hw, ∃ l : Multiset ℤ, l.Nodup ∧ φ.co w hw = l.map fun m => (2 * m, 0)
def CaraianiRamanujanSupercuspidal : Prop := AllL fun _ _ r => ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) φ,
  Polarised f → Odd f.n → (∃ v, IsSupercuspidalAt v f.φ) → OfForm r f φ → (∀ v, (φ.fin v).IsTemperedParameter) ∧
    ∀ w hw, ∃ l : Multiset ℤ, l.Nodup ∧ φ.co w hw = l.map fun m => (2 * m, 0)
def RankinSelbergFunctionalEq : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) η, Sph f.φ → Sph g.φ → IsRankinSelbergFamily r f g η → FamilySelfFunctionalEquation ε η
def RankinSelbergFinitePart : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) η, Sph f.φ → Sph g.φ → IsRankinSelbergFamily r f g η →
  ((∀ t, ¬ Tw f g t) → ∃ E, IsFin η 1 E ∧ FinOrd E ∧ ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0) ∧
  ∀ t, Tw f g t → ∃ E, IsFin η (fun s => s - 1 - t * I) E ∧ FinOrd E ∧ ∀ s : ℂ, 1 ≤ s.re → E s ≠ 0
def BrumleyThornerZaman : Prop := AllK fun F _ _ => ∀ R : ℕ, ∃ C c : ℝ, ∀ (Q : ℝ) (m : ℕ) (f : Fin m → RamanujanSelberg.Form F), 1 ≤ Q →
  (∀ i, IsNormalizedForm (f i) ∧ (f i).n ≤ R ∧ cond (f i) ≤ Q) → (∀ i j, Pair.Near (f i) (f j) → i = j) → (m : ℝ) ≤ c * Q ^ C
def EulerFactorUniformBound : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ C : ℝ, ∀ σ ≥ (1 : ℝ), ∃ c : ℝ,
  ∀ (f g : RamanujanSelberg.Form F) η E, IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η →
    IsFin η (fun s => (s - 1) ^ δ f g) E → ∀ s : ℂ, 1 - σ ≤ s.re → s.re ≤ 2 →
      ‖E s‖ ≤ c * (cond f * cond g * (2 + ‖s - 1‖)) ^ (C * σ)
def HarcosThornerConvexityBound : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ C : ℝ, ∀ e > (0 : ℝ), ∃ c : ℝ,
  ∀ (f g : RamanujanSelberg.Form F) η E, IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η →
    IsFin η (fun s => (s - 1) ^ δ f g) E → ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖E s‖ ≤ c * ‖s‖ ^ δ f g * (cond f * cond g * (1 + ‖s - 1‖)) ^ (C * max (1 - s.re) 0 + e)
def Br : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ A c : ℝ, 0 < c ∧
  ∀ (f g : RamanujanSelberg.Form F) η E, IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η →
    IsFin η (fun s => (s - 1) ^ δ f g) E → ∀ t : ℝ,
      c * (cond f * cond g * (1 + |t|)) ^ (-A) ≤ ‖E (1 + t * I)‖
def GrunwaldWangSoluble : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F] (S : Finset (RamanujanSelberg.Pl F)) (y : RamanujanSelberg.Pl F → LocalCorrespondence.LF)
  (e : ∀ v, LocalCorrespondence.Ext (lf v) (y v)), (∀ v ∈ S, letI := (e v).f.toAlgebra; IsGalois (lf v).K (y v).K) →
  ∃ (M : DworkFamily.St.Fld) (_ : NumberField M) (h : F ≤ M), letI : Algebra F M := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois F M ∧ Group.IsSolvable (M ≃ₐ[F] M) ∧ ∀ v ∈ S, ∀ w : RamanujanSelberg.Pl M, w.under (𝓞 F) = v →
      ∃ c : (lf w).K ≃+* (y v).K, Continuous c ∧
        ∀ a : F, c (algebraMap M (lf w).K (algebraMap F M a)) = (e v).f (algebraMap F (lf v).K a)
def ArthurClozelSoluble : Prop := AllExt fun F K _ _ _ _ _ => IsGalois F K → Group.IsSolvable (K ≃ₐ[F] K) →
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, IsExactBaseChange f S) ∧ ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S

def AsLoc {x y : LocalCorrespondence.LF} {n l : ℕ} (c : ℤˣ) (e : LocalCorrespondence.Ext x y) (V : WD y n) (U : WD x l) : Prop := l = n * n ∧
  ∃ (s : x.W) (s2 : y.W) (t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] Fin l → ℂ), (∀ w', ¬ e.Im w' s) ∧ e.Im s2 (s * s) ∧
    Submodule.span ℂ {z | ∃ a b, z = t a b} = ⊤ ∧ ∀ a b,
      U.N.mulVec (t a b) = t (V.N.mulVec a) b + LocalCorrespondence.LF.nrm 1 s • t a (V.N.mulVec b) ∧
      (U.ρ s).mulVec (t a b) = ((c : ℤ) : ℂ) • t b ((V.ρ s2).mulVec a) ∧
      ∀ w w' w'', e.Im w' w → e.Im w'' (s * w * s⁻¹) → (U.ρ w).mulVec (t a b) = t ((V.ρ w').mulVec a) ((V.ρ w'').mulVec b)
def AsR (c : ℤˣ) (P : ComplexParameter₅) (Q : RealParameter₄) : Prop := ∃ (n : ℕ) (a : Fin n → ℤ × ℂ), P = Finset.univ.val.map a ∧
  Q = (Finset.univ.val.map fun i => ((Sum.inl (decide (Odd (a i).1 ↔ c = 1), 2 * (a i).2.im) : SymmetricPowerDeduction.RI), 2 * (a i).2.re)) +
    AutomorphicRepresentationsGL.weilInductionComplexReal ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).val.map
      fun p => ((a p.1).1 - (a p.2).1, (a p.1).2 + (a p.2).2))
section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def IsAs (c : ℤˣ) (φ : Fam K) (η : Fam F) : Prop :=
  (∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)), w.under (𝓞 F) = v → e.Over →
    (e.deg = 2 → AsLoc c e (φ.fin w) (η.fin v)) ∧
    ∀ (w' : RamanujanSelberg.Pl K) (e' : LocalCorrespondence.Ext (lf v) (lf w')) (V V' : WD (lf v) φ.n), w' ≠ w → w'.under (𝓞 F) = v → e'.Over →
      V.IsRes e (φ.fin w) → V'.IsRes e' (φ.fin w') → V.IsTensorProductWD V' (η.fin v)) ∧
  ∀ v hv (w : InfinitePlace K) hw, w.comap (algebraMap F K) = v → AsR c (φ.co w hw) (η.re v hv)
def IsBC (j : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K) : Prop :=
  Continuous j ∧ ∀ a : F, j (algebraMap F _ a) = algebraMap K _ (algebraMap F K a)
def CenTriv (j : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K) {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ (z : (RamanujanSelberg.Ad F)ˣ) g, φ (RamanujanSelberg.blockScalarDiagonal n (Units.map j.toMonoidHom z) * g) = φ g
end two
def ForallCMExtensions (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Prop) : Prop :=
  AllExt fun F K _ _ _ _ _ => IsTotallyReal F → IsTotallyComplex K → Module.finrank F K = 2 → P F K
def AsaiExistsUnique : Prop := ForallCMExtensions fun F K _ _ _ _ _ => (∃! j : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K, IsBC j) ∧ ∀ (c : ℤˣ) (φ : Fam K),
  (∃ η : Fam F, IsAs c φ η) ∧ ∀ η η' : Fam F, IsAs c φ η → IsAs c φ η' →
    InfEq η η' ∧ ∃ h : η.n = η'.n, ∀ v, (h ▸ η.fin v : WD (lf v) η'.n).Iso (η'.fin v)
def Asai : Prop := AllL fun _ ε r => ForallCMExtensions fun F K _ _ _ _ _ => ∀ (c : ℤˣ) (f : RamanujanSelberg.Form K) φ (η : Fam F), IsNormalizedForm f →
  OfForm r f φ → IsAs c φ η → FamilySelfFunctionalEquation ε η ∧ (∃ E, IsFin η (fun s => s * (s - 1)) E ∧ FinOrd E) ∧
    ∀ j : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K, IsBC j → c = 1 → ¬ CenTriv j f.φ → ∃ E, IsFin η 1 E
def EpsAbs : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) (η : Fam F) D Φ, Sph f.φ → Sph g.φ →
  (IsRankinSelbergFamily r f g η ∨ ∃ φ ψ, OfForm r f φ ∧ OfForm r g ψ ∧ IsTensorFamily₃ φ ψ η) → StdPsi D → IsGeometricFrobeniusFamily Φ →
  (∀ᶠ v in cofinite, weilDeligneArtinConductor ε (η.fin v) = 0 ∧ ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s = 1) ∧ ∀ s : ℂ,
    ‖∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s‖ = (((|discr F| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ weilDeligneArtinConductor ε (η.fin v)) ^ (1 / 2 - s.re)
def StirlingGammaRatioBound : Prop := ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (d : ℝ), |d| ≤ A → A⁻¹ ≤ z.re → A⁻¹ ≤ z.re + d →
  C⁻¹ * (1 + ‖z‖) ^ d * ‖Gamma z‖ ≤ ‖Gamma (z + d)‖ ∧ ‖Gamma (z + d)‖ ≤ C * (1 + ‖z‖) ^ d * ‖Gamma z‖
structure Tree : Prop where
  llc : LocalCorrespondence.LLC
  comp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp
  small : ArtinGalois.LocalGlobalCompatibilityInputs.SmallSum
  brauer : ArtinGalois.LocalGlobalCompatibilityInputs.Brauer
  gw : ArtinGalois.LocalGlobalCompatibilityInputs.GrunwaldWangPrimeDegree
  compF : LocalComponentsExistUnique₂
  compTw : ArtinGalois.LocalGlobalCompatibilityInputs.CompTw
  conductorInfCharCompat₂ : ConductorInfCharCompat
  condEps : CondEps
  levCond : LevCond
  smo : StrongMultiplicityOne₆
  ms : MuellerSpehBound
  caraianiRamanujanSupercuspidalCase : CaraianiRamanujanSupercuspidal
  rankinSelbergFinitePart₂ : RankinSelbergFinitePart
  rankinSelbergFunctionalEquation₂ : RankinSelbergFunctionalEq
  epsAbs : EpsAbs
  stirlingBound : StirlingGammaRatioBound
  newform : Newform
structure Glob : Prop where
  main : ArtinGalois.LocalGlobalCompatibilityInputs.Main
  condEps : CondEps
  newform : Newform
  smo : StrongMultiplicityOne₆
  ms : MuellerSpehBound
  ca : Ca
  rankinSelbergFinitePart₂ : RankinSelbergFinitePart
  brumleyThornerZaman₂ : BrumleyThornerZaman
  ht : HarcosThornerConvexityBound
  br : Br
  grunwaldWangSoluble₂ : GrunwaldWangSoluble
  asai : Asai
end ArtinGalois.AutomorphicAnalyticInputs
