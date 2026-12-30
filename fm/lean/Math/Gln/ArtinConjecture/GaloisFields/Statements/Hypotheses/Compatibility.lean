import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.Functoriality.SmallRank.Statements.BaseChange.ArthurClozel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.LocalGlobalCompatibilityInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

def Comp : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ S : RamanujanSelberg.RealIsobaricSum F, (∀ i, Sph (S.f i).φ) →
  (∃ φ, OfSum r S φ) ∧ ∀ φ, OfSum r S φ → φ.n = S.rank ∧ HasDat φ (isobaricSumDatum S) ∧ HasAutomorphicDeterminant r φ ∧
    ∀ ψ, OfSum r S ψ → InfEq φ ψ ∧ ∃ h : φ.n = ψ.n, ∀ v, (h ▸ φ.fin v : WD (lf v) ψ.n).Iso (ψ.fin v)
def CompTw : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) (φ η : Fam F), OfForm r f φ → Sph g.φ →
  (Dual φ η → EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum f)) → OfForm r g η) ∧
  ∀ (χ : RamanujanSelberg.Form F) (c : Fam F), χ.n = 1 → OfForm r χ c → IsTensorFamily₃ φ c η → EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ) → OfForm r g η
def CompOne : Prop := AllL fun a _ r => AllF fun F _ _ => ∀ (χ : RamanujanSelberg.Form F) (c : Fam F), χ.n = 1 → OfForm r χ c →
  (∀ v (w : (lf v).W) g, χ.φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal χ.n (a (lf v) w))) = ((c.fin v).ρ w).det * χ.φ g) ∧
  (∀ w hw, ∃ (e : Bool) (t : ℝ), c.re w hw = {(.inl (e, t), 0)} ∧ ∀ (x : ℝˣ) g,
    χ.φ (g * RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RamanujanSelberg.blockScalarDiagonal χ.n x)) =
      ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) x * χ.φ g) ∧
  ∀ w hw, ∃ (k : ℤ) (t : ℝ), c.co w hw = {(k, t * I)} ∧ ∀ (e : w.Completion ≃+* ℂ), Continuous e →
    (∀ y : F, e (algebraMap F _ y) = w.embedding y) → ∀ (z : ℂˣ) g,
      χ.φ (g * RamanujanSelberg.infinitePlaceEmbedding w e (RamanujanSelberg.blockScalarDiagonal χ.n z)) = ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z * χ.φ g
def SmallSum : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (S : RamanujanSelberg.RealIsobaricSum F) φ, IsSum S → OfSum r S φ → Small φ
def RankinSelbergNice : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) φ ψ η, Sph f.φ → Sph g.φ →
  OfForm r f φ → OfForm r g ψ → IsTensorFamily₃ φ ψ η → FamilySelfFunctionalEquation ε η ∧
    ((∀ t : ℝ, ¬ EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => star (cuspFormDatum f v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I * m)) → Nice ε η)
def PartialRankinSelbergContinuation : Prop := AllF fun F _ _ => ∀ f g : RamanujanSelberg.Form F, Sph f.φ → Sph g.φ → ∃ G : ℂ → ℂ, MeromorphicOn G Set.univ ∧
  (∀ z : ℂ, 0 < z.re → G z = exp (Z (cuspFormDatum f) (cuspFormDatum g) z)) ∧ ∀ z : ℂ, z.re ≠ 0 → AnalyticAt ℂ G z
def One : Prop := AllExt fun F K _ _ _ _ _ => Module.finrank F K = 1 →
  ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ g : RamanujanSelberg.Form K, ExB f (single g)
def NormChar : Prop := AllExt fun F K _ _ _ _ _ => ∀ χ : RamanujanSelberg.Form F, χ.n = 1 → Sph χ.φ → ∃ g : RamanujanSelberg.Form K, ExB χ (single g)
def RankinSelbergFamilyFunctionalEq : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) φ ψ η,
  OfForm r f φ → OfForm r g ψ → IsTensorFamily₃ φ ψ η → FamilySelfFunctionalEquation ε η ∧
    ((∀ t : ℝ, ¬ EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => star (cuspFormDatum f v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I * m)) →
      (∀ w hw, ∀ c ∈ η.re w hw, |c.2| < 1 / 2) → (∀ w hw, ∀ c ∈ η.co w hw, |c.2.re| < 1 / 2) → Nice ε η)
def GammaFactorInductivity : Prop := AllL fun _ ε _ => AllExt fun F K _ _ _ _ _ => ∀ (φ' : Fam K) (φ : Fam F), Ind φ' φ → Poly φ' →
  (FamilySelfFunctionalEquation ε φ ↔ FamilySelfFunctionalEquation ε φ') ∧ (Nice ε φ ↔ Nice ε φ')
def CondLe (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) (c : ℕ) : Prop := ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 →
  ∃ (b : ℂ) (f : ℤ), |f| ≤ c ∧ ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))
def TensorConductorBound : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m c : ℕ) (V : WD x n), ∃ c' : ℕ,
  ∀ (k l : ℕ) (W : WD x k) (U : WD x l), k ≤ m → CondLe ε D W c → V.IsTensorProductWD W U → CondLe ε D U c'
def TwBy (a : LocalCorrespondence.ArtinMapFamily) {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (χ : x.Kˣ →* ℂˣ) (U : WD x n) : Prop :=
  U.N = V.N ∧ ∀ w, U.ρ w = (χ (a x w) : ℂ) • V.ρ w
def DeligneHenniartStability : Prop := AllL fun a ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n c : ℕ), ∃ M : ℕ, ∀ (V V' U U' : WD x n) (χ : x.Kˣ →* ℂˣ) Φ,
  CondLe ε D V c → CondLe ε D V' c → (∀ w, (V.ρ w).det = (V'.ρ w).det) → Continuous χ →
  (∃ u : x.Kˣ, ‖(u : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1) → TwBy a V χ U → TwBy a V' χ U' → LocalCorrespondence.LF.deg Φ = -1 →
  ∀ s, U.WeilDeligneLFactorInv Φ s = 1 ∧ U'.WeilDeligneLFactorInv Φ s = 1 ∧ U.eps ε Φ D.ψ s = U'.eps ε Φ D.ψ s
def IsUnitaryHeckeCharacter₇ {F : Type} [Field F] [NumberField F] (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) : Prop :=
  Continuous χ ∧ ∀ y : Fˣ, χ (Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom y) = 1
def IdelesSupportedOn {F : Type} [Field F] [NumberField F] (S : Finset (RamanujanSelberg.Pl F)) : Set (RamanujanSelberg.Ad F)ˣ := {y | ∀ v ∉ S, y.val.2 v = 1}
def Dens : Prop := AllF fun F _ _ => ∀ (S : Finset (RamanujanSelberg.Pl F)) (B : Subgroup (RamanujanSelberg.Ad F)ˣ) (ξ : B →* Circle),
  (B : Set (RamanujanSelberg.Ad F)ˣ) ⊆ IdelesSupportedOn S → Continuous ξ →
  ((B : Set (RamanujanSelberg.Ad F)ˣ) = IdelesSupportedOn S → ∀ (C : Set B) (δ : ℝ), IsCompact C → 0 < δ →
    ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ y ∈ C, dist (χ y.1) (ξ y) < δ) ∧
  (IsCompact (B : Set (RamanujanSelberg.Ad F)ˣ) → ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ y : B, χ y.1 = ξ y)
def Conv (tw : ℕ → ℕ) : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (φ : Fam F) (S : Finset (RamanujanSelberg.Pl F)) (a : Dat F),
  2 ≤ φ.n → Small φ → HasAutomorphicDeterminant r φ → HasDat φ a →
  (∀ (σ : RamanujanSelberg.Form F) (ψ η : Fam F), Sph σ.φ → σ.n ≤ tw φ.n → OfForm r σ ψ → (∀ v ∈ S, (ψ.fin v).Unr) → IsTensorFamily₃ φ ψ η → Nice ε η) →
  ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces a (isobaricSumDatum T) ∧ (S = ∅ → T.r = 1) ∧
    (T.Unitary → ∃ θ, OfSum r T θ ∧ InfEq θ φ ∧ ∃ h : θ.n = φ.n, ∀ v ∉ S, (h ▸ θ.fin v : WD (lf v) φ.n).Iso (φ.fin v))
def CogdellPiatetskiShapiroConverse₂ : Prop := Conv fun n => max 1 (n - 2)
def CogdellPiatetskiShapiroConverseRankPred : Prop := Conv fun n => n - 1
def ArthurClozelBaseChange : Prop := CyclicBaseChange.BaseChangeAny
def ArthurClozelCompatibility : Prop := CyclicBaseChange.CyclicBaseChangeTotallyComplex ∧ SolubleTowers.BaseChange
def CycAdm : Prop := AllExt fun F K _ _ _ _ _ => SolubleTowers.Admissible F → SolubleTowers.Admissible K → IsGalois F K → IsCyclic (K ≃ₐ[F] K) →
  (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S) ∧ ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S
def SplitEx : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K →
  (Module.finrank F K).Prime → ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (θ X : Fam K), IsSum A → IsSum A' →
  EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → Res φ θ → OfSum r A' X → InfEq X θ ∧
    ∀ w : RamanujanSelberg.Pl K, w.asIdeal.ramificationIdx (𝓞 F) = 1 → w.asIdeal.inertiaDeg (𝓞 F) = 1 → (X.fin w).tr = (θ.fin w).tr
def ConjTw {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K] (s : K ≃ₐ[F] K) (b c : Dat K) : Prop :=
  ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ w' : RamanujanSelberg.Pl K, w'.asIdeal = s • w.asIdeal → ∀ m, 0 < m → b w' m = c w m
def Inv (F : Type) {K : Type} [Field F] [Field K] [NumberField K] [Algebra F K] (b : Dat K) : Prop :=
  ∀ s : K ≃ₐ[F] K, ConjTw s b b
def CycDesc : Prop := AllExt fun F K _ _ _ _ _ => IsGalois F K → IsCyclic (K ≃ₐ[F] K) →
  ∀ P : RamanujanSelberg.Form K, Sph P.φ → Inv F (cuspFormDatum P) → ∃ π : RamanujanSelberg.Form F, Sph π.φ ∧ EqAtAlmostAllPlaces (res K (cuspFormDatum π)) (cuspFormDatum P)
def Desc (F : Type) {L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : RamanujanSelberg.Form L)
    (π : RamanujanSelberg.Form F) (χ : RamanujanSelberg.Form L) : Prop :=
  Sph π.φ ∧ Sph χ.φ ∧ χ.n = 1 ∧ Inv F (cuspFormDatum χ) ∧ EqAtAlmostAllPlaces (res L (cuspFormDatum π)) (cuspFormDatum P * cuspFormDatum χ)
def ClozelRajanSolubleTorsor : Prop := AllExt fun F L _ _ _ _ _ => IsGalois F L → Group.IsSolvable (L ≃ₐ[F] L) →
  ∀ P : RamanujanSelberg.Form L, Sph P.φ → Inv F (cuspFormDatum P) → (∃ π χ, Desc F P π χ) ∧
    ∀ π χ π' χ', Desc F P π χ → Desc F P π' χ' → ∃ ψ : RamanujanSelberg.Form F, ψ.n = 1 ∧ Sph ψ.φ ∧
      EqAtAlmostAllPlaces (cuspFormDatum π') (cuspFormDatum π * cuspFormDatum ψ) ∧ EqAtAlmostAllPlaces (cuspFormDatum χ') (cuspFormDatum χ * res L (cuspFormDatum ψ)) ∧
      ∀ ψ' : RamanujanSelberg.Form F, ψ'.n = 1 → Sph ψ'.φ → EqAtAlmostAllPlaces (cuspFormDatum π') (cuspFormDatum π * cuspFormDatum ψ') →
        EqAtAlmostAllPlaces (cuspFormDatum χ') (cuspFormDatum χ * res L (cuspFormDatum ψ')) → Pair.Near ψ ψ'
def LocConv : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (V V' : WD x n) Φ, 2 ≤ n → V.Irr → V'.Irr →
  LocalCorrespondence.LF.deg Φ = -1 → (∀ w, (V.ρ w).det = (V'.ρ w).det) →
  (∀ (m : ℕ) (W : WD x m) (U U' Ud Ud' : WD x (n * m)), m < n → W.Irr → V.IsTensorProductWD W U → V'.IsTensorProductWD W U' → U.IsDual Ud → U'.IsDual Ud' →
    ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * Ud'.WeilDeligneLFactorInv Φ (1 - s) = U'.eps ε Φ D.ψ s * U'.WeilDeligneLFactorInv Φ s * Ud.WeilDeligneLFactorInv Φ (1 - s)) → V.Iso V'
def Brauer : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ] (d : ℕ) (ρ : Γ →* GL (Fin d) ℂ), ∃ (r : ℕ) (n : Fin r → ℤ)
  (H : Fin r → Subgroup Γ) (ξ : ∀ i, H i →* ℂˣ), (∀ i, Group.IsNilpotent (H i)) ∧ ∀ g : Γ,
    ∑ i, (n i : ℂ) * ((∑ᶠ y : Γ, if h : y⁻¹ * g * y ∈ H i then (ξ i ⟨_, h⟩ : ℂ) else 0) / (Nat.card (H i) : ℂ)) =
      (ρ g).val.trace
def IdeleClassCharacterExtension : Prop := AllF fun F _ _ => ∀ (B : Subgroup (RamanujanSelberg.Ad F)ˣ) (ξ : B →* Circle), IsClosed (B : Set (RamanujanSelberg.Ad F)ˣ) →
  Continuous ξ → (∀ y : Fˣ, ∃ h : Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom y ∈ B, ξ ⟨_, h⟩ = 1) →
  ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ y : B, χ y.1 = ξ y
def HeckeCharacterRankOneForm : Prop := AllF fun F _ _ =>
  (∀ χ : (RamanujanSelberg.Ad F)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ → RamanujanSelberg.IsCuspForm (fun g : RamanujanSelberg.G F 1 => (χ (Matrix.GeneralLinearGroup.det g) : ℂ)) ∧
    Sph fun g : RamanujanSelberg.G F 1 => (χ (Matrix.GeneralLinearGroup.det g) : ℂ)) ∧
  ∀ φ : RamanujanSelberg.G F 1 → ℂ, RamanujanSelberg.IsCuspForm φ → ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ g, φ g = φ 1 * (χ (Matrix.GeneralLinearGroup.det g) : ℂ)
def GlobalClassFieldTheory₂ : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F],
  (∀ ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ, ArtinRep F ρ → ∃ f : RamanujanSelberg.Form F, f.n = 1 ∧ Sph f.φ ∧ IsArtinParameterOf F ρ f) ∧
  ∀ (f : RamanujanSelberg.Form F) (m : ℕ), f.n = 1 → 0 < m → (∀ g, f.φ g ^ m = f.φ 1 ^ m) →
    ∃ ρ : DworkFamily.St.AbsGaloisRat → GL (Fin 1) ℂ, ArtinRep F ρ ∧ IsArtinParameterOf F ρ f
def Glob : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (n : ℕ) (V : WD (lf v) n), (Set.range V.ρ).Finite →
  ∃ (m m' : ℕ) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin m) ℂ) (ρ' : DworkFamily.St.AbsGaloisRat → GL (Fin m') ℂ) (A A' : Fam F), ArtinRep F ρ ∧ ArtinRep F ρ' ∧
    OfArtin F ρ A ∧ OfArtin F ρ' A' ∧ V.tr + (A'.fin v).tr = (A.fin v).tr
def GrunwaldWangPrimeDegree : Prop := AllF fun F _ _ => ∀ (p : ℕ) (S : Finset (RamanujanSelberg.Pl F)) (B : Subgroup (RamanujanSelberg.Ad F)ˣ) (ξ : B →* Circle), p.Prime →
  (B : Set (RamanujanSelberg.Ad F)ˣ) = IdelesSupportedOn S → Continuous ξ → (∀ y, ξ y ^ p = 1) → ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ (∀ y, χ y ^ p = 1) ∧ ∀ y : B, χ y.1 = ξ y
structure Main : Prop where
  llc : LocalCorrespondence.LLC
  orth : Orth
  orthE : PartialRankinSelbergContinuation
  lrs : LuoRudnickSarnakExponentBound
  one : One
  norm : NormChar
  comp : Comp
  compTw : CompTw
  compOne : CompOne
  small : SmallSum
  rs : RankinSelbergFamilyFunctionalEq
  indFE : GammaFactorInductivity
  st : DeligneHenniartStability
  tensorConductorBound₂ : TensorConductorBound
  dens : Dens
  ac : ArthurClozelCompatibility
  cycAdm : CycAdm
  split : SplitEx
  locConv : LocConv
  brauer : Brauer
  cft : GlobalClassFieldTheory₂
  glob : Glob
  gw : GrunwaldWangPrimeDegree
end ArtinGalois.LocalGlobalCompatibilityInputs
