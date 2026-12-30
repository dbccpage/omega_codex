import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.GaloisInduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.BaseChangeIntermediate
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

def HasFiniteNorm {F : Type} [Field F] [NumberField F] (a : Dat F) : Prop := Conv a ∧
  ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → (Z a a x).re ≤ C * Real.log (1 / x)
def IsSemidefiniteInnerProduct : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (a b c : Dat F) (z : ℂ), HasFiniteNorm a → HasFiniteNorm b → HasFiniteNorm c → HasFiniteNorm (a + b) ∧ HasFiniteNorm (z • a) ∧ ip (a + b) c = ip a c + ip b c ∧
    ip (z • a) b = z * ip a b ∧ ip b a = star (ip a b) ∧ 0 ≤ (ip a a).re ∧ ‖ip a b‖ ^ 2 ≤ ‖ip a a‖ * ‖ip b b‖) ∧
  (∀ (a b : Dat F) (c : ℂ), Pair a b c → ip a b = c ∧ (a = b → HasFiniteNorm a)) ∧
  (∀ (a a' b : Dat F) (ϑ : ℝ), 0 < ϑ → Bd ϑ a → Bd ϑ a' → EqAtAlmostAllPlaces a a' → HasFiniteNorm a → HasFiniteNorm b → Bd ϑ b → HasFiniteNorm a' ∧ ip a' b = ip a b) ∧
  (∀ (a η : Dat F) (C : ℝ), HasFiniteNorm a → (∀ v m, ‖η v m‖ ≤ C) → HasFiniteNorm (η * a) ∧ ‖ip (η * a) (η * a)‖ ≤ C ^ 2 * ‖ip a a‖ ∧
    ∀ b, ip (η * a) b = ip a (star η * b)) ∧
  ∀ (a : Dat F) (b : Dat K), HasFiniteNorm a → HasFiniteNorm b → HasFiniteNorm (ind F b) ∧ HasFiniteNorm (res K a) ∧ ip (ind F b) a = ip b (res K a) ∧
    ‖ip (ind F b) (ind F b)‖ ≤ Module.finrank F K * ‖ip b b‖ ∧ ‖ip (res K a) (res K a)‖ ≤ Module.finrank F K * ‖ip a a‖
def VirtualStrongMultiplicityOne : Prop := AllF fun F _ _ => ∀ (r : ℕ) (f : Fin r → RamanujanSelberg.Form F) (c : Fin r → ℂ), (∀ i, Sph (f i).φ) →
  EqAtAlmostAllPlaces (fun v m => ∑ i, c i * cuspFormDatum (f i) v m) 0 → ∀ i, ∑ j with Pair.Near (f i) (f j), c j = 0
def NearPar : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (f : RamanujanSelberg.Form F) (φ : Fam F), OfForm r f φ →
  (∀ g : RamanujanSelberg.Form F, Sph g.φ → Pair.Near f g → OfForm r g φ) ∧
  (∀ v a, RamanujanSelberg.Sat v f.φ a → (φ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((φ.fin v).ρ Φ).charpoly.roots = a) ∧
  (∀ v, (φ.fin v).Unr ↔ Unr v f.φ) ∧
  ∃ g : RamanujanSelberg.Form F, Sph g.φ ∧ Pair.Near f g ∧ ∀ v, (φ.fin v).Unr → ∃ a, RamanujanSelberg.Sat v g.φ a
def TowerBaseChangeInduction : Prop := AllExt fun F K _ _ _ _ _ => IsTotallyComplex F ∨ SolubleTowers.Admissible F →
  (SolubleTowers.IsTower F K → (∀ a : Dat F, Auto a → Auto (res K a)) ∧ ∀ b : Dat K, Auto b → Auto (ind F b)) ∧
  ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ
def TowOne : Prop := AllF fun F _ _ => ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → σ.n = 1 → HasTowerBaseChanges σ
def TowAll : Prop := AllF fun F _ _ => ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ
def Towers : Prop := ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [IsGalois F L],
  (Group.IsNilpotent (L ≃ₐ[F] L) → SolubleTowers.IsTower F K) ∧ (Group.IsSolvable (L ≃ₐ[F] L) → SolubleTowers.IsTower F L)

structure Dec (F K₁ K₂ : Type) [Field F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂] where
  r : ℕ
  M : Fin r → Fld
  nf : ∀ i, NumberField (M i)
  a₁ : ∀ i, Algebra K₁ (M i)
  a₂ : ∀ i, Algebra K₂ (M i)
  comm : ∀ i x, algebraMap K₁ (M i) (algebraMap F K₁ x) = algebraMap K₂ (M i) (algebraMap F K₂ x)
  univ : ∀ (N : Type) [Field N] (σ₁ : K₁ →+* N) (σ₂ : K₂ →+* N), σ₁.comp (algebraMap F K₁) = σ₂.comp (algebraMap F K₂) →
    ∃! p : Σ i, M i →+* N, p.2.comp (algebraMap K₁ (M p.1)) = σ₁ ∧ p.2.comp (algebraMap K₂ (M p.1)) = σ₂
def ForAllExtensionPairs (P : ∀ (F K₁ K₂ : Type) [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    [Algebra F K₁] [Algebra F K₂], Prop) : Prop := ∀ (F K₁ K₂ : Type) [Field F] [NumberField F] [Field K₁] [NumberField K₁]
  [Field K₂] [NumberField K₂] [Algebra F K₁] [Algebra F K₂], P F K₁ K₂
def Mackey : Prop := ForAllExtensionPairs fun F K₁ K₂ _ _ _ _ _ _ _ _ => Nonempty (Dec F K₁ K₂) ∧ ∀ (d : Dec F K₁ K₂) (b : Dat K₁),
  EqAtAlmostAllPlaces (res K₂ (ind F b)) (∑ i, letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; ind K₂ (res (d.M i) b))
def MackeyF : Prop := ForAllExtensionPairs fun F K₁ K₂ _ _ _ _ _ _ _ _ => ∀ (d : Dec F K₁ K₂) (φ₁ : Fam K₁) (φ : Fam F) (ψ : Fam K₂)
  (θ : Fin d.r → Fam K₂), Ind φ₁ φ → Res φ ψ →
  (∀ i, letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i; ∃ ρ : Fam (d.M i), Res φ₁ ρ ∧ Ind ρ (θ i)) → SumEq (fun _ : Unit => ψ) θ

def Markers : Prop := AllF fun F _ _ => ∀ (w : RamanujanSelberg.Pl F) (Z : Finset (RamanujanSelberg.Pl F)), ∃ η : RamanujanSelberg.Form F,
  FinChar η ∧ EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1 ∧ ¬ Unr w η.φ ∧ ∀ u ∈ Z, u ≠ w → Unr u η.φ
def Deep : Prop := AllF fun F _ _ => ∀ (S : Finset (RamanujanSelberg.Pl F)) (M : ℕ), ∃ η : RamanujanSelberg.Form F, η.n = 1 ∧ Sph η.φ ∧ ∀ v ∈ S,
  ∃ u : (lf v).Kˣ, ‖(u : (lf v).K) - 1‖ ≤ ((lf v).q : ℝ) ^ (-(M : ℤ)) ∧ η.φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal η.n u)) ≠ η.φ 1
def Adapt : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois ℚ M],
  ∃ bad : Finset ℕ, ∀ Sg : Finset ℕ, (∀ l ∈ Sg, l.Prime ∧ l ∉ bad) → ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧
    ∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
      ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ
def DetInd : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => ∀ (φ' : Fam K) (φ : Fam F), Ind φ' φ → HasAutomorphicDeterminant r φ' → HasAutomorphicDeterminant r φ

def LocalGammaQuotientConstant : Prop := AllL fun a ε r => AllF fun F _ _ => ∀ φ ψ : Fam F, Par.Near φ ψ → GamEq ε r φ ψ →
  (∀ v (D : LocalCorrespondence.Ms (lf v)) Φ, LocalCorrespondence.LF.deg Φ = -1 → (∀ w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) → ∃ c : ℂ, c ≠ 0 ∧
    ∀ (χ : (lf v).Kˣ →* ℂˣ) (U U' : WD (lf v) φ.n) (V V' : WD (lf v) ψ.n), Continuous χ →
      TwBy a (φ.fin v) χ U → U.IsDual U' → TwBy a (ψ.fin v) χ V → V.IsDual V' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = c * (V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s))) ∧
  (∀ w hw (e : Bool) (t : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
    invLFactorReal (tensorReal (φ.re w hw) {(.inl (e, t), 0)}) s * invLFactorReal (dualReal (tensorReal (ψ.re w hw) {(.inl (e, t), 0)})) (1 - s) =
      c * (invLFactorReal (tensorReal (ψ.re w hw) {(.inl (e, t), 0)}) s * invLFactorReal (dualReal (tensorReal (φ.re w hw) {(.inl (e, t), 0)})) (1 - s))) ∧
  ∀ w hw (k : ℤ) (t : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
    invLFactorComplex (tensorComplex (φ.co w hw) {(k, t * I)}) s * invLFactorComplex (dualComplex (tensorComplex (ψ.co w hw) {(k, t * I)})) (1 - s) =
      c * (invLFactorComplex (tensorComplex (ψ.co w hw) {(k, t * I)}) s * invLFactorComplex (dualComplex (tensorComplex (φ.co w hw) {(k, t * I)})) (1 - s))
def DetEq : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ φ ψ : Fam F, Par.Near φ ψ → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ →
  ∀ v w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det
def FunSum : Prop := AllL fun _ ε r => AllExt fun F K _ _ _ _ _ => ∀ (S T : RamanujanSelberg.RealIsobaricSum K) (φ ψ η : Fam K), IsSum S → IsSum T →
  OfSum r S φ → OfSum r T ψ → Functional ε r φ ∧ (IsTensorFamily₃ φ ψ η → Functional ε r η ∧ ∀ θ : Fam F, Ind η θ → Functional ε r θ) ∧
    ∀ θ : Fam F, Ind φ θ → Functional ε r θ
def Swap : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ (τ : RamanujanSelberg.Form F) (φ : Fam F) (S : Finset (RamanujanSelberg.Pl F))
  (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (m c : ℕ), OfForm r τ φ → S.Nonempty → (∀ v ∉ S, (φ.fin v).Unr) →
  ∃ (τ' η : RamanujanSelberg.Form F) (φ' : Fam F), η.n = 1 ∧ Sph η.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum τ') (cuspFormDatum τ * cuspFormDatum η) ∧ OfForm r τ' φ' ∧
    ∀ (A : RamanujanSelberg.RealIsobaricSum F) (X θ ζ : Fam F), IsSum A → OfSum r A X → Par.Near X θ → Small θ → HasAutomorphicDeterminant r θ → Functional ε r θ →
      θ.n ≤ m → (∀ v ∈ S, CondLe ε (D v) (θ.fin v) c) → IsTensorFamily₃ φ' θ ζ → Nice ε ζ
def CondInd : Prop := AllL fun _ ε _ => AllExt fun F K _ _ _ _ _ => ∀ (c₀ : Fam K) (v : RamanujanSelberg.Pl F) (D : LocalCorrespondence.Ms (lf v)) (m : ℕ),
  ∃ c : ℕ, ∀ (ψ ψ' : Fam K) (θ : Fam F), ψ.n ≤ m → (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → (ψ.fin w).Unr) → IsTensorFamily₃ c₀ ψ ψ' →
    Ind ψ' θ → CondLe ε D (θ.fin v) c
def L2c : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime →
  ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (θ X : Fam K) (w : RamanujanSelberg.Pl K), IsSum A → IsSum A' →
    EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → Res φ θ → OfSum r A' X → Abel (φ.fin (w.under (𝓞 F))) →
    (X.fin w).tr = (θ.fin w).tr
def WeakInductionBaseChangeOfTwists (tw : ℕ → ℕ) : Prop := AllExt fun F K _ _ _ _ _ => ∀ τ : RamanujanSelberg.Form F, Sph τ.φ →
  (∀ σ : RamanujanSelberg.Form K, Sph σ.φ → σ.n ≤ tw τ.n → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd σ S) → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC τ S
def ExactInductionBaseChangeOfTwists (tw : ℕ → ℕ) : Prop := AllExt fun F K _ _ _ _ _ => ∀ τ : RamanujanSelberg.Form F, Sph τ.φ →
  (∀ σ : RamanujanSelberg.Form K, Sph σ.φ → σ.n ≤ tw τ.n → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI σ S) → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB τ S
def CuspidalAlmostEverywhere : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F], CharacterInductionHypothesis F → ∀ V : Fam F, MonoIrr r V →
  ∃ (f : RamanujanSelberg.Form F) (X : Fam F), OfForm r f X ∧ Par.Near X V ∧ InfEq X V
def UnramifiedConstituentsMatch : Prop := AllL fun _ _ r => ForAllSubfieldExtensionPairs fun K K' M _ _ _ _ _ _ _ _ => ∀ (σ : RamanujanSelberg.Form K'), Sph σ.φ → Gd σ →
  ∃ bad : Finset ℕ, ∀ Sg : Finset ℕ, (∀ l ∈ Sg, l.Prime ∧ l ∉ bad) → ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧
    (∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
      ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ) ∧
    ∀ (φ' : Fam K') (φ : Fam K) (φM : Fam M), OfForm r σ φ' → Ind φ' φ → Res φ φM →
      (∃ (S : RamanujanSelberg.RealIsobaricSum K) (X : Fam K), IsSum S ∧ OfSum r S X ∧
        EqAtAlmostAllPlaces (isobaricSumDatum S * cuspFormDatum χ) (res K (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ)))) ∧ ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ u.asIdeal →
          (φ.fin u).Unr ∧ ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φ.fin u) μ) ∧
      ∃ (S : RamanujanSelberg.RealIsobaricSum M) (X : Fam M), IsSum S ∧ OfSum r S X ∧
        EqAtAlmostAllPlaces (isobaricSumDatum S * res M (cuspFormDatum χ)) (res M (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ)))) ∧ ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ u.asIdeal →
          (φM.fin u).Unr ∧ ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φM.fin u) μ
def BrauerD : Prop := AllL fun _ _ r => ∀ (F L : Fld) [NumberField F] [NumberField L], F ≤ L → CharactersWithLocalConditions.GalOver F L →
  ∃ (k : ℕ) (n : Fin k → ℤ) (M : Fin k → Fld) (_ : ∀ i, NumberField (M i)) (h : ∀ i, F ≤ M i) (ξ : ∀ i, RamanujanSelberg.Form (M i)),
    (∀ i, FieldTowers.ALayer F L (M i) ∧ FinChar (ξ i) ∧ ∀ (hL : M i ≤ L), EqAtAlmostAllPlaces (letI := Top.alg hL; res L (cuspFormDatum (ξ i))) 1) ∧
    EqAtAlmostAllPlaces (fun v m => ∑ i, (n i : ℂ) * inductionAlongInclusion (h i) (cuspFormDatum (ξ i)) v m) 1 ∧
    ∀ (c : ∀ i, Fam (M i)) (θ : Fin k → Fam F), (∀ i, OfForm r (ξ i) (c i) ∧ letI := Top.alg (h i); Ind (c i) (θ i)) →
      ∀ v w, ∑ i, (n i : ℂ) * ((θ i).fin v).tr w = 1
def S4l : Prop := AllL fun _ ε r => AllK fun k _ L K' _ _ _ h => letI := ArtinGalois.alg h
  ∀ (π : RamanujanSelberg.Form k) (S : RamanujanSelberg.RealIsobaricSum K') (φ : Fam k) (θ X θ' X' : Fam K') (w : RamanujanSelberg.Pl K') (D : LocalCorrespondence.Ms (lf w)) Φ (hL : k ≤ L),
    WeakBC π S → OfForm r π φ → Res φ θ → OfSum r S X → Dual θ θ' → Dual X X' → LocalCorrespondence.LF.deg Φ = -1 →
    (letI := ArtinGalois.alg hL; ∀ P : RamanujanSelberg.Pl L, P.under (𝓞 k) = w.under (𝓞 k) → P.asIdeal.ramificationIdx (𝓞 k) = 1) →
    ∀ s, (X.fin w).WeilDeligneLFactorInv Φ s = (θ.fin w).WeilDeligneLFactorInv Φ s ∧ (X'.fin w).WeilDeligneLFactorInv Φ s = (θ'.fin w).WeilDeligneLFactorInv Φ s ∧
      (X.fin w).eps ε Φ D.ψ s = (θ.fin w).eps ε Φ D.ψ s
structure Base : Prop where
  dict : WeakTransferIffDataEq
  adj : Adj
  tw : InducedDatumApproximation.Tw
  hk : HeckeCharacterRankOneForm
  ip : IsSemidefiniteInnerProduct
  smo : VirtualStrongMultiplicityOne
  towers : Towers
  mackey : Mackey
  nearPar : NearPar
  solC : TowerBaseChangeInduction
  towOne : TowOne
end ArtinGalois.BaseChangeIntermediate
