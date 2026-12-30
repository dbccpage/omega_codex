import Gln.Functoriality.Statements.ArchimedeanParameters.Statement
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg Representation
open scoped Quaternion Classical DirectSum
noncomputable section
namespace ArchimedeanLanglandsParameter
def WeilCheck : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) (x : ℍˣ),
  x ∈ W τ ↔ (x.val.imJ = 0 ∧ x.val.imK = 0) ∨ ComplexEmbedding.IsReal τ ∧ x.val.re = 0 ∧ x.val.imI = 0
def ParCheck : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) (n : ℕ) (ρ : Representation ℂ (W τ) (Fin n → ℂ)),
  ((∀ v, Continuous fun x => ρ x v) ∧ ρ.IsSemisimpleRepresentation ↔
    if ComplexEmbedding.IsReal τ then IsRealParameterOf (n := n) (fun _ => True) ρ else IsComplexParameterOf (n := n) (fun _ => True) ρ)
def IsNonzeroGKModule {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop := (∃ f ∈ M, f ≠ 0) ∧
  (∃ U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), M = U) ∧ ∀ f ∈ M, (∀ X, lie (.id _) X f ∈ M) ∧
    ∀ k : GL (Fin n) 𝕜, k.val ∈ unitaryGroup _ 𝕜 → (fun g => f (g * k)) ∈ M
def StdCheck : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) (n : ℕ) (ρ : Representation ℂ (W τ) (Fin n → ℂ)),
  (∀ R, IsRealParameterOf (n := n) R ρ → IsRealParameterOf (n := n) (fun M => R M ∧ IsNonzeroGKModule M) ρ) ∧
  ∀ R, IsComplexParameterOf (n := n) R ρ → IsComplexParameterOf (n := n) (fun M => R M ∧ IsNonzeroGKModule M) ρ
def DiscCheck : Prop := ∀ (k : ℤ) (e e' : ℕ) (u : ℂ) (m : ℤ), 0 < k → Odd (e + e' + k) →
  ((∃ f ∈ principalSeries ![realQuasiCharacter e (u + k / 2), realQuasiCharacter e' (u - k / 2)], DiscreteSeriesBlockCondition 0 1 k f ∧ f ≠ 0 ∧ ∀ (θ : ℝ) (r g : GL (Fin 2) ℝ),
    r.val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] → f (g * r) = exp (m * θ * I) * f g) ↔ k < |m| ∧ Odd (m + k))
def Checks : Prop := WeilCheck ∧ ParCheck ∧ StdCheck ∧ DiscCheck
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def Maps (j : GL (Fin n) 𝕜 →* H) (P : Set (GL (Fin n) 𝕜 → ℂ)) (A : Set (H → ℂ)) : Prop :=
  ∃ T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ), (∃ f ∈ P, T f ≠ 0) ∧ ∀ f ∈ P, T f ∈ A ∧
    (∀ k : GL (Fin n) 𝕜, k.val ∈ unitaryGroup _ 𝕜 → ∀ g, T (fun h => f (h * k)) g = T f (g * j k)) ∧
    ∀ X g, HasDerivAt (fun t : ℝ => T f (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) (T (lie (.id _) X f) g) 0
end
section rec
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {V : Type} [AddCommMonoid V] [Module ℂ V]
def CuspidalRepresentationSpace (φ : G F n → ℂ) : Set (G F n → ℂ) := {ψ | ψ = 0 ∨ IsCuspForm ψ ∧ ∀ᶠ v in cofinite, ∃ a, Sat v φ a ∧ Sat v ψ a}
def Rec (τ : F →+* ℂ) (φ : G F n → ℂ) (ρ : Representation ℂ (W τ) V) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, IsRealParameterOf (fun P => Maps (infinitePlaceEmbedding _ e) P (CuspidalRepresentationSpace φ)) ρ) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    IsComplexParameterOf (fun P => Maps (infinitePlaceEmbedding _ e) P (CuspidalRepresentationSpace φ)) ρ
def IsParameterOfIsobaricSum (S : RealIsobaricSum F) (τ : F →+* ℂ) (R : Representation ℂ (W τ) V) : Prop :=
  ∃ ρ : ∀ i, Representation ℂ (W τ) (Fin (S.f i).n → ℂ), (∀ i, Rec τ (S.f i).φ (ρ i)) ∧
    Nonempty (R.Equiv (directSum fun i => tw (S.x i) (ρ i)))
end rec
section clauses
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
abbrev Par (τ : F →+* ℂ) (n : ℕ) := Representation ℂ (W τ) (Fin n → ℂ)
def InductionMatchesAtInfinity (f : Form K) (S : RealIsobaricSum F) : Prop := ∀ (τ : F →+* ℂ)
  (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ) (h : ∀ w, (t w).comp (algebraMap F K) = τ)
  (ρ : ∀ w, Par (t w) f.n), (∀ w, .mk (t w) = w.1 ∧ Rec (t w) f.φ (ρ w)) →
    IsParameterOfIsobaricSum S τ (directSum fun w => coind (Subgroup.inclusion (W_le (h w))) (ρ w))
def RestrictionMatchesAtInfinity (f : Form F) (S : RealIsobaricSum K) : Prop := ∀ (τ : K →+* ℂ) (ρ : Par (τ.comp (algebraMap F K)) f.n),
  Rec _ f.φ ρ → IsParameterOfIsobaricSum S τ (ρ.comp (Subgroup.inclusion (W_le rfl)))
def TensorMatchesAtInfinity (f f' : Form F) (S : RealIsobaricSum F) (τ : F →+* ℂ) : Prop := ∀ (ρ : Par τ f.n) (ρ' : Par τ f'.n),
  Rec τ f.φ ρ → Rec τ f'.φ ρ' → IsParameterOfIsobaricSum S τ (ρ.tprod ρ')
def SymPowerMatchesAtInfinity (k : ℕ) (f : Form F) (S : RealIsobaricSum F) : Prop := ∀ (τ : F →+* ℂ) (ρ : Par τ f.n) (R : Par τ (k + 1)),
  Rec τ f.φ ρ → IsSym k ρ R → IsParameterOfIsobaricSum S τ R
def ArtinMatchesAtInfinity {N : ℕ} (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (f : Form F) : Prop :=
  ∀ (ι : AlgebraicClosure F →+* ℂ) (d : W (ι.comp (algebraMap F _)) →* Gal(AlgebraicClosure F/F)),
    (∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) → Rec _ f.φ ((ArtinSatoTate.rep r).comp d)
def FormTemperedAtEmbedding (f : Form F) (τ : F →+* ℂ) : Prop := ∃ (ρ : Par τ f.n) (b : Module.Basis (Fin f.n) ℂ _) (l : _) (u : _),
  Rec τ f.φ ρ ∧ IsOrderedWeightBasis ρ b l u ∧ ∀ a, (u a).re = 0
def IsWeakInductionOfForm (f : Form K) (S : RealIsobaricSum F) : Prop := ∃ b : Pl K → Multiset ℂ, (∀ᶠ w in cofinite, Sat w f.φ (b w)) ∧ ∀ᶠ v in cofinite,
  S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
def IsWeakBaseChangeOfForm (f : Form F) (S : RealIsobaricSum K) : Prop := ∀ᶠ w : Pl K in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧
  S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def IsWeakTensorProduct (f f' : Form F) (S : RealIsobaricSum F) : Prop := ∀ᶠ v in cofinite, ∃ a a', Sat v f.φ a ∧ Sat v f'.φ a' ∧
  S.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))
def IsWeakSymPowerOfForm (k : ℕ) (f : Form F) (S : RealIsobaricSum F) : Prop := ∀ᶠ v in cofinite, ∃ α β, Sat v f.φ {α, β} ∧
  S.HasIsobaricSatakeParameters v ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)
def IsWeakArtinLift {N : ℕ} (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (f : Form F) : Prop := ∀ᶠ v : Pl F in cofinite,
  ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) σ, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
    (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → Sat v f.φ (r σ).val.charpoly.roots
end clauses
def WellDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Form F) (τ : F →+* ℂ),
  (SolubleTowers.IsAlmostEverywhereUnramifiedForm f → (∃ ρ : Par τ f.n, Rec τ f.φ ρ) ∧ (f.Tempered → FormTemperedAtEmbedding f τ)) ∧ ∀ ρ : Par τ f.n, Rec τ f.φ ρ →
  (∀ ρ' : Par τ f.n, Rec τ f.φ ρ' ↔ Nonempty (ρ.Equiv ρ')) ∧
  (∀ (b : Module.Basis (Fin f.n) ℂ _) l u, IsOrderedWeightBasis ρ b l u → (∀ a, |(u a).re| < 1 / 2) ∧
    ∀ m, HasInfinitesimalCharacter τ f.φ m → m = Finset.univ.val.map fun a => u a + l a / 2) ∧
  (∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (x : W τ) (y : ℝˣ) c,
    y.val = x.1.val.re ^ 2 + x.1.val.imI ^ 2 - x.1.val.imJ ^ 2 - x.1.val.imK ^ 2 →
    (∀ g, f.φ (g * infinitePlaceEmbedding _ e (blockScalarDiagonal f.n y)) = c * f.φ g) → LinearMap.det (ρ x) = c) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    ∀ (x : W τ) (y : ℂˣ) c, x.1.val = y.val → (∀ g, f.φ (g * infinitePlaceEmbedding _ e (blockScalarDiagonal f.n y)) = c * f.φ g) → LinearMap.det (ρ x) = c
def ArchimedeanDataExist : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (τ : F →+* ℂ) (ρ : Par τ 2) k, ∃ R : Par τ (k + 1), IsSym k ρ R) ∧
  (∀ ι : AlgebraicClosure F →+* ℂ, ∃! d : W (ι.comp (algebraMap F _)) →* Gal(AlgebraicClosure F/F),
    ∀ x y, (ι (d x y) : ℍ) * x.1.val = x.1.val * ι y) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (τ : F →+* ℂ) (w : InfinitePlace K),
    w.comap (algebraMap F K) = .mk τ → ∃ t : K →+* ℂ, t.comp (algebraMap F K) = τ ∧ .mk t = w
def Exact : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (f f' : Form F) (S : RealIsobaricSum F) τ, S.Unitary → IsWeakTensorProduct f f' S → FormTemperedAtEmbedding f τ ∨ FormTemperedAtEmbedding f' τ → TensorMatchesAtInfinity f f' S τ) ∧
  (∀ N (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (f : Form F), Continuous r → IsWeakArtinLift r f → ArtinMatchesAtInfinity r f) ∧
  (SymmetricPowerLifts F → ∀ k (f : Form F) (S : RealIsobaricSum F), f.n = 2 → (∀ τ, FormTemperedAtEmbedding f τ) → S.Unitary → IsWeakSymPowerOfForm k f S → SymPowerMatchesAtInfinity k f S) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    (∀ (f : Form K) (S : RealIsobaricSum F), S.Unitary → IsWeakInductionOfForm f S → InductionMatchesAtInfinity f S) ∧
    (C1 F K → ∀ (f : Form F) (S : RealIsobaricSum K), S.Unitary → IsWeakBaseChangeOfForm f S → RestrictionMatchesAtInfinity f S)
def PairTransfersAtInfinity (F : Type) [Field F] [NumberField F] : Prop := ∀ f f' : Form F, SolubleTowers.IsAlmostEverywhereUnramifiedForm f' → f.IsTemperedAtAlmostAllPlaces →
  ∃ S : RealIsobaricSum F, S.Unitary ∧ IsWeakTensorProduct f f' S ∧ ∀ τ, TensorMatchesAtInfinity f f' S τ
def SymPowerTransfersAtInfinity (F : Type) [Field F] [NumberField F] : Prop := ∀ (f : Form F) k, f.n = 2 → SolubleTowers.IsAlmostEverywhereUnramifiedForm f →
  ∃ S : RealIsobaricSum F, S.Unitary ∧ IsWeakSymPowerOfForm k f S ∧ SymPowerMatchesAtInfinity k f S
def InductionBaseChangeTransfersAtInfinity (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  (∀ f : Form K, SolubleTowers.IsAlmostEverywhereUnramifiedForm f → ∃ S : RealIsobaricSum F, S.Unitary ∧ IsWeakInductionOfForm f S ∧ InductionMatchesAtInfinity f S) ∧
  ∀ f : Form F, SolubleTowers.IsAlmostEverywhereUnramifiedForm f → ∃ S : RealIsobaricSum K, S.Unitary ∧ IsWeakBaseChangeOfForm f S ∧ RestrictionMatchesAtInfinity f S
def TotallyRealTransfersAtInfinity : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], PairTransfersAtInfinity F ∧ SymPowerTransfersAtInfinity F ∧
  (∀ N (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ), Continuous r → (ArtinSatoTate.rep r).IsIrreducible →
    (∀ c (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (r c).val = a • 1) →
    ∃ f : Form F, f.n = N ∧ IsWeakArtinLift r f ∧ ArtinMatchesAtInfinity r f) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K → InductionBaseChangeTransfersAtInfinity F K
def Adm : Prop := ∀ (K : Type) [Field K] [NumberField K], SolubleTowers.Admissible K → PairTransfersAtInfinity K ∧ SymPowerTransfersAtInfinity K ∧
  (∀ N (r : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous r → (ArtinSatoTate.rep r).IsIrreducible →
    (∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (ι : M →ₐ[K] AlgebraicClosure K),
      SolubleTowers.Admissible M ∧ ∀ σ, (∀ x, σ (ι x) = ι x) → r σ = 1) → ∃ f : Form K, f.n = N ∧ IsWeakArtinLift r f ∧ ArtinMatchesAtInfinity r f) ∧
  ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'], SolubleTowers.Admissible K' → InductionBaseChangeTransfersAtInfinity K K'
end ArchimedeanLanglandsParameter
end
