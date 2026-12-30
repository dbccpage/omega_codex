import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.SimilitudeGroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.AbstractComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TraceComputation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.SummandTraceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.IwahoriFactorisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw IsParahoricExtensionOfLeviFunction ctW IsDiagFirstEntryValuation)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
def nw {R : Type} [Ring R] (S N : R) : ℕ → R
  | 0 => 2
  | 1 => S
  | r + 2 => S * nw S N (r + 1) - N * nw S N r
def LocalFactorGroupProperty : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (E : Type) [Field E]
  [NumberField E] (w : Pl E) (N : ℕ) [NeZero N] (p : Γ →* GLw w N) (a : GLw w N →* Γ) (S : IsCommutingSplitting p a) (K : Subgroup Γ)
  (P : Submodule ℂ (Γ → ℂ)) (D : GLw w N → ℤ) (φ F : Γ → ℤ) (r : ℕ) (u : GLw w N) (c : Γ),
  Continuous p → Continuous a → IsOpen (K : Set Γ) → IsCompact (K : Set Γ) → UnitarySimilitudeShimura.LocalHeckeLift.Sp p a K (KOs w N) →
  UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep Γ P → (∀ K' : Subgroup Γ, IsOpen (K' : Set Γ) → IsCompact (K' : Set Γ) →
    FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt Γ))) → IsResultantHeckeFunction w N D → HFn K φ → 0 < r → IsDiagFirstEntryValuation w N r u →
  c ∈ Subgroup.center Γ → p c = 1 → HFn (SplitProductSubgroup S (KPw w N) K) F →
  (∀ l, p l = 1 → IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) (fun g => φ (a g * l)) D) (m.1 * u⁻¹))
    fun h => F (c * (a h * l))) →
  (P ⊓ subgroupFixedVectors K (rt _) = ⊥ → trOn (P ⊓ subgroupFixedVectors (SplitProductSubgroup S (KPw w N) K) (rt _)) (hk (SplitProductSubgroup S (KPw w N) K) (rt _) F) = 0) ∧
  ∀ y α, y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
    trOn (P ⊓ subgroupFixedVectors (SplitProductSubgroup S (KPw w N) K) (rt _)) (hk (SplitProductSubgroup S (KPw w N) K) (rt _) F) =
      (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) *
        trOn (P ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K φ (UnitarySimilitudeShimura.LocalHeckeLift.up p a K D)) * rt _ c)
def ParahoricSphericalComparison : Prop := ∀ (H A' : Type) [Group H] [Group A'] [TopologicalSpace H] [TopologicalSpace A']
  [IsTopologicalGroup H] [IsTopologicalGroup A'] (Δ' : Subgroup (H × A')) (E : Type) [Field E] [NumberField E]
  (w : Pl E) (p : H →* GLw w 2) (a : GLw w 2 →* H) (S : IsCommutingSplitting p a) (KH : Subgroup H) (K' : Subgroup A')
  (D : GLw w 2 → ℤ) (φ F : H → ℤ) (f' : A' → ℂ) (r : ℕ) (u ϖ : GLw w 2) (c : H),
  Continuous p → Continuous a → IsOpen (KH : Set H) → IsCompact (KH : Set H) → IsOpen (K' : Set A') →
  IsCompact (K' : Set A') → UnitarySimilitudeShimura.LocalHeckeLift.Sp p a KH (KOs w 2) →
  (∀ L : Subgroup (H × A'), IsOpen (L : Set (H × A')) → IsCompact (L : Set (H × A')) → Fin2 Δ' L) →
  IsResultantHeckeFunction w 2 D → HFn KH φ → IsComplexHeckeFunction K' f' → 0 < r → IsDiagFirstEntryValuation w 2 r u → c ∈ Subgroup.center H → p c = 1 →
  ϖ.val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew E w) → HFn (SplitProductSubgroup S (KPw w 2) KH) F →
  (∀ l, p l = 1 → IsParahoricExtensionOfLeviFunction w 2 (fun m => ctW w 2 (conv (KOs w 2) (fun g => φ (a g * l)) D) (m.1 * u⁻¹))
    fun h => F (c ^ r * (a h * l))) →
  let ρ : H →* Module.End ℂ (H × A' → ℂ) := (rt _).comp (MonoidHom.inl H A')
  trOn (DoubleCosetFunctions ((SplitProductSubgroup S (KPw w 2) KH).prod K') Δ') (complexHeckeOperator ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _) fun g => F g.1 * f' g.2) =
    trOn (DoubleCosetFunctions (KH.prod K') Δ') (hk KH ρ (conv KH φ (UnitarySimilitudeShimura.LocalHeckeLift.up p a KH D)) *
      complexHeckeOperator K' ((rt _).comp (MonoidHom.inr H A')) f' *
      nw (hk (KOs w 2) (ρ.comp a) (HeckeIndicator₂ w 2 1) * ρ (c * (a ϖ)⁻¹)) ((qw w : ℂ) • ρ (c ^ 2 * (a ϖ)⁻¹)) r)
def TraceChangeOfLevel : Prop := ∀ (Γ : Type) [Group Γ] (K K₁ : Subgroup Γ) (R V : Type) [Field R] [CharZero R] [AddCommGroup V]
  [Module R V] (ρ : Γ →* Module.End R V) (b : Module.End R V), K ≤ K₁ → (K.subgroupOf K₁).FiniteIndex →
  FiniteDimensional R (subgroupFixedVectors K ρ) → (∀ g, b * ρ g = ρ g * b) → ∀ φ, HFn K₁ φ → HFn K φ ∧
    trOn (subgroupFixedVectors K ρ) (hk K ρ φ * b) = ((K.subgroupOf K₁).index : R) * trOn (subgroupFixedVectors K₁ ρ) (hk K₁ ρ φ * b)
def LVc : Prop := ∀ (Γ : Type) [Group Γ] (Δ K K₁ : Subgroup Γ), K ≤ K₁ → (K.subgroupOf K₁).FiniteIndex →
  FiniteDimensional ℂ (DoubleCosetFunctions K Δ) → ∀ φ, IsComplexHeckeFunction K₁ φ → IsComplexHeckeFunction K φ ∧
    trOn (DoubleCosetFunctions K Δ) (complexHeckeOperator K (rt Γ) φ) = ((K.subgroupOf K₁).index : ℂ) * trOn (DoubleCosetFunctions K₁ Δ) (complexHeckeOperator K₁ (rt Γ) φ)
def gE {L V Λ : Type} [Field L] [AddCommGroup V] [Module L V] (τ : Λ → Module.End L V) (lam : Λ → L) :
    Submodule L V := ⨅ x, (τ x).maxGenEigenspace (lam x)
def ev {L V Λ : Type} [Field L] [AddCommGroup V] [Module L V] (τ : Λ → Module.End L V) (μ : List Λ →₀ L) :
    Module.End L V := μ.sum fun m c => c • (m.map τ).prod
def X1 : Prop := ∀ (L L' : Type) [Field L] [Field L'] [IsAlgClosed L] (ι : L ≃+* L') (Λ V U : Type) [AddCommGroup V]
  [Module L V] [FiniteDimensional L V] [AddCommGroup U] [Module L' U] [FiniteDimensional L' U]
  (τ : Λ → Module.End L V) (τ' : Λ → Module.End L' U) (lam : Λ → L), (∀ x y, Commute (τ x) (τ y)) →
  (∀ x y, Commute (τ' x) (τ' y)) → ∃ μ : List Λ →₀ L,
    (∀ Y : Module.End L V, (∀ x, Commute Y (τ x)) → LinearMap.trace L V (ev τ μ * Y) = trOn (gE τ lam) Y) ∧
    ∀ Y : Module.End L' U, (∀ x, Commute Y (τ' x)) →
      LinearMap.trace L' U (ev τ' (μ.mapRange ι (map_zero ι)) * Y) = trOn (gE τ' fun x => ι (lam x)) Y
def X2 : Prop := ∀ (L V : Type) [Field L] [IsAlgClosed L] [CharZero L] [AddCommGroup V] [Module L V]
  [FiniteDimensional L V],
  (∀ (T Y : Module.End L V) (a : L), T.maxGenEigenspace a = ⊤ → Commute T Y →
    LinearMap.trace L V (T * Y) = a * LinearMap.trace L V Y) ∧
  (∀ (S N Y : Module.End L V) (β₁ β₂ : L) (r : ℕ), S.maxGenEigenspace (β₁ + β₂) = ⊤ →
    N.maxGenEigenspace (β₁ * β₂) = ⊤ → Commute S N → Commute S Y → Commute N Y →
    LinearMap.trace L V (Y * nw S N r) = (β₁ ^ r + β₂ ^ r) * LinearMap.trace L V Y) ∧
  (∀ (Θ Z : Module.End L V) (c z : L), c ≠ 0 → Z.maxGenEigenspace z = ⊤ → Commute Θ Z →
    (∀ x, Z x = z • x → Θ (Θ x) = c • Θ x) →
    (∀ Y, Commute Y Θ → LinearMap.trace L V (Θ * Y) = c * trOn (Θ.maxGenEigenspace c) Y) ∧
    ((∃ x, Z x = z • x ∧ Θ x ≠ 0) → LinearMap.trace L V Θ ≠ 0)) ∧
  ∀ (n : ℕ) (M : GL (Fin n) L) (m β₁ β₂ : L), β₁ ≠ 0 → β₂ ≠ 0 →
    (∀ᶠ r in atTop, (M.val ^ r).trace = m * (β₁ ^ r + β₂ ^ r)) →
    (n : L) = 2 * m ∧ M.val.charpoly ^ 2 = ((X - Polynomial.C β₁) * (X - Polynomial.C β₂)) ^ n
def X3 : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (r : Rep n (Ol l)) (β : Pl k → Fin 2 → ℂ) (R : Finset (Pl k)) (M : Subfield ℂ) (e : ℕ), UnitarySimilitudeShimura.Base k E₀ → 0 < n →
  IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → FiniteDimensional ℚ M → 0 < e →
  (∀ w ∉ R, SplitE E₀ w → β w 0 + β w 1 ∈ M ∧ (β w 0 * β w 1) ^ e = (qw w : ℂ) ^ e ∧
    ∀ v : Over k w, (l : Zb) ∉ v.P → ∀ φ, IsFrob k v.P φ → (gen r φ⁻¹).val.charpoly.map ι.toRingHom ^ 2 =
      ((X - Polynomial.C (β w 0)) * (X - Polynomial.C (β w 1))) ^ n) →
  ∃ (r' : Rep 2 (Ol l)), IsRep (Gal k) r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r') ∧
    (∀ g ∈ Gal k, (gen r g).val.charpoly ^ 2 = (gen r' g).val.charpoly ^ n ∧ (r g = 1 → r' g = 1)) ∧
    ∀ (P : Ideal Zb) (b : ℕ), CrisBox b k P r → CrisBox b k P r'
def X5 : Prop := ∀ (Γ : Type) [Group Γ] (Δ K : Subgroup Γ) (y : Γ → ℂ), Fin2 Δ K → y ∈ DoubleCosetFunctions K Δ → y ≠ 0 →
  (∃ e, 0 < e ∧ ∀ c ∈ Subgroup.center Γ, ∀ z : ℂ, rt Γ c y = z • y → z ^ e = 1) ∧
  ∀ (Λ : Type) (τ : Λ → Module.End ℂ (Γ → ℂ)) (lam : Λ → ℂ), (∀ x, ∀ f ∈ DoubleCosetFunctions K Δ, τ x f ∈ DoubleCosetFunctions K Δ ∧
    ((∀ g, ∃ q : ℚ, f g = q) → ∀ g, ∃ q : ℚ, τ x f g = q)) → (∀ x, τ x y = lam x • y) →
    ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ x, lam x ∈ M
def CF {H : Type} [Group H] (K : Subgroup H) : Type :=
  {φ : H → ℤ // HFn K φ ∧ ∀ ψ, HFn K ψ → conv K φ ψ = conv K ψ φ}
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
namespace InvolutiveAlgebraData.Tr
def iH : H2 d s →* A.G := t.eG.symm.toMonoidHom.comp (MonoidHom.inl _ _)
def iA : A.LocalAlgebraUnits →* A.G := t.eG.symm.toMonoidHom.comp (MonoidHom.inr _ _)
def iA' : GLw s 2 →* G2 d := t.eΓ.symm.toMonoidHom.comp (MonoidHom.inr _ _)
def K₁ (KH : Subgroup (H2 d s)) (KA : Subgroup A.LocalAlgebraUnits) : Subgroup A.G := (KH.prod KA).comap t.eG.toMonoidHom
def K₁' (KH : Subgroup (H2 d s)) (K' : Subgroup (GLw s 2)) : Subgroup (G2 d) := (KH.prod K').comap t.eΓ.toMonoidHom
end InvolutiveAlgebraData.Tr
abbrev ρH (d : CMQuaternionData) (s : Pl d.K) : H2 d s →* Module.End ℂ (G2 d → ℂ) := (rt _).comp (p2 d s).ker.subtype
def localProjection (s w : Pl d.K) : H2 d s →* GLw w 2 := (p2 d w).comp (p2 d s).ker.subtype
structure Ctx (d : CMQuaternionData) (s : Pl d.K) (l : ℕ) [Fact l.Prime] : Type 1 where
  A : InvolutiveAlgebraData d s
  t : A.Tr
  T : TwistedShimuraCohomology.Tower A.C A.I
  X : TwistedShimuraCohomology.Pack T d.E₀ l
  KA : Subgroup A.LocalAlgebraUnits
  f : A.LocalAlgebraUnits → ℂ
  U : Set A.LocalAlgebraUnits
  K' : Subgroup (GLw s 2)
  f' : GLw s 2 → ℂ
  z : ℂ
  KH : Subgroup (H2 d s)
  K : Subgroup A.G
  spl : SplitE d.E₀ s
  similitudeGroupFacts₂ : SimilitudeGroupFacts d
  uni : A.Uni
  pair : Pair (v := s) (D := LocalAlgebraAt A.B s) KA f U K' f' z
  isOpenIsCompact : IsOpen (KH : Set (H2 d s)) ∧ IsCompact (KH : Set (H2 d s))
  sm : T.sm K
  le : K ≤ t.K₁ KH KA
  full : T.Full d.E₀
def TraceIdentityAtPlace : Prop := ∀ (d : CMQuaternionData) s (l : ℕ) [Fact l.Prime] (c : Ctx d s l) (w : Pl d.K) (h : w ≠ s) (h' : w ≠ conjPlace d.K s)
  (_ : TwistedShimuraCohomology.Model c.T d.E₀ c.K (c.A.ψ w h h')) (v : Over d.K w) (σ : G) (D : GLw w 2 → ℤ) (a : GLw w 2 →* H2 d s)
  (ϖ : GLw w 2) (cw : H2 d s), SplitE d.E₀ w → Far {s} w → TwistedShimuraCohomology.GoodAt d.E₀ c.K (c.A.ψ w h h') →
  IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w → (l : Zb) ∉ v.P → IsFrob d.K v.P σ → IsResultantHeckeFunction w 2 D →
  I2 d w ((p2 d s).ker.subtype.comp a) → ϖ.val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew d.K w) →
  IsOppositeCentralElement d w ((qw w : ℚ)⁻¹) cw.1 → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ φ, HFn c.KH φ → ∀ j : ℕ, ∀ᶠ r in atTop,
    ∃ n : c.A.LocalAlgebraUnits ⧸ c.KA → ℚ, (∀ g, c.f g.out ≠ 0 → ∑ i ∈ Finset.range 3, (-1) ^ i * trOn (subgroupFixedVectors (c.t.K₁ c.KH c.KA) (c.X.R i))
      (hk c.KH ((c.X.R i).comp c.t.iH) (conv c.KH φ (UnitarySimilitudeShimura.LocalHeckeLift.up (localProjection s w) a c.KH D)) *
        c.X.R i (c.t.iA (scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j * g.out)) * c.X.ρ i (σ⁻¹ ^ r)) = (n g : ℚ_[l])) ∧
    ∑ᶠ g, c.f g.out * (n g : ℂ) = κ * trOn (DoubleCosetFunctions (c.t.K₁' c.KH c.K') (D2 d))
      (hk c.KH (ρH d s) (conv c.KH φ (UnitarySimilitudeShimura.LocalHeckeLift.up (localProjection s w) a c.KH D)) * rt _ (c.t.iA' (scG s (SymplecticTransfer.unif s) ^ j)) *
        complexHeckeOperator c.K' ((rt _).comp c.t.iA') c.f' *
        nw (hk (KOs w 2) ((ρH d s).comp a) (HeckeIndicator₂ w 2 1) * ρH d s (cw * (a ϖ)⁻¹))
          ((qw w : ℂ) • ρH d s (cw ^ 2 * (a ϖ)⁻¹)) r)
def τD (KH : Subgroup (H2 d s)) : Option (CF KH) → Module.End ℂ (G2 d → ℂ)
  | none => rt _ (t.iA' (scG s (SymplecticTransfer.unif s)))
  | some φ => hk KH (ρH d s) φ.1
structure IsEigenformNonzeroTrace (KH : Subgroup (H2 d s)) (K' : Subgroup (GLw s 2)) (f' : GLw s 2 → ℂ) (z : ℂ) (y : G2 d → ℂ)
    (lam : Option (CF KH) → ℂ) : Prop where
  mem : y ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d)
  ne : y ≠ 0
  eig : ∀ x, τD t KH x y = lam x • y
  cen : lam none = z
  tr : trOn (DoubleCosetFunctions (t.K₁' KH K') (D2 d) ⊓ gE (τD t KH) lam) (complexHeckeOperator K' ((rt _).comp t.iA') f') ≠ 0
  gen : ∀ᶠ w in cofinite, ∀ i α, SplitE d.E₀ w → I2 d w i →
    EigV w 2 ((rt _).comp i) y α → ∀ a b, α a ≠ qw w * α b
  ctr : ∀ c ∈ Subgroup.center (G2 d), ∃ a : ℂ, rt _ c y = a • y
def SmallLevelRepresentation : Prop := ∀ (d : CMQuaternionData) s (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (c : Ctx d s l) y lam,
  IsEigenformNonzeroTrace c.t c.KH c.K' c.f' c.z y lam → ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧
    ∀ (w : Pl d.K) h h' (_ : TwistedShimuraCohomology.Model c.T d.E₀ c.K (c.A.ψ w h h')) (v : Over d.K w), SplitE d.E₀ w → Far {s} w →
      TwistedShimuraCohomology.GoodAt d.E₀ c.K (c.A.ψ w h h') → IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w →
      ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r) ∧ ((l : Zb) ∉ v.P → ∀ i α cw (z : ℂ), I2 d w i →
        EigV w 2 ((rt _).comp i) y α → (∀ a b, α a ≠ qw w * α b) → IsOppositeCentralElement d w ((qw w : ℚ)⁻¹) cw →
        rt _ cw y = z • y → HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (z * (qw w : ℂ) / α a))))
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open QuaternionJacquetLanglands (IsSplitPlaceEmbedding pw FormsOfLevel₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
def TIb : Prop := ∀ (d : CMQuaternionData) s (l : ℕ) [Fact l.Prime] (c : Ctx d s l) (w : Pl d.K) (h : w ≠ s) (h' : w ≠ conjPlace d.K s)
  (M : TwistedShimuraCohomology.Model c.T d.E₀ c.K (c.A.ψ w h h')) (v : Over d.K w) (a : GLw w 2 →* H2 d s) (S : IsCommutingSplitting (localProjection s w) a),
  SplitE d.E₀ w → Far {s} w → TwistedShimuraCohomology.GoodAt d.E₀ c.K (c.A.ψ w h h') → IsGoodSimilitudeLevel d (c.t.K₁' c.KH c.K') w →
  I2 d w ((p2 d s).ker.subtype.comp a) → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (F : H2 d s → ℤ) (j : ℕ)
    (fM : c.A.LocalAlgebraUnits ⧸ c.KA → TwistedShimuraCohomology.MM (C := c.A.C) (c.A.ψ w h h') → ℤ), HFn (SplitProductSubgroup S (KPw w 2) c.KH) F →
    (∀ g, TwistedShimuraCohomology.Ext c.K (c.A.ψ w h h') (fM g) fun δ => F (c.t.eG δ).1 *
      if (((scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j)⁻¹ * (c.t.eG δ).2 : c.A.LocalAlgebraUnits) : c.A.LocalAlgebraUnits ⧸ c.KA) = g then 1 else 0) →
    ∑ᶠ g, c.f g.out * (M.twistedOrdinaryFixedPointCount v (fM g) : ℂ) = κ * trOn (DoubleCosetFunctions ((SplitProductSubgroup S (KPw w 2) c.KH).prod c.K') c.t.Δ')
      (complexHeckeOperator ((SplitProductSubgroup S (KPw w 2) c.KH).prod c.K') (rt _) fun g => F g.1 * c.f' ((scG s (SymplecticTransfer.unif s) ^ j)⁻¹ * g.2))
def GdT : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) (KH : Subgroup (H2 d s)) (KA : Subgroup A.LocalAlgebraUnits)
  (K' : Subgroup (GLw s 2)) (w : Pl d.K) (h : w ≠ s) (h' : w ≠ conjPlace d.K s), SplitE d.E₀ s → SplitE d.E₀ w →
  Far {s} w → SimilitudeGroupFacts d →
  (IsGoodSimilitudeLevel d (t.K₁' KH K') w → TwistedShimuraCohomology.GoodAt d.E₀ (t.K₁ KH KA) (A.ψ w h h')) ∧
  (∃ a : GLw w 2 →* H2 d s, I2 d w ((p2 d s).ker.subtype.comp a)) ∧
  (∀ a : GLw w 2 →* H2 d s, I2 d w ((p2 d s).ker.subtype.comp a) → Continuous a ∧ Continuous (localProjection (d := d) s w) ∧
    IsCommutingSplitting (localProjection s w) a ∧ TwistedShimuraCohomology.IsInc (A.ψ w h h') (t.iH.comp a) ∧ (∀ x, TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iH x) = localProjection s w x) ∧
    (∀ x, TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iA x) = 1) ∧
    (IsGoodSimilitudeLevel d (t.K₁' KH K') w → UnitarySimilitudeShimura.LocalHeckeLift.Sp (localProjection s w) a KH (KOs w 2))) ∧
  (∀ (q : ℚ), q ≠ 0 → ∃ c : H2 d s, IsOppositeCentralElement d w q c.1) ∧
  (∀ (q : ℚ) (c : H2 d s), q ≠ 0 → IsOppositeCentralElement d w q c.1 → c ∈ Subgroup.center _ ∧ localProjection s w c = 1 ∧
    TwistedShimuraCohomology.IsTwistedOppositeCentral d.E₀ w q (t.iH c) ∧ ∀ n : ℕ, IsOppositeCentralElement d w (q ^ n) (c ^ n).1) ∧
  Far {s, conjPlace d.K s} w
variable (d : CMQuaternionData)
def jU : d.Γ →* G2 d := Subgroup.inclusion fun g hg => Subgroup.subset_closure ⟨1, by
  have h : QuaternionJacquetLanglands.θ d.C g = g := hg
  simp [S2, h]⟩
def SimilitudeExtensionByZero : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) (U : Subgroup d.Γ) (K' : Subgroup (GLw s 2))
  (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) (w₀ : Pl d.K) (i₀ : GLw w₀ 2 →* d.Γ), AdelicUnitaryGroupFacts d → SimilitudeGroupFacts d → SplitE d.E₀ s → d.IsOpenCompactLevel U →
  IsOpen (K' : Set (GLw s 2)) → IsCompact (K' : Set (GLw s 2)) → IsSplitPlaceEmbedding d.C s i → SplitE d.E₀ w₀ → Far {s} w₀ →
  d.At U i₀ (KOs w₀ 2) → f ∈ FormsOfLevel₃ d.Δ ℂ (U ⊓ (pw d.C s).ker) → (∀ h ∈ K', SymplecticTransfer.rt (i h) f = f) →
  ∃ (KH : Subgroup (H2 d s)) (y : G2 d → ℂ), IsOpen (KH : Set (H2 d s)) ∧ IsCompact (KH : Set (H2 d s)) ∧
    IsGoodSimilitudeLevel d (t.K₁' KH K') w₀ ∧ y ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d) ∧ (∀ u, y (jU d u) = f u) ∧
    (∀ cf : GLw s 2 →₀ ℂ, (cf.sum fun h c => c • SymplecticTransfer.rt (i h) f) = 0 → (cf.sum fun h c => c • rt _ (t.iA' h) y) = 0) ∧
    (∀ h, jU d (i h) = t.iA' h) ∧ ∀ w (iw : GLw w 2 →* d.Γ) α, w ≠ s → w ≠ conjPlace d.K s → SplitE d.E₀ w →
      IsSplitPlaceEmbedding d.C w iw → IsGoodSimilitudeLevel d (t.K₁' KH K') w → I2 d w ((jU d).comp iw) ∧
      (EigV w 2 (d.ρ iw) f α → EigV w 2 ((rt _).comp ((jU d).comp iw)) y α)
variable {d} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)
def EigAt (KH : Subgroup (H2 d s)) (K' : Subgroup (GLw s 2)) (Gs : Set (Pl d.K)) (α : Pl d.K → Fin 2 → ℂ)
    (y : G2 d → ℂ) : Prop := y ∈ DoubleCosetFunctions (t.K₁' KH K') (D2 d) ∧ y ≠ 0 ∧
  ∀ w ∈ Gs, ∀ i, I2 d w i → EigV w 2 ((rt _).comp i) y (α w)
def IsGoodPlaceSet (KH : Subgroup (H2 d s)) (K' : Subgroup (GLw s 2)) (Gs : Set (Pl d.K)) (α : Pl d.K → Fin 2 → ℂ) : Prop :=
  IsOpen (KH : Set (H2 d s)) ∧ IsCompact (KH : Set (H2 d s)) ∧ (∀ᶠ w in cofinite, SplitE d.E₀ w → w ∈ Gs) ∧
  ∀ w ∈ Gs, w ≠ s ∧ w ≠ conjPlace d.K s ∧ SplitE d.E₀ w ∧ IsGoodSimilitudeLevel d (t.K₁' KH K') w ∧ ∀ a b, α w a ≠ qw w * α w b
def NonvanishingSupercuspidal : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) KH (K' : Subgroup (GLw s 2)) (f' : GLw s 2 → ℂ) (z e : ℂ) Gs α y₀, SimilitudeGroupFacts d →
  SplitE d.E₀ s → IsOpen (K' : Set (GLw s 2)) → IsCompact (K' : Set (GLw s 2)) → IsComplexHeckeFunction K' f' → e ≠ 0 →
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLw s 2 →* Module.End ℂ V) (x : V),
    (∀ a ∈ K', ρ a x = x) → ρ (scG s (SymplecticTransfer.unif s)) x = z • x → complexHeckeOperator K' ρ f' (complexHeckeOperator K' ρ f' x) = e • complexHeckeOperator K' ρ f' x) →
  IsGoodPlaceSet t KH K' Gs α → EigAt t KH K' Gs α y₀ → rt _ (t.iA' (scG s (SymplecticTransfer.unif s))) y₀ = z • y₀ →
  complexHeckeOperator K' ((rt _).comp t.iA') f' y₀ ≠ 0 → ∃ y lam, IsEigenformNonzeroTrace t KH K' f' z y lam ∧ EigAt t KH K' Gs α y
def NonvanishingSteinberg : Prop := ∀ (d : CMQuaternionData) s (A : InvolutiveAlgebraData d s) (t : A.Tr) KH Gs α y₀ (η : GLw s 2), AdelicUnitaryGroupFacts d → SimilitudeGroupFacts d → SplitE d.E₀ s →
  η.val = !![0, 1; (SymplecticTransfer.unif s : Ew d.K s), 0] → IsGoodPlaceSet t KH (IwahoriGL2 s) Gs α → EigAt t KH (IwahoriGL2 s) Gs α y₀ →
  (∑ᶠ k : KOs s 2 ⧸ (IwahoriGL2 s).subgroupOf (KOs s 2), rt _ (t.iA' k.out.1) y₀ = 0) →
  (∑ᶠ k : KOs s 2 ⧸ (IwahoriGL2 s).subgroupOf (KOs s 2), rt _ (t.iA' (k.out.1 * η)) y₀ = 0) →
  ∃ y lam z, IsEigenformNonzeroTrace t KH (IwahoriGL2 s) (fSt s) z y lam ∧ EigAt t KH (IwahoriGL2 s) Gs α y
def CentralCharacterTwist : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K' : Subgroup (G2 d)) (y : G2 d → ℂ)
  (r₀ : Rep 2 (Ol l)), SimilitudeGroupFacts d → IsOpen (K' : Set (G2 d)) → IsCompact (K' : Set (G2 d)) → y ∈ DoubleCosetFunctions K' (D2 d) → y ≠ 0 →
  (∀ c ∈ Subgroup.center (G2 d), ∃ a : ℂ, rt _ c y = a • y) → IsRep (Gal d.K) r₀ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r₀) →
  ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ ∀ w (v : Over d.K w), SplitE d.E₀ w →
    IsGoodSimilitudeLevel d K' w → ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r₀ → CrisBox 1 d.K v.P r) ∧
    ((l : Zb) ∉ v.P → ∀ i α cw (z : ℂ), I2 d w i → EigV w 2 ((rt _).comp i) y α → IsOppositeCentralElement d w ((qw w : ℚ)⁻¹) cw →
      rt _ cw y = z • y → HasFrobeniusCharpoly ι d.K v.P r₀ (∏ a, (X - Polynomial.C (z * (qw w : ℂ) / α a))) →
      HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α a))))
def G1w : Prop := ∀ (d : CMQuaternionData) s (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (A : InvolutiveAlgebraData d s) (t : A.Tr) KA f U K' f' z KH Gs α
  y lam (w₀ : Pl d.K), SimilitudeGroupFacts d → SplitE d.E₀ s → Pair (v := s) (D := LocalAlgebraAt A.B s) KA f U K' f' z → IsGoodPlaceSet t KH K' Gs α →
  IsEigenformNonzeroTrace t KH K' f' z y lam → EigAt t KH K' Gs α y → w₀ ∈ Gs → Far {s} w₀ →
  ∃ (r : Rep 2 (Ol l)) (R : Finset (Pl d.K)), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ w₀ ∉ R ∧
    ∀ w ∉ R, ∀ v : Over d.K w, SplitE d.E₀ w → ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r) ∧
      ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a))))
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open UnitarySimilitudeShimura (trOn)
open Polynomial Module
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TraceSeparation
section
variable {L M Λ : Type} [Field L] [AddCommGroup M] [Module L M]

theorem ev_exists (T : Λ → End L M) {A : End L M} (hA : A ∈ Algebra.adjoin L (Set.range T)) :
    ∃ μ : List Λ →₀ L, ev T μ = A := by
  have h : A ∈ Subalgebra.toSubmodule (Algebra.adjoin L (Set.range T)) := hA
  rw [Algebra.adjoin_eq_span] at h
  have hle : Submodule.span L (Submonoid.closure (Set.range T) : Set (End L M)) ≤
      LinearMap.range (Finsupp.linearCombination L fun m : List Λ => (m.map T).prod) := by
    refine Submodule.span_le.2 fun B hB => ?_
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hB
    have : ∀ l : List (End L M), (∀ y ∈ l, y ∈ Set.range T) → ∃ m : List Λ, m.map T = l := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons a l ih =>
        intro h
        obtain ⟨x, rfl⟩ := h a (by simp)
        obtain ⟨m, rfl⟩ := ih fun y hy => h y (by simp [hy])
        exact ⟨x :: m, rfl⟩
    obtain ⟨m, rfl⟩ := this l hl
    exact ⟨Finsupp.single m 1, by simp⟩
  obtain ⟨μ, hμ⟩ := hle h
  exact ⟨μ, by rw [← hμ, Finsupp.linearCombination_apply]; rfl⟩

variable [FiniteDimensional L M]

theorem gen_N {f : End L M} {a : L} {y : M} (h : y ∈ f.maxGenEigenspace a) :
    ((f - a • (1 : End L M)) ^ Module.finrank L M) y = 0 := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at h
  exact End.mem_genEigenspace_nat.1 h

theorem pair (f : End L M) {a b : L} (hab : a ≠ b) : ∃ p : L[X],
    (∀ y ∈ f.maxGenEigenspace a, aeval f p y = y) ∧ ∀ y ∈ f.maxGenEigenspace b, aeval f p y = 0 := by
  set N := Module.finrank L M
  have hc : IsCoprime ((X - C a) ^ N) ((X - C b) ^ N) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow
  obtain ⟨u, v, huv⟩ := hc
  have ha : ∀ c : L, aeval f ((X - C c) ^ N : L[X]) = (f - c • (1 : End L M)) ^ N := fun c => by
    simp [map_pow, Algebra.algebraMap_eq_smul_one]
  have h1 := congrArg (aeval f) huv
  simp only [map_add, map_mul, map_one, ha] at h1
  refine ⟨v * (X - C b) ^ N, fun y hy => ?_, fun y hy => ?_⟩
  · have hN : ((f - a • (1 : End L M)) ^ N) y = 0 := gen_N hy
    have h2 := LinearMap.congr_fun h1 y
    simp only [LinearMap.add_apply, Module.End.mul_apply, hN, map_zero, zero_add, Module.End.one_apply] at h2
    simpa [map_mul, ha, Module.End.mul_apply] using h2
  · have hN : ((f - b • (1 : End L M)) ^ N) y = 0 := gen_N hy
    simp [map_mul, ha, Module.End.mul_apply, hN]

theorem sep (T : Λ → End L M) (hT : ∀ x y, Commute (T x) (T y)) (lam : Λ → L) :
    ∃ A ∈ Algebra.adjoin L (Set.range T), (∀ y ∈ gE T lam, A y = y) ∧ ∀ χ, χ ≠ lam → ∀ y ∈ gE T χ, A y = 0 := by
  have hind : iSupIndep fun χ : Λ → L => gE T χ := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (hT j i) φ
  have hS : {χ : Λ → L | gE T χ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hcm := CompatibilityTheory.Algebra.isMulCommutative_adjoin L (s := Set.range T) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact hT x y)
  have key : ∀ F : Finset (Λ → L), lam ∉ F → ∃ A ∈ Algebra.adjoin L (Set.range T), (∀ y ∈ gE T lam, A y = y) ∧
      ∀ χ ∈ F, ∀ y ∈ gE T χ, A y = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨1, Subalgebra.one_mem _, fun _ _ => rfl, by simp⟩
    | insert χ F _ ih =>
      intro hl
      obtain ⟨A, hA, h1, h2⟩ := ih fun h => hl (Finset.mem_insert_of_mem h)
      have hne : χ ≠ lam := fun h => hl (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
      obtain ⟨p, hp1, hp2⟩ := pair (T x) hx.symm
      have hB : aeval (T x) p ∈ Algebra.adjoin L (Set.range T) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_range_self x)) (aeval_mem_adjoin_singleton L (T x))
      have hcomm : A * aeval (T x) p = aeval (T x) p * A :=
        congrArg Subtype.val (hcm.is_comm.comm (⟨A, hA⟩ : Algebra.adjoin L (Set.range T)) ⟨_, hB⟩)
      refine ⟨A * aeval (T x) p, Subalgebra.mul_mem _ hA hB, fun y hy => ?_, fun ψ hψ y hy => ?_⟩
      · rw [Module.End.mul_apply, hp1 y (Submodule.mem_iInf _ |>.1 hy x), h1 y hy]
      · rcases Finset.mem_insert.1 hψ with rfl | hψ
        · rw [Module.End.mul_apply, hp2 y (Submodule.mem_iInf _ |>.1 hy x), map_zero]
        · rw [hcomm, Module.End.mul_apply, h2 ψ hψ y hy, map_zero]
  obtain ⟨A, hA, h1, h2⟩ := key (hS.toFinset.erase lam) (by simp)
  refine ⟨A, hA, h1, fun χ hχ y hy => ?_⟩
  by_cases h0 : gE T χ = ⊥
  · rw [h0, Submodule.mem_bot] at hy; rw [hy, map_zero]
  · exact h2 χ (by simp [hχ, h0]) y hy

theorem tr_proj (W : Submodule L M) (E Y : End L M) (hr : ∀ v, E v ∈ W) (hid : ∀ y ∈ W, E y = y)
    (hY : ∀ y ∈ W, Y y ∈ W) : LinearMap.trace L M (E * Y) = trOn W Y := by
  rw [show trOn W Y = LinearMap.trace L W (Y.restrict hY) from dif_pos hY]
  let g : M →ₗ[L] W := (E * Y).codRestrict W fun v => hr _
  have h1 : E * Y = W.subtype ∘ₗ g := LinearMap.ext fun _ => rfl
  rw [h1, LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun y => Subtype.ext (hid _ (hY y y.2))

theorem side [IsAlgClosed L] (σ : Λ → End L M) (hσ : ∀ x y, Commute (σ x) (σ y)) (lam : Λ → L) (E : End L M)
    (h1 : ∀ y ∈ gE σ lam, E y = y) (h0 : ∀ χ, χ ≠ lam → ∀ y ∈ gE σ χ, E y = 0) (Y : End L M)
    (hY : ∀ x, Commute Y (σ x)) : LinearMap.trace L M (E * Y) = trOn (gE σ lam) Y := by
  have htop : ⨆ χ : Λ → L, gE σ χ = ⊤ := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo σ
    (fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (hσ j i) φ) fun i => End.iSup_maxGenEigenspace_eq_top _
  refine tr_proj _ E Y (fun v => ?_) h1 fun y hy => ?_
  · have hv : v ∈ ⨆ χ : Λ → L, gE σ χ := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v => E v ∈ gE σ lam) hv (fun χ y hy => ?_) (by simp)
      fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    by_cases h : χ = lam
    · subst h; rw [h1 y hy]; exact hy
    · rw [h0 χ h y hy]; exact zero_mem _
  · refine (Submodule.mem_iInf _).2 fun x => ?_
    exact End.mapsTo_maxGenEigenspace_of_comm (hY x).symm _ ((Submodule.mem_iInf _).1 hy x)

end

theorem trace_ev_mul_eq_trOn_generalized_eigenspace {L L' Λ V U : Type} [Field L] [Field L'] [IsAlgClosed L] (ι : L ≃+* L') [AddCommGroup V]
    [Module L V] [FiniteDimensional L V] [AddCommGroup U] [Module L' U] [FiniteDimensional L' U] [Module L U]
    [FiniteDimensional L U] (hι : ∀ (c : L) (u : U), c • u = ι c • u) (τ : Λ → End L V) (τ' : Λ → End L' U)
    (lam : Λ → L) (hτ : ∀ x y, Commute (τ x) (τ y)) (hτ' : ∀ x y, Commute (τ' x) (τ' y)) :
    ∃ μ : List Λ →₀ L,
    (∀ Y : End L V, (∀ x, Commute Y (τ x)) → LinearMap.trace L V (ev τ μ * Y) = trOn (gE τ lam) Y) ∧
    ∀ Y : End L' U, (∀ x, Commute Y (τ' x)) →
      LinearMap.trace L' U (ev τ' (μ.mapRange ι (map_zero ι)) * Y) = trOn (gE τ' fun x => ι (lam x)) Y := by
  have : IsAlgClosed L' := IsAlgClosed.of_ringEquiv L L' ι
  let τ'' : Λ → End L U := fun x =>
    { toFun := τ' x, map_add' := map_add _, map_smul' := fun c u => by simp [hι] }
  let T : Λ → End L (V × U) := fun x => (τ x).prodMap (τ'' x)
  have hTa : ∀ x v u, T x (v, u) = (τ x v, τ' x u) := fun _ _ _ => rfl
  have hT : ∀ x y, Commute (T x) (T y) := fun x y => LinearMap.ext fun ⟨v, u⟩ => by
    simp only [Module.End.mul_apply, hTa]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply,
      (hτ x y).eq, (hτ' x y).eq]
  have hpow : ∀ x (a : L) k v u, ((T x - a • (1 : End L (V × U))) ^ k) (v, u) =
      (((τ x - a • (1 : End L V)) ^ k) v, ((τ' x - ι a • (1 : End L' U)) ^ k) u) := by
    intro x a k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v u
      simp only [pow_succ', Module.End.mul_apply, ih]
      simp [hTa, hι]
  have mV : ∀ χ v, v ∈ gE τ χ → (v, (0 : U)) ∈ gE T χ := fun χ v hv => (Submodule.mem_iInf _).2 fun x => by
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hv x)
    exact (End.mem_maxGenEigenspace _ _ _).2 ⟨k, by rw [hpow, hk, map_zero]; rfl⟩
  have mU : ∀ χ u, u ∈ gE τ' (fun x => ι (χ x)) → ((0 : V), u) ∈ gE T χ := fun χ u hu =>
    (Submodule.mem_iInf _).2 fun x => by
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hu x)
      exact (End.mem_maxGenEigenspace _ _ _).2 ⟨k, by rw [hpow, hk, map_zero]; rfl⟩
  have hl : ∀ (m : List Λ) v u, (m.map T).prod (v, u) = ((m.map τ).prod v, (m.map τ').prod u) := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => intro v u; simp [Module.End.mul_apply, ih, hTa]
  have hev : ∀ (μ : List Λ →₀ L) v u, ev T μ (v, u) = (ev τ μ v, ev τ' (μ.mapRange ι (map_zero ι)) u) := by
    intro μ v u
    rw [ev, ev, ev, Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, hl]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, hι]
  obtain ⟨A, hA, h1, h0⟩ := sep T hT lam
  obtain ⟨μ, rfl⟩ := ev_exists T hA
  refine ⟨μ, fun Y hY => side τ hτ lam _ (fun y hy => ?_) (fun χ hχ y hy => ?_) Y hY,
    fun Y hY => side τ' hτ' _ _ (fun y hy => ?_) (fun χ hχ y hy => ?_) Y hY⟩
  · have := h1 _ (mV _ y hy); rw [hev] at this; exact congrArg Prod.fst this
  · have := h0 χ hχ _ (mV _ y hy); rw [hev] at this; exact congrArg Prod.fst this
  · have := h1 _ (mU _ y hy); rw [hev] at this; exact congrArg Prod.snd this
  · have h2 : (fun x => ι (ι.symm (χ x))) = χ := funext fun x => ι.apply_symm_apply _
    have hne : (fun x => ι.symm (χ x)) ≠ lam := fun h => hχ (by rw [← h, h2])
    have := h0 _ hne _ (mU _ y (h2.symm ▸ hy)); rw [hev] at this; exact congrArg Prod.snd this

theorem fin_along {L L' U : Type} [Field L] [Field L'] (ι : L ≃+* L') [AddCommGroup U] [Module L' U] [Module L U]
    [FiniteDimensional L' U] (hι : ∀ (c : L) (u : U), c • u = ι c • u) : FiniteDimensional L U := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule L' U).FG)
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hu : u ∈ Submodule.span L' (S : Set U) := hS ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul c x _ hx =>
    have := Submodule.smul_mem _ (ι.symm c) (hx trivial)
    rwa [hι, ι.apply_symm_apply] at this
end TraceSeparation

theorem x1 : X1 := by
  intro L L' _ _ _ ι Λ V U _ _ _ _ _ _ τ τ' lam h h'
  let _ : Module L U := Module.compHom U (ι : L →+* L')
  have hι : ∀ (c : L) (u : U), c • u = ι c • u := fun _ _ => rfl
  have : FiniteDimensional L U := TraceSeparation.fin_along ι hι
  exact TraceSeparation.trace_ev_mul_eq_trOn_generalized_eigenspace ι hι τ τ' lam h h'
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Db
variable {Γ : Type} [Group Γ]

theorem finiteIndex_subgroupOf_of_isOpen_of_isCompact [TopologicalSpace Γ] [IsTopologicalGroup Γ] {L M : Subgroup Γ} (hL : IsOpen (L : Set Γ))
    (hM : IsCompact (M : Set Γ)) : (L.subgroupOf M).FiniteIndex := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 hM
  haveI : Finite (M ⧸ L.subgroupOf M) :=
    Subgroup.quotient_finite_of_isOpen _ (hL.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem out_mem (K : Subgroup Γ) (g : Γ) : g⁻¹ * (g : Γ ⧸ K).out ∈ K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm

theorem isComplexHeckeFunction_mono {K J : Subgroup Γ} {φ : Γ → ℂ} (h : IsComplexHeckeFunction K φ) (hJ : J ≤ K)
    (fi : (J.subgroupOf K).FiniteIndex) : IsComplexHeckeFunction J φ := by
  refine ⟨fun a ha g => h.1 a (hJ ha) g, ?_⟩
  haveI : Finite (K ⧸ J.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  have hk : ∀ δ : Γ ⧸ J, ((δ.out : Γ ⧸ K).out)⁻¹ * δ.out ∈ K := fun δ => by
    have := inv_mem (out_mem K δ.out)
    simpa using this
  let q : Γ ⧸ J → (Γ ⧸ K) × (K ⧸ J.subgroupOf K) := fun δ =>
    ((δ.out : Γ ⧸ K), ((⟨_, hk δ⟩ : K) : K ⧸ J.subgroupOf K))
  have inj : Function.Injective q := fun δ δ' e => by
    have e1 : (δ.out : Γ ⧸ K) = δ'.out := congrArg Prod.fst e
    have e2 := QuotientGroup.eq.1 (congrArg Prod.snd e)
    have e3 := Subgroup.mem_subgroupOf.1 e2
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, e1] at e3
    have e4 : δ.out⁻¹ * δ'.out ∈ J := by simpa [mul_assoc] using e3
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ']
    exact QuotientGroup.eq.2 e4
  refine Set.Finite.of_finite_image (f := q) ?_ inj.injOn
  refine (h.2.prod (Set.finite_univ (α := K ⧸ J.subgroupOf K))).subset ?_
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨?_, Set.mem_univ _⟩
  change φ (δ.out : Γ ⧸ K).out ≠ 0
  have := (h.1 _ (out_mem K δ.out) δ.out).2
  rw [mul_inv_cancel_left] at this
  rw [this]; exact hδ

theorem isComplexHeckeFunction_center_mul {K : Subgroup Γ} {φ : Γ → ℂ} (h : IsComplexHeckeFunction K φ) {c : Γ} (hc : c ∈ Subgroup.center Γ) :
    IsComplexHeckeFunction K fun x => φ (c * x) := by
  have cm : ∀ x, c * x = x * c := fun x => (Subgroup.mem_center_iff.1 hc x).symm
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · change φ (c * (a * g)) = φ (c * g)
    rw [← mul_assoc, cm a, mul_assoc]; exact (h.1 a ha _).1 |>.symm ▸ rfl
  · change φ (c * (g * a)) = φ (c * g)
    rw [← mul_assoc]; exact (h.1 a ha _).2
  · let q : Γ ⧸ K → Γ ⧸ K := fun δ => ((c * δ.out : Γ) : Γ ⧸ K)
    have inj : Function.Injective q := fun δ δ' e => by
      have e3 := QuotientGroup.eq.1 e
      have e4 : δ.out⁻¹ * δ'.out ∈ K := by simpa [mul_assoc] using e3
      rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ']
      exact QuotientGroup.eq.2 e4
    refine Set.Finite.of_finite_image (f := q) (h.2.subset ?_) inj.injOn
    rintro _ ⟨δ, hδ, rfl⟩
    change φ ((c * δ.out : Γ) : Γ ⧸ K).out ≠ 0
    have := (h.1 _ (out_mem K (c * δ.out)) (c * δ.out)).2
    rw [mul_inv_cancel_left] at this
    rw [this]; exact hδ

theorem orb_sh (T K : Subgroup Γ) (F : Γ → ℂ) {c : Γ} (hc : c ∈ Subgroup.center Γ) (γ : Γ) :
    orb T K (fun x => F (c * x)) γ = orb T K F (c * γ) := by
  have cm : ∀ x, c * x = x * c := fun x => (Subgroup.mem_center_iff.1 hc x).symm
  have : (fun x : Γ ⧸ K => F (c * (x.out⁻¹ * γ * x.out))) = fun x => F (x.out⁻¹ * (c * γ) * x.out) :=
    funext fun x => by rw [mul_assoc, mul_assoc, ← mul_assoc c, cm, mul_assoc, mul_assoc]
  simp only [orb, this]

theorem sh_conj {c : Γ} (hc : c ∈ Subgroup.center Γ) (x γ : Γ) : c * (x⁻¹ * γ * x) = x⁻¹ * (c * γ) * x := by
  have cm : ∀ x, c * x = x * c := fun x => (Subgroup.mem_center_iff.1 hc x).symm
  rw [mul_assoc, mul_assoc, ← mul_assoc c, cm, mul_assoc, mul_assoc]

section tr
variable {Γ' : Type} [Group Γ'] (e : Γ ≃* Γ') {Δ K : Subgroup Γ} {Δ' K' : Subgroup Γ'}

theorem reps_tr {E U : Set Γ} {E' U' : Set Γ'} {A : Type} {j : A → Γ × Γ} (h : Reps Δ K E U j)
    (hΔ : ∀ x, x ∈ Δ' ↔ e.symm x ∈ Δ) (hK : ∀ x, x ∈ K' ↔ e.symm x ∈ K) (hE : ∀ x, x ∈ E' ↔ e.symm x ∈ E)
    (hU : ∀ x, x ∈ U' ↔ e.symm x ∈ U) : Reps Δ' K' E' U' fun α => (e (j α).1, e (j α).2) where
  mem α := by
    refine ⟨(hE _).2 ?_, (hU _).2 ?_⟩
    · simpa using (h.mem α).1
    · simpa using (h.mem α).2
  surj x g hx hg := by
    obtain ⟨α, γ, hγ, c, hc, e1, e2⟩ := h.surj (e.symm x) (e.symm g) (by simpa using (hE _).1 hx) ((hU _).1 hg)
    refine ⟨α, e γ, (hΔ _).2 (by simpa using hγ), e c, (hK _).2 (by simpa using hc), ?_, ?_⟩
    · simpa using congrArg e e1
    · simpa using congrArg e e2
  uniq α α' γ hγ c hc e1 e2 := by
    refine h.uniq α α' (e.symm γ) ((hΔ _).1 hγ) (e.symm c) ((hK _).1 hc) ?_ ?_
    · simpa using congrArg e.symm e1
    · simpa using congrArg e.symm e2

theorem fin2_tr (h : Fin2 Δ K) (hΔ : ∀ x, x ∈ Δ' ↔ e.symm x ∈ Δ) (hK : ∀ x, x ∈ K' ↔ e.symm x ∈ K) :
    Fin2 Δ' K' where
  f1 := by
    obtain ⟨X, hX⟩ := h.f1
    refine ⟨X.image e, fun x => ?_⟩
    obtain ⟨γ, hγ, a, ha, b, hb, e1⟩ := hX (e.symm x)
    refine ⟨e γ, (hΔ _).2 (by simpa using hγ), e a, Finset.mem_image_of_mem _ ha, e b,
      (hK _).2 (by simpa using hb), ?_⟩
    simpa using congrArg e e1
  f2 x := by
    refine ((h.f2 (e.symm x)).image e).subset ?_
    rintro b ⟨hb, hx⟩
    exact ⟨e.symm b, ⟨(hK _).1 hb, by simpa using (hΔ _).1 hx⟩, by simp⟩
end tr

theorem ex_core [TopologicalSpace Γ] [IsTopologicalGroup Γ] {KA J₀ : Subgroup Γ} {z : Γ}
    (hc : z ∈ Subgroup.center Γ) (hKn : KA.Normal) (hKo : IsOpen (KA : Set Γ)) (hJo : IsOpen (J₀ : Set Γ))
    (hJ : J₀ ≤ KA) (fi : (J₀.subgroupOf KA).FiniteIndex) (hfin : Finite (Γ ⧸ (Subgroup.zpowers z ⊔ KA)))
    (hz : ∀ n : ℤ, z ^ n ∈ KA → n = 0) : ∃ J : Subgroup Γ, J ≤ J₀ ∧ IsOpen (J : Set Γ) ∧ J.Normal := by
  have cz : ∀ (n : ℤ) (x : Γ), z ^ n * x = x * z ^ n := fun n x =>
    ((Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hc n)) x).symm
  haveI : (Subgroup.zpowers z).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [← cz, mul_inv_cancel_right]; exact Subgroup.zpow_mem_zpowers z k⟩
  set J₁ := Subgroup.zpowers z ⊔ J₀ with hJ₁
  haveI : Finite (KA ⧸ J₀.subgroupOf KA) := Subgroup.finite_quotient_of_finiteIndex
  have mem1 : ∀ x, x ∈ J₁ ↔ ∃ n : ℤ, ∃ b ∈ J₀, x = z ^ n * b := fun x => by
    rw [← SetLike.mem_coe, hJ₁, Subgroup.normal_mul, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
      exact ⟨n, b, hb, rfl⟩
    · rintro ⟨n, b, hb, rfl⟩
      exact ⟨_, Subgroup.zpow_mem_zpowers z n, b, hb, rfl⟩
  have mem2 : ∀ x, x ∈ Subgroup.zpowers z ⊔ KA → ∃ n : ℤ, ∃ b ∈ KA, x = z ^ n * b := fun x hx => by
    rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    exact ⟨n, b, hb, rfl⟩
  haveI : Finite (Γ ⧸ J₁) := by
    refine Finite.of_surjective (α := (Γ ⧸ (Subgroup.zpowers z ⊔ KA)) × (KA ⧸ J₀.subgroupOf KA))
      (fun p => ((p.1.out * (p.2.out : Γ) : Γ) : Γ ⧸ J₁)) fun y => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, b, hb, e⟩ := mem2 _ (inv_mem (out_mem (Subgroup.zpowers z ⊔ KA) x))
    set δ : Γ ⧸ (Subgroup.zpowers z ⊔ KA) := (x : Γ ⧸ (Subgroup.zpowers z ⊔ KA)) with hδ
    have hj := out_mem (J₀.subgroupOf KA) (⟨b, hb⟩ : KA)
    set κ : KA ⧸ J₀.subgroupOf KA := ((⟨b, hb⟩ : KA) : KA ⧸ J₀.subgroupOf KA) with hκ
    refine ⟨(δ, κ), QuotientGroup.eq.2 ?_⟩
    have hj' : ((κ.out : KA) : Γ)⁻¹ * b ∈ J₀ := by
      have := Subgroup.mem_subgroupOf.1 (inv_mem hj)
      simpa using this
    have e' : δ.out⁻¹ * x = z ^ n * b := by simpa using e
    refine (mem1 _).2 ⟨n, _, hj', ?_⟩
    rw [mul_inv_rev, mul_assoc, e', ← mul_assoc, ← cz, mul_assoc]
  let ρ := MulAction.toPermHom Γ (Γ ⧸ J₁)
  have memk : ∀ x, x ∈ ρ.ker ↔ ∀ q : Γ ⧸ J₁, q.out⁻¹ * x * q.out ∈ J₁ := fun x => by
    rw [MonoidHom.mem_ker]
    refine ⟨fun h q => ?_, fun h => Equiv.ext fun q => ?_⟩
    · have e1 : x • q = q := Equiv.congr_fun h q
      have e0 : ((q.out : Γ) : Γ ⧸ J₁) = q := QuotientGroup.out_eq' q
      have e2 : ((x * q.out : Γ) : Γ ⧸ J₁) = (q.out : Γ ⧸ J₁) :=
        calc ((x * q.out : Γ) : Γ ⧸ J₁) = x • ((q.out : Γ) : Γ ⧸ J₁) := rfl
          _ = x • q := by rw [e0]
          _ = q := e1
          _ = _ := e0.symm
      have := QuotientGroup.eq.1 e2.symm
      rwa [← mul_assoc] at this
    · change x • q = q
      have e0 : ((q.out : Γ) : Γ ⧸ J₁) = q := QuotientGroup.out_eq' q
      have e2 : ((x * q.out : Γ) : Γ ⧸ J₁) = (q.out : Γ ⧸ J₁) :=
        (QuotientGroup.eq.2 (by rw [← mul_assoc]; exact h q)).symm
      calc x • q = x • ((q.out : Γ) : Γ ⧸ J₁) := by rw [e0]
        _ = ((x * q.out : Γ) : Γ ⧸ J₁) := rfl
        _ = _ := e2
        _ = q := e0
  have ho1 : IsOpen (J₁ : Set Γ) := Subgroup.isOpen_mono le_sup_right hJo
  refine ⟨ρ.ker ⊓ KA, ?_, ?_, inferInstance⟩
  · rintro x ⟨hk, hka⟩
    have e1 : ((x : Γ) : Γ ⧸ J₁) = ((1 : Γ) : Γ ⧸ J₁) := by
      have := Equiv.congr_fun (MonoidHom.mem_ker.1 hk) ((1 : Γ) : Γ ⧸ J₁)
      change ((x * 1 : Γ) : Γ ⧸ J₁) = _ at this
      simpa using this
    have e2 : x ∈ J₁ := by simpa using inv_mem (QuotientGroup.eq.1 e1)
    obtain ⟨n, b, hb, rfl⟩ := (mem1 _).1 e2
    have : z ^ n ∈ KA := by
      have h1 : z ^ n * b ∈ KA := hka
      have h2 : b ∈ KA := hJ hb
      have := mul_mem h1 (inv_mem h2)
      simpa using this
    rw [hz n this, zpow_zero, one_mul]; exact hb
  · have : ((ρ.ker ⊓ KA : Subgroup Γ) : Set Γ) = (⋂ q : Γ ⧸ J₁, (fun x => q.out⁻¹ * x * q.out) ⁻¹' (J₁ : Set Γ)) ∩ KA := by
      ext x
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, memk, Set.mem_iInter, Set.mem_preimage]
    rw [this]
    exact (isOpen_iInter_of_finite fun q => ho1.preimage (by fun_prop)).inter hKo
end Db
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Db
section pol
variable {R : Type} [Field R]

theorem matrix_charpoly_smul_eq_comp {n : Type} [Fintype n] [DecidableEq n] {c : R} (hc : c ≠ 0) (M : Matrix n n R) :
    (c • M).charpoly = C (c ^ Fintype.card n) * M.charpoly.comp (C c⁻¹ * X) := by
  have e1 : M.charpoly.comp (C c⁻¹ * X) =
      ((compRingHom (C c⁻¹ * X : R[X])).mapMatrix (charmatrix M)).det := by
    rw [← RingHom.map_det]; rfl
  have hcc : (C c : R[X]) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  have e2 : charmatrix (c • M) = (C c : R[X]) • (compRingHom (C c⁻¹ * X : R[X])).mapMatrix (charmatrix M) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_sub, ← mul_assoc, hcc]
    · simp [charmatrix_apply, Matrix.diagonal_apply_ne _ hij]
  rw [Matrix.charpoly, e2, Matrix.det_smul, e1, C_pow]

theorem linearMap_charpoly_smul_eq_comp {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V] {c : R} (hc : c ≠ 0)
    (f : V →ₗ[R] V) :
    (c • f).charpoly = C (c ^ Module.finrank R V) * f.charpoly.comp (C c⁻¹ * X) := by
  rw [LinearMap.charpoly_def, LinearMap.charpoly_def, map_smul, matrix_charpoly_smul_eq_comp hc,
    Module.finrank_eq_card_chooseBasisIndex]

theorem sep_comp {p : R[X]} {a : R} (ha : a ≠ 0) (h : p.Separable) : (p.comp (C a * X)).Separable := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨u.comp (C a * X), v.comp (C a * X) * C a⁻¹, ?_⟩
  have e' := congrArg (fun q => q.comp (C a * X)) e
  simp only [add_comp, mul_comp, one_comp] at e'
  rw [derivative_comp]
  simp only [derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add]
  rw [← e']
  congr 1
  rw [mul_assoc, ← mul_assoc (C a⁻¹), ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]

theorem irr_comp {p : R[X]} {a : R} (ha : a ≠ 0) (h : Irreducible p) : Irreducible (p.comp (C a * X)) := by
  let _ : Invertible a := invertibleOfNonzero ha
  have e : (algEquivCMulXAddC a (0 : R)) p = p.comp (C a * X) := by
    simp [algEquivCMulXAddC, Polynomial.comp, aeval_def, eval₂_eq_sum_range]
  rw [← e]
  exact (MulEquiv.irreducible_iff (algEquivCMulXAddC a (0 : R))).2 h

theorem isU {c : R} (hc : c ≠ 0) (n : ℕ) : IsUnit (C (c ^ n) : R[X]) :=
  isUnit_C.2 (IsUnit.pow _ (isUnit_iff_ne_zero.2 hc))
end pol
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem val_scG_mul (u : (Fv F v)ˣ) (g : GLv (Fin 2) v) : (scG v u * g).val = (u : Fv F v) • g.val := by
  ext i j
  simp [scG, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_mul]

theorem scG_mem_center (u : (Fv F v)ˣ) : scG v u ∈ Subgroup.center (GLv (Fin 2) v) :=
  Subgroup.mem_center_iff.2 fun g => Units.ext (by
    rw [val_scG_mul]
    ext i j
    simp [scG, Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm])

theorem sep_sc (u : (Fv F v)ˣ) {g : GLv (Fin 2) v} (h : g.val.charpoly.Separable) :
    (scG v u * g).val.charpoly.Separable := by
  rw [val_scG_mul, matrix_charpoly_smul_eq_comp u.ne_zero]
  exact (sep_comp (inv_ne_zero u.ne_zero) h).unit_mul (isU u.ne_zero _)

theorem ell_sc (u : (Fv F v)ˣ) {g : GLv (Fin 2) v} (h : SimpleTraceFormula.Ell g) : SimpleTraceFormula.Ell (scG v u * g) := by
  change Irreducible _
  rw [val_scG_mul, matrix_charpoly_smul_eq_comp u.ne_zero]
  exact (irreducible_isUnit_mul (isU u.ne_zero _)).2 (irr_comp (inv_ne_zero u.ne_zero) h)

variable {D : Type} [Ring D] [Algebra (Fv F v) D] [Module.Free (Fv F v) D] [Module.Finite (Fv F v) D]

theorem scD_mem_center (u : (Fv F v)ˣ) : scD v D u ∈ Subgroup.center Dˣ :=
  Subgroup.mem_center_iff.2 fun g => Units.ext (by simp [scD, Algebra.commutes])

theorem match_sc (u : (Fv F v)ˣ) {g : GLv (Fin 2) v} {g' : Dˣ} (h : Match g g') :
    Match (scG v u * g) (scD v D u * g') := by
  refine ⟨sep_sc u h.1, charpoly_monic _, ?_⟩
  obtain ⟨hs, hm, e⟩ := h
  have e1 : LinearMap.mulLeft (Fv F v) ((scD v D u * g' : Dˣ) : D) =
      (u : Fv F v) • LinearMap.mulLeft (Fv F v) (g' : D) := by
    ext x
    simp [scD, Algebra.smul_def]
  have hd : Module.finrank (Fv F v) D = 4 := by
    have := congrArg natDegree e
    rw [LinearMap.charpoly_natDegree, hm.natDegree_pow, Matrix.charpoly_natDegree_eq_dim] at this
    simpa using this.symm
  rw [e1, linearMap_charpoly_smul_eq_comp u.ne_zero, ← e, val_scG_mul, matrix_charpoly_smul_eq_comp u.ne_zero, hd, pow_comp, mul_pow, ← C_pow]
  simp [← pow_mul]
end loc
end Db
end HilbertGaloisRepresentation
end
end
section
open scoped Classical Matrix
open UnitarySimilitudeShimura (trOn)
open Polynomial Module Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TraceSeparation
section
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]

theorem tr_nil {A : End L V} (h : IsNilpotent A) : LinearMap.trace L V A = 0 :=
  (LinearMap.isNilpotent_trace_of_isNilpotent h).eq_zero

theorem x2a (T Y : End L V) (a : L) (hT : T.maxGenEigenspace a = ⊤) (hc : Commute T Y) :
    LinearMap.trace L V (T * Y) = a * LinearMap.trace L V Y := by
  have h0 : (T - a • (1 : End L V)) ^ Module.finrank L V = 0 :=
    LinearMap.ext fun y => gen_N (hT ▸ Submodule.mem_top)
  have hc' : Commute (T - a • (1 : End L V)) Y := hc.sub_left ((Commute.one_left Y).smul_left a)
  have hn : IsNilpotent ((T - a • (1 : End L V)) * Y) := ⟨_, by rw [hc'.mul_pow, h0, zero_mul]⟩
  have h1 := tr_nil hn
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  exact h1

theorem commute_nw {X S N : End L V} (hS : Commute X S) (hN : Commute X N) (r : ℕ) : Commute X (nw S N r) := by
  induction r using Nat.twoStepInduction with
  | zero => exact Commute.ofNat_right X 2
  | one => exact hS
  | more r h0 h1 => exact (hS.mul_right h1).sub_right (hN.mul_right h0)

theorem x2b (S N Y : End L V) (β₁ β₂ : L) (r : ℕ) (hS : S.maxGenEigenspace (β₁ + β₂) = ⊤)
    (hN : N.maxGenEigenspace (β₁ * β₂) = ⊤) (hSN : Commute S N) (hSY : Commute S Y) (hNY : Commute N Y) :
    LinearMap.trace L V (Y * nw S N r) = (β₁ ^ r + β₂ ^ r) * LinearMap.trace L V Y := by
  induction r using Nat.twoStepInduction with
  | zero =>
    change LinearMap.trace L V (Y * 2) = _
    rw [mul_two, map_add]; ring
  | one =>
    change LinearMap.trace L V (Y * S) = _
    rw [← hSY.eq, x2a S Y _ hS hSY]; ring
  | more r h0 h1 =>
    have e : Y * nw S N (r + 2) = S * (Y * nw S N (r + 1)) - N * (Y * nw S N r) := by
      change Y * (S * nw S N (r + 1) - N * nw S N r) = _
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hSY.eq, hNY.eq]
    rw [e, map_sub, x2a S _ _ hS (hSY.mul_right (commute_nw (Commute.refl S) hSN _)),
      x2a N _ _ hN (hNY.mul_right (commute_nw hSN.symm (Commute.refl N) _)), h0, h1]
    ring

theorem aeval_comm {A Y : End L V} (h : Commute Y A) (p : L[X]) : Commute Y (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]
    exact Commute.mul_right (Algebra.commutes a Y).symm (h.pow_right n)

theorem x2c [CharZero L] (Θ Z : End L V) (c z : L) (hc : c ≠ 0) (hZ : Z.maxGenEigenspace z = ⊤)
    (hΘ : Commute Θ Z) (h : ∀ x, Z x = z • x → Θ (Θ x) = c • Θ x) :
    (∀ Y, Commute Y Θ → LinearMap.trace L V (Θ * Y) = c * trOn (Θ.maxGenEigenspace c) Y) ∧
    ((∃ x, Z x = z • x ∧ Θ x ≠ 0) → LinearMap.trace L V Θ ≠ 0) := by
  set Q : End L V := Θ * Θ - c • Θ with hQdef
  set D : End L V := Z - z • (1 : End L V) with hDdef
  have hQD : Commute Q D := by
    have h1 : Commute Θ D := hΘ.sub_right ((Commute.one_right Θ).smul_right z)
    exact (h1.mul_left h1).sub_left (h1.smul_left c)
  have hD : ∀ j x, (D ^ j) x = 0 → (Q ^ j) x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      have h1 := ih _ hx
      rw [← Module.End.mul_apply, (hQD.pow_left j).eq, Module.End.mul_apply] at h1
      have h2 : Z ((Q ^ j) x) = z • (Q ^ j) x := by
        simpa [hDdef, sub_eq_zero] using h1
      rw [pow_succ', Module.End.mul_apply]
      change Θ (Θ ((Q ^ j) x)) - c • Θ ((Q ^ j) x) = 0
      rw [h _ h2, sub_self]
  set N := Module.finrank L V + 1 with hNdef
  have hQ : Q ^ N = 0 := LinearMap.ext fun x => by
    rw [hNdef, pow_succ', Module.End.mul_apply, hD _ x (gen_N (hZ ▸ Submodule.mem_top))]
    simp
  have hco : IsCoprime (X : L[X]) (X - C c) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a := (0 : L)) (b := c) (by simpa using hc.isUnit)
  obtain ⟨u, w, huv⟩ := (hco.pow (m := N) (n := N))
  set p : L[X] := u * X ^ N with hp
  set f : L[X] := X - C c * p with hf
  set E : End L V := aeval Θ p with hE
  have hXc : aeval Θ (X - C c : L[X]) = Θ - c • (1 : End L V) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hQe : aeval Θ ((X * (X - C c)) ^ N : L[X]) = 0 := by
    rw [map_pow, map_mul, hXc, aeval_X, ← hQ, hQdef, mul_sub]
    simp
  have hr : ∀ v, E v ∈ Θ.maxGenEigenspace c := fun v => by
    refine (End.mem_maxGenEigenspace _ _ _).2 ⟨N, ?_⟩
    have e : ((X - C c) ^ N * p : L[X]) = u * (X * (X - C c)) ^ N := by
      simp only [hp, mul_pow]; ring
    have h1 : (Θ - c • (1 : End L V)) ^ N * E = 0 := by
      rw [hE, ← hXc, ← map_pow, ← map_mul, e, map_mul, hQe, mul_zero]
    exact LinearMap.congr_fun h1 v
  have hid : ∀ y ∈ Θ.maxGenEigenspace c, E y = y := fun y hy => by
    have h1 : ((Θ - c • (1 : End L V)) ^ N) y = 0 := by
      rw [hNdef, pow_succ', Module.End.mul_apply, gen_N hy, map_zero]
    have h2 := LinearMap.congr_fun (congrArg (aeval Θ) huv) y
    rw [map_add, map_mul (aeval Θ) w, map_pow, hXc, LinearMap.add_apply, Module.End.mul_apply, h1, map_zero,
      add_zero, map_one] at h2
    exact h2
  have hdv : X * (X - C c) ∣ f := by
    refine hco.mul_dvd ?_ ?_
    · exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _)
    · have e : f = (X - C c) + C c * (w * (X - C c) ^ N) := by
        have : p = 1 - w * (X - C c) ^ N := by rw [← huv, hp]; ring
        rw [hf, this]; ring
      rw [e]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _)
  obtain ⟨g, hg⟩ := hdv
  have hfN : aeval Θ f ^ N = 0 := by
    rw [← map_pow, hg, mul_pow, map_mul, hQe, zero_mul]
  have hfE : aeval Θ f = Θ - c • E := by
    rw [hf, map_sub, aeval_X, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have key : ∀ Y, Commute Y Θ → LinearMap.trace L V (Θ * Y) = c * trOn (Θ.maxGenEigenspace c) Y := by
    intro Y hY
    have hcm : Commute (aeval Θ f) Y := (aeval_comm hY f).symm
    have h1 : LinearMap.trace L V (aeval Θ f * Y) = 0 := tr_nil ⟨N, by rw [hcm.mul_pow, hfN, zero_mul]⟩
    have h2 : Θ * Y = aeval Θ f * Y + c • (E * Y) := by
      rw [hfE, sub_mul, smul_mul_assoc]; abel
    rw [h2, map_add, h1, zero_add, map_smul, smul_eq_mul,
      tr_proj _ E Y hr hid fun y hy => End.mapsTo_maxGenEigenspace_of_comm hY.symm c hy]
  refine ⟨key, fun ⟨x, hx, hx0⟩ h0 => ?_⟩
  have h1 := key 1 (Commute.one_left Θ)
  rw [mul_one, h0] at h1
  have hs : ∀ y ∈ Θ.maxGenEigenspace c, (1 : End L V) y ∈ Θ.maxGenEigenspace c := fun y hy => hy
  have h3 : trOn (Θ.maxGenEigenspace c) (1 : End L V) = (Module.finrank L (Θ.maxGenEigenspace c) : L) := by
    rw [show trOn (Θ.maxGenEigenspace c) (1 : End L V) = LinearMap.trace L _ (LinearMap.restrict _ hs) from dif_pos hs]
    have : LinearMap.restrict (1 : End L V) hs = LinearMap.id := LinearMap.ext fun _ => rfl
    rw [this, LinearMap.trace_id]
  have hmem : Θ x ∈ Θ.maxGenEigenspace c := (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by
    simp [h x hx]⟩
  have hpos : 0 < Module.finrank L (Θ.maxGenEigenspace c) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hmem⟩, fun e => hx0 (congrArg Subtype.val e)⟩
  rw [h3] at h1
  exact (mul_ne_zero hc (Nat.cast_ne_zero.2 hpos.ne')) h1.symm

end

theorem geo_ind {K : Type} [Field K] (T : Finset K) (h0 : (0 : K) ∉ T) (c : K → K) (r₀ : ℕ)
    (h : ∀ r, r₀ ≤ r → ∑ a ∈ T, c a * a ^ r = 0) : ∀ a ∈ T, c a = 0 := by
  induction T using Finset.induction_on generalizing c with
  | empty => simp
  | insert b T hb ih =>
    have hb0 : b ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self _ _)
    have h0' : (0 : K) ∉ T := fun e => h0 (Finset.mem_insert_of_mem e)
    have h' : ∀ r, r₀ ≤ r → ∑ a ∈ T, (c a * (a - b)) * a ^ r = 0 := fun r hr => by
      have e1 := h (r + 1) (by omega)
      have e2 := h r hr
      rw [Finset.sum_insert hb] at e1 e2
      have : ∑ a ∈ T, (c a * (a - b)) * a ^ r = ∑ a ∈ T, c a * a ^ (r + 1) - b * ∑ a ∈ T, c a * a ^ r := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]
      linear_combination e1 - b * e2
    have hT := ih h0' _ h'
    have hcT : ∀ a ∈ T, c a = 0 := fun a ha => by
      have hab : a - b ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ ha)
      exact (mul_eq_zero.1 (hT a ha)).resolve_right hab
    have e := h r₀ le_rfl
    rw [Finset.sum_insert hb, Finset.sum_eq_zero fun a ha => by rw [hcT a ha, zero_mul], add_zero] at e
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ hb0)
    · exact hcT a ha

theorem sum_cnt {K : Type} [Field K] (u : Multiset K) (T : Finset K) (hu : u.toFinset ⊆ T) (r : ℕ) :
    (u.map (· ^ r)).sum = ∑ a ∈ T, (u.count a : K) * a ^ r := by
  rw [Finset.sum_multiset_map_count, Finset.sum_subset hu fun y _ hy => by
    rw [Multiset.count_eq_zero.2 (fun h => hy (Multiset.mem_toFinset.2 h)), zero_smul]]
  simp [nsmul_eq_mul]

theorem x2d {L : Type} [Field L] [IsAlgClosed L] [CharZero L] (n : ℕ) (M : GL (Fin n) L) (m β₁ β₂ : L)
    (h₁ : β₁ ≠ 0) (h₂ : β₂ ≠ 0) (hr : ∀ᶠ r in atTop, (M.val ^ r).trace = m * (β₁ ^ r + β₂ ^ r)) :
    (n : L) = 2 * m ∧ M.val.charpoly ^ 2 = ((X - C β₁) * (X - C β₂)) ^ n := by
  set A := M.val
  have hA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero
  have hM : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have htr : ∀ r, (A ^ r).trace = (A.charpoly.roots.map (· ^ r)).sum := fun r => by
    rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hs0 : (0 : L) ∉ A.charpoly.roots := fun h0 => by
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.det_aeval hM X
    rw [aeval_X] at this
    rw [this] at hA
    exact hA (Multiset.prod_eq_zero (by simpa using h0))
  have hcard := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hM
  set s := A.charpoly.roots
  let t : Multiset L := {β₁, β₂}
  let T := (s + t).toFinset
  have hsT : s.toFinset ⊆ T := Multiset.toFinset_subset.2 (Multiset.subset_of_le le_self_add)
  have htT : t.toFinset ⊆ T := Multiset.toFinset_subset.2 (Multiset.subset_of_le le_add_self)
  have hT0 : (0 : L) ∉ T := fun h => by
    rcases Multiset.mem_add.1 (Multiset.mem_toFinset.1 h) with h | h
    · exact hs0 h
    · simp only [t, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with h | h
      · exact h₁ h.symm
      · exact h₂ h.symm
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hr
  have hc := geo_ind T hT0 (fun a => (s.count a : L) - m * t.count a) r₀ fun r hr => by
    have e1 := sum_cnt s T hsT r
    have e2 := sum_cnt t T htT r
    have e3 : (t.map (· ^ r)).sum = β₁ ^ r + β₂ ^ r := by simp [t]
    have e4 := hr₀ r hr
    rw [htr, e1] at e4
    rw [e3] at e2
    rw [e2] at e4
    simp only [sub_mul, Finset.sum_sub_distrib, e4, mul_assoc, Finset.mul_sum, sub_self]
  have hc' : ∀ a ∈ T, (s.count a : L) = m * t.count a := fun a ha => sub_eq_zero.1 (hc a ha)
  have hn : (n : L) = 2 * m := by
    have e1 := sum_cnt s T hsT 0
    have e2 := sum_cnt t T htT 0
    have e3 : (t.map (· ^ 0)).sum = 2 := by simp [t]; norm_num
    have e4 : (s.map (· ^ 0)).sum = (n : L) := by simp [hcard]
    rw [e4, Finset.sum_congr rfl fun a ha => by rw [hc' a ha]] at e1
    rw [e3] at e2
    rw [e1, mul_comm 2 m, e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨hn, ?_⟩
  have key : 2 • s = n • t := by
    ext a
    by_cases ha : a ∈ T
    · have := hc' a ha
      rw [Multiset.count_nsmul, Multiset.count_nsmul]
      have : ((2 * s.count a : ℕ) : L) = ((n * t.count a : ℕ) : L) := by
        push_cast; rw [this, hn]; ring
      exact_mod_cast this
    · have h1 : a ∉ s := fun h => ha (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl h)))
      have h2 : a ∉ t := fun h => ha (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr h)))
      simp [Multiset.count_nsmul, Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]
  have h2 : (s.map fun α => (X : L[X]) - C α).prod ^ 2 = ((2 • s).map fun α => (X : L[X]) - C α).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
  rw [hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, h2, key, Multiset.map_nsmul, Multiset.prod_nsmul]
  simp [t]
end TraceSeparation

theorem x2 : X2 := by
  intro L V _ _ _ _ _ _
  exact ⟨fun T Y a hT hc => TraceSeparation.x2a T Y a hT hc,
    fun S N Y β₁ β₂ r hS hN h1 h2 h3 => TraceSeparation.x2b S N Y β₁ β₂ r hS hN h1 h2 h3,
    fun Θ Z c z hc hZ hΘ h => TraceSeparation.x2c Θ Z c z hc hZ hΘ h,
    fun n M m β₁ β₂ h₁ h₂ hr => TraceSeparation.x2d n M m β₁ β₂ h₁ h₂ hr⟩
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open UnitarySimilitudeShimura (HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions GLw KOs)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw IsParahoricExtensionOfLeviFunction ctW)
open UnitarySimilitudeShimura.LocalHeckeLift (Sp up out_r)
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TraceIdentityLemmas
theorem fs_mul {α R : Type} [Ring R] [IsDomain R] (t : R) (f : α → R) : ∑ᶠ a, t * f a = t * ∑ᶠ a, f a :=
  (mul_finsum f t).symm
section loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
theorem ctW_mul_const (t : ℤ) (S : GLw w N → ℤ) (m : GLw w N) : ctW w N (fun g => S g * t) m = ctW w N S m * t := by
  unfold ctW
  rw [mul_comm _ t, ← fs_mul]
  refine finsum_congr fun δ => ?_
  split_ifs <;> simp [mul_comm]
theorem extW_eq_mul_of_eq_mul {f f' : UnitarySimilitudeShimura.ParahoricTrace₂.Mw w N → ℤ} {F F' : GLw w N → ℤ} (h : IsParahoricExtensionOfLeviFunction w N f F) (h' : IsParahoricExtensionOfLeviFunction w N f' F') {t : ℤ}
    (e : ∀ m, f' m = f m * t) (g : GLw w N) : F' g = F g * t := by
  by_cases hg : ∃ a ∈ KPw w N, ∃ b ∈ KPw w N, ∃ m : UnitarySimilitudeShimura.ParahoricTrace₂.Mw w N, UnitarySimilitudeShimura.ParahoricTrace₂.SlopeW w N m.1 ∧ g = a * m.1 * b
  · obtain ⟨a, ha, b, hb, m, hm, rfl⟩ := hg
    rw [(h.hF.1 b hb _).2, (h.hF.1 a ha _).1, (h'.hF.1 b hb _).2, (h'.hF.1 a ha _).1, h.res m hm, h'.res m hm, e]
  · have h1 : F g = 0 := by by_contra x; exact hg (h.supp g x)
    have h2 : F' g = 0 := by by_contra x; exact hg (h'.supp g x)
    rw [h1, h2, zero_mul]
end loc
section tn
variable {Γ H A : Type} [Group Γ] [Group H] [Group A] (e : Γ ≃* H × A) (KH : Subgroup H) (KA : Subgroup A)
def chi (z : A) (g : A ⧸ KA) (y : A) : ℤ := if ((z⁻¹ * y : A) : A ⧸ KA) = g then 1 else 0
def tn (Φ : H → ℤ) (z : A) (g : A ⧸ KA) (δ : Γ) : ℤ := Φ (e δ).1 * chi KA z g (e δ).2
abbrev K1 : Subgroup Γ := (KH.prod KA).comap e.toMonoidHom
abbrev jH : H →* Γ := e.symm.toMonoidHom.comp (MonoidHom.inl _ _)
abbrev jA : A →* Γ := e.symm.toMonoidHom.comp (MonoidHom.inr _ _)
theorem map_jH_eq_pair_one (x : H) : e (jH e x) = (x, 1) := e.apply_symm_apply _
theorem map_jA_eq_one_pair (x : A) : e (jA e x) = (1, x) := e.apply_symm_apply _
variable {e KH KA}
theorem mem_K1 {δ : Γ} : δ ∈ K1 e KH KA ↔ (e δ).1 ∈ KH ∧ (e δ).2 ∈ KA := Iff.rfl
theorem chi_r (z : A) (g : A ⧸ KA) (y : A) {k : A} (hk : k ∈ KA) : chi KA z g (y * k) = chi KA z g y := by
  unfold chi; rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ hk]
theorem chi_l (hn : KA.Normal) (z : A) (g : A ⧸ KA) (y : A) {k : A} (hk : k ∈ KA) :
    chi KA z g (k * y) = chi KA z g y := by
  rw [show k * y = y * (y⁻¹ * k * y⁻¹⁻¹) by group, chi_r z g y (hn.conj_mem _ hk _)]
theorem chi_one : chi KA 1 ((1 : A) : A ⧸ KA) 1 = 1 := by simp [chi]
theorem chi_out (z : A) (g : A ⧸ KA) : chi KA z g (z * g.out) = 1 := by simp [chi]
theorem chi_ne {z : A} {g : A ⧸ KA} {y : A} (h : chi KA z g y ≠ 0) : (z * g.out)⁻¹ * y ∈ KA := by
  have h1 : ((z⁻¹ * y : A) : A ⧸ KA) = g := by by_contra x; exact h (if_neg x)
  rw [← QuotientGroup.out_eq' g, eq_comm, QuotientGroup.eq] at h1
  simpa [mul_assoc] using h1
theorem sp1 : Sp ((MonoidHom.fst H A).comp e.toMonoidHom) (jH e) (K1 e KH KA) KH where
  pa g := by simp
  comm g δ h := e.injective (by
    have h' : (e δ).1 = 1 := h
    rw [map_mul, map_mul, map_jH_eq_pair_one]; ext <;> simp [h'])
  aK g hg := by rw [mem_K1, map_jH_eq_pair_one]; exact ⟨hg, one_mem _⟩
  pK δ h := h.1
theorem exists_decomposition_of_tn_ne_zero {Φ : H → ℤ} {z : A} {g : A ⧸ KA} {δ : Γ} (h : tn e KA Φ z g δ ≠ 0) :
    ∃ k ∈ K1 e KH KA, δ = jH e (e δ).1 * jA e (z * g.out) * k :=
  ⟨jA e ((z * g.out)⁻¹ * (e δ).2), by rw [mem_K1, map_jA_eq_one_pair]; exact ⟨one_mem _, chi_ne (right_ne_zero_of_mul h)⟩,
    e.injective (by rw [map_mul, map_mul, map_jH_eq_pair_one, map_jA_eq_one_pair, map_jA_eq_one_pair]; ext <;> simp [mul_assoc])⟩
theorem hfn_K1_tn (hn : KA.Normal) {Φ : H → ℤ} (hΦ : HFn KH Φ) (z : A) (g : A ⧸ KA) :
    HFn (K1 e KH KA) (tn e KA Φ z g) := by
  have hr : ∀ δ, ∀ k ∈ K1 e KH KA, tn e KA Φ z g (δ * k) = tn e KA Φ z g δ := fun δ k hk => by
    simp only [tn, map_mul, Prod.fst_mul, Prod.snd_mul, (hΦ.1 _ (mem_K1.1 hk).1 _).2, chi_r z g _ (mem_K1.1 hk).2]
  refine ⟨fun k hk δ => ⟨?_, hr δ k hk⟩, ?_⟩
  · simp only [tn, map_mul, Prod.fst_mul, Prod.snd_mul, (hΦ.1 _ (mem_K1.1 hk).1 _).1, chi_l hn z g _ (mem_K1.1 hk).2]
  · refine (hΦ.2.image (UnitarySimilitudeShimura.LocalHeckeLift.sl (jH e) (K1 e KH KA) KH (jA e (z * g.out)))).subset fun δ hδ => ?_
    obtain ⟨k, hk, h⟩ := exists_decomposition_of_tn_ne_zero (KH := KH) hδ
    refine ⟨((e δ.out).1 : H ⧸ KH), ?_, ?_⟩
    · show Φ _ ≠ 0
      rw [out_r fun g k hk => (hΦ.1 k hk g).2]; exact left_ne_zero_of_mul hδ
    · rw [sp1.sl_mk (by simp), ← QuotientGroup.mk_mul_of_mem _ hk, ← h, QuotientGroup.out_eq']
theorem hk_K1_tn_apply {R V : Type} [Field R] [AddCommGroup V] [Module R V] (ρ : Γ →* Module.End R V) (hn : KA.Normal)
    {Φ : H → ℤ} (hΦ : HFn KH Φ) (z : A) (g : A ⧸ KA) {x : V} (hx : x ∈ subgroupFixedVectors (K1 e KH KA) ρ) :
    hk (K1 e KH KA) ρ (tn e KA Φ z g) x = hk KH (ρ.comp (jH e)) Φ (ρ (jA e (z * g.out)) x) := by
  have hT := hfn_K1_tn (e := e) hn hΦ z g
  rw [UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum hT, UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum hΦ, sp1.sum_sl (l := jA e (z * g.out)) (by simp)
    (fun δ => tn e KA Φ z g δ • ρ δ x) (fun δ k hk => by simp only [(hT.1 k hk δ).2, UnitarySimilitudeShimura.Hk.fix_mul hx _ hk])
    (fun δ h => ⟨_, exists_decomposition_of_tn_ne_zero (Φ := Φ) fun h0 => h (by simp only [h0, zero_smul])⟩)]
  refine finsum_congr fun η => ?_
  rw [tn, map_mul e, map_jH_eq_pair_one, map_jA_eq_one_pair, map_mul ρ]
  simp [chi_out]
theorem conv_tn_up {L : Type} [Group L] {K₀ : Subgroup L} {K : Subgroup Γ} {p : Γ →* L} {ι : L →* Γ} {pH : H →* L}
    {a : L →* H} (SK : Sp p ι K K₀) (SH : Sp pH a KH K₀) (hp : ∀ δ, p δ = pH (e δ).1) (hι : ∀ h, e (ι h) = (a h, 1))
    {φ : H → ℤ} (hφ : HFn KH φ) {D : L → ℤ} (hD : HFn K₀ D) {z : A} {g : A ⧸ KA} (hT : HFn K (tn e KA φ z g)) :
    conv K (tn e KA φ z g) (up p ι K D) = tn e KA (conv KH φ (up pH a KH D)) z g := by
  funext δ
  obtain ⟨l, hl, h⟩ := SK.split δ
  rw [h, SK.conv_up_r hD hT hl]
  simp only [tn, map_mul, hι, Prod.fst_mul, Prod.snd_mul, one_mul]
  rw [SH.conv_up_r hD hφ (by rw [← hp, hl])]
  unfold conv
  rw [mul_comm _ (chi KA z g _), ← fs_mul]
  exact finsum_congr fun η => by ring
end tn
section tr
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ')
def pb : (Γ' → ℂ) ≃ₗ[ℂ] (Γ → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.toEquiv
def Th : Module.End ℂ (Γ' → ℂ) ≃ₐ[ℂ] Module.End ℂ (Γ → ℂ) := (pb e).conjAlgEquiv ℂ
theorem Th_ap (Y : Module.End ℂ (Γ' → ℂ)) (f : Γ' → ℂ) : Th e Y (pb e f) = pb e (Y f) := by
  simp [Th, LinearEquiv.conjAlgEquiv_apply]
theorem operatorTransport_rightTranslation (g : Γ') : Th e (rt Γ' g) = rt Γ (e.symm g) := LinearMap.ext fun f => by
  obtain ⟨f, rfl⟩ := (pb e).surjective f
  rw [Th_ap]; funext x
  show f (e x * g) = f (e (x * e.symm g))
  simp
theorem operatorTransport_hecke {L : Type} [Group L] (K : Subgroup L) (i : L →* Γ') (φ : L → ℤ) :
    Th e (hk K ((rt Γ').comp i) φ) = hk K ((rt Γ).comp (e.symm.toMonoidHom.comp i)) φ := by
  unfold hk
  refine (AddEquiv.map_finsum (Th e).toAddEquiv _).trans ?_
  exact finsum_congr fun δ => (map_zsmul (Th e) _ _).trans (congrArg _ (operatorTransport_rightTranslation e _))
theorem Th_hkc_eq_hkc {L : Type} [Group L] (K : Subgroup L) (i : L →* Γ') (φ : L → ℂ) :
    Th e (complexHeckeOperator K ((rt Γ').comp i) φ) = complexHeckeOperator K ((rt Γ).comp (e.symm.toMonoidHom.comp i)) φ := by
  unfold complexHeckeOperator
  refine (AddEquiv.map_finsum (Th e).toAddEquiv _).trans ?_
  exact finsum_congr fun δ => (map_smul (Th e) _ _).trans (congrArg _ (operatorTransport_rightTranslation e _))
theorem map_auxOperator {R R' : Type} [Ring R] [Ring R'] (f : R →+* R') (S N : R) : ∀ r, f (nw S N r) = nw (f S) (f N) r
  | 0 => by simp [nw, map_ofNat]
  | 1 => rfl
  | r + 2 => by simp [nw, map_auxOperator f S N (r + 1), map_auxOperator f S N r]
theorem commute_auxOperator {R : Type} [Ring R] {c S N : R} (h : Commute c S) (h' : Commute c N) : ∀ r, Commute c (nw S N r)
  | 0 => Commute.ofNat_right _ _
  | 1 => h
  | r + 2 => (h.mul_right (commute_auxOperator h h' (r + 1))).sub_right (h'.mul_right (commute_auxOperator h h' r))
theorem pullback_mem_AF_comap_iff (K : Subgroup Γ') (Δ : Subgroup Γ) (f : Γ' → ℂ) :
    pb e f ∈ DoubleCosetFunctions (K.comap e.toMonoidHom) Δ ↔ f ∈ DoubleCosetFunctions K (Δ.map e.toMonoidHom) := by
  refine ⟨fun h => ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => ?_, ?_⟩,
    fun h => ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => ?_, fun γ hγ x => ?_⟩⟩
  · have : f (e (e.symm x * e.symm a)) = f (e (e.symm x)) :=
      congrFun (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 h.1 (e.symm a) (by simpa using ha)) (e.symm x)
    show f (x * a) = f x
    simpa using this
  · rintro _ ⟨γ, hγ, rfl⟩ x
    have : f (e (γ * e.symm x)) = f (e (e.symm x)) := h.2 γ hγ (e.symm x)
    simpa using this
  · show f (e (x * a)) = f (e x)
    rw [map_mul]; exact congrFun (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 h.1 (e a) ha) (e x)
  · show f (e (γ * x)) = f (e x)
    rw [map_mul]; exact h.2 _ ⟨γ, hγ, rfl⟩ _
theorem trOn_Th (K : Subgroup Γ') (Δ : Subgroup Γ) (Y : Module.End ℂ (Γ' → ℂ)) :
    trOn (DoubleCosetFunctions (K.comap e.toMonoidHom) Δ) (Th e Y) = trOn (DoubleCosetFunctions K (Δ.map e.toMonoidHom)) Y := by
  by_cases h : ∀ x ∈ DoubleCosetFunctions K (Δ.map e.toMonoidHom), Y x ∈ DoubleCosetFunctions K (Δ.map e.toMonoidHom)
  · rw [← UnitarySimilitudeShimura.Cg.trOn_map (pb e).toLinearMap (pb e).injective _ h fun x _ => Th_ap e Y x]
    congr 1
    ext f
    obtain ⟨f, rfl⟩ := (pb e).surjective f
    rw [pullback_mem_AF_comap_iff]
    exact ⟨fun h => ⟨f, h, rfl⟩, fun ⟨g, hg, e'⟩ => (pb e).injective e' ▸ hg⟩
  · unfold trOn
    rw [dif_neg h, dif_neg fun h' => h fun x hx => ?_]
    rw [← pullback_mem_AF_comap_iff, ← Th_ap]; exact h' _ ((pullback_mem_AF_comap_iff e K Δ x).2 hx)
theorem fin2_map {K : Subgroup Γ'} {Δ : Subgroup Γ} (h : Fin2 Δ (K.comap e.toMonoidHom)) :
    Fin2 (Δ.map e.toMonoidHom) K := by
  obtain ⟨⟨X, hX⟩, h2⟩ := h
  refine ⟨⟨X.image e, fun x => ?_⟩, fun x => ((h2 (e.symm x)).image e).subset fun b hb => ?_⟩
  · obtain ⟨γ, hγ, a, ha, b, hb, h⟩ := hX (e.symm x)
    exact ⟨e γ, ⟨γ, hγ, rfl⟩, e a, Finset.mem_image_of_mem _ ha, e b, hb, by
      rw [← map_mul, ← map_mul, ← h, e.apply_symm_apply]⟩
  · obtain ⟨γ, hγ, h⟩ := hb.2
    refine ⟨e.symm b, ⟨by simpa using hb.1, ?_⟩, e.apply_symm_apply b⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← h]; simpa using hγ
end tr
section sh
variable {L V : Type} [Group L] [AddCommGroup V] [Module ℂ V] {K : Subgroup L} {f : L → ℂ}
theorem isComplexHeckeFunction_shift_center (h : IsComplexHeckeFunction K f) {c : L} (hz : c ∈ Subgroup.center L) : IsComplexHeckeFunction K fun g => f (c * g) := by
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hz g
  refine ⟨fun x hx g => ⟨?_, ?_⟩, (h.2.preimage (MulAction.injective c).injOn).subset fun δ hδ => ?_⟩
  · show f (c * (x * g)) = f (c * g)
    rw [← mul_assoc, ← hc, mul_assoc, (h.1 x hx _).1]
  · show f (c * (g * x)) = f (c * g)
    rw [← mul_assoc, (h.1 x hx _).2]
  · show f (c • δ).out ≠ 0
    rw [UnitarySimilitudeShimura.Hk.smul_out, out_r (fun g x hx => (h.1 x hx g).2)]
    exact hδ
theorem complexHeckeOperator_eq_finsum_smul (ρ : L →* Module.End ℂ V) (h : IsComplexHeckeFunction K f) (x : V) : complexHeckeOperator K ρ f x = ∑ᶠ δ : L ⧸ K, f δ.out • ρ δ.out x := by
  unfold complexHeckeOperator
  exact (LinearMap.applyₗ (R := ℂ) x).toAddMonoidHom.map_finsum
    (h.2.subset fun δ hδ h0 => hδ (by simp only [h0, zero_smul]))
theorem hkc_translate_of_mem_center (ρ : L →* Module.End ℂ V) (h : IsComplexHeckeFunction K f) {c : L} (hz : c ∈ Subgroup.center L) {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : complexHeckeOperator K ρ (fun g => f (c⁻¹ * g)) x = ρ c (complexHeckeOperator K ρ f x) := by
  have h' := isComplexHeckeFunction_shift_center h (inv_mem hz)
  rw [complexHeckeOperator_eq_finsum_smul ρ h', complexHeckeOperator_eq_finsum_smul ρ h, ← UnitarySimilitudeShimura.LocalHeckeLift.fs_left c (f := fun g => f (c⁻¹ * g) • ρ g x) fun g k hk => by
    simp only [(h'.1 k hk g).2, UnitarySimilitudeShimura.Hk.fix_mul hx _ hk]]
  refine Eq.trans (finsum_congr fun δ => ?_) ((ρ c).toAddMonoidHom.map_finsum
    (h.2.subset fun δ hδ h0 => hδ (by simp only [h0, zero_smul]))).symm
  simp
end sh
end HilbertGaloisRepresentation.TraceIdentityLemmas
end
end
section
open scoped Classical
open MulAction
open UnitarySimilitudeShimura (HFn trOn rt DoubleCosetFunctions)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Db
section
variable {Γ : Type} [Group Γ]

theorem ind_l {K : Subgroup Γ} {U : Set Γ} (h : IsComplexHeckeFunction K (U.indicator 1)) {a : Γ} (ha : a ∈ K) (g : Γ) :
    a * g ∈ U ↔ g ∈ U := by
  have := (h.1 a ha g).1
  by_cases h1 : a * g ∈ U <;> by_cases h2 : g ∈ U <;> simp_all [Set.indicator]

theorem ind_r {K : Subgroup Γ} {U : Set Γ} (h : IsComplexHeckeFunction K (U.indicator 1)) {a : Γ} (ha : a ∈ K) (g : Γ) :
    g * a ∈ U ↔ g ∈ U := by
  have := (h.1 a ha g).2
  by_cases h1 : g * a ∈ U <;> by_cases h2 : g ∈ U <;> simp_all [Set.indicator]

theorem ind_sh {K : Subgroup Γ} {U : Set Γ} (h : IsComplexHeckeFunction K (U.indicator 1)) {c : Γ} (hc : c ∈ Subgroup.center Γ) :
    IsComplexHeckeFunction K (({a | c * a ∈ U} : Set Γ).indicator 1) := by
  have e : ({a | c * a ∈ U} : Set Γ).indicator (1 : Γ → ℂ) = fun x => U.indicator 1 (c * x) := by
    ext x; simp [Set.indicator]
  rw [e]; exact isComplexHeckeFunction_center_mul h hc

theorem heckeFunComplex_of_heckeFunInt {K : Subgroup Γ} {F : Γ → ℤ} (h : HFn K F) : IsComplexHeckeFunction K fun x => (F x : ℂ) :=
  ⟨fun a ha g => ⟨congrArg _ (h.1 a ha g).1, congrArg _ (h.1 a ha g).2⟩, by simpa using h.2⟩

theorem inv_cen {c : Γ} (hc : c ∈ Subgroup.center Γ) : c⁻¹ ∈ Subgroup.center Γ := inv_mem hc

theorem sum_cl {K : Subgroup Γ} {f : Γ → ℂ} (h : IsComplexHeckeFunction K f) (T : Finset (Γ ⧸ K))
    (hT : ∀ g : Γ ⧸ K, f g.out ≠ 0 → g ∈ T) (y : Γ) :
    f y = ∑ g ∈ T, f g.out * (if ((y : Γ) : Γ ⧸ K) = g then 1 else 0) := by
  have e : f ((y : Γ) : Γ ⧸ K).out = f y := by
    have := (h.1 _ (out_mem K y) y).2
    rwa [mul_inv_cancel_left] at this
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with h1
  · exact e.symm
  · by_contra h2
    exact h1 (hT _ (e ▸ h2))
end
section
variable {H As A' : Type} [Group H] [Group As] [Group A']

def CosetIndicatorFunction {KA : Subgroup As} (F : H → ℤ) (π : As) (g : As ⧸ KA) (x : H × As) : ℤ :=
  F x.1 * if ((π⁻¹ * x.2 : As) : As ⧸ KA) = g then 1 else 0

theorem count_abs (hCmp : Cmp) (hRL : FreeCountLevelChange) (hLV : LVc) {Δ : Subgroup (H × As)} {Δ' : Subgroup (H × A')}
    {E : Set (H × As)} {R : H × As → H × A' → Prop} {z : H × As} {z' : H × A'} (M : Mat Δ Δ' E R z z')
    {K₀ : Subgroup (H × As)} {KH₂ KH₁ : Subgroup H} {J KA : Subgroup As} {K' : Subgroup A'}
    (h21 : KH₂ ≤ KH₁) (hJ : J ≤ KA) (hK₀ : KH₂.prod J ≤ K₀)
    (fi₀ : ((KH₂.prod J).subgroupOf K₀).FiniteIndex) (fiH : (KH₂.subgroupOf KH₁).FiniteIndex)
    (fiJ : (J.subgroupOf KA).FiniteIndex) (fiP : ((KH₂.prod K').subgroupOf (KH₁.prod K')).FiniteIndex)
    (hzH : z.1 ∈ KH₂) (f2 : Fin2 Δ' (KH₂.prod K')) (hfin : Finite (As ⧸ (Subgroup.zpowers z.2 ⊔ J)))
    (hJn : J.Normal) (hn : ∀ n : ℤ, z.2 ^ n ∈ J → n = 0) (hn' : ∀ n : ℤ, z'.2 ^ n ∈ K' → n = 0)
    (free : ∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ K₀ → t = 1)
    {f : As → ℂ} {f' : A' → ℂ} {U : Set As} {Ω : Set A'} {κ : ℂ} (hf : IsComplexHeckeFunction KA f) (hf' : IsComplexHeckeFunction K' f')
    (hU : IsComplexHeckeFunction KA (U.indicator 1)) (hfU : ∀ a, f a ≠ 0 → a ∈ U) (hΩ : IsComplexHeckeFunction K' (Ω.indicator 1))
    {π : As} {π' : A'} (cπ : π ∈ Subgroup.center As) (cπ' : π' ∈ Subgroup.center A')
    (hom : ∀ γ γ', R γ γ' → (∃ y, y⁻¹ * (π⁻¹ * γ.2) * y ∈ U) → ∃ y, y⁻¹ * (π'⁻¹ * γ'.2) * y ∈ Ω)
    (hmt : ∀ γ γ', R γ γ' → orb (Subgroup.zpowers z.2) J f (π⁻¹ * γ.2) =
      κ * orb (Subgroup.zpowers z'.2) K' f' (π'⁻¹ * γ'.2))
    (F : H → ℤ) (hF : HFn KH₁ F)
    (hun : ∀ γ' ∈ Δ', (¬ ∃ γ, R γ γ') → ∀ x : H, F (x⁻¹ * γ'.1 * x) ≠ 0 → ∀ S : Subgroup A',
      (∀ a ∈ S, a * γ'.2 = γ'.2 * a) → (∀ y : A' ⧸ K', Finite (stabilizer S y)) →
      {ω : orbitRel.Quotient S (A' ⧸ K') | f' (π'⁻¹ * (ω.out.out⁻¹ * γ'.2 * ω.out.out)) ≠ 0}.Finite →
      orb S K' f' (π'⁻¹ * γ'.2) = 0)
    (nig : As ⧸ KA → ℤ)
    (hg : ∀ g : As ⧸ KA, f g.out ≠ 0 → (∀ a ∈ K₀, ∀ x, CosetIndicatorFunction F π g (a * x) = CosetIndicatorFunction F π g x ∧ CosetIndicatorFunction F π g (x * a) = CosetIndicatorFunction F π g x) ∧
      ∃ (I : Type) (j : I → (H × As) × (H × As)),
      Reps Δ K₀ E {x | CosetIndicatorFunction F π g x ≠ 0} j ∧ (Finite I → nig g = ∑ᶠ α, CosetIndicatorFunction F π g (j α).2)) :
    ∑ᶠ g, f g.out * (nig g : ℂ) = κ * ((((KH₂.prod K').subgroupOf (KH₁.prod K')).index : ℂ) /
        (((KH₂.prod J).subgroupOf K₀).index : ℂ)) *
      trOn (DoubleCosetFunctions (KH₁.prod K') Δ') (complexHeckeOperator (KH₁.prod K') (rt _) fun g => (F g.1 : ℂ) * f' (π'⁻¹ * g.2)) := by
  have cπi := inv_cen cπ
  have cπi' := inv_cen cπ'
  set Fc : H → ℂ := fun x => (F x : ℂ) with hFc
  have hFc₁ : IsComplexHeckeFunction KH₁ Fc := heckeFunComplex_of_heckeFunInt hF
  have hFc₂ : IsComplexHeckeFunction KH₂ Fc := isComplexHeckeFunction_mono hFc₁ h21 fiH
  have hfj : IsComplexHeckeFunction J fun x => f (π⁻¹ * x) := isComplexHeckeFunction_center_mul (isComplexHeckeFunction_mono hf hJ fiJ) cπi
  have hfj' : IsComplexHeckeFunction K' fun x => f' (π'⁻¹ * x) := isComplexHeckeFunction_center_mul hf' cπi'
  set Uj : Set As := {a | π⁻¹ * a ∈ U} with hUj
  set Ωj : Set A' := {a | π'⁻¹ * a ∈ Ω} with hΩj
  set U₂ : Set (H × As) := {g | Fc g.1 ≠ 0 ∧ g.2 ∈ Uj} with hU₂
  have hUj' := ind_sh hU cπi
  have cU₂ : ∀ g ∈ U₂, ∀ c ∈ KH₂.prod J, c⁻¹ * g * c ∈ U₂ := by
    rintro g ⟨g1, g2⟩ c ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · have : Fc (c.1⁻¹ * g.1 * c.1) = Fc g.1 := by
        rw [(hFc₂.1 _ c1 _).2, (hFc₂.1 _ (inv_mem c1) _).1]
      change Fc (c.1⁻¹ * g.1 * c.1) ≠ 0
      rwa [this]
    · have e := (ind_r hUj' (hJ c2) (c.2⁻¹ * g.2)).2 ((ind_l hUj' (inv_mem (hJ c2)) g.2).2 g2)
      exact e
  have rl : ∀ {U₁ : Set (H × As)}, U₁ ⊆ U₂ → (∀ g ∈ U₁, ∀ c ∈ K₀, c⁻¹ * g * c ∈ U₁) → _ := fun {U₁} h1 h2 =>
    hRL (H × As) Δ K₀ (KH₂.prod J) E U₁ U₂ M.sub M.cj hK₀ fi₀ h1 h2 cU₂ free
  obtain ⟨J₂, j₂, hj₂⟩ := (rl (U₁ := ∅) (Set.empty_subset _) (by simp)).1
  have free₂ : ∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ KH₂.prod J → t = 1 :=
    fun γ hγ x t ht e hx => free γ hγ x t ht e (hK₀ hx)
  obtain ⟨finJ₂, hsum⟩ := hCmp H As A' Δ Δ' E R z z' KH₂ J K' Fc (fun x => f (π⁻¹ * x)) (fun x => f' (π'⁻¹ * x))
    Uj Ωj κ M hzH hFc₂ hfj hfj' f2 hfin hJn hn hn' free₂ (fun a ha => hfU _ ha)
    (fun a ha b hb => (ind_r hUj' (hJ hb) a).2 ha) (ind_sh hΩ cπi')
    (fun γ γ' hR ⟨y, hy⟩ => by
      obtain ⟨y', hy'⟩ := hom γ γ' hR ⟨y, by rw [← sh_conj cπi]; exact hy⟩
      exact ⟨y', by change π'⁻¹ * _ ∈ Ω; rw [sh_conj cπi']; exact hy'⟩)
    (fun γ γ' hR => by rw [orb_sh _ _ _ cπi, orb_sh _ _ _ cπi']; exact hmt γ γ' hR)
    (fun γ' h1 h2 x hx S a b c => by
      rw [orb_sh _ _ _ cπi']
      exact hun γ' h1 h2 x (Int.cast_ne_zero.1 hx) S a b c) J₂ j₂ hj₂
  obtain ⟨X, hX⟩ := f2.f1
  have fd := UnitarySimilitudeShimura.D.automorphicForm_fd X hX
  have lv := (hLV (H × A') Δ' (KH₂.prod K') (KH₁.prod K') (Subgroup.prod_mono h21 le_rfl) fiP fd _
    (IsComplexHeckeFunction.prod hFc₁ hfj')).2
  have i0 : (((KH₂.prod J).subgroupOf K₀).index : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fi₀.index_ne_zero
  set T := hf.2.toFinset with hT
  have hTm : ∀ g : As ⧸ KA, f g.out ≠ 0 → g ∈ T := fun g h => hf.2.mem_toFinset.2 h
  haveI : Fintype J₂ := Fintype.ofFinite J₂
  have per : ∀ g ∈ T, ∑ α, (CosetIndicatorFunction F π g (j₂ α).2 : ℂ) = (((KH₂.prod J).subgroupOf K₀).index : ℂ) * (nig g : ℂ) := by
    intro g hgT
    have hg0 : f g.out ≠ 0 := hf.2.mem_toFinset.1 hgT
    obtain ⟨hFn, I, j, hj, hni⟩ := hg g hg0
    have sub : {x | CosetIndicatorFunction F π g x ≠ 0} ⊆ U₂ := fun x hx => by
      have h1 : F x.1 ≠ 0 := fun e => hx (by simp [CosetIndicatorFunction, e])
      have h2 : ((π⁻¹ * x.2 : As) : As ⧸ KA) = g := by
        by_contra e
        exact hx (by simp [CosetIndicatorFunction, e])
      refine ⟨Int.cast_ne_zero.2 h1, ?_⟩
      have h3 := hfU _ hg0
      have h4 := out_mem KA (π⁻¹ * x.2)
      rw [h2] at h4
      have h5 := (ind_r hU (inv_mem h4) g.out).2 h3
      have h6 : π⁻¹ * x.2 ∈ U := by simpa using h5
      exact h6
    have cj : ∀ {c x}, c ∈ K₀ → CosetIndicatorFunction F π g (c⁻¹ * x * c) = CosetIndicatorFunction F π g x := fun {c x} hc => by
      rw [(hFn _ hc _).2, (hFn _ (inv_mem hc) _).1]
    obtain ⟨fI, hφ⟩ := (rl sub fun x hx c hc => by
      change CosetIndicatorFunction F π g _ ≠ 0
      rw [cj hc]; exact hx).2 I J₂ j j₂ hj hj₂ finJ₂
    have e := hφ (fun x => (CosetIndicatorFunction F π g x : ℂ)) (fun x c hc => by rw [cj hc]) fun x hx => by
      change CosetIndicatorFunction F π g x ≠ 0
      exact_mod_cast hx
    haveI : Fintype I := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e
    rw [e, hni fI, finsum_eq_sum_of_fintype]
    push_cast
    rfl
  have pt : ∀ x : H × As, Fc x.1 * f (π⁻¹ * x.2) = ∑ g ∈ T, f g.out * (CosetIndicatorFunction F π g x : ℂ) := fun x => by
    rw [sum_cl hf T hTm (π⁻¹ * x.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases e : ((π⁻¹ * x.2 : As) : As ⧸ KA) = g <;> simp [CosetIndicatorFunction, e, hFc, mul_comm]
  have e0 : ∑ᶠ g, f g.out * (nig g : ℂ) = ∑ g ∈ T, f g.out * (nig g : ℂ) :=
    finsum_eq_sum_of_support_subset _ fun g hg' => hTm g fun e => hg' (by simp [e])
  have e1 : (((KH₂.prod J).subgroupOf K₀).index : ℂ) * ∑ g ∈ T, f g.out * (nig g : ℂ) =
      ∑ᶠ α, Fc (j₂ α).2.1 * f (π⁻¹ * (j₂ α).2.2) := by
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    simp only [pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg' => ?_
    rw [← Finset.mul_sum, per g hg']
    ring
  rw [e0]
  rw [hsum, lv] at e1
  field_simp
  rw [mul_comm, e1]
  ring
end
end Db
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace Db
variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

theorem eG_iH_eq_pair_one (x : H2 d s) : t.eG (t.iH x) = (x, 1) := by simp [InvolutiveAlgebraData.Tr.iH]
theorem eG_iA_eq_one_pair (b : A.LocalAlgebraUnits) : t.eG (t.iA b) = (1, b) := by simp [InvolutiveAlgebraData.Tr.iA]
theorem symm_eq (x : H2 d s × A.LocalAlgebraUnits) : t.eG.symm x = t.iH x.1 * t.iA x.2 :=
  t.eG.injective (by rw [map_mul, eG_iH_eq_pair_one, eG_iA_eq_one_pair]; simp)
theorem iH_cont : Continuous t.iH := t.cG.2.comp (by
  change Continuous fun x : H2 d s => (x, (1 : A.LocalAlgebraUnits)); fun_prop)
theorem continuous_iA : Continuous t.iA := t.cG.2.comp (by
  change Continuous fun x : A.LocalAlgebraUnits => ((1 : H2 d s), x); fun_prop)

variable {w : Pl d.K} {h : w ≠ s} {h' : w ≠ conjPlace d.K s} {a : GLw w 2 →* H2 d s} (S : IsCommutingSplitting (localProjection s w) a)
  {K : Subgroup A.G}

theorem levelSubgroup_le_at_place : TwistedShimuraCohomology.TwistedLineStabiliser K (A.ψ w h h') ≤ K :=
  (Subgroup.closure_le _).2 fun _ hδ => hδ.1

theorem lev_le (hG : TwistedShimuraCohomology.GoodAt d.E₀ K (A.ψ w h h')) (hi : TwistedShimuraCohomology.IsInc (A.ψ w h h') (t.iH.comp a))
    (hH : ∀ x, TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iH x) = localProjection s w x) (hA : ∀ x, TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iA x) = 1)
    {J : Subgroup A.LocalAlgebraUnits} (hJ : ∀ b ∈ J, t.iA b ∈ K) {x : H2 d s × A.LocalAlgebraUnits}
    (hx : x ∈ (SplitProductSubgroup S (KPw w 2) (K.comap t.iH)).prod J) : t.eG.symm x ∈ TwistedShimuraCohomology.TwistedLineStabiliser K (A.ψ w h h') := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨⟨hp, hr⟩, hb⟩ := hx
  have one : ∀ δ, δ ∈ K → TwistedShimuraCohomology.cwG (A.ψ w h h') δ = 1 → δ ∈ TwistedShimuraCohomology.TwistedLineStabiliser K (A.ψ w h h') := fun δ h1 h2 =>
    Subgroup.subset_closure ⟨h1, fun i hi => by
      have e : TwistedShimuraCohomology.cw (A.ψ w h h') δ = 1 := by
        have := congrArg Units.val h2
        exact this
      rw [e, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one⟩
  rw [symm_eq]
  refine mul_mem ?_ (one _ (hJ _ hb) (hA _))
  change t.iH x1 ∈ _
  rw [UnitarySimilitudeShimura.Cg.dec_rest (p := localProjection s w) (a := a) x1, map_mul]
  refine mul_mem ?_ (one _ hr (by rw [hH]; exact S.p_rest x1))
  obtain ⟨⟨i1, i2⟩, i3⟩ := UnitarySimilitudeShimura.ParahoricTrace₂.mem_localParahoric_iff.1 hp
  have e1 : TwistedShimuraCohomology.cw (A.ψ w h h') (t.iH (a (localProjection s w x1))) = (localProjection s w x1).val :=
    congrArg Units.val (hi _).2
  have e2 : TwistedShimuraCohomology.cw (A.ψ w h h') (t.iH (a (localProjection s w x1)))⁻¹ = ((localProjection s w x1)⁻¹).val := by
    have : TwistedShimuraCohomology.cwG (A.ψ w h h') (t.iH (a (localProjection s w x1)))⁻¹ = (localProjection s w x1)⁻¹ := by
      rw [map_inv]; exact congrArg _ (hi _).2
    exact congrArg Units.val this
  refine Subgroup.subset_closure ⟨hG.2.1 _ (hi _).1 (e1 ▸ i1) (e2 ▸ i2), fun i hi' => ?_⟩
  rw [e1]; exact i3 i hi'

section km
variable {Γ Hh : Type} [Group Γ] [Group Hh] {p : Γ →* Hh} {b : Hh →* Γ} (S' : IsCommutingSplitting p b)

theorem isOpen_Km [TopologicalSpace Γ] [TopologicalSpace Hh] [IsTopologicalGroup Γ] (cp : Continuous p)
    (cb : Continuous b) {J : Subgroup Hh} {M : Subgroup Γ} (hJ : IsOpen (J : Set Hh)) (hM : IsOpen (M : Set Γ)) :
    IsOpen (SplitProductSubgroup S' J M : Set Γ) := by
  have e : (SplitProductSubgroup S' J M : Set Γ) = p ⁻¹' J ∩ (fun δ => (b (p δ))⁻¹ * δ) ⁻¹' M := rfl
  rw [e]
  exact (hJ.preimage cp).inter (hM.preimage ((cb.comp cp).inv.mul continuous_id))

theorem Km_le_Km_of_le {J : Subgroup Hh} {M M' : Subgroup Γ} (h : M ≤ M') : SplitProductSubgroup S' J M ≤ SplitProductSubgroup S' J M' :=
  fun _ hδ => ⟨hδ.1, h hδ.2⟩

theorem modifiedLevel_le {J K₀ : Subgroup Hh} {M : Subgroup Γ} (hS : UnitarySimilitudeShimura.LocalHeckeLift.Sp p b M K₀) (hJ : J ≤ K₀) : SplitProductSubgroup S' J M ≤ M :=
  fun δ hδ => by
    rw [UnitarySimilitudeShimura.Cg.dec_rest (p := p) (a := b) δ]
    exact mul_mem (hS.aK _ (hJ hδ.1)) hδ.2

theorem isCompact_modifiedLevel_of_isOpen [TopologicalSpace Γ] [IsTopologicalGroup Γ] {J K₀ : Subgroup Hh} {M : Subgroup Γ}
    (hS : UnitarySimilitudeShimura.LocalHeckeLift.Sp p b M K₀) (hJ : J ≤ K₀) (hc : IsCompact (M : Set Γ)) (ho : IsOpen (SplitProductSubgroup S' J M : Set Γ)) :
    IsCompact (SplitProductSubgroup S' J M : Set Γ) :=
  hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (modifiedLevel_le S' hS hJ)
end km

theorem dom_conj {E : Type} [Field E] [NumberField E] {w : Pl E} (x g : GLw w 2) (h : Dom g.val) :
    Dom (x * g * x⁻¹).val := by
  have e1 : (x * g * x⁻¹).val.det = g.val.det := by
    rw [Units.val_mul, Units.val_mul]
    exact Matrix.det_conj_of_mul_eq_one (show x.val * (x⁻¹).val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      (show (x⁻¹).val * x.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have e2 : (x * g * x⁻¹).val.trace = g.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  rw [Dom, e1, e2]; exact h

theorem mat_of (hEx : MEx) (hIff : MatchedConjugateIffConjugate) (hTor : MatchedCentralizerProperties) (v : Over d.K w) (spl : SplitE d.E₀ s) (kit : SimilitudeGroupFacts d)
    (uni : A.Uni) (hh : w ≠ s) (hh' : w ≠ conjPlace d.K s) {ζ : d.Kˣ} {z : H2 d s × A.LocalAlgebraUnits} {z' : H2 d s × GLw s 2}
    (hZ : t.Z ζ z z') : Mat t.Δ t.Δ' (t.E v) (t.R v) z z' := by
  obtain ⟨h1, h2, h3⟩ := hTor d s A t w v spl hh hh' kit uni
  obtain ⟨h4, h5, h6⟩ := h3 ζ z z' hZ
  refine ⟨?_, h1, fun γ γ' r => ⟨r.1, r.2.1⟩, hEx d s A t w v spl hh hh' kit uni, fun γ γ' r => (h2 γ γ' r).2,
    hIff d s A t w v spl hh hh' kit uni, h4, h5, h6⟩
  rintro _ ⟨δ, ⟨g, x, y, l, u, q, e, -⟩, rfl⟩
  exact ⟨δ, Subgroup.mem_subgroupOf.2 ⟨g, e⟩, rfl⟩

theorem free_of {K₀ : Subgroup (H2 d s × A.LocalAlgebraUnits)} (v : Over d.K w)
    (hf : ∀ γ ∈ DominantEigenlineElements A.C A.I v, ∀ x, ∀ τ ∈ TwistedShimuraCohomology.Del A.B A.C, τ * γ = γ * τ → x⁻¹ * τ * x ∈ K → τ = 1)
    (hK : ∀ x ∈ K₀, t.eG.symm x ∈ K) :
    ∀ γ ∈ t.E v, ∀ x, ∀ τ ∈ t.Δ, τ * γ = γ * τ → x⁻¹ * τ * x ∈ K₀ → τ = 1 := by
  rintro _ ⟨γ, hγ, rfl⟩ x _ ⟨τ, hτ, rfl⟩ e hx
  have : τ = 1 := hf γ hγ (t.eG.symm x) τ hτ (t.eG.injective (by simpa using e)) (by simpa using hK _ hx)
  simp [this]

theorem f2_of (kit : SimilitudeGroupFacts d) {KH : Subgroup (H2 d s)} {K' : Subgroup (GLw s 2)}
    (ho : IsOpen (KH : Set (H2 d s))) (hc : IsCompact (KH : Set (H2 d s))) (ho' : IsOpen (K' : Set (GLw s 2)))
    (hc' : IsCompact (K' : Set (GLw s 2))) : Fin2 t.Δ' (KH.prod K') := by
  have hq : IsOpen (t.K₁' KH K' : Set (G2 d)) := by
    have : IsOpen ((KH.prod K' : Subgroup _) : Set (H2 d s × GLw s 2)) := by
      rw [Subgroup.coe_prod]; exact ho.prod ho'
    exact this.preimage t.cΓ.1
  have hqc : IsCompact (t.K₁' KH K' : Set (G2 d)) := by
    have e : (t.K₁' KH K' : Set (G2 d)) = t.eΓ.symm '' ((KH : Set _) ×ˢ (K' : Set _)) := by
      ext x
      constructor
      · intro hx; exact ⟨t.eΓ x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        change t.eΓ (t.eΓ.symm y) ∈ KH.prod K'
        rw [MulEquiv.apply_symm_apply]
        exact Subgroup.mem_prod.2 hy
    rw [e]; exact (hc.prod hc').image t.cΓ.2
  refine fin2_tr t.eΓ (kit.fin _ hq hqc).1 (fun x => Subgroup.mem_map_equiv) fun x => ?_
  change x ∈ KH.prod K' ↔ t.eΓ (t.eΓ.symm x) ∈ KH.prod K'
  simp
end Db
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter MulAction
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw CrisBox HasFrobeniusCharpoly)
open UnitarySimilitudeShimura.ParahoricTrace₂ (KPw)
open UnitarySimilitudeShimura.Cg (IsCommutingSplitting SplitProductSubgroup)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace HilbertGaloisRepresentation
open Db
set_option maxHeartbeats 1000000 in
theorem traceIdentity_of_matching : B2R → FreeCountLevelChange → Cmp → MEx → EllipticClassesAreMatched → MatchedConjugateIffConjugate → MatchedCentralizerProperties → ZEx → LVc → GdT → HilbertGaloisRepresentation.TwistedShimuraCohomology.LocalRootEigenvalues.Loc → TIb := by
  intro hB hRL hCmp hEx hBack hIff hTor hZ hLV hGd hLoc d s l _ c w h h' M v a S splw far good gd i2
  haveI := c.similitudeGroupFacts₂.top
  obtain ⟨ca, cp, -, hinc, hH, hA, hSp⟩ := (hGd d s c.A c.t c.KH c.KA c.K' w h h' c.spl splw far c.similitudeGroupFacts₂).2.2.1 a i2
  have Sp := hSp gd
  obtain ⟨Ko, Kc⟩ := c.T.small_isOpen_isCompact _ c.sm
  have hloc := hLoc d.K d.E₀ c.A.B 2 c.A.C {s, conjPlace d.K s} c.K w (c.A.ψ w h h') ⟨d.base, by norm_num, c.A.dat, d.unr⟩
    Ko Kc splw good
  have KPo : IsOpen (TwistedShimuraCohomology.TwistedLineStabiliser c.K (c.A.ψ w h h') : Set c.A.G) := hloc.2.1
  have KPc : IsCompact (TwistedShimuraCohomology.TwistedLineStabiliser c.K (c.A.ψ w h h') : Set c.A.G) := hloc.2.2.1
  clear hloc
  obtain ⟨⟨KAo, KAc, KAn⟩, ⟨K'o, K'c⟩, hf, hf', ⟨hUi, hfU⟩, ⟨Ω, hΩ, hom₀⟩, hell, hyp, -⟩ := c.pair
  have hK₂o : IsOpen (c.K.comap c.t.iH : Set (H2 d s)) := Ko.preimage (iH_cont c.t)
  have hK₂le : c.K.comap c.t.iH ≤ c.KH := fun x hx => by
    have e : c.t.eG (c.t.iH x) ∈ c.KH.prod c.KA := c.le hx
    rw [eG_iH_eq_pair_one] at e
    exact e.1
  obtain ⟨_, _, _, u₀, -, -, hu₀, -, -, -⟩ := hZ d s c.A c.t c.KH c.KA c.K' c.spl c.similitudeGroupFacts₂ c.isOpenIsCompact.1 KAo K'o
  obtain ⟨_, -, hu⟩ := hell c.KA le_rfl KAo KAn
  obtain ⟨fin₀, n₀, -, -⟩ := hu u₀ hu₀
  have J₀o : IsOpen ((c.KA ⊓ c.K.comap c.t.iA : Subgroup c.A.LocalAlgebraUnits) : Set c.A.LocalAlgebraUnits) :=
    KAo.inter (Ko.preimage (continuous_iA c.t))
  obtain ⟨J, hJ0, Jo, Jn⟩ := ex_core (scD_mem_center u₀) KAn KAo J₀o inf_le_left (finiteIndex_subgroupOf_of_isOpen_of_isCompact J₀o KAc) fin₀ n₀
  have KH₂o := isOpen_Km S cp ca UnitarySimilitudeShimura.Cg.parahoric_open hK₂o
  have KH₁o := isOpen_Km S cp ca UnitarySimilitudeShimura.Cg.parahoric_open c.isOpenIsCompact.1
  have KH₁c := isCompact_modifiedLevel_of_isOpen S Sp UnitarySimilitudeShimura.ParahoricTrace₂.localParahoric_le_integral c.isOpenIsCompact.2 KH₁o
  have h21 := Km_le_Km_of_le S (J := KPw w 2) hK₂le
  have hJKA : J ≤ c.KA := fun x hx => (hJ0 hx).1
  have hJK : ∀ b ∈ J, c.t.iA b ∈ c.K := fun b hb => (hJ0 hb).2
  obtain ⟨κ₁, hκ₁, hmt₁⟩ := hell J hJKA Jo Jn
  obtain ⟨ζ, z, z', u, hZz, hz1, hu', hz2, hz2', a₀, ha₀, b₀, hb₀, n₁, e1, e2⟩ :=
    hZ d s c.A c.t _ J c.K' c.spl c.similitudeGroupFacts₂ KH₂o Jo K'o
  obtain ⟨fin₁, hn, hn', hmt⟩ := hmt₁ u hu'
  have hmt' := hmt ⟨a₀, ha₀, b₀, hb₀, n₁, e1, e2⟩
  have Mt := mat_of c.t hEx hIff hTor v c.spl c.similitudeGroupFacts₂ c.uni h h' hZz
  have hK₀c : IsCompact (((TwistedShimuraCohomology.TwistedLineStabiliser c.K (c.A.ψ w h h')).map c.t.eG.toMonoidHom : Subgroup _) : Set (H2 d s × c.A.LocalAlgebraUnits)) := by
    rw [Subgroup.coe_map]; exact KPc.image c.t.cG.1
  have hK₀ : (SplitProductSubgroup S (KPw w 2) (c.K.comap c.t.iH)).prod J ≤ (TwistedShimuraCohomology.TwistedLineStabiliser c.K (c.A.ψ w h h')).map c.t.eG.toMonoidHom :=
    fun x hx => Subgroup.mem_map_equiv.2 (lev_le c.t S good hinc hH hA hJK hx)
  have po : IsOpen (((SplitProductSubgroup S (KPw w 2) (c.K.comap c.t.iH)).prod J : Subgroup _) : Set (H2 d s × c.A.LocalAlgebraUnits)) := by
    rw [Subgroup.coe_prod]; exact KH₂o.prod Jo
  have po' : IsOpen (((SplitProductSubgroup S (KPw w 2) (c.K.comap c.t.iH)).prod c.K' : Subgroup _) : Set (H2 d s × GLw s 2)) := by
    rw [Subgroup.coe_prod]; exact KH₂o.prod K'o
  have pc' : IsCompact (((SplitProductSubgroup S (KPw w 2) c.KH).prod c.K' : Subgroup _) : Set (H2 d s × GLw s 2)) := by
    rw [Subgroup.coe_prod]; exact KH₁c.prod K'c
  have fi₀ := finiteIndex_subgroupOf_of_isOpen_of_isCompact po hK₀c
  have fiP := finiteIndex_subgroupOf_of_isOpen_of_isCompact po' pc'
  have f2 := f2_of c.t c.similitudeGroupFacts₂ KH₂o (KH₁c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ KH₂o) h21) K'o K'c
  have hBf := hB d s c.A c.T c.K w (c.A.ψ w h h') M v c.uni c.sm splw good
  have free := free_of c.t (K := c.K) v hBf.1 (K₀ := (TwistedShimuraCohomology.TwistedLineStabiliser c.K (c.A.ψ w h h')).map c.t.eG.toMonoidHom)
    (fun x hx => levelSubgroup_le_at_place (Subgroup.mem_map_equiv.1 hx))
  refine ⟨κ₁ * (_ / _), mul_ne_zero hκ₁ (div_ne_zero (Nat.cast_ne_zero.2 fiP.index_ne_zero)
    (Nat.cast_ne_zero.2 fi₀.index_ne_zero)), fun F j fM hF hExt => ?_⟩
  set uj : (Ew d.K s)ˣ := (SymplecticTransfer.unif s ^ j)⁻¹ with huj
  have eπ : (scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j)⁻¹ = scD s (LocalAlgebraAt c.A.B s) uj := by simp [huj]
  have eπ' : (scG s (SymplecticTransfer.unif s) ^ j)⁻¹ = scG s uj := by simp [huj]
  have cπ : scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j ∈ Subgroup.center c.A.LocalAlgebraUnits := Subgroup.pow_mem _ (scD_mem_center _) j
  have cπ' : scG s (SymplecticTransfer.unif s) ^ j ∈ Subgroup.center (GLw s 2) := Subgroup.pow_mem _ (scG_mem_center _) j
  have hMt : ∀ γ γ', c.t.R v γ γ' → DefiniteUnitaryGroup.Match ((scG s (SymplecticTransfer.unif s) ^ j)⁻¹ * γ'.2)
      ((scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j)⁻¹ * γ.2) := fun γ γ' r => by
    rw [eπ, eπ']
    exact match_sc uj ((hTor d s c.A c.t w v c.spl h h' c.similitudeGroupFacts₂ c.uni).2.1 γ γ' r).1
  refine count_abs hCmp hRL hLV Mt h21 hJKA hK₀ fi₀ (finiteIndex_subgroupOf_of_isOpen_of_isCompact KH₂o KH₁c) (finiteIndex_subgroupOf_of_isOpen_of_isCompact Jo KAc) fiP hz1 f2 (hz2 ▸ fin₁) Jn
    (hz2 ▸ hn) (hz2' ▸ hn') free hf hf' hUi hfU hΩ cπ cπ' (fun γ γ' r hy => hom₀ _ _ (hMt γ γ' r) hy)
    (fun γ γ' r => by rw [hz2, hz2']; exact hmt' _ _ (hMt γ γ' r)) F hF ?_ (fun g => M.twistedOrdinaryFixedPointCount v (fM g)) ?_
  · intro γ' hγ' hno x hx Ss c1 c2 c3
    set π' := scG s (SymplecticTransfer.unif s) ^ j with hπ'
    set δ := c.t.eG.symm (x⁻¹ * γ'.1 * x, scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j) with hδ
    have eδ : c.t.eG δ = (x⁻¹ * γ'.1 * x, scD s (LocalAlgebraAt c.A.B s) (SymplecticTransfer.unif s) ^ j) := by simp [hδ]
    have dom := (hBf.2 _ _ (hExt ((1 : c.A.LocalAlgebraUnits) : c.A.LocalAlgebraUnits ⧸ c.KA))).1 δ (by simp [eδ, hx])
    rw [← c.t.G_u δ w h h', eδ] at dom
    have dom' : Dom (p2 d w γ'.1.1).val := by
      have e := dom_conj (p2 d w x.1) _ dom
      have e3 : p2 d w x.1 * p2 d w (x⁻¹ * γ'.1 * x).1 * (p2 d w x.1)⁻¹ = p2 d w γ'.1.1 := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
        group
      rwa [e3] at e
    obtain ⟨sep, ell⟩ := hBack d s c.A c.t w v c.spl h h' c.similitudeGroupFacts₂ c.uni γ' hγ' dom'
    have nell : ¬ SimpleTraceFormula.Ell γ'.2 := fun e => hno (ell e)
    have cc : π'⁻¹ ∈ Subgroup.center (GLw s 2) := inv_cen cπ'
    refine hyp _ (eπ' ▸ sep_sc uj sep) (fun e => nell ?_) Ss (fun b hb => ?_) c2 ?_
    · have := ell_sc uj⁻¹ (eπ' ▸ e)
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at this
    · rw [← mul_assoc, Subgroup.mem_center_iff.1 cc b, mul_assoc, c1 b hb, mul_assoc]
    · simpa only [sh_conj cc] using c3
  · intro g _
    obtain ⟨-, I, jj, hj, hnig⟩ := hBf.2 _ _ (hExt g)
    refine ⟨?_, I, _, reps_tr c.t.eG hj (fun x => Subgroup.mem_map_equiv) (fun x => Subgroup.mem_map_equiv)
      (fun x => ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa using hy, fun hx => ⟨_, hx, by simp⟩⟩)
      (fun x => ?_), fun fi => hnig fi⟩
    · rintro _ ⟨a', ha', rfl⟩ x
      obtain ⟨y, rfl⟩ := c.t.eG.surjective x
      have := (hExt g).hF.1 a' ha' y
      have e1 : c.t.eG.toMonoidHom a' * c.t.eG y = c.t.eG (a' * y) := (map_mul c.t.eG a' y).symm
      have e2 : c.t.eG y * c.t.eG.toMonoidHom a' = c.t.eG (y * a') := (map_mul c.t.eG y a').symm
      rw [e1, e2]
      exact this
    · change CosetIndicatorFunction _ _ g x ≠ 0 ↔ CosetIndicatorFunction _ _ g (c.t.eG (c.t.eG.symm x)) ≠ 0
      rw [MulEquiv.apply_symm_apply]
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open _root_.UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions HeckeIndicator₂ EigV IsResultantHeckeFunction qw CrisBox HasFrobeniusCharpoly)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.OpenCompactLevelSubgroups

lemma cPl_ne {d : CMQuaternionData} {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, h1, -, h2⟩ := h
  exact fun e => h2 (by rw [e]; exact h1)

lemma openCompact_comap {G P Q : Type} [Group G] [Group P] [Group Q] [TopologicalSpace G] [TopologicalSpace P]
    [TopologicalSpace Q] (e : G ≃* P × Q) (h1 : Continuous e) (h2 : Continuous e.symm) {L : Subgroup P}
    {M : Subgroup Q} (hL : IsOpen (L : Set P) ∧ IsCompact (L : Set P)) (hM : IsOpen (M : Set Q) ∧ IsCompact (M : Set Q)) :
    IsOpen (((L.prod M).comap e.toMonoidHom : Subgroup G) : Set G) ∧
      IsCompact (((L.prod M).comap e.toMonoidHom : Subgroup G) : Set G) := by
  have hs : (((L.prod M).comap e.toMonoidHom : Subgroup G) : Set G) = e ⁻¹' ((L : Set P) ×ˢ (M : Set Q)) := by
    ext x; simp [Subgroup.mem_prod]
  have hi : (((L.prod M).comap e.toMonoidHom : Subgroup G) : Set G) = e.symm '' ((L : Set P) ×ˢ (M : Set Q)) := by
    rw [hs]; exact (e.toEquiv.image_symm_eq_preimage _).symm
  exact ⟨hs ▸ (hL.1.prod hM.1).preimage h1, hi ▸ (hL.2.prod hM.2).image h2⟩

variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

lemma isOpen_isCompact_productLevel {KH : Subgroup (H2 d s)} {KA : Subgroup A.LocalAlgebraUnits} (hH : IsOpen (KH : Set (H2 d s)) ∧ IsCompact (KH : Set (H2 d s)))
    (hA : IsOpen (KA : Set A.LocalAlgebraUnits) ∧ IsCompact (KA : Set A.LocalAlgebraUnits)) :
    IsOpen (t.K₁ KH KA : Set A.G) ∧ IsCompact (t.K₁ KH KA : Set A.G) :=
  openCompact_comap t.eG t.cG.1 t.cG.2 hH hA

lemma isOpen_isCompact_productLevel_GL2 {KH : Subgroup (H2 d s)} {K' : Subgroup (GLw s 2)} (hH : IsOpen (KH : Set (H2 d s)) ∧ IsCompact (KH : Set (H2 d s)))
    (hK : IsOpen (K' : Set (GLw s 2)) ∧ IsCompact (K' : Set (GLw s 2))) :
    IsOpen (t.K₁' KH K' : Set (G2 d)) ∧ IsCompact (t.K₁' KH K' : Set (G2 d)) :=
  openCompact_comap t.eΓ t.cΓ.1 t.cΓ.2 hH hK

lemma decomposition_awayInclusion (h : H2 d s) : t.eG (t.iH h) = (h, 1) := by simp [InvolutiveAlgebraData.Tr.iH]
lemma decomposition_localInclusion (a : A.LocalAlgebraUnits) : t.eG (t.iA a) = (1, a) := by simp [InvolutiveAlgebraData.Tr.iA]

lemma cont_iH : Continuous t.iH := t.cG.2.comp (continuous_id.prodMk continuous_const)
lemma continuous_localInclusion₂ : Continuous t.iA := t.cG.2.comp (continuous_const.prodMk continuous_id)

lemma K₁_le (K : Subgroup A.G) : t.K₁ (K.comap t.iH) (K.comap t.iA) ≤ K := by
  intro δ hδ
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 (Subgroup.mem_comap.1 hδ)
  have e : δ = t.iH (t.eG δ).1 * t.iA (t.eG δ).2 := by
    apply t.eG.injective
    rw [map_mul, decomposition_awayInclusion, decomposition_localInclusion]
    simp
  rw [e]
  exact K.mul_mem h1 h2

lemma isOpen_isCompact_comap_awayInclusion (kit : SimilitudeGroupFacts d) {K : Subgroup A.G} {KH : Subgroup (H2 d s)} {KA : Subgroup A.LocalAlgebraUnits}
    (hc : IsCompact (KH : Set (H2 d s))) (ho : IsOpen (K : Set A.G)) (hle : K ≤ t.K₁ KH KA) :
    IsOpen ((K.comap t.iH : Subgroup (H2 d s)) : Set (H2 d s)) ∧
      IsCompact ((K.comap t.iH : Subgroup (H2 d s)) : Set (H2 d s)) := by
  have := kit.top
  have h1 : IsOpen ((K.comap t.iH : Subgroup (H2 d s)) : Set (H2 d s)) := ho.preimage (cont_iH t)
  refine ⟨h1, hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ h1) fun h hh => ?_⟩
  have := Subgroup.mem_comap.1 (hle hh)
  have := (Subgroup.mem_prod.1 this).1
  rwa [show (t.eG.toMonoidHom (t.iH h)).1 = h by simpa using congrArg Prod.fst (decomposition_awayInclusion t h)] at this

end HilbertGaloisRepresentation.OpenCompactLevelSubgroups
namespace HilbertGaloisRepresentation
open OpenCompactLevelSubgroups
theorem g1w (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : TwistedShimuraCohomology.ShVar) (hA : TwistedShimuraCohomology.StA) (hU : QuaternionAlgebraUniformity) (hG : GdT) (hCO : SmallLevelRepresentation) (hT : CentralCharacterTwist) :
    G1w := by
  intro d s l _ ι A t KA f U K' f' z KH Gs α y lam w₀ kit hs pr gs sy ea hw₀ hfar
  obtain ⟨hKHo, hKHc, hcof, hgs⟩ := gs
  have hKA : IsOpen (KA : Set A.LocalAlgebraUnits) ∧ IsCompact (KA : Set A.LocalAlgebraUnits) := ⟨pr.isOpenIsCompactNormal.1, pr.isOpenIsCompactNormal.2.1⟩
  have hK' := pr.oc'
  obtain ⟨T, hT1, hT2⟩ := hS d.K d.E₀ A.B 2 A.C {s, conjPlace d.K s} d.base (by norm_num) A.dat A.I
  obtain ⟨h₀, h₀', hsp₀, hgd₀, -⟩ := hgs w₀ hw₀
  have G₀ := hG d s A t KH KA K' w₀ h₀ h₀' hs hsp₀ hfar kit
  have oc₁ := isOpen_isCompact_productLevel t ⟨hKHo, hKHc⟩ hKA
  obtain ⟨K, hle, hsm, hgood₀, ⟨M₀⟩⟩ := hT1 w₀ (A.ψ w₀ h₀ h₀') (t.K₁ KH KA) hsp₀ G₀.2.2.2.2.2 oc₁.1 oc₁.2 (G₀.1 hgd₀)
  obtain ⟨W, hW, hWc⟩ := hC l
  obtain ⟨Pk⟩ := hA d.K d.E₀ A.B 2 A.C A.I T l W hW hWc ⟨K, hsm⟩
  have hfull : T.Full d.E₀ := hT2
  let c : Ctx d s l := ⟨A, t, T, Pk, KA, f, U, K', f', z, KH, K, hs, kit, hU d s A, pr, ⟨hKHo, hKHc⟩, hsm, hle, hfull⟩
  obtain ⟨r₀, hr1, hr2, hr3⟩ := hCO d s l ι c y lam sy
  have oc' := isOpen_isCompact_productLevel_GL2 t ⟨hKHo, hKHc⟩ hK'
  obtain ⟨r, q1, q2, q3⟩ := hT d l ι (t.K₁' KH K') y r₀ kit oc'.1 oc'.2 sy.mem sy.ne sy.ctr hr1 hr2
  have key : ∀ w ∈ Gs, ∀ h h', Nonempty (TwistedShimuraCohomology.Model T d.E₀ K (A.ψ w h h')) → Far {s} w →
      TwistedShimuraCohomology.GoodAt d.E₀ K (A.ψ w h h') → ∀ v : Over d.K w, ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r) ∧
        ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a)))) := by
    rintro w hw h h' ⟨M⟩ hf hg v
    obtain ⟨-, -, hsp, hgd, hgen⟩ := hgs w hw
    have b := hr3 w h h' M v hsp hf hg hgd
    have b' := q3 w v hsp hgd
    refine ⟨fun hl => b'.1 hl (b.1 hl), fun hl => ?_⟩
    obtain ⟨i, hi, -⟩ := kit.inc w (cPl_ne hsp)
    obtain ⟨-, cw, hcw, descentField1, -⟩ := kit.cz w ((qw w : ℚ)⁻¹) hsp (inv_ne_zero (by exact_mod_cast _root_.UnitarySimilitudeShimura.D.residueCard_ne_zero₆ w))
    obtain ⟨z', hz⟩ := sy.ctr cw descentField1
    have e := ea.2.2 w hw i hi
    exact b'.2 hl i (α w) cw z' hi e hcw hz (b.2 hl i (α w) cw z' hi e hgen hcw hz)
  have oK := (T.small_isOpen_isCompact K hsm).1
  have o₂ := isOpen_isCompact_comap_awayInclusion t kit hKHc oK hle
  have hfin := (kit.fin _ (isOpen_isCompact_productLevel_GL2 t o₂ hK').1 (isOpen_isCompact_productLevel_GL2 t o₂ hK').2).2
  obtain ⟨p₀, hp₀, hp₀s⟩ := _root_.UnitarySimilitudeShimura.E.ex_prime s
  have hfar' : ∀ᶠ w : Pl d.K in cofinite, (p₀ : 𝓞 d.K) ∉ w.asIdeal :=
    Filter.eventually_cofinite.2 (by simpa using _root_.UnitarySimilitudeShimura.E.finite_over p₀ hp₀)
  obtain ⟨R₁, hR₁⟩ := (hfull K hsm).1
  have hfs := Filter.eventually_cofinite.1 (hcof.and (hfin.and hfar'))
  refine ⟨r, (R₁ ∪ hfs.toFinset).erase w₀, q1, q2, by simp, fun w hw v hsp => ?_⟩
  by_cases e : w = w₀
  · subst e
    exact key w hw₀ h₀ h₀' ⟨M₀⟩ hfar hgood₀ v
  have hw' : w ∉ R₁ ∧ w ∉ hfs.toFinset := by simpa [e] using hw
  have hb : (SplitE d.E₀ w → w ∈ Gs) ∧ (SplitE d.E₀ w → IsGoodSimilitudeLevel d (t.K₁' (K.comap t.iH) K') w) ∧ (p₀ : 𝓞 d.K) ∉ w.asIdeal := by
    by_contra hn
    exact hw'.2 (hfs.mem_toFinset.2 hn)
  have hwG := hb.1 hsp
  obtain ⟨h, h', -, hgd, -⟩ := hgs w hwG
  have hf : Far {s} w := _root_.UnitarySimilitudeShimura.E.far_of (Finset.mem_singleton_self s) hp₀ hp₀s hb.2.2
  have g₁ := (hG d s A t KH KA K' w h h' hs hsp hf kit).1 hgd
  have g₃ := (hG d s A t (K.comap t.iH) (K.comap t.iA) K' w h h' hs hsp hf kit).1 (hb.2.1 hsp)
  have hg : TwistedShimuraCohomology.GoodAt d.E₀ K (A.ψ w h h') := ⟨fun δ hδ => g₁.1 δ (hle hδ),
    fun δ a b c => K₁_le t K (g₃.2.1 δ a b c), fun a δ b c => K₁_le t K (g₃.2.2 a δ b c)⟩
  have hnR₁ : w ∉ R₁ := hw'.1
  exact key w hwG h h' (hR₁ w hnR₁ _ hsp hg) hf hg v

end HilbertGaloisRepresentation
end
end
