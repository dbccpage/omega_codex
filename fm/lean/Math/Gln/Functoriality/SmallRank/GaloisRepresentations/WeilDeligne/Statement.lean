import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.PoitouTateCriterion
import Gln.Functoriality.SmallRank.RepresentationTheory.FiniteGroups.BrauerInduction
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
section
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField MeasureTheory
noncomputable section
namespace WeilDeligneTheory.T

structure Weil : Prop where
  mem : ∀ (x : Pt) g, g ∈ x.W ↔ ∃ n, IsDeg x.k x.P g n
  uniq : ∀ (x : Pt) g n, IsDeg x.k x.P g n → deg x.k x.P g = n
  le : ∀ x : Pt, LocalInertiaGroup x.k x.P ≤ x.W ∧ x.W ≤ x.D
  mul : ∀ x : Pt, ∀ a ∈ x.W, ∀ b ∈ x.W, deg x.k x.P (a * b) = deg x.k x.P a + deg x.k x.P b
  ker : ∀ x : Pt, ∀ a ∈ x.W, (deg x.k x.P a = 0 ↔ a ∈ LocalInertiaGroup x.k x.P) ∧ (deg x.k x.P a = 1 ↔ IsFrob x.k x.P a)
  phi : ∀ x : Pt, Phi x.k x.P ∈ x.W ∧ deg x.k x.P (Phi x.k x.P) = -1 ∧ 1 < x.q ∧ x.q = Ideal.absNorm x.v.asIdeal
  dense : ∀ (x : Pt) (N : Fld), FiniteDimensional ℚ N → ∀ d ∈ x.D, ∃ w ∈ x.W, w⁻¹ * d ∈ Gal N
  conj : ∀ (x : Pt) (s g : G), s ∈ Gal x.k → (g ∈ WW x.k (s • x.P) ↔ s⁻¹ * g * s ∈ x.W) ∧
    deg x.k (s • x.P) g = deg x.k x.P (s⁻¹ * g * s)
  sub : ∀ x y : Pt, x.IsLocalExtension y → y.W = x.W ⊓ Gal y.k ∧ ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧
    (∀ g ∈ y.W, deg x.k x.P g = f * deg y.k y.P g) ∧ (y.W.subgroupOf x.W).FiniteIndex ∧
    y.W.relIndex x.W = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) * f
  idx : ∀ {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (w : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K),
    (LocalInertiaGroup K.K (pt K w).P).relIndex (LocalInertiaGroup F.K (pt K w).P) = SymmetricPowerDeduction.placeRamificationIdx h w ∧
    (WW K.K (pt K w).P).relIndex (WW F.K (pt K w).P) = SymmetricPowerDeduction.deg h (.inl w)
  mv : ∀ x y : Pt, x.k ≤ y.k → y.P.under (𝓞 x.k) = x.v.asIdeal → mv x y ∈ Gal x.k ∧ y.P = mv x y • x.P

def BrauerNesbitt : Prop := ∀ (E H : Type) [Field E] [IsAlgClosed E] [CharZero E] [Group H] (n n' : ℕ)
  (ρ : H →* Mat n E) (ρ' : H →* Mat n' E), Irred ρ → Irred ρ' → (∀ g, (ρ g).trace = (ρ' g).trace) →
  ∃ (A : Matrix (Fin n) (Fin n') E) (B : Matrix (Fin n') (Fin n) E), A * B = 1 ∧ B * A = 1 ∧
    ∀ g, ρ g * A = A * ρ' g
structure Dec : Prop where
  ex : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ((dec x.k x.P θ).map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ
  inj : ∀ x : Pt, Function.Injective fun M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) =>
    (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum
  ex0 : ∀ (x : Pt) n (ρ : x.W →* Mat n ℂ), Smooth ρ → Bdd ρ →
    ((boundedConstituents x.k x.P (ch ρ)).map fun a => a.1).sum = ch ρ
  isCh : ∀ (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)), ∃ n,
    IsCh x.k x.P n (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum
  cls : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ∀ d ∈ x.D, ∀ g, θ (d * g * d⁻¹) = θ g
  art : ∀ (x : Pt) (a : BoundedIrreducibleWeilCharacter x.k x.P), ∃ (n : ℕ) (ρ : x.D →* Mat n ℂ) (N : Fld) (t : ℝ),
    FiniteDimensional ℚ N ∧ (∀ g : x.D, (g : G) ∈ Gal N → ρ g = 1) ∧
    a.1 = restrictConjCharacter x.W 1 (ch ρ) * nrm x.k x.P (t * Complex.I)

def Brauer : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ) (ρ : Γ →* Mat n ℂ),
  ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ),
    ∀ g, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = (ρ g).trace

structure Rec : Prop where
  ext : ∀ x y : Pt, x.IsLocalExtension y → ∃! f, x.IsExt y f
  spec : ∀ (x : Pt) (w : x.W) (g : x.D), (g : G) = w → localArtinMap₂ x (weilReciprocityMap x w) = (toAb g)⁻¹
  surj : ∀ x : Pt, Function.Surjective (weilReciprocityMap x)
  val : ∀ (x : Pt) (w : x.W), Valued.v (weilReciprocityMap x w : x.K) = WithZero.exp (deg x.k x.P w)
  norm : ∀ x y : Pt, x.IsLocalExtension y → ∀ (w : x.W) (w' : y.W), (w : G) = w' →
    (weilReciprocityMap x w : x.K) = x.nm y (weilReciprocityMap y w')
  conj : ∀ (x : Pt) P' hP' ho' (w : x.W) (w' : WW x.k P'), ∀ s ∈ Gal x.k, P' = s • x.P →
    (w' : G) = s * w * s⁻¹ → weilReciprocityMap ⟨x.k, x.fd, x.v, P', hP', ho'⟩ w' = weilReciprocityMap x w
  ch1 : ∀ (x : Pt) θ, IsCh x.k x.P 1 θ ↔ ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ θ = chQ x χ
structure Psi : Prop where
  std : ∀ x : Pt, (∃! ψ, IsStd x ψ) ∧ GoodPsi x (psi x)
  tr : ∀ x y : Pt, x.IsLocalExtension y → ∀ b, psi y b = psi x (x.tr y b)
  sd : ∀ (x : Pt) ψ, GoodPsi x ψ → (sd x ψ).IsAddHaarMeasure ∧
    (sd x ψ).real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)
  additiveCharacterLevel : ∀ (x : Pt) ψ, GoodPsi x ψ → ∀ n : ℤ,
    (∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1) ↔ n ≤ nPsi x ψ
  ae : ∀ (k : Fld) [NumberField k], ∀ᶠ v in Filter.cofinite, nPsi (ptV k v) (psi (ptV k v)) = 0
structure Hecke : Prop where
  spec : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] (χ : Gal k →* A), Continuous χ → Continuous (hecke k χ) ∧
    (∀ u, hecke k χ (principalIdele₄ k u) = 1) ∧ (∀ a g, globalArtinMap₂ k a = toAb g → hecke k χ a = (χ g)⁻¹) ∧
    (∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
      IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a → hecke k χ a = χ g)
  surj : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] (μ : IdeleGroup₄ k →* A),
    IsOpen (μ.ker : Set (IdeleGroup₄ k)) → μ.ker.FiniteIndex → (∀ u, μ (principalIdele₄ k u) = 1) →
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      hecke k χ = μ

structure Eps : Prop where
  shape : ∀ (x : Pt) ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, deligneEpsilon x ψ dx (θ * nrm x.k x.P s) = deligneEpsilon x ψ dx θ * (A : ℂ) ^ s
  unr : ∀ (x : Pt) ψ (φ : Par x) s, GoodPsi x ψ → nPsi x ψ = 0 → SymmetricPowerDeduction.Loc.Unr φ → epsPsi x ψ φ s = 1
  uniq : ∀ e e', IsEps e → IsEps e' → ∀ x ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure →
    IsCh x.k x.P n θ → e x ψ dx θ = e' x ψ dx θ

structure ParFacts : Prop where
  dim : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), SymmetricPowerDeduction.Loc.parameterDim (l := locOf x) V.par = n
  chP : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), chP x V.par = ch V.ρ
  fss : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), (∃ V', V.IsFrobeniusSemisimplification V') ∧ ∀ V', V.IsFrobeniusSemisimplification V' → V'.IsFrobeniusSemisimple ∧ V'.par = V.par
  inj : ∀ (x : Pt) n (V V' : WeilDeligneRep₂ x.k x.P ℂ n), (V.Iso V' → V.par = V'.par) ∧
    (V.IsFrobeniusSemisimple → V'.IsFrobeniusSemisimple → V.par = V'.par → V.Iso V')
  surj : ∀ (x : Pt) (φ : Par x), ∃ V : WeilDeligneRep₂ x.k x.P ℂ (SymmetricPowerDeduction.Loc.parameterDim φ), V.IsFrobeniusSemisimple ∧ V.par = φ
  L : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n) s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := locOf x) V.par s = V.InverseLFactor₂ s
  sp : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ (n + 1)), (∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔
    ∃ a z, IsUnramifiedIrreducible a ∧ V.par = {((a, n), z)}
def ParEps : Prop := ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n) ψ s, GoodPsi x ψ → epsPsi x ψ V.par s = V.eps x ψ s
def ClebschGordanParameter : Prop := ∀ (x : Pt) n n' (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') (U : WeilDeligneRep₂ x.k x.P ℂ (n * n')),
  (∀ w, U.ρ w = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (V.ρ w) (V'.ρ w))) →
  U.N = Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) V.N 1 + Matrix.kroneckerMap (· * ·) 1 V'.N) →
  U.par = SymmetricPowerDeduction.Loc.tenP (l := locOf x) V.par V'.par

def GrothendieckMonodromyTheorem : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : Pt) (r : G → Mat n (Ql l)), (l : Zb) ∉ x.P →
  IsHom x.D r → r 1 = 1 → ContinuousOn r x.D → (∃ V, IsAttachedWeilDeligne x.k x.P r V) ∧
    ∀ V V', IsAttachedWeilDeligne x.k x.P r V → IsAttachedWeilDeligne x.k x.P r V' → V.Iso V'
def SteinbergAgreesAwayFromEll {m : ℕ} (W : AutomorphyLiftingStatement.World m) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ,
  (l : Zb) ∉ P → (W.sp l k P ρ ↔ sp l k P ρ)
structure SteinbergProperties (m : ℕ) : Prop where
  reg : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)), (l : Zb) ∉ P → sp l k P ρ →
    ∃ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1) ∧ ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0
  of : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (AutomorphyLiftingStatement.loc k P) ρ →
    (∀ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1)) →
    (∃ σ ∈ Ine P ⊓ Gal k, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0) → sp l k P ρ
  stable : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l)), (l : Zb) ∉ P →
    k ≤ k' → FiniteDimensional ℚ k' → Iso (AutomorphyLiftingStatement.loc k' P) (gen ρ) (gen ρ') → sp l k P ρ → sp l k' P ρ'
  l71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)), (l : Zb) ∉ P → sp l k P ρ →
    ∃ χ, Flag (AutomorphyLiftingStatement.loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
def Tame' (m : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : ℕ) (P : Ideal Zb), s.Prime → s ≠ l → P.IsMaximal →
    (s : Zb) ∉ P → CharactersWithLocalConditions.Dec P ≤ Gal (cyc s) → ∃ ψ : G → (Ol l)ˣ,
      IsRep (CharactersWithLocalConditions.Dec P) (TensorProductLifting.dg (n := m) fun _ => ψ) ∧ ∃ x ∈ Ine P, IsLocalRing.residue (Ol l) (ψ x) ≠ 1
def ChrFin (m : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (θ : G → (Ol l)ˣ), FiniteDimensional ℚ k →
    IsRep (Gal k) (TensorProductLifting.dg (n := m) fun _ => θ) → ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal N, θ g = 1

open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData in
structure GaloisWeilDeligneProperties (R : Rest) : Prop where
  iso : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Iso r' →
    ∀ v, ¬ Dv v ι.l → (world R).WD r v = (world R).WD r' v
  res : ∀ {ι F K} (h : F ≤ K) (r : MatrixGaloisRep ι F), r.IsContinuousRep → ∀ w, ¬ Dv w ι.l → (world R).WD (r.res h) w =
    restrictParameter (W := world R) h (.inl (finitePlaceBelow h w)) (.inl w) ((world R).WD r (finitePlaceBelow h w))
  ten : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → ∀ v, ¬ Dv v ι.l →
    (world R).WD (r.kroneckerTensorProduct r') v = tenP ((world R).WD r v) ((world R).WD r' v)
  twist : ∀ {ι K} (r : MatrixGaloisRep ι K) (χ : GG K →* ℂˣ) (L : TotallyRealSubfield), r.IsContinuousRep → TrivOn χ L →
    ∀ v, ¬ Dv v ι.l → (world R).WD (r.twist χ) v =
      tenP ((world R).WD r v) (artinLocalParameters K (subgroupExtendByZero₃ fun g => (χ g : ℂ)) (.inl v))
  irr : ∀ {ι K} (r : MatrixGaloisRep ι K) (u : TotallyRealFieldFinitePlace K) a x, r.IsContinuousRep → ¬ Dv u ι.l → (world R).WD r u = {(a, x)} →
    ((world R).loc K (.inl u)).len a = 1 → r.Irred
  cheb : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Irred → r'.Irred →
    (∀ᶠ v : TotallyRealFieldFinitePlace K in Filter.cofinite, Unr ((world R).WD r v) ∧ (world R).WD r v = (world R).WD r' v) →
    r.Iso r'
  artin : ∀ {F F₁ : TotallyRealSubfield} (I : Type) [Fintype I] (n : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i)
    (χ : ∀ i, GG (E i) →* ℂˣ), (∀ i, TrivOn (χ i) F₁) →
    (∀ g : GG F, ∑ i, (n i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = 1) → ∀ v,
    {((loc F v).one, 0)} + ∑ i, (-n i).toNat •
        InduceFamily (W := world R) (h i) (artinLocalParameters (E i) (subgroupExtendByZero₃ fun g => (χ i g : ℂ))) v
      = ∑ i, (n i).toNat • InduceFamily (W := world R) (h i) (artinLocalParameters (E i) (subgroupExtendByZero₃ fun g => (χ i g : ℂ))) v
end WeilDeligneTheory.T
end
end
section
open scoped Classical
open Module LinearMap
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.P
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

def tO (A : End E V) (U : Submodule E V) : E :=
  if h : ∀ v ∈ U, A v ∈ U then trace E U (A.restrict h) else 0

theorem traceOn_eq_trace_mul_proj {A π : End E V} {U : Submodule E V} (h : ∀ v ∈ U, A v ∈ U) (h1 : ∀ v, π v ∈ U)
    (h2 : ∀ v ∈ U, π v = v) : tO A U = trace E V (A * π) := by
  rw [tO, dif_pos h]
  have : A * π = U.subtype ∘ₗ (A.restrict h ∘ₗ π.codRestrict U h1) := by ext v; simp
  rw [this, trace_comp_comm']
  congr 1
  ext v
  simp [h2 v v.2]

theorem exists_proj (U : Submodule E V) : ∃ π : End E V, (∀ v, π v ∈ U) ∧ ∀ v ∈ U, π v = v := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  exact ⟨U.projection W hW, fun v => Submodule.projection_apply_mem hW v,
    fun v hv => Submodule.projection_apply_left hW ⟨v, hv⟩⟩

theorem traceOn_top (A : End E V) : tO A ⊤ = trace E V A := by
  rw [traceOn_eq_trace_mul_proj (π := 1)] <;> simp
theorem traceOn_bot (A : End E V) : tO A ⊥ = 0 := by
  rw [traceOn_eq_trace_mul_proj (π := 0)] <;> simp
theorem traceOn_add₂ {A B : End E V} {U : Submodule E V} (h : ∀ v ∈ U, A v ∈ U) (h' : ∀ v ∈ U, B v ∈ U) :
    tO (A + B) U = tO A U + tO B U := by
  obtain ⟨π, a, b⟩ := exists_proj U
  rw [traceOn_eq_trace_mul_proj h a b, traceOn_eq_trace_mul_proj h' a b, traceOn_eq_trace_mul_proj (fun v hv => U.add_mem (h v hv) (h' v hv)) a b, add_mul,
    map_add]
theorem traceOn_smul {A : End E V} {U : Submodule E V} (h : ∀ v ∈ U, A v ∈ U) (c : E) :
    tO (c • A) U = c * tO A U := by
  obtain ⟨π, a, b⟩ := exists_proj U
  rw [traceOn_eq_trace_mul_proj h a b, traceOn_eq_trace_mul_proj (fun v hv => U.smul_mem c (h v hv)) a b, smul_mul_assoc, map_smul,
    smul_eq_mul]
theorem traceOn_congr₂ {A B : End E V} {U : Submodule E V} (h : ∀ v ∈ U, A v = B v) : tO A U = tO B U := by
  by_cases hA : ∀ v ∈ U, A v ∈ U
  · obtain ⟨π, a, b⟩ := exists_proj U
    rw [traceOn_eq_trace_mul_proj hA a b, traceOn_eq_trace_mul_proj (fun v hv => h v hv ▸ hA v hv) a b]
    congr 1; ext v; exact h _ (a v)
  · rw [tO, dif_neg hA, tO, dif_neg fun hB => hA fun v hv => (h v hv).symm ▸ hB v hv]
theorem traceOn_eq_zero_of_isNilpotent {A : End E V} {U : Submodule E V} (h : ∀ v ∈ U, A v ∈ U) (hn : IsNilpotent A) :
    tO A U = 0 := by
  rw [tO, dif_pos h]
  exact (isNilpotent_trace_of_isNilpotent (Module.End.isNilpotent.restrict h hn)).eq_zero
theorem traceOn_sup_of_disjoint {A : End E V} {U U' : Submodule E V} (h : ∀ v ∈ U, A v ∈ U) (h' : ∀ v ∈ U', A v ∈ U')
    (hd : Disjoint U U') : tO A (U ⊔ U') = tO A U + tO A U' := by
  obtain ⟨W, hW⟩ := (U ⊔ U').exists_isCompl
  have c1 : IsCompl U (U' ⊔ W) := ⟨(hd.disjoint_sup_right_of_disjoint_sup_left hW.disjoint), by rw [codisjoint_iff, ← sup_assoc]; exact hW.sup_eq_top⟩
  have c2 : IsCompl U' (U ⊔ W) := ⟨(hd.symm.disjoint_sup_right_of_disjoint_sup_left
    (by rw [sup_comm]; exact hW.disjoint)), by
    rw [codisjoint_iff, ← sup_assoc, sup_comm U']; exact hW.sup_eq_top⟩
  rw [traceOn_eq_trace_mul_proj h (Submodule.projection_apply_mem c1) fun v hv => Submodule.projection_apply_left c1 ⟨v, hv⟩,
    traceOn_eq_trace_mul_proj h' (Submodule.projection_apply_mem c2) fun v hv => Submodule.projection_apply_left c2 ⟨v, hv⟩,
    ← map_add, ← mul_add]
  refine traceOn_eq_trace_mul_proj (fun v hv => ?_) (fun v => Submodule.add_mem_sup (Submodule.projection_apply_mem c1 v)
    (Submodule.projection_apply_mem c2 v)) fun v hv => ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]; exact Submodule.add_mem_sup (h a ha) (h' b hb)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    simp only [LinearMap.add_apply, map_add]
    rw [Submodule.projection_apply_left c1 ⟨a, ha⟩, Submodule.projection_apply_left c2 ⟨b, hb⟩,
      Submodule.projection_apply_right c1 ⟨b, Submodule.mem_sup_left hb⟩,
      Submodule.projection_apply_right c2 ⟨a, Submodule.mem_sup_left ha⟩]
    simp
theorem traceOn_map_of_injOn {V' : Type} [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] {A : End E V}
    {A' : End E V'} {U : Submodule E V} (T : V →ₗ[E] V') (h : ∀ v ∈ U, A v ∈ U)
    (hT : ∀ v ∈ U, T v = 0 → v = 0) (hc : ∀ v ∈ U, T (A v) = A' (T v)) : tO A' (U.map T) = tO A U := by
  have h' : ∀ v ∈ U.map T, A' v ∈ U.map T := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨A v, h v hv, hc v hv⟩
  rw [tO, dif_pos h', tO, dif_pos h]
  have hb : Function.Bijective (T.submoduleMap U) := ⟨(injective_iff_map_eq_zero _).2 fun v hv =>
    Subtype.ext (hT v v.2 (congrArg Subtype.val hv)), T.submoduleMap_surjective U⟩
  rw [← trace_conj' (A.restrict h) (LinearEquiv.ofBijective _ hb)]
  congr 1
  ext v
  obtain ⟨u, rfl⟩ := hb.2 v
  rw [LinearEquiv.conj_apply_apply]
  have : (LinearEquiv.ofBijective _ hb).symm (T.submoduleMap U u) = u :=
    (LinearEquiv.ofBijective _ hb).symm_apply_apply u
  rw [this]
  exact (hc u u.2).symm
theorem traceOn_eq_of_mapsTo_le {B : End E V} {U K : Submodule E V} (hK : K ≤ U) (h : ∀ v ∈ U, B v ∈ K) :
    tO B U = tO B K := by
  obtain ⟨π, a, b⟩ := exists_proj U
  obtain ⟨π', a', b'⟩ := exists_proj K
  rw [traceOn_eq_trace_mul_proj (fun v hv => hK (h v hv)) a b, traceOn_eq_trace_mul_proj (fun v hv => h v (hK hv)) a' b']
  have : B * π = π' * (B * π) := by ext v; exact (b' _ (h _ (a v))).symm
  rw [this, trace_mul_comm]
  congr 1; ext v; simp [b _ (hK (a' v))]
theorem traceOn_eq_ker_inf_add_map {V' : Type} [AddCommGroup V'] [Module E V'] [FiniteDimensional E V'] {A : End E V}
    {A' : End E V'} {U : Submodule E V} (T : V →ₗ[E] V') (h : ∀ v ∈ U, A v ∈ U)
    (hc : ∀ v ∈ U, T (A v) = A' (T v)) : tO A U = tO A (ker T ⊓ U) + tO A' (U.map T) := by
  obtain ⟨W, hW⟩ := (ker T ⊓ U).exists_isCompl
  set p := (ker T ⊓ U).projection W hW
  have p1 : ∀ v, p v ∈ ker T ⊓ U := Submodule.projection_apply_mem hW
  have p2 : ∀ v ∈ ker T ⊓ U, p v = v := fun v hv => Submodule.projection_apply_left hW ⟨v, hv⟩
  have p3 : ∀ v, v - p v ∈ W := fun v => Submodule.sub_projection_mem hW v
  have e : A = p * A + (1 - p) * A := by rw [← add_mul]; simp
  have q1 : ∀ v ∈ U, ((1 - p) * A) v ∈ W ⊓ U := fun v hv => ⟨p3 _, U.sub_mem (h v hv) (p1 _).2⟩
  have hm : (W ⊓ U).map T = U.map T := le_antisymm (Submodule.map_mono inf_le_right) (by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v - p v, ⟨p3 v, U.sub_mem hv (p1 v).2⟩, by simp [mem_ker.1 (p1 v).1]⟩)
  conv_lhs => rw [e]
  rw [traceOn_add₂ (A := p * A) (fun v _ => (p1 _).2) (fun v hv => (q1 v hv).2), traceOn_eq_of_mapsTo_le (B := p * A) inf_le_right fun v _ => p1 _,
    traceOn_eq_of_mapsTo_le inf_le_right q1, ← hm, traceOn_map_of_injOn (A := (1 - p) * A) T (fun v hv => q1 v hv.2)]
  · congr 1
    refine traceOn_congr₂ fun v hv => p2 _ ⟨?_, h v hv.2⟩
    exact mem_ker.2 (by rw [hc v hv.2, mem_ker.1 hv.1, map_zero])
  · intro v hv h0
    exact (Submodule.disjoint_def.1 hW.disjoint) v ⟨h0, hv.2⟩ hv.1
  · intro v hv
    simp [mem_ker.1 (p1 _).1, hc v hv.2]

structure SlTwoRepresentations (e h f : End E V) : Prop where
  he : h * e = e * h + 2 * e
  hf : h * f = f * h - 2 * f
  ef : e * f = f * e + h
  fin : ∃ T : ℕ, ∀ (m : ℤ) v, h v = (m : E) • v → (T : ℤ) ≤ |m| → v = 0
def wt (h : End E V) (m : ℤ) : Submodule E V := ker (h - (m : E) • 1)
theorem mem_wt {h : End E V} {m : ℤ} {v} : v ∈ wt h m ↔ h v = (m : E) • v := by
  simp [wt, sub_eq_zero]
namespace SlTwoRepresentations
variable {e h f : End E V}
theorem symm (S : SlTwoRepresentations e h f) : SlTwoRepresentations f (-h) e :=
  ⟨by rw [neg_mul, S.hf]; noncomm_ring, by rw [neg_mul, S.he]; noncomm_ring, by rw [S.ef]; abel,
    S.fin.imp fun T hT m v hv hm => hT (-m) v (by simp [← hv]) (by simpa using hm)⟩
theorem e_wt (S : SlTwoRepresentations e h f) {m v} (hv : v ∈ wt h m) : e v ∈ wt h (m + 2) := by
  rw [mem_wt] at *
  have := congr($(S.he) v)
  simp only [End.mul_apply, LinearMap.add_apply, hv, map_smul, two_mul] at this
  rw [this]; push_cast; module
theorem pow_wt (S : SlTwoRepresentations e h f) {m v} (hv : v ∈ wt h m) (k : ℕ) : (e ^ k) v ∈ wt h (m + 2 * k) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', End.mul_apply]
    convert S.e_wt ih using 2; push_cast; ring
theorem wt_neg {m v} : v ∈ wt (-h) m ↔ v ∈ wt h (-m) := by
  simp [mem_wt, neg_eq_iff_eq_neg]
def C (e h f : End E V) : End E V := 4 * (f * e) + h * h + 2 * h
theorem C_symm (S : SlTwoRepresentations e h f) : C f (-h) e = C e h f := by
  simp only [C, S.ef]; noncomm_ring
theorem C_e (S : SlTwoRepresentations e h f) : C e h f * e = e * C e h f := by
  have h1 : e * (f * e) = f * e * e + h * e := by rw [← mul_assoc, S.ef, add_mul]
  have h2 : h * h * e = e * (h * h) + 4 * (e * h) + 4 * e := by
    rw [mul_assoc, S.he, mul_add, ← mul_assoc, S.he, show h * (2 * e) = 2 * (h * e) by noncomm_ring, S.he]
    noncomm_ring
  simp only [C, mul_add, add_mul]
  rw [h2, show e * (4 * (f * e)) = 4 * (e * (f * e)) by noncomm_ring, h1, mul_assoc 2 h e, S.he]
  noncomm_ring
def c (m : ℤ) : E := (m : E) * m + 2 * m
theorem C_wt {m v} (hv : v ∈ wt h m) : C e h f v = (4 : E) • f (e v) + (c m : E) • v := by
  rw [mem_wt] at hv
  have h4 : (4 : End E V) = (4 : E) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  simp only [C, h4, two_mul, LinearMap.add_apply, End.mul_apply, hv, map_smul, LinearMap.smul_apply,
    End.one_apply, c]
  module
def Q (X : End E V) (p : ℤ) : ℕ → End E V
  | 0 => 1
  | k + 1 => Q X (p + 2) k * (X - (c p : E) • 1)
theorem Q_comm {X Y : End E V} (hc : X * Y = Y * X) (k) : ∀ p, Q X p k * Y = Y * Q X p k := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    intro p
    rw [Q, mul_assoc, sub_mul, hc, ← mul_assoc Y, ← ih, mul_assoc, mul_sub Y]; simp
theorem Q_kill (S : SlTwoRepresentations e h f) (k : ℕ) : ∀ p, (∀ v ∈ wt h (p + 2 * k), v = 0) → ∀ v ∈ wt h p,
    Q (C e h f) p k v = 0 := by
  induction k with
  | zero => intro p h0 v hv; simpa [Q] using h0 v (by simpa using hv)
  | succ k ih =>
    intro p h0 v hv
    have hf : C e h f * f = f * C e h f := by rw [← S.C_symm]; exact S.symm.C_e
    have := ih (p + 2) (fun v hv => h0 v (by convert hv using 2; push_cast; ring)) _ (S.e_wt hv)
    have h2 := congr($(Q_comm hf k (p + 2)) (e v))
    simp only [End.mul_apply, this, map_zero] at h2
    simp [Q, C_wt (e := e) (f := f) hv, h2]
theorem Q_mod {X : End E V} {U : Submodule E V} {a : E} {v : V} (hU : ∀ u ∈ U, X u ∈ U)
    (hv : X v - a • v ∈ U) (k) : ∀ p,
    Q X p k v - (∏ s ∈ Finset.range k, (a - c (p + 2 * s))) • v ∈ U := by
  have hQ : ∀ k p, ∀ u ∈ U, Q X p k u ∈ U := by
    intro k
    induction k with
    | zero => intro p u hu; simpa [Q] using hu
    | succ k ih => intro p u hu; exact ih _ _ (U.sub_mem (hU u hu) (U.smul_mem _ hu))
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    intro p
    have := U.add_mem (hQ k (p + 2) _ hv) (U.smul_mem (a - c p) (ih (p + 2)))
    convert this using 1
    rw [Finset.prod_range_succ']
    simp only [Q, End.mul_apply, LinearMap.sub_apply, map_sub, map_smul, LinearMap.smul_apply,
      End.one_apply, show ∀ s : ℕ, p + 2 * ((s + 1 : ℕ) : ℤ) = p + 2 + 2 * s from fun s => by push_cast; ring]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    module
theorem prod_ne [CharZero E] {a p : ℤ} (ha : -1 ≤ a) (hp : a < p) (k : ℕ) :
    (∏ s ∈ Finset.range k, (c a - c (p + 2 * s) : E)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
  have : (c a - c (p + 2 * s) : E) = ((a * a + 2 * a - ((p + 2 * s) * (p + 2 * s) + 2 * (p + 2 * s)) : ℤ) : E) := by
    simp [c]
  rw [this, Int.cast_ne_zero]
  have : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  nlinarith
theorem Q_big (S : SlTwoRepresentations e h f) {p : ℤ} (hp : 0 ≤ p) : ∃ k, ∀ v ∈ wt h p, Q (C e h f) p k v = 0 := by
  obtain ⟨T, hT⟩ := S.fin
  exact ⟨T, S.Q_kill T p fun v hv => hT _ v (mem_wt.1 hv) (by
    rw [abs_of_nonneg (by positivity)]; omega)⟩
theorem surj [CharZero E] (S : SlTwoRepresentations e h f) {j : ℤ} (hj : -1 ≤ j) : (wt h j).map e = wt h (j + 2) := by
  refine le_antisymm (by rintro _ ⟨v, hv, rfl⟩; exact S.e_wt hv) fun w hw => ?_
  obtain ⟨k, hk⟩ := S.Q_big (p := j + 2) (by omega)
  have hw' : w ∈ wt (-h) (-(j + 2)) := wt_neg.2 (by simpa using hw)
  have hfw : f w ∈ wt h j := by simpa using wt_neg.1 (S.symm.e_wt hw')
  have h1 : C e h f w - (c j : E) • w ∈ (wt h j).map e := by
    rw [← S.C_symm, C_wt hw', show (c (-(j + 2)) : E) = c j by simp [c]; ring, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ ⟨_, hfw, rfl⟩
  have h2 := Q_mod (U := (wt h j).map e) (by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨C e h f v, ?_, (congr($(S.C_e) v)).symm⟩
    rw [C_wt hv]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hv)
    simpa using wt_neg.1 (S.symm.e_wt ((wt_neg (m := -(j + 2))).2 (by simpa using S.e_wt hv)))) h1 k (j + 2)
  rw [hk w hw, zero_sub, neg_mem_iff] at h2
  exact (Submodule.smul_mem_iff _ (prod_ne hj (by omega) k)).1 h2
theorem prim_zero [CharZero E] (S : SlTwoRepresentations e h f) {m : ℤ} {r : ℕ} {u} (hu : u ∈ wt h (m - 2 * r))
    (hr : m < r) (h0 : e ((e ^ r) u) = 0) : (e ^ r) u = 0 := by
  have hv : (e ^ r) u ∈ wt h m := by simpa using S.pow_wt hu r
  have hC : C e h f ((e ^ r) u) - (c m : E) • (e ^ r) u ∈ (⊥ : Submodule E V) := by simp [C_wt hv, h0]
  by_cases hm : -1 ≤ m
  · obtain ⟨k, hk⟩ := S.symm.Q_big (p := 2 * r - m) (by omega)
    have := hk u (wt_neg.2 (by simpa using hu))
    rw [S.C_symm] at this
    have h3 := congr($(Q_comm ((Commute.pow_right S.C_e r).eq) k (2 * r - m)) u)
    have h2 := Q_mod (by simp) hC k (2 * r - m)
    simp only [End.mul_apply, this, map_zero] at h3
    rw [h3, zero_sub, neg_mem_iff] at h2
    exact (Submodule.smul_mem_iff _ (prod_ne hm (by omega) k)).1 h2
  · obtain ⟨k, hk⟩ := S.symm.Q_big (p := -m) (by omega)
    have := hk _ (wt_neg.2 (by simpa using hv))
    rw [S.C_symm] at this
    rw [show (c m : E) = c (-m - 2) by simp [c]; ring] at hC
    have h2 := Q_mod (by simp) hC k (-m)
    rw [this, zero_sub, neg_mem_iff] at h2
    exact (Submodule.smul_mem_iff _ (prod_ne (by omega) (by omega) k)).1 h2
end SlTwoRepresentations
end WeilDeligneTheory.P
end
end
section
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData Filter
noncomputable section
namespace WeilDeligneTheory.T
structure EpsLoc : Prop where
  shape : ∀ (x : Pt) a, ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s : ℂ, (locOf x).eps a s = c * (A : ℂ) ^ s
  gam : ∀ (x : Pt) (φ : (locOf x).Par) s, parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)
    = parameterEpsilon (sup φ) s * ParameterLFactorInv (sup φ) s * ParameterLFactorInv (dualP φ) (1 - s)
  ind : ∀ (R : Rest) {F K : TotallyRealSubfield} (h : F ≤ K) v (w : TotallyRealFieldFinitePlace K), finitePlaceBelow h w = v →
    ∀ (φ : ((world R).loc K (.inl w)).Par) s,
    parameterEpsilon (induceParameter h (.inl v) (.inl w) φ) s = (world R).lam h (.inl w) ^ parameterDim φ * parameterEpsilon φ s
  lam_prod : ∀ {F K : TotallyRealSubfield} (h : F ≤ K), ∀ᶠ S : Finset (Pl K) in atTop, ∏ w ∈ S, lam h w = 1
end WeilDeligneTheory.T
end
end
section
open scoped Matrix Classical
noncomputable section
namespace WeilDeligneTheory

lemma sep_mod {R : Type} [Ring R] {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, IsSimpleModule R (M i)]
    (h : ∀ i j, i ≠ j → ∀ f : M i →ₗ[R] M j, f = 0) (s : Finset (∀ i, M i)) (i₀ : ι) :
    ∃ r : R, ∀ m ∈ s, r • m = Pi.single i₀ (m i₀) := by
  let p : Module.End (Module.End R (∀ i, M i)) (∀ i, M i) :=
    { toFun := fun m => Pi.single i₀ (m i₀)
      map_add' := fun a b => by simp [Pi.single_add]
      map_smul' := fun φ m => by
        have key : ∀ i j, i ≠ j → ∀ y : M i, φ (Pi.single i y) j = 0 := fun i j hij y =>
          congrArg (fun f => f y) (h i j hij
            ((LinearMap.proj j).comp (φ.comp (LinearMap.single R M i))))
        show Pi.single i₀ (φ m i₀) = φ (Pi.single i₀ (m i₀))
        funext j
        by_cases hj : j = i₀
        · subst hj
          conv_lhs => rw [← Finset.univ_sum_single m]
          rw [Pi.single_eq_same, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · intro b _ hb; exact key b j hb _
          · simp
        · rw [Pi.single_eq_of_ne hj, key _ _ (Ne.symm hj)] }
  obtain ⟨r, hr⟩ := jacobson_density p s
  exact ⟨r, fun m hm => (hr m hm).symm⟩

variable {E H : Type} [Field E] [Group H] {n n' : ℕ}

def toRep (ρ : H →* Mat n E) : Representation E H (Fin n → E) :=
  (Matrix.toLinAlgEquiv' (R := E) (n := Fin n)).toMonoidHom.comp ρ
@[simp] lemma toRep_apply (ρ : H →* Mat n E) (g : H) (v) : toRep ρ g v = ρ g *ᵥ v := rfl

lemma Irred.simple {ρ : H →* Mat n E} (h : Irred ρ) :
    IsSimpleModule (MonoidAlgebra E H) (toRep ρ).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  haveI : Nontrivial (Fin n → E) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    infer_instance
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e)
  · refine (h.2 U.toSubmodule fun g v hv => U.apply_mem_toSubmodule g hv).imp ?_ ?_ <;>
      exact fun e => Subrepresentation.toSubmodule_injective e

lemma Irred.schur {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (h : Irred ρ) (h' : Irred ρ')
    (A : Matrix (Fin n) (Fin n') E) (hA : ∀ g, ρ g * A = A * ρ' g) :
    A = 0 ∨ ∃ B : Matrix (Fin n') (Fin n) E, A * B = 1 ∧ B * A = 1 := by
  rcases h'.2 (LinearMap.ker A.mulVecLin) (fun g v hv => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hA, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]) with hk | hk
  · rcases h.2 (LinearMap.range A.mulVecLin) (by
      rintro g _ ⟨v, rfl⟩
      exact ⟨ρ' g *ᵥ v, by simp [Matrix.mulVec_mulVec, hA]⟩) with hr | hr
    · left
      rw [LinearMap.range_eq_bot] at hr
      exact Matrix.toLin'.injective (by rw [map_zero]; exact hr)
    · right
      let e := LinearEquiv.ofBijective A.mulVecLin
        ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩
      refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩ <;> apply Matrix.toLin'.injective <;>
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one] <;>
        refine LinearMap.ext fun v => ?_
      · exact e.apply_symm_apply v
      · exact e.symm_apply_apply v
  · left
    rw [LinearMap.ker_eq_top] at hk
    exact Matrix.toLin'.injective (by rw [map_zero]; exact hk)

lemma Irred.scalar [IsAlgClosed E] {ρ : H →* Mat n E} (h : Irred ρ) (A : Mat n E)
    (hA : ∀ g, ρ g * A = A * ρ g) : ∃ c : E, A = c • (1 : Mat n E) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional E A
  refine ⟨c, ?_⟩
  rcases h.schur h (c • 1 - A) (fun g => by simp [mul_sub, sub_mul, hA]) with e | ⟨B, h1, h2⟩
  · exact (sub_eq_zero.1 e).symm
  · exact absurd ⟨⟨_, B, by rwa [Algebra.algebraMap_eq_smul_one], by
      rwa [Algebra.algebraMap_eq_smul_one]⟩, rfl⟩ (spectrum.mem_iff.1 hc)

def trc (ρ : H →* Mat n E) : H → E := fun g => (ρ g).trace

lemma linearIndependent_trace_of_intertwiner_eq_zero [CharZero E] {ι : Type} [Fintype ι] (m : ι → ℕ) (ρ : ∀ i, H →* Mat (m i) E)
    (hi : ∀ i, Irred (ρ i))
    (h : ∀ i j, i ≠ j → ∀ A : Matrix (Fin (m i)) (Fin (m j)) E, (∀ g, ρ i g * A = A * ρ j g) → A = 0) :
    LinearIndependent E fun i => trc (ρ i) := by
  haveI := fun i => (hi i).simple
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨r, hr⟩ := sep_mod (R := MonoidAlgebra E H) (fun i => (toRep (ρ i)).asModule)
    (fun i j hij f => by
      let f' : (Fin (m i) → E) →ₗ[E] (Fin (m j) → E) := f.restrictScalars E
      have : LinearMap.toMatrix' f' = 0 := h j i hij.symm _ fun g => by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        have := f.map_smul (MonoidAlgebra.single g 1) (show (toRep (ρ i)).asModule from v)
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at this
        exact this.symm
      have h0 : f' = 0 := by simpa using this
      exact LinearMap.ext fun v => congrArg (fun φ => φ v) h0)
    (Finset.univ.image fun p : Σ i, Fin (m i) =>
      Pi.single p.1 (Pi.single p.2 (1 : E) : Fin (m p.1) → E)) i₀
  have e : ∀ i, (MonoidAlgebra.lift E _ H (ρ i) r) = if i = i₀ then 1 else 0 := fun i => by
    ext a b
    have := congrFun (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, b⟩))) i
    simp only [Pi.smul_apply, Pi.single_eq_same] at this
    have h2 : (toRep (ρ i)).asAlgebraHom r (Pi.single b 1) = (MonoidAlgebra.lift E _ H (ρ i) r) *ᵥ Pi.single b 1 := by
      clear this hr
      generalize (Pi.single b 1 : Fin (m i) → E) = v
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Matrix.add_mulVec]
      | single g a => simp [Matrix.smul_mulVec]
    erw [Pi.single_eq_same] at this
    have h3 := congrFun (h2.symm.trans this) a
    rw [Matrix.mulVec_single_one] at h3
    refine h3.trans ?_
    by_cases hi : i = i₀
    · subst hi; erw [Pi.single_eq_same, Pi.single_eq_same]; simp [Pi.single_apply, Matrix.one_apply]
    · erw [Pi.single_eq_of_ne hi, if_neg hi]; rfl
  have : ∑ i, c i * (MonoidAlgebra.lift E _ H (ρ i) r).trace = 0 := by
    clear e hr
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | single g a =>
      have := congrFun hc g
      simp only [Finset.sum_apply, Pi.smul_apply, trc, smul_eq_mul, Pi.zero_apply] at this
      rw [← mul_zero a, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring
  rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [e, hb]) (by simp), e] at this
  simpa [(hi i₀).1.ne'] using this

def IrreducibleCharacters (E H : Type) [Field E] [Group H] : Set (H → E) :=
  {θ | ∃ (n : ℕ) (ρ : H →* Mat n E), Irred ρ ∧ θ = trc ρ}

lemma trace_eq_of_intertwining_iso {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} {A : Matrix (Fin n) (Fin n') E}
    {B : Matrix (Fin n') (Fin n) E} (h1 : A * B = 1) (h2 : B * A = 1) (h : ∀ g, ρ g * A = A * ρ' g) :
    trc ρ = trc ρ' := funext fun g => by
  rw [trc, trc, ← mul_one (ρ g), ← h1, ← Matrix.mul_assoc, h, Matrix.trace_mul_cycle, h2, one_mul]

theorem linearIndependent_irreducibleCharacters [CharZero E] : LinearIndependent E fun θ : IrreducibleCharacters E H => θ.1 := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  choose m ρ hi he using fun θ : IrreducibleCharacters E H => θ.2
  have := linearIndependent_trace_of_intertwiner_eq_zero (fun i : s => m i) (fun i => ρ i) (fun i => hi i) fun i j hij A hA =>
    ((hi i).schur (hi j) A hA).resolve_right fun ⟨B, h1, h2⟩ =>
      hij (Subtype.ext (Subtype.ext (by rw [he, he j, trace_eq_of_intertwining_iso h1 h2 hA])))
  convert this using 2 with i
  exact he i

theorem bn' [CharZero E] {ρ : H →* Mat n E} {ρ' : H →* Mat n' E} (h : Irred ρ) (h' : Irred ρ')
    (e : trc ρ = trc ρ') : ∃ (A : Matrix (Fin n) (Fin n') E) (B : Matrix (Fin n') (Fin n) E),
    A * B = 1 ∧ B * A = 1 ∧ ∀ g, ρ g * A = A * ρ' g := by
  by_contra hc
  have := linearIndependent_trace_of_intertwiner_eq_zero (ι := Bool) (fun b => Bool.rec n n' b) (fun b => Bool.rec ρ ρ' b)
    (fun b => Bool.rec h h' b) (by
      rintro (_ | _) (_ | _) hij A hA
      · exact absurd rfl hij
      · exact (h.schur h' A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨A, B, h1, h2, hA⟩
      · refine (h'.schur h A hA).resolve_right fun ⟨B, h1, h2⟩ => hc ⟨B, A, h2, h1, fun g => ?_⟩
        have hA : ρ' g * A = A * ρ g := hA g
        calc ρ g * B = B * A * ρ g * B := by rw [h2, one_mul]
          _ = B * ρ' g * (A * B) := by rw [Matrix.mul_assoc B A, ← hA]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.mul_one]
      · exact absurd rfl hij)
  exact absurd (this.injective (a₁ := false) (a₂ := true) e) (by simp)

theorem bn : T.BrauerNesbitt := fun _ _ _ _ _ _ _ _ _ _ h h' e => bn' h h' (funext e)

lemma multiset_map_sum_injective [CharZero E] {α V : Type} [AddCommGroup V] [Module E V] {f : α → V}
    (h : LinearIndependent E f) : Function.Injective fun M : Multiset α => (M.map f).sum := by
  have key : ∀ M : Multiset α, (M.map f).sum =
      Finsupp.linearCombination E f (M.toFinsupp.mapRange (Nat.cast : ℕ → E) Nat.cast_zero) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Multiset.singleton_add, map_add,
        Finsupp.mapRange_add (by simp), map_add]
      simp
  intro M M' e
  simp only [key] at e
  ext a
  have := congrArg (fun x => x a) (h e)
  simpa using this

lemma linearIndependent_mul_prod {α β X Y : Type} {f : α → X → E} {h : β → Y → E} (hf : LinearIndependent E f)
    (hh : LinearIndependent E h) :
    LinearIndependent E fun (p : α × β) (y : Y) (x : X) => f p.1 x * h p.2 y := by
  rw [linearIndependent_iff'']
  intro s c hc e p
  have e2 : ∀ y, ∑ a ∈ s.image Prod.fst, (∑ b ∈ s.image Prod.snd, c (a, b) * h b y) • f a = 0 := by
    intro y; funext x
    have := congrFun (congrFun e y) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul] at this ⊢
    rw [← Finset.sum_product', ← this]
    symm
    refine (Finset.sum_subset (Finset.subset_product) fun q _ hq => by simp [hc q hq]).trans ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  by_cases hp : p ∈ s
  · refine linearIndependent_iff'.1 hh (s.image Prod.snd) (fun b => c (p.1, b)) (funext fun y => ?_)
      p.2 (Finset.mem_image_of_mem _ hp)
    simpa using linearIndependent_iff'.1 hf _ _ (e2 y) p.1 (Finset.mem_image_of_mem _ hp)
  · exact hc p hp
end WeilDeligneTheory
end
end
section
namespace WeilDeligneTheory.T
def TrGood : Prop := ∀ x y : Pt, x.IsLocalExtension y → ∀ ψ, GoodPsi x ψ → ∃ ψ', GoodPsi y ψ' ∧ ∀ b, ψ' b = ψ (x.tr y b)
end WeilDeligneTheory.T
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace WeilDeligneTheory
section
variable {k : Type} [Field k] [NumberField k]
def evI (v : HeightOneSpectrum (𝓞 k)) : IdeleGroup₄ k →* (v.adicCompletion k)ˣ :=
  (Units.map (RestrictedProduct.evalRingHom
    (fun w : HeightOneSpectrum (𝓞 k) => w.adicCompletion k) v).toMonoidHom).comp (MonoidHom.snd _ _)
lemma coe_ideleComponent₃ (v : HeightOneSpectrum (𝓞 k)) (a : IdeleGroup₄ k) : (evI v a : v.adicCompletion k) = a.2.val v := rfl
lemma continuous_ideleComponent₄ (v : HeightOneSpectrum (𝓞 k)) : Continuous (evI v) :=
  (Continuous.units_map _ (RestrictedProduct.continuous_eval v)).comp continuous_snd
lemma ideleComponent_principalIdele₂ (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    evI v (principalIdele₄ k u) = Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom u := Units.ext rfl
lemma IsLocalIdeleAtFinitePlace.self {v : HeightOneSpectrum (𝓞 k)} {b a} (h : IsLocalIdeleAtFinitePlace v b a) : evI v a = b := Units.ext h.2.1
lemma IsLocalIdeleAtFinitePlace.ne {v w : HeightOneSpectrum (𝓞 k)} {b a} (h : IsLocalIdeleAtFinitePlace v b a) (hw : w ≠ v) : evI w a = 1 :=
  Units.ext (h.2.2 w hw)
lemma exists_isLocalIdeleAtFinitePlace (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) : ∃ a, IsLocalIdeleAtFinitePlace v b a := by
  obtain ⟨y, hy⟩ := exists_unit (E := k) (Function.update (fun _ => 1) v b) (fun w => by
    by_cases h : w = v
    · subst h; simp
    · simp [h]) ((eventually_cofinite_ne v).mono fun w h => by simp [h])
  exact ⟨(1, y), rfl, by simp [hy], fun w h => by simp [hy, h]⟩
def IdelesUnitOutside₂ (S : Set (HeightOneSpectrum (𝓞 k))) : Subgroup (IdeleGroup₄ k) :=
  ⨅ v, ⨅ _ : v ∉ S, ((vl v).comp (MonoidHom.snd _ _)).ker
lemma mem_idelesUnitOutside₂ {S : Set (HeightOneSpectrum (𝓞 k))} {a : IdeleGroup₄ k} :
    a ∈ IdelesUnitOutside₂ S ↔ ∀ v ∉ S, Valued.v (evI v a : v.adicCompletion k) = 1 := by
  simp only [IdelesUnitOutside₂, Subgroup.mem_iInf]; rfl
lemma isOpen_idelesUnitOutside (S : Set (HeightOneSpectrum (𝓞 k))) : IsOpen (IdelesUnitOutside₂ S : Set (IdeleGroup₄ k)) := by
  have h : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_imp_mem
      (A := fun v : HeightOneSpectrum (𝓞 k) => (v.adicCompletionIntegers k : Set (v.adicCompletion k)))
      fun _ => Valued.isOpen_valuationSubring _
  convert (h.preimage (Units.continuous_val.comp continuous_snd)).inter
    (h.preimage (Units.continuous_coe_inv.comp continuous_snd)) using 1
  ext a
  simp only [SetLike.mem_coe, mem_idelesUnitOutside₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    ← forall_and, HeightOneSpectrum.mem_adicCompletionIntegers]
  refine forall₂_congr fun v _ => ?_
  change vl v a.2 = 1 ↔ vl v a.2 ≤ 1 ∧ vl v a.2⁻¹ ≤ 1
  rw [map_inv, inv_le_one₀ (zero_lt_iff.2 (adelicValuation_ne_zero v _)), le_antisymm_iff]
lemma pow_nhds (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ x : (v.adicCompletion k)ˣ in 𝓝 1, ∃ y, x = y ^ r := by
  let _ : NontriviallyNormedField (v.adicCompletion k) := Valued.toNontriviallyNormedField _ _
  have : CharZero (v.adicCompletion k) := algebraRat.charZero _
  have h := (hasStrictDerivAt_pow r (1 : v.adicCompletion k)).map_nhds_eq (by simpa using hr)
  have h1 : Set.range (fun x : v.adicCompletion k => x ^ r) ∈ 𝓝 1 := by
    rw [one_pow] at h; rw [← h]; exact range_mem_map
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) h1] with x ⟨y, hy⟩
  have : y ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa [hr] using hy.symm)
  exact ⟨Units.mk0 y this, Units.ext (by simpa using hy.symm)⟩
end

lemma exists_gal (hH : T.Hecke) {k : Fld} [NumberField k] {A : Type} [CommGroup A] [Finite A]
    (μ : IdeleGroup₄ k →* A) (ho : IsOpen (μ.ker : Set (IdeleGroup₄ k))) (hp : ∀ u, μ (principalIdele₄ k u) = 1) :
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      IsOpen (χ.ker : Set (Gal k)) ∧ (∀ a g, globalArtinMap₂ k a = toAb g → μ a = (χ g)⁻¹) ∧
      ∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
        IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a → μ a = χ g := by
  obtain ⟨χ, N, hN, h1, rfl⟩ := hH.surj k A μ ho inferInstance hp
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have h2 : IsOpen (χ.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal k))
    h1 ((isOpen_Gal N).preimage continuous_subtype_val)
  have h3 : Continuous χ := continuous_of_continuousAt_one χ (by
    rw [ContinuousAt, map_one, nhds_discrete A, tendsto_pure]
    exact h2.mem_nhds (one_mem _))
  obtain ⟨-, -, h4, h5⟩ := hH.spec k A χ h3
  exact ⟨χ, N, hN, h1, h2, h4, h5⟩

lemma exists_valued_recL_eq_one_of_mem_inertia (hW : T.Weil) (hR : T.Rec) (x : Pt) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) :
    ∃ w : x.W, g = w ∧ Valued.v (weilReciprocityMap x w : x.K) = 1 :=
  ⟨⟨g, (hW.le x).1 hg⟩, rfl, by rw [hR.val, ((hW.ker x g ((hW.le x).1 hg)).1.2 hg : deg _ _ g = 0)]; rfl⟩
lemma exists_valued_weilReciprocityMap_of_isFrob (hW : T.Weil) (hR : T.Rec) (x : Pt) {g : G} (hg : IsFrob x.k x.P g) :
    ∃ w : x.W, g = w ∧ Valued.v (weilReciprocityMap x w : x.K) = exp (1 : ℤ) :=
  have h : g ∈ x.W := Subgroup.subset_closure hg
  ⟨⟨g, h⟩, rfl, by rw [hR.val, ((hW.ker x g h).2.2 hg : deg _ _ g = 1)]⟩
lemma real_glob (hG : GlobRec) {k : Fld} [NumberField k] (φ : Qb →+* ℂ) (c : Gal k)
    (h : ∀ x, φ ((c : G) x) = (starRingEnd ℂ) (φ x)) :
    ∃ v : {w : InfinitePlace k // w.IsReal}, v.1 = InfinitePlace.mk (φ.comp (algebraMap k Qb)) ∧
      globalArtinMap₂ k ((Pi.mulSingle v (-1), 1), 1) = toAb c := by
  have h1 : IsPhiG k (globalArtinMap₂ k) := Classical.epsilon_spec (hG k).1.exists
  have h2 : (InfinitePlace.mk (φ.comp (algebraMap k Qb))).IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, ← h]
    exact congrArg φ (mem_Gal.1 c.2 x x.2)
  exact ⟨⟨_, h2⟩, rfl, (h1.2.2.1 ⟨_, h2⟩ (-1)).2 (by simp) c ⟨φ, rfl, h⟩⟩

lemma pow_r {r : ℕ} (y : Multiplicative (ZMod r)) : y ^ r = 1 := by
  rw [← ofAdd_toAdd y, ← ofAdd_nsmul]; simp
lemma extend_U {M K : Type} [CommGroup M] [CommGroup K] {r : ℕ} (hr : r.Prime) (U : Subgroup M)
    (f : K →* M) (l : M →* Multiplicative (ZMod r))
    (h : ∀ b ∈ U, ∀ u z, b * f u = z ^ r → l (f u) = 1) :
    ∃ μ : M →* Multiplicative (ZMod r), (∀ u, μ (f u) = 1) ∧ ∀ a ∈ U, μ a = l a := by
  obtain ⟨μ, hμ⟩ := extend_mul hr (U.subtype.coprod f) ((l.comp U.subtype).comp (MonoidHom.fst _ K)) (by
    rintro ⟨b, u⟩ ⟨z, hz⟩
    have := congrArg l hz
    simpa [h b b.2 u z hz, pow_r] using this)
  exact ⟨μ, fun u => by simpa using hμ (1, u), fun a ha => by simpa using hμ (⟨a, ha⟩, 1)⟩
lemma exists_mu {k : Fld} [NumberField k] {r : ℕ} (hr : r.Prime) (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ →* Multiplicative (ZMod r))
    (hχ : ∀ u : kˣ, (∀ v ∉ S, (r : ℤ) ∣ ord v u) → ∏ v ∈ S, χ v (CharactersWithLocalConditions.loc v u) = 1) :
    ∃ μ : IdeleGroup₄ k →* Multiplicative (ZMod r), IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧
      ∀ a ∈ IdelesUnitOutside₂ (S : Set _), μ a = ∏ v ∈ S, χ v (evI v a) := by
  let l : IdeleGroup₄ k →* Multiplicative (ZMod r) := ∏ v ∈ S, (χ v).comp (evI v)
  have hl : ∀ a, l a = ∏ v ∈ S, χ v (evI v a) := fun a => MonoidHom.finsetProd_apply _ _ _
  obtain ⟨μ, hμ, hU⟩ := extend_U hr (IdelesUnitOutside₂ (S : Set _)) (principalIdele₄ k) l fun b hb u z hz => by
    rw [hl]
    refine hχ u fun v hv => ?_
    have := congrArg (fun a => Valued.v (evI v a : v.adicCompletion k)) hz
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mem_idelesUnitOutside₂.1 hb v hv,
      one_mul] at this
    have e : CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ k u) := (ideleComponent_principalIdele₂ v u).symm
    rw [ord_eq, dvd_neg, e, this, log_pow]
    exact Dvd.intro _ rfl
  refine ⟨μ, (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ S, ∃ y, evI v a = y ^ r := (eventually_all_finset S).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v hr.ne_zero)
    filter_upwards [this, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h ha
    show μ a = 1
    rw [hU a ha, hl]
    exact Finset.prod_eq_one fun v hv => by
      obtain ⟨y, e⟩ := h v hv
      rw [e, map_pow, pow_r])), hμ, fun a ha => (hU a ha).trans (hl a)⟩

lemma ideleComponent_infinite_eq_one₂ {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (x) :
    evI v (x, 1) = 1 := Units.ext rfl

theorem poitouTate (hG : GlobRec) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil) : CharactersWithLocalConditions.PoitouTate := by
  intro k _ r hr S _ χ hχ
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨μ, o1, o2, hU⟩ := exists_mu hr S χ hχ
  obtain ⟨ξ, N, -, -, h1, h2, h3⟩ := exists_gal hH μ o1 o2
  have hS : ∀ v ∈ S, ∀ b a, IsLocalIdeleAtFinitePlace v b a → μ a = χ v b := fun v hv b a h => by
    rw [hU a (mem_idelesUnitOutside₂.2 fun w hw => by rw [h.ne fun e => hw (by rw [e]; exact hv)]; simp),
      Finset.prod_eq_single_of_mem v hv fun w _ hw => by rw [h.ne hw, map_one], h.self]
  refine ⟨ξ⁻¹, by convert h1 using 2; ext; simp, fun φ c hc => ?_, fun v hv P hP ho g hg => ?_,
    fun v hv hu => ⟨fun P hP ho g hg => ?_, fun ϖ hϖ P hP ho g hg => ?_⟩⟩
  · obtain ⟨v, -, e⟩ := real_glob hG φ c hc
    rw [MonoidHom.inv_apply, ← h2 _ _ e, hU _ (mem_idelesUnitOutside₂.2 fun w _ => by rw [ideleComponent_infinite_eq_one₂]; simp)]
    exact Finset.prod_eq_one fun w _ => by
      rw [ideleComponent_infinite_eq_one₂, map_one]
  · obtain ⟨w, e, hw⟩ := exists_valued_recL_eq_one_of_mem_inertia hW hR ⟨k, inferInstance, v, P, hP, ho⟩ ⟨hg, g.2⟩
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [MonoidHom.inv_apply, ← h3 v P hP ho w g a e ha, hU a (mem_idelesUnitOutside₂.2 fun u _ => by
      by_cases h : u = v
      · subst h; rw [ha.self]; exact hw
      · rw [ha.ne h]; simp), inv_eq_one]
    exact Finset.prod_eq_one fun u hu => by rw [ha.ne fun e => hv (e ▸ hu), map_one]
  · obtain ⟨w, e, hw⟩ := exists_valued_recL_eq_one_of_mem_inertia hW hR ⟨k, inferInstance, v, P, hP, ho⟩ ⟨hg, g.2⟩
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [MonoidHom.inv_apply, ← h3 v P hP ho w g a e ha, hS v hv _ a ha, hu _ hw, inv_one]
  · obtain ⟨w, e, hw⟩ := exists_valued_weilReciprocityMap_of_isFrob hW hR ⟨k, inferInstance, v, P, hP, ho⟩ hg
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [MonoidHom.inv_apply, ← h3 v P hP ho w g a e ha, hS v hv _ a ha, inv_eq_iff_mul_eq_one,
      ← map_mul]
    refine hu _ ?_
    rw [Units.val_mul, map_mul, hϖ]
    erw [hw]
    rw [← exp_add]; rfl
end WeilDeligneTheory
end
end
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction
noncomputable section
namespace WeilDeligneTheory.Br
variable {Γ : Type} [Group Γ] {d : ℕ}

@[reducible] def act (A : Subgroup Γ) [A.Normal] : MulAction Γ (A →* ℂˣ) where
  smul x l := l.comp (MulAut.conjNormal x⁻¹ : MulAut A).toMonoidHom
  one_smul l := by ext a; show ((l (MulAut.conjNormal _ a) : ℂˣ) : ℂ) = _; simp
  mul_smul x y l := by
    ext a; show ((l (MulAut.conjNormal _ a) : ℂˣ) : ℂ) = l (MulAut.conjNormal _ (MulAut.conjNormal _ a))
    simp
attribute [local instance] act
lemma act_apply {A : Subgroup Γ} [A.Normal] (x : Γ) (l : A →* ℂˣ) (a : A) :
    (x • l) a = l (MulAut.conjNormal x⁻¹ a) := rfl

section
variable (A : Subgroup Γ) [Fintype A] (σ : Γ → Matrix (Fin d) (Fin d) ℂ)
def pr (l : A →* ℂˣ) : Matrix (Fin d) (Fin d) ℂ :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (((l a)⁻¹ : ℂˣ) : ℂ) • σ a
variable {A σ} (hσ : ∀ a b, σ (a * b) = σ a * σ b)
include hσ
lemma mul_isotypicProjector (l : A →* ℂˣ) (a : A) : σ a * pr A σ l = (l a : ℂ) • pr A σ l := by
  rw [pr, mul_smul_comm, smul_comm (l a : ℂ)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
    fun b => (l a : ℂ) • (((l b)⁻¹ : ℂˣ) : ℂ) • σ b]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [hσ, smul_smul, mul_comm]
lemma isotypicProjector_conj [A.Normal] (l : A →* ℂˣ) (x : Γ) : σ x * pr A σ l = pr A σ (x • l) * σ x := by
  rw [pr, pr, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ← (MulAut.conjNormal x : MulAut A).toEquiv.sum_comp
      fun b => ((((x • l) b)⁻¹ : ℂˣ) : ℂ) • σ b * σ x]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [act_apply, ← hσ]
lemma isotypicProjector_mul_isotypicProjector (l m : A →* ℂˣ) : pr A σ m * pr A σ l = if m = l then pr A σ l else 0 := by
  conv_lhs => rw [pr, smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, mul_isotypicProjector hσ, smul_smul, ← Finset.sum_smul]
  split_ifs with h
  · subst h; simp
  · have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (m⁻¹ * l)) fun e => h (by
      rw [← inv_mul_eq_one]; ext a; exact DFunLike.congr_fun e a)
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.coeHom_apply,
      Units.val_mul] at this
    rw [this]; simp
lemma isotypicProjector_mul_one (l : A →* ℂˣ) : pr A σ l * σ 1 = pr A σ l := by
  simp [pr, Finset.sum_mul, ← hσ]
omit hσ in
lemma finsum_isotypicProjector (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    Finite (A →* ℂˣ) ∧ ∑ᶠ l, pr A σ l = σ 1 := by
  let _ : CommGroup A := { mul_comm := fun a b => Subtype.ext (hA _ a.2 _ b.2) }
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
  have hf : Finite (A →* ℂˣ) := Nat.finite_of_card_ne_zero (hc ▸ Nat.card_pos.ne')
  have := Fintype.ofFinite (A →* ℂˣ)
  refine ⟨hf, ?_⟩
  simp only [finsum_eq_sum_of_fintype, pr, ← Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun a _ ha => ?_) (by simp)]
  · simp only [Nat.card_eq_fintype_card] at hc
    simp [hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha
    have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval (M := A) (N := ℂˣ) a⁻¹))
      fun e => hφ (Units.ext (by simpa using DFunLike.congr_fun e φ))
    rw [← Finset.sum_smul]
    simp only [MonoidHom.comp_apply, MonoidHom.eval_apply_apply, Units.coeHom_apply] at this
    simp only [map_inv] at this
    rw [this, zero_smul]
omit [Fintype A] in
lemma tr_conj (x g : Γ) (e : Matrix (Fin d) (Fin d) ℂ) :
    (σ g * (σ x * e * σ x⁻¹)).trace = (σ (x⁻¹ * g * x) * e).trace := by
  rw [← mul_assoc, Matrix.trace_mul_comm, hσ, hσ]; simp only [mul_assoc]
end

lemma exists_A [Finite Γ] (h : IsAbelianByPGroup (⊤ : Subgroup Γ)) : ∃ A : Subgroup Γ, A.Normal ∧
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (A = ⊤ ∨ ∃ g, ∃ a ∈ A, g * a ≠ a * g) := by
  obtain ⟨p, C, hp, h1, h2, h3⟩ := h
  by_cases hC : C ≤ Subgroup.center Γ
  swap
  · obtain ⟨a, ha, hn⟩ := SetLike.not_le_iff_exists.1 hC
    rw [Subgroup.mem_center_iff, not_forall] at hn
    obtain ⟨g, hg⟩ := hn
    exact ⟨C, ⟨fun n hn g => h2 g trivial n hn⟩, h1, .inr ⟨g, a, ha, hg⟩⟩
  by_cases hZ : Subgroup.center Γ = ⊤
  · exact ⟨⊤, inferInstance, fun a _ b _ => Subgroup.mem_center_iff.1 (hZ ▸ Subgroup.mem_top b) a, .inl rfl⟩
  have := Fact.mk hp
  have hP : IsPGroup p (Γ ⧸ Subgroup.center Γ) := fun q => by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := h3 h trivial
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hC hk⟩
  have := QuotientGroup.nontrivial_iff.2 hZ
  have := hP.center_nontrivial
  obtain ⟨⟨q, hq⟩, hq1⟩ := exists_ne (1 : Subgroup.center (Γ ⧸ Subgroup.center Γ))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∉ Subgroup.center Γ := fun e => hq1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 e))
  have hn : (Subgroup.zpowers (x : Γ ⧸ Subgroup.center Γ)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le_of_mem hq) hn) g]; simpa using hn⟩
  have key : ∀ a ∈ (Subgroup.zpowers (x : Γ ⧸ Subgroup.center Γ)).comap (QuotientGroup.mk' _),
      ∃ (i : ℤ) (z : Γ), z ∈ Subgroup.center Γ ∧ a = x ^ i * z := fun a ⟨i, e⟩ =>
    ⟨i, (x ^ i)⁻¹ * a, QuotientGroup.eq.1 e, by simp⟩
  refine ⟨_, hn.comap (QuotientGroup.mk' _), fun a ha b hb => ?_, .inr ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := key a ha
    obtain ⟨j, w, hw, rfl⟩ := key b hb
    have h1 : ∀ y, Commute y z := Subgroup.mem_center_iff.1 hz
    have h2 : ∀ y, Commute y w := Subgroup.mem_center_iff.1 hw
    exact Commute.mul_right (Commute.mul_left (Commute.zpow_zpow_self x i j) (h1 _).symm) (h2 _)
  · rw [Subgroup.mem_center_iff, not_forall] at hx
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, x, Subgroup.mem_zpowers _, hg⟩

theorem tr_mem (n : ℕ) : ∀ (Γ : Type) [Group Γ] [Finite Γ], Nat.card Γ = n →
    ∀ (σ : Γ → Matrix (Fin d) (Fin d) ℂ), (∀ a b, σ (a * b) = σ a * σ b) →
      (fun g => (σ g).trace) ∈ Mon Γ := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro Γ _ _ hn σ hσ
  have lt : ∀ H : Subgroup Γ, H ≠ ⊤ → Nat.card H < n := fun H hH => hn ▸
    lt_of_le_of_ne H.card_le_card_group fun e => hH (H.eq_top_of_card_eq e)
  by_cases hQ : IsAbelianByPGroup (⊤ : Subgroup Γ)
  swap
  · refine solomon _ _ (fun x g => ?_) fun H hH => ind_mem H _ (fun g hg => if_neg hg) ?_
    · rw [hσ, Matrix.trace_mul_comm, ← hσ]; simp
    · simpa using ih _ (lt H fun e => hQ (e ▸ hH)) H rfl (fun g => σ g) fun a b => hσ a b
  obtain ⟨A, hA, hc, hor⟩ := exists_A hQ
  have := Fintype.ofFinite A
  obtain ⟨hf, hs⟩ := finsum_isotypicProjector (σ := σ) hc
  have := Fintype.ofFinite (A →* ℂˣ)
  have hm : ∀ l : A →* ℂˣ, ∀ a, ∀ b ∈ stabilizer Γ l,
      σ (a * b) * pr A σ l = σ a * pr A σ l * (σ b * pr A σ l) := fun l a b hb => by
    have := isotypicProjector_conj hσ l b
    rw [mem_stabilizer_iff.1 hb] at this
    rw [mul_assoc, ← mul_assoc (pr A σ l), ← this, mul_assoc, isotypicProjector_mul_isotypicProjector hσ, if_pos rfl, hσ, mul_assoc]
  have := orbit_mem (Mon Γ) (fun (l : A →* ℂˣ) g => (σ g * pr A σ l).trace) (fun x l g => by
    rw [← tr_conj hσ, isotypicProjector_conj hσ l x, mul_assoc (pr _ _ _), ← hσ, mul_inv_cancel, isotypicProjector_mul_one hσ]) fun l => ?_
  · convert this using 1
    funext g
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, ← hσ, mul_one]
  have hee : pr A σ l * pr A σ l = pr A σ l := by rw [isotypicProjector_mul_isotypicProjector hσ, if_pos rfl]
  refine ind_mem _ _ (fun g hg => ?_) ?_
  · rw [← hee, ← mul_assoc, isotypicProjector_conj hσ, mul_assoc, Matrix.trace_mul_comm, mul_assoc, isotypicProjector_mul_isotypicProjector hσ,
      if_neg fun e => hg e.symm]; simp
  by_cases hl : stabilizer Γ l = ⊤
  swap
  · exact ih _ (lt _ hl) _ rfl (fun g => σ g * pr A σ l) fun a b => hm l a b b.2
  have hall : ∀ g, g ∈ stabilizer Γ l := fun g => hl ▸ Subgroup.mem_top g
  refine comap_mem (f := fun g => (σ g * pr A σ l).trace) (stabilizer Γ l).subtype
    (fun g => ⟨⟨g, hall g⟩, rfl⟩) ?_
  rcases hor with rfl | ⟨g, a, ha, hne⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (pr ⊤ σ l).trace = r := by
      by_cases h0 : Matrix.toLin' (pr ⊤ σ l) = 0
      · exact ⟨0, by rw [← Matrix.trace_toLin'_eq, h0]; simp⟩
      obtain ⟨r, -, -, e⟩ := idem_trace (Matrix.toLin' (pr ⊤ σ l))
        (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hee]) h0
      exact ⟨r, by rw [← e, Matrix.trace_toLin'_eq]⟩
    have h1 : indChar ⊤ l ∈ Mon Γ := AddSubgroup.subset_closure ⟨⊤, l, trivial, rfl⟩
    convert (Mon Γ).nsmul_mem h1 r using 1
    funext g
    have := QuotientGroup.subsingleton_quotient_top (G := Γ)
    rw [mul_isotypicProjector hσ l ⟨g, trivial⟩, Matrix.trace_smul, hr, Pi.smul_apply, indChar_eq,
      finsum_eq_single _ 1 fun x hx => (hx (Subsingleton.elim _ _)).elim, extendCharacterByZero_conj l trivial]
    simp [GlobalParameters₂.extendCharacterByZero, mul_comm]
  · let N := l.ker.map A.subtype
    have hinv : ∀ g (b : A), l (MulAut.conjNormal g b) = l b := fun g b => by
      have := act_apply g⁻¹ l b
      rw [inv_inv, mem_stabilizer_iff.1 (hall _)] at this; exact this.symm
    have : N.Normal := ⟨by
      rintro _ ⟨b, hb, rfl⟩ g
      exact ⟨MulAut.conjNormal g b, (hinv g b).trans hb, by simp⟩⟩
    have hN : N ≠ ⊥ := fun e => hne (by
      have : g * a * g⁻¹ * a⁻¹ ∈ N := ⟨MulAut.conjNormal g ⟨a, ha⟩ * (⟨a, ha⟩ : A)⁻¹, by
        show l _ = 1
        rw [map_mul, hinv, map_inv, mul_inv_cancel], by simp⟩
      rw [e, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this)
    have hq : ∀ x : Γ, σ (x : Γ ⧸ N).out * pr A σ l = σ x * pr A σ l := fun x => by
      obtain ⟨⟨_, b, hb, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul N x
      rw [e, hσ, mul_assoc]
      simp only [Subgroup.coe_subtype]
      rw [mul_isotypicProjector hσ, show l b = 1 from hb]; simp
    have := comap_mem (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      (ih (Nat.card (Γ ⧸ N)) (by
        rw [← hn, N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hN)) _ rfl
        (fun q => σ q.out * pr A σ l) fun a b => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, hq, hq, hq, hm l a b (hall b)])
    convert this using 1
    funext x; simp [hq]
end WeilDeligneTheory.Br

namespace WeilDeligneTheory
theorem brauer : T.Brauer := fun Γ _ _ n ρ => by
  obtain ⟨I, i, m, H, χ, -, e⟩ := Br.unpack (Br.tr_mem _ Γ rfl ρ ρ.map_mul)
  exact ⟨I, i, m, H, χ, e⟩
end WeilDeligneTheory
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace WeilDeligneTheory.B
variable {k : Fld} [NumberField k] {r : ℕ}

lemma mu_T (hC : Chebotarev) (hr : r.Prime) (S : Finset (HeightOneSpectrum (𝓞 k)))
    (l : IdeleGroup₄ k →* Multiplicative (ZMod r)) (hl : ∀ᶠ a in 𝓝 1, l a = 1) :
    ∃ μ : IdeleGroup₄ k →* Multiplicative (ZMod r), IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧
      ∀ a, (∀ v ∉ S, evI v a = 1) → μ a = l a := by
  obtain ⟨T, hd, hT⟩ := exists_pow_eq_of_local_pow hC k S hr
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (powMonoidHom r).range.comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, ∃ y, y ^ r = evI t a := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ, hU⟩ := extend_U hr U (principalIdele₄ k) l fun b hb u z hz => by
    have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ k u) := fun v => (ideleComponent_principalIdele₂ v u).symm
    obtain ⟨w, rfl⟩ := hT u (fun v hv => by
      have := congrArg (fun a => Valued.v (evI v a : v.adicCompletion k)) hz
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        mem_idelesUnitOutside₂.1 ((mU b).1 hb).1 v hv, one_mul] at this
      rw [ord_eq, dvd_neg, e, this, log_pow]
      exact Dvd.intro _ rfl) fun t ht => by
      obtain ⟨y, hy⟩ := ((mU b).1 hb).2 t ht
      refine ⟨evI t z / y, ?_⟩
      rw [div_pow, hy, ← map_pow, ← hz, e, map_mul, mul_div_cancel_left]
    rw [map_pow, map_pow, pow_r]
  refine ⟨μ, (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, ∃ y, evI v a = y ^ r := (eventually_all_finset T).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v hr.ne_zero)
    filter_upwards [this, hl, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h h' ha
    show μ a = 1
    rw [hU a ((mU a).2 ⟨ha, fun t ht => (h t ht).imp fun _ => Eq.symm⟩), h'])), hμ,
    fun a ha => hU a ((mU a).2 ⟨mem_idelesUnitOutside₂.2 fun v hv => by rw [ha v hv]; simp, fun t ht =>
      ⟨1, by rw [ha t (Finset.disjoint_left.1 hd ht), one_pow]⟩⟩)⟩

lemma ext_D (hW : T.Weil) (x : Pt) {A : Type} [Group A] (f f' : x.D →* A) (N : Fld)
    (hN : FiniteDimensional ℚ N) (h1 : ∀ g : x.D, (g : G) ∈ Gal N → f g = f' g)
    (h2 : ∀ g : x.D, (g : G) ∈ x.W → f g = f' g) (g : x.D) : f g = f' g := by
  obtain ⟨w, hw, h⟩ := hW.dense x N hN g g.2
  let w' : x.D := ⟨w, (hW.le x).2 hw⟩
  rw [← mul_inv_cancel_left w' g, map_mul, map_mul f' w', h2 w' hw, h1 _ h]

lemma grunwald_character_exists (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hr : r.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (l : IdeleGroup₄ k →* Multiplicative (ZMod r)) (hl : ∀ᶠ a in 𝓝 1, l a = 1) :
    ∃ (ξ : Gal k →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → ξ g = 1) ∧
      (∀ v ∈ S, ∀ P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
        IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a → ξ g = l a) ∧
      ∀ (φ : Qb →+* ℂ) (c : Gal k), (∀ x, φ ((c : G) x) = (starRingEnd ℂ) (φ x)) →
        ∃ v : {w : InfinitePlace k // w.IsReal}, v.1 = InfinitePlace.mk (φ.comp (algebraMap k Qb)) ∧
          (ξ c)⁻¹ = l ((Pi.mulSingle v (-1), 1), 1) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨μ, o1, o2, hU⟩ := mu_T hC hr S l hl
  obtain ⟨ξ, N, hN, h0, -, h2, h3⟩ := exists_gal hH μ o1 o2
  refine ⟨ξ, N, hN, h0, fun v hv P hP ho w g a e ha => ?_, fun φ c hc => ?_⟩
  · rw [← h3 v P hP ho w g a e ha, hU a fun u hu => ha.ne fun e => hu (e ▸ hv)]
  · obtain ⟨v, h, e⟩ := real_glob hG φ c hc
    exact ⟨v, h, by rw [← h2 _ _ e, hU _ fun w _ => ideleComponent_infinite_eq_one₂ w _]⟩

lemma exists_chi (hR : T.Rec) (hW : T.Weil) (x : Pt) {A : Type} [CommGroup A] (ψ : x.D →* A) (M : Fld)
    [FiniteDimensional ℚ M] (h : ∀ g : x.D, (g : G) ∈ Gal M → ψ g = 1) :
    ∃ χ : x.Kˣ →* A, ∀ w : x.W, χ (weilReciprocityMap x w) = ψ ⟨w, (hW.le x).2 w.2⟩ := by
  have ho : IsOpen (ψ.ker : Set x.D) := Subgroup.isOpen_mono (H₁ := (Gal M).subgroupOf x.D)
    h ((isOpen_Gal M).preimage continuous_subtype_val)
  let f : x.W →* A := ψ.comp (Subgroup.inclusion (hW.le x).2)
  have hk : (weilReciprocityMap x).ker ≤ f.ker := fun w hw => by
    have := hR.spec x w ⟨w, (hW.le x).2 w.2⟩ rfl
    rw [show weilReciprocityMap x w = 1 from hw, map_one, eq_comm, inv_eq_one] at this
    exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker ψ)
      (Subgroup.isClosed_of_isOpen _ ho) ((QuotientGroup.eq_one_iff _).1 this)
  exact ⟨(weilReciprocityMap x).liftOfSurjective (hR.surj x) ⟨f, hk⟩, fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w⟩

lemma grunwald_finite_place (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil) (hr : r.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 k))) (Q : Ideal Zb) [hQ : Q.IsMaximal] (hS : placeUnderMaximalIdeal₃ k Q ∈ S)
    (ψ : AutomorphyLiftingStatement.loc k Q →* Multiplicative (ZMod r)) (M : Fld) [FiniteDimensional ℚ M]
    (h : ∀ g : AutomorphyLiftingStatement.loc k Q, (g : G) ∈ Gal M → ψ g = 1) :
    ∃ (ξ : Gal k →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → ξ g = 1) ∧ RealTrivial ξ ∧
      (∀ g : AutomorphyLiftingStatement.loc k Q, ξ ⟨g, g.2.2⟩ = ψ g) ∧ ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ k P ∈ S →
        placeUnderMaximalIdeal₃ k P ≠ placeUnderMaximalIdeal₃ k Q → ∀ g : Gal k, (g : G) ∈ CharactersWithLocalConditions.Dec P → ξ g = 1 := by
  let x : Pt := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k Q, Q, hQ, rfl⟩
  obtain ⟨χ, hχ⟩ := exists_chi hR hW x ψ M h
  obtain ⟨ξ, N, hN, h0, h1, h2⟩ := grunwald_character_exists hC hG hH hr S (χ.comp (evI (placeUnderMaximalIdeal₃ k Q))) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∃ y, evI (placeUnderMaximalIdeal₃ k Q) a = y ^ r :=
      (continuous_ideleComponent₄ _).continuousAt.eventually (by rw [map_one]; exact pow_nhds (placeUnderMaximalIdeal₃ k Q) hr.ne_zero)
    filter_upwards [this] with a ⟨y, e⟩
    rw [MonoidHom.comp_apply, e]; erw [map_pow]; exact pow_r _)
  refine ⟨ξ, N, hN, h0, fun φ c hc => ?_, ?_, fun P hP a b g hg => ?_⟩
  · obtain ⟨v, -, e⟩ := h2 φ c hc
    rw [MonoidHom.comp_apply, ideleComponent_infinite_eq_one₂] at e
    exact inv_eq_one.1 (e.trans (map_one χ))
  · refine ext_D hW x (ξ.comp (Subgroup.inclusion inf_le_right)) ψ (N ⊔ M) inferInstance
      (fun g hg => ?_) fun g hg => ?_
    · rw [Gal_sup] at hg
      exact (h0 _ hg.1).trans (h g hg.2).symm
    · obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace (placeUnderMaximalIdeal₃ k Q) (weilReciprocityMap x ⟨g, hg⟩)
      refine (h1 _ hS Q hQ rfl ⟨g, hg⟩ _ a rfl ha).trans ?_
      rw [MonoidHom.comp_apply, ha.self]; exact hχ _
  · let y : Pt := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩
    refine ext_D hW y (ξ.comp (Subgroup.inclusion inf_le_right)) 1 N hN
      (fun g hg => h0 _ hg) (fun g hg => ?_) ⟨g, hg, g.2⟩
    obtain ⟨c, hc⟩ := exists_isLocalIdeleAtFinitePlace (placeUnderMaximalIdeal₃ k P) (weilReciprocityMap y ⟨g, hg⟩)
    refine (h1 _ a P hP rfl ⟨g, hg⟩ _ c rfl hc).trans ?_
    rw [MonoidHom.comp_apply, hc.ne b.symm]; exact map_one χ

def sg : ℝˣ →* Multiplicative (ZMod 2) where
  toFun x := if 0 < (x : ℝ) then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' x y := by
    rcases x.ne_zero.lt_or_gt with a | a <;> rcases y.ne_zero.lt_or_gt with b | b
    · simp only [Units.val_mul, mul_pos_of_neg_of_neg a b, a.not_gt, b.not_gt, if_true, if_false]; rfl
    · simp [(mul_neg_of_neg_of_pos a b).not_gt, a.not_gt, b]
    · simp [(mul_neg_of_pos_of_neg a b).not_gt, b.not_gt, a]
    · simp [a, b]
lemma sign_eq_one_of_pos₂ {x : ℝˣ} (h : 0 < (x : ℝ)) : sg x = 1 := if_pos h
lemma sign_neg_one_ne_one : sg (-1) ≠ 1 := by
  rw [show sg (-1) = Multiplicative.ofAdd 1 from if_neg (by simp)]; decide

lemma grunwald_real_places (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hW : T.Weil)
    (S : Finset (HeightOneSpectrum (𝓞 k))) (b : InfinitePlace k → Prop) :
    ∃ (ξ : Gal k →* Multiplicative (ZMod 2)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → ξ g = 1) ∧
      (∀ v (c : Gal k), IsConjAt k v c → (ξ c = 1 ↔ b v)) ∧ ∀ (P : Ideal Zb) [P.IsMaximal],
        placeUnderMaximalIdeal₃ k P ∈ S → ∀ g : Gal k, (g : G) ∈ CharactersWithLocalConditions.Dec P → ξ g = 1 := by
  let R := {w : InfinitePlace k // w.IsReal}
  let l : IdeleGroup₄ k →* Multiplicative (ZMod 2) := ∏ v : R with ¬ b v.1,
    sg.comp ((Pi.evalMonoidHom _ v).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)))
  have hl : ∀ a, l a = ∏ v : R with ¬ b v.1, sg (a.1.1 v) := fun a => MonoidHom.finsetProd_apply _ _ _
  obtain ⟨ξ, N, hN, h0, h1, h2⟩ := grunwald_character_exists hC hG hH Nat.prime_two S l (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v : R, 0 < (a.1.1 v : ℝ) := eventually_all.2 fun v =>
      (show Continuous fun a : IdeleGroup₄ k => (a.1.1 v : ℝ) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simp))
    filter_upwards [this] with a h
    rw [hl]; exact Finset.prod_eq_one fun v _ => sign_eq_one_of_pos₂ (h v))
  refine ⟨ξ, N, hN, h0, fun v c ⟨φ, e, hc⟩ => ?_, fun P hP a g hg => ?_⟩
  · obtain ⟨w, e1, e2⟩ := h2 φ c hc
    rw [← e, ← e1, ← inv_eq_one, e2, hl]
    by_cases h : b w.1
    · refine iff_of_true (Finset.prod_eq_one fun u hu => ?_) h
      have : u ≠ w := fun e => (Finset.mem_filter.1 hu).2 (e ▸ h)
      simp [this]
    · refine iff_of_false ?_ h
      rw [Finset.prod_eq_single_of_mem w (by simpa using h) fun u _ hu => by simp [hu]]
      simpa using sign_neg_one_ne_one
  · let y : Pt := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩
    refine ext_D hW y (ξ.comp (Subgroup.inclusion inf_le_right)) 1 N hN
      (fun g hg => h0 _ hg) (fun g hg => ?_) ⟨g, hg, g.2⟩
    obtain ⟨c, hc⟩ := exists_isLocalIdeleAtFinitePlace (placeUnderMaximalIdeal₃ k P) (weilReciprocityMap y ⟨g, hg⟩)
    refine (h1 _ a P hP rfl ⟨g, hg⟩ _ c rfl hc).trans ?_
    rw [hl, hc.1]; simp
end WeilDeligneTheory.B
end
end
section
open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory
abbrev r1 {A : Type} [CommRing A] (χ : G → Aˣ) : Rep 1 A := TensorProductLifting.dg fun _ => χ

def LocAlg : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Pt) (χ : G → (Ql l)ˣ), (l : Zb) ∈ x.P →
  (∀ j, PadicHodge.Ind j x.P → PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j x.k x.P) fun γ => r1 χ (PadicHodge.res j γ)) →
  ∃ (S : Finset (x.K →+* Ql l)) (n : (x.K →+* Ql l) → ℤ) (U : Subgroup x.Kˣ), (∀ τ ∈ S, Continuous τ) ∧
    IsOpen (U : Set x.Kˣ) ∧ ∀ w : x.W, weilReciprocityMap x w ∈ U → (χ w : Ql l) = ∏ τ ∈ S, τ (weilReciprocityMap x w) ^ n τ

def CMCharacterExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (Fp F : Fld) (I : Type) [Finite I] (P : I → Ideal Zb)
    (χ : G → (Ol l)ˣ) (ψ : I → G → (Ol l)ˣ), TR Fp → Fp ≤ F → Fp.relfinrank F = 2 → IsTotallyComplex F →
  (∀ i, (P i).IsMaximal) → (∀ i i', Same F (P i) (P i') → i = i') →
  (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same F (P i) Q) →
  (∀ i, ∀ s ∈ Gal Fp, ∃ i', Same F (P i') (s • P i)) →
  IsRep (Gal Fp) (r1 χ) → (∀ i, IsRep (AutomorphyLiftingStatement.loc F (P i)) (r1 (ψ i))) →
  (∀ i i', ∀ s ∈ Gal Fp, s ∉ Gal F → P i' = s • P i → ∀ g ∈ LocalInertiaGroup F (P i), ψ i g * ψ i' (s * g * s⁻¹) = χ g) →
  (∀ i, (l : Zb) ∈ P i → ∀ j, PadicHodge.Ind j (P i) → PadicHodge.DeR (PadicHodge.localGaloisComap j F (P i)) (PadicHodge.localPullbackRep j (r1 (ψ i)))) →
  (∀ i, LocalInertiaGroup Fp (P i) ≤ Gal F) → (∀ v v' c c', IsConjAt Fp v c → IsConjAt Fp v' c' → χ c = χ c') →
  ∃ θ : G → (Ol l)ˣ, IsRep (Gal F) (r1 θ) ∧
    (∀ s ∈ Gal Fp, s ∉ Gal F → ∀ g ∈ Gal F, θ g * θ (s * g * s⁻¹) = χ g) ∧
    ∀ i, ∀ g ∈ LocalInertiaGroup F (P i), θ g = ψ i g

open SymmetricPowerDeduction in
def HodgeTateCompatible (R : Rest) : Prop := ∀ (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield) (r : MatrixGaloisRep ι K), ∃ ρ : Rep r.n (Ql ι.l),
  (∀ g : GG K, (ρ g).val = r.ρ g) ∧ (R.IsHT r → PadicHodge.isHodgeTateAboveEll K.K ρ) ∧
    ∀ v, R.HT r v = PadicHodge.ht K.K ρ (ι.e.symm.toRingHom.comp v.embedding)
end WeilDeligneTheory
end
end
