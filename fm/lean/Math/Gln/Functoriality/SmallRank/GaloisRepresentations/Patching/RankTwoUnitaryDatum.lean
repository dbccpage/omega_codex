import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 IntegralUnitaryLevel pw IsSplitPlaceEmbedding localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ FormsOfOpenLevel Const Loc IsIsotypic₂ bc Lev)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
open NumberField (IsCMField)

noncomputable section
namespace RankTwoModularityLifting
def Det {a l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ a K) (ι : Ql l ≃+* ℂ)
    (r : 𝒰.X → Rep a (Ol l)) : Prop := ∀ x w P ϖ φ, 𝒰.OccursAtTameParahoricLevel l x → Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P →
  Unif ϖ → IsFrob K P φ → ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w a) 1,
    (Ideal.absNorm w.asIdeal : ℂ) ^ (a * (a - 1) / 2) • tr 𝒰.D w (diagonalPowerOnSet ϖ Finset.univ) f =
      ι (gen (r x) φ⁻¹).val.det • f
structure IsChainCMExtension (K L : Fld) [Algebra K L] : Prop where
  alg : ∀ x : K, (algebraMap K L x : Qb) = x
  fd : PolarisedDeformation.Fd L
  kp : PolarisedDeformation.kp L = K
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] (Q : Quat K) (C : AdConj L)
structure RankTwoUnitaryDatum : Type 1 where
  D : Fac (PolarisedDeformation.kp L) L ∅ 2 (U2 C) (IntegralUnitaryLevel C)
  hp : ∀ w, D.p w = pw C w
  hi : ∀ w, Gd (PolarisedDeformation.kp L) ∅ w → IsSplitPlaceEmbedding C w (D.i w)
  cls : ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ u ∈ IntegralUnitaryLevel C, x = δ * y * u
  fin : ∀ x, Finite ↥(IntegralUnitaryLevel C ⊓ (Q.ΔU C).map (MulAut.conj x).toMonoidHom)
  tors : ∀ δ ∈ Q.ΔU C, ∀ p : ℕ, p.Prime → orderOf δ = p → (Gal (cyc p)).relIndex (Gal L) ≤ 2
  X : Type
  V : X → Submodule ℂ (U2 C → ℂ)
  stab : ∀ x w, Gd (PolarisedDeformation.kp L) ∅ w → ∀ h, ∀ f ∈ V x, tr D w h f ∈ V x
  span : ∀ S b (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → Fv w → ℂ), Adm (PolarisedDeformation.kp L) ∅ S b χ →
    ParahoricCharacterForms D (Q.ΔU C) S b χ ≤ ⨆ x, V x ⊓ ParahoricCharacterForms D (Q.ΔU C) S b χ
variable {Q C}
def RankTwoUnitaryDatum.uc (𝒟 : RankTwoUnitaryDatum Q C) : DefiniteUnitaryDatum₂ 2 L := ⟨U2 C, Q.ΔU C, IntegralUnitaryLevel C, 𝒟.D, 𝒟.cls, 𝒟.fin, 𝒟.tors, 𝒟.X, 𝒟.V, 𝒟.stab, 𝒟.span⟩
abbrev sc {F : Type} [Field F] [NumberField F] : (FiniteAdeles₄ F)ˣ →* FiniteAdelicGL2 F := Matrix.GeneralLinearGroup.scalar (Fin 2)
variable (Q C)
structure Dec : Prop where
  fix : ∀ y : FiniteAdeles₄ L, C.c y = y ↔ y ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L).range
  inj : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L)
  all : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * sc z
  int : ∀ g ∈ IntegralUnitaryLevel C, ∃ d ∈ productLevelSubgroup fun v : TameTaylorWilesSystems.Pl K => SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∃ z, g.1 = bc K L d * sc z ∧
    ∀ w : TameTaylorWilesSystems.Pl L, Valued.v (z.val w) = 1
  unit : ∀ t : (FiniteAdeles₄ K)ˣ, (∀ v : TameTaylorWilesSystems.Pl K, Valued.v (t.val v) = 1) → ∃ z : (FiniteAdeles₄ L)ˣ,
    (∀ w : TameTaylorWilesSystems.Pl L, Valued.v (z.val w) = 1) ∧ UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L t.val = z.val * C.c z.val
  rat : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (z : Lˣ),
    g.1 = bc K L (Q.u d) * sc (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom z)
  pos : ∀ a : K, (a ≠ 0 ∧ ∀ φ : K →+* ℝ, 0 < φ a) ↔ ∃ d : Q.Dˣ, (Q.u d).val.det = algebraMap K (FiniteAdeles₄ K) a
  reducedNorm₂ : ∀ d : Q.Dˣ, ∃ a : K, (Q.u d).val.det = algebraMap K (FiniteAdeles₄ K) a
end
section
variable {K : Fld} [NumberField K] (Q : Quat K)
def jr (v : TameTaylorWilesSystems.Pl K) : Representation ℂ (Gv v 2) (FiniteAdelicGL2 K → ℂ) where
  toFun h := { toFun := SymplecticTransfer.rt (localToFiniteAdelicGL2 v h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp [SymplecticTransfer.rt]
  map_mul' g h := by ext f x; exact congrArg f (by rw [map_mul, mul_assoc])
def IwahoriOrMaximalLevel (V : Set (TameTaylorWilesSystems.Pl K)) (v : TameTaylorWilesSystems.Pl K) : Subgroup (Gv v 2) := if v ∈ V then TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 else Kx v 2
def IsQuaternionicFormOfLevel (V : Set (TameTaylorWilesSystems.Pl K)) (f : FiniteAdelicGL2 K → ℂ) : Prop :=
  f ∈ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup (IwahoriOrMaximalLevel V)) ∧ ∀ t x, f (x * sc t) = f x
def IsHeckeEigenform₃ (f : FiniteAdelicGL2 K → ℂ) (v : TameTaylorWilesSystems.Pl K) (t : ℂ) : Prop := ∀ ϖ, Unif ϖ →
  hkR (jr v) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f = t • f
structure Soft : Prop where
  proj : ∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, f ≠ 0 → ∃ σ, Const Q.Γ σ ∧ ∃ p : (FiniteAdelicGL2 K → ℂ) →ₗ[ℂ] (FiniteAdelicGL2 K → ℂ), p f ≠ 0 ∧
    ∀ f' ∈ FormsOfOpenLevel Q.Γ ℂ, p f' ∈ σ ∧ ∀ g, p (SymplecticTransfer.rt g f') = SymplecticTransfer.rt g (p f')
  isotypic₂ : ∀ σ v ρ, Const Q.Γ σ → Loc σ v ρ → IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ
  glob : ∀ σ (ρ : ∀ v : TameTaylorWilesSystems.Pl K, AutomorphicComparison.Rp (Gv v 2)) (J : ∀ v : TameTaylorWilesSystems.Pl K, Subgroup (Gv v 2)), Const Q.Γ σ →
    (∀ v, Loc σ v (ρ v)) → Lev J → (∀ v, AutomorphicRepresentationsGL.Fixes (ρ v) (J v)) → σ ⊓ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup J) ≠ ⊥
end
def ForallCMPairs (p : ∀ (K L : Fld) [NumberField K] [NumberField L] [IsCMField L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Fld) [NumberField K] [NumberField L] [IsCMField L] [Algebra K L], IsChainCMExtension K L → p K L
def QDec : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L), Dec Q C ∧ Soft Q
def UnitaryDatumGaloisRepsExist : Prop := ∃ C₀ : ℕ, ForallCMPairs fun K L _ _ _ _ => ∃ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C),
  ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), PolarisedDeformation.Lrg C₀ l L → ∃ r : 𝒟.uc.X → Rep 2 (Ol l),
    IsGal 𝒟.uc ι r ∧ Det 𝒟.uc ι r ∧ ∀ ρb : Rep 2 (kl l), PolarisedDeformation.Big L ρb →
      (∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) → Cris 𝒟.uc r ρb
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting.T
def LocalIsotypicFunctionSpaces : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (Γ : Type) [Group Γ]
  (i : Gv v 2 →* Γ) (T : Representation ℂ (Gv v 2) (Γ → ℂ)) (W : Submodule ℂ (Γ → ℂ)) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)),
  (∀ h f, T h f = SymplecticTransfer.rt (i h) f) → ρ.Good → QuaternionJacquetLanglands.IsIsotypic₂ i W ρ → TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 = AutomorphicRepresentationsGL.Iw v 2 ∧ Kx v 2 = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧
  (W ⊓ Iso T (Kx v 2) 1 ≠ ⊥ → ρ.Sph) ∧ (W ⊓ Iso T (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 ≠ ⊥ → AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw v 2)) ∧
  (ρ.Sph → (AutomorphicTensorProduct.sat ρ).card = 2 ∧ ∀ ϖ, Unif ϖ → ∀ f ∈ W ⊓ Iso T (Kx v 2) 1,
    hkR T (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f =
      ((((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ)) * (AutomorphicTensorProduct.sat ρ).sum) • f ∧
    T (diagonalPowerOnSet ϖ Finset.univ) f = (AutomorphicTensorProduct.sat ρ).prod • f)
end RankTwoModularityLifting.T
end
end
