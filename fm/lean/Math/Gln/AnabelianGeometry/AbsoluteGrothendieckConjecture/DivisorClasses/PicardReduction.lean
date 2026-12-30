import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceGluing.Statement

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus WW dm)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Cov
variable {k : Type} [Field k]
def IsKummerCover {X Y : Cv k} (i : X.F →ₐ[k] Y.F) (n : ℕ) (x : J X) (y : Y.F) : Prop := addOrderOf x = n ∧
  (∃ (f : X.F) (E : Dv k X.F), Rep x E ∧ IsDiv X f (n • E) ∧ y ^ n = i f) ∧
  IntermediateField.adjoin k (Set.range i ∪ {y}) = ⊤
def Deck {X Y : Cv k} (i : X.F →ₐ[k] Y.F) (y : Y.F) (ζ : k) (σ : RingAut Y.F) : Prop :=
  (∀ f : X.F, σ (i f) = i f) ∧ σ y = algebraMap k Y.F ζ * y
def CyclicCoversIsogenous (l : ℕ) [Fact l.Prime] {X X' : Cv k} (x : J X) (x' : J X') : Prop :=
  ∀ (n : ℕ) (Y Y' : Cv k) (i : X.F →ₐ[k] Y.F) (i' : X'.F →ₐ[k] Y'.F) (y : Y.F) (y' : Y'.F), 1 ≤ n →
    IsKummerCover i n x y → IsKummerCover i' n x' y' → ∃ (φ : J Y →+ J Y') (ψ : J Y' →+ J Y), Cor Y Y' φ ψ ∧
      Function.Bijective (RationalTateModuleMap l φ) ∧ ∀ (ζ : k) (σ : RingAut Y.F) (σ' : RingAut Y'.F),
        Deck i y ζ σ → Deck i' y' ζ σ' → φ.comp (aJ σ) = (aJ σ').comp φ
variable {G : Type} [Group G] [Fintype G]
def uJ {X : Cv k} (a : G →* RingAut X.F) (u : G → ℤ) : J X →+ J X := ∑ s : G, u s • aJ (a s)
def Idem (u : G → ℤ) (N : ℕ) : Prop := (∀ s t : G, u (t * s * t⁻¹) = u s) ∧ (∀ s : G, u s⁻¹ = u s) ∧
  ∀ s : G, ∑ t : G, u t * u (t⁻¹ * s) = N * u s
variable [CharZero k]
def formPullbackCoefficient {X : Cv k} (σ : RingAut X.F) (f : X.F) : X.F :=
  σ f * dx k X.F (σ (algebraMap (RatFunc k) X.F RatFunc.X))
def NewRegularForms {X : Cv k} (a : G →* RingAut X.F) (u : G → ℤ) (N : ℕ) : Set X.F :=
  {f | f ∈ WW (0 : Dv k X.F) ∧ ∑ s : G, (u s : X.F) * formPullbackCoefficient (a s) f = (N : X.F) * f}
def Bir (X : Cv k) (V : Set X.F) : Prop := (∀ P : Place k X.F, ∃ f ∈ V, f ≠ 0 ∧ formOrder₂ P f = 0) ∧
  IntermediateField.adjoin k {z | ∃ f ∈ V, ∃ g ∈ V, z = f / g} = ⊤ ∧ 4 ≤ dm k V
def Van {X : Cv k} (P : Place k X.F) (f : X.F) : Prop := f = 0 ∨ 0 < formOrder₂ P f
def Scn {X X' : Cv k} (V : Set X.F) (V' : Set X'.F) (A : X.F →ₗ[k] X'.F) : Prop := Set.BijOn A V V' ∧
  ∃ Z W : Set (Place k X.F), ¬ Z.Countable ∧ ¬ W.Countable ∧ ∀ z ∈ Z, ∀ w ∈ W, ∃ z' w' : Place k X'.F,
    ∀ f ∈ V, (Van z f ∧ Van w f) ↔ (Van z' (A f) ∧ Van w' (A f))
end Cov

structure CurveWithActionReduction (K : Type) [Field K] (q : ℕ) [Fact q.Prime] (G : Type) [Group G] where
  X : Cv K
  Y : Cv (Fb q)
  R : RankOneReductionValuation X Y
  a : G →* RingAut X.F
  XC : Cv ℂ_[q]
  ι : X.F →+* XC.F
  aC : G →* RingAut XC.F
  RC : RankOneReductionValuation XC Y
  ab : G →* RingAut Y.F
structure CurveWithActionReduction.Ok {K : Type} [Field K] [CharZero K] {q : ℕ} [Fact q.Prime] [Algebra K ℂ_[q]] {G : Type} [Group G]
    [Fintype G] (S : CurveWithActionReduction K q G) (j : K →+* Qb q) (g : ℕ) (u : G → ℤ) (N : ℕ) : Prop where
  gen : IsRiemannGenus K S.X.F g
  good : S.R.Good
  reg : S.R.Reg
  nrm : S.R.Nrm j
  lin : ∀ (s : G) (c : RatFunc K), S.a s (algebraMap (RatFunc K) S.X.F c) = algebraMap (RatFunc K) S.X.F c
  ext : IsConstExt K ℂ_[q] S.ι
  linC : ∀ (s : G) (c : RatFunc ℂ_[q]), S.aC s (algebraMap (RatFunc ℂ_[q]) S.XC.F c) = algebraMap (RatFunc ℂ_[q]) S.XC.F c
  eqv : ∀ (s : G) (f : S.X.F), S.aC s (S.ι f) = S.ι (S.a s f)
  bir : Bir S.X (NewRegularForms S.a u N)
  rk : {x : J S.X | x ∈ Tor S.X q ∧ uJ S.a u x = N • x}.ncard = q ^ (2 * dm K (NewRegularForms S.a u N))
  goodC : S.RC.Good
  regC : S.RC.Reg
  nrmC : ∀ c : ℂ_[q], algebraMap ℂ_[q] S.XC.F c ∈ S.RC.O ↔ ‖c‖ ≤ 1
  ovr : S.R.ReductionLiesOver S.RC S.ι (RingHom.id S.Y.F)
  red : ∀ s : G, S.R.Eqv (S.a s) (S.ab s) ∧ S.RC.Eqv (S.aC s) (S.ab s)
  ord : ∀ f : S.Y.F, IsRegularExactDifferential S.Y f → ∑ s : G, u s • KaehlerDifferential.D (Fb q) S.Y.F (S.ab s f) =
    N • KaehlerDifferential.D (Fb q) S.Y.F f → KaehlerDifferential.D (Fb q) S.Y.F f = 0
def GoodAt {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (j : K →+* Qb p) (X : Cv K) : Prop :=
  ∃ (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y), R.Good ∧ R.Reg ∧ R.Nrm j
def IsIsogenyMatchingTorsionIso (l : ℕ) [Fact l.Prime] {k : Type} [Field k] {G : Type} [Group G] {X X' : Cv k} (a : G →* RingAut X.F)
    (a' : G →* RingAut X'.F) (θ : AddCommGroup.torsion (J X) ≃+ AddCommGroup.torsion (J X')) : Prop :=
  (∀ (s : G) (x y : AddCommGroup.torsion (J X)), (y : J X) = aJ (a s) x → (θ y : J X') = aJ (a' s) (θ x)) ∧
    ∀ x : AddCommGroup.torsion (J X), CyclicCoversIsogenous l (x : J X) (θ x : J X')

def CoreStatement₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (l q p : ℕ) [Fact l.Prime] [Fact q.Prime]
    [Fact p.Prime] [Algebra (Kb k) ℂ_[q]] (j : Kb k →+* Qb q) (jp : Kb k →+* Qb p) (G : Type) [Group G] [Fintype G]
    (S S' : CurveWithActionReduction (Kb k) q G) (g N : ℕ) (u : G → ℤ)
    (θ : AddCommGroup.torsion (J S.X) ≃+ AddCommGroup.torsion (J S'.X)),
  (∀ c : Kb k, algebraMap (Kb k) ℂ_[q] c = algebraMap (Qb q) ℂ_[q] (j c)) →
  5 < q → q % 4 = 3 → q ≠ l → p ≠ q → p ≠ l → 0 < N → ¬ q ∣ N → orderOf (p : ZMod (q ^ 2)) = q * (q - 1) → 2 ≤ g →
  Idem u N → S.Ok j g u N → S'.Ok j g u N → GoodAt jp S.X → IsIsogenyMatchingTorsionIso l S.a S'.a θ →
  ∃ A : S.XC.F →ₗ[ℂ_[q]] S'.XC.F, Scn (NewRegularForms S.aC u N) (NewRegularForms S'.aC u N) A ∧
    ∀ (s : G), ∀ f ∈ NewRegularForms S.aC u N, A (formPullbackCoefficient (S.aC s) f) = formPullbackCoefficient (S'.aC s) (A f)
def CyclicUnramifiedCoverGoodReduction : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (p : ℕ) [Fact p.Prime] (X Z : Cv k)
    (Y : Cv (Fb p)) (R : RankOneReductionValuation X Y) (i : X.F →ₐ[k] Z.F) (n : ℕ) (x : J X) (y : Z.F), R.Good → R.Reg → ¬ p ∣ n →
  i (algebraMap (RatFunc k) X.F RatFunc.X) = algebraMap (RatFunc k) Z.F RatFunc.X → IsKummerCover i n x y →
  ∃ (Y' : Cv (Fb p)) (R' : RankOneReductionValuation Z Y') (b : Y.F →ₐ[Fb p] Y'.F), R'.Good ∧ R'.Reg ∧ R.ReductionLiesOver R' i.toRingHom b.toRingHom
def SecAuxiliaryStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X X' : Cv k) (V : Submodule k X.F)
    (V' : Submodule k X'.F) (A : X.F →ₗ[k] X'.F), (V : Set X.F) ⊆ WW (0 : Dv k X.F) →
  (V' : Set X'.F) ⊆ WW (0 : Dv k X'.F) → Bir X V → Bir X' V' → Scn (V : Set X.F) (V' : Set X'.F) A →
  ∃ β : X.F ≃ₐ[k] X'.F, ∀ f ∈ V, ∀ g ∈ V, β (f / g) = A f / A g
def PropIAll : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k) (m : ℕ)
    (z : Fin (m + 2) → k) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), Eps ε → Function.Injective z → IsEmbeddingOverBase k ι → AdicCharacterTraces.PropI l ε z ι
def PicardReductionStatement : Prop := Inputs → CyclicUnramifiedCoverGoodReduction → CoreStatement₂ → PropIAll

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
