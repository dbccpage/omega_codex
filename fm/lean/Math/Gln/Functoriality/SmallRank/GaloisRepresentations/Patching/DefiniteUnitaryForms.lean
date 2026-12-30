import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
section
variable {a : ℕ} {K : Fld} [NumberField K] {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac (PolarisedDeformation.kp K) K ∅ a Γ U)
def tr (w : TameTaylorWilesSystems.Pl K) : Representation ℂ (Gv w a) (Γ → ℂ) where
  toFun h := { toFun := fun f x => f (x * D.i w h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]
def ParahoricCharacterForms (Δ : Subgroup Γ) (Q : Finset (TameTaylorWilesSystems.Pl K)) (b : TameTaylorWilesSystems.Pl K → Fin a → ℕ) (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ) :
    Submodule ℂ (Γ → ℂ) where
  carrier := {f | (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧
    ∀ u ∈ D.lev Q b, ∀ x, f (x * u) = (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u)) * f x}
  add_mem' h h' := ⟨fun δ d x => by simp [h.1 δ d, h'.1 δ d], fun u d x => by simp [h.2 u d, h'.2 u d, mul_add]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' c f h := ⟨fun δ d x => by simp [h.1 δ d], fun u d x => by simp [h.2 u d, mul_left_comm]⟩
end
structure DefiniteUnitaryDatum₂ (a : ℕ) (K : Fld) [NumberField K] : Type 1 where
  Γ : Type
  [grp : Group Γ]
  Δ : Subgroup Γ
  U : Subgroup Γ
  D : Fac (PolarisedDeformation.kp K) K ∅ a Γ U
  cls : ∃ X : Finset Γ, ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u
  fin : ∀ x, Finite ↥(U ⊓ Δ.map (MulAut.conj x).toMonoidHom)
  tors : ∀ δ ∈ Δ, ∀ p : ℕ, p.Prime → orderOf δ = p → (Gal (cyc p)).relIndex (Gal K) ≤ a
  X : Type
  V : X → Submodule ℂ (Γ → ℂ)
  stab : ∀ x w, Gd (PolarisedDeformation.kp K) ∅ w → ∀ h, ∀ f ∈ V x, tr D w h f ∈ V x
  span : ∀ Q b (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ), Adm (PolarisedDeformation.kp K) ∅ Q b χ →
    ParahoricCharacterForms D Δ Q b χ ≤ ⨆ x, V x ⊓ ParahoricCharacterForms D Δ Q b χ
attribute [instance] DefiniteUnitaryDatum₂.grp

variable {a : ℕ} {K : Fld} [NumberField K]
def DefiniteUnitaryDatum₂.OccursAtLevel₃ (𝒰 : DefiniteUnitaryDatum₂ a K) (Q : Finset (TameTaylorWilesSystems.Pl K)) (b : TameTaylorWilesSystems.Pl K → Fin a → ℕ) (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ)
    (x : 𝒰.X) : Prop := 𝒰.V x ⊓ ParahoricCharacterForms 𝒰.D 𝒰.Δ Q b χ ≠ ⊥
def DefiniteUnitaryDatum₂.OccursAtTameParahoricLevel (𝒰 : DefiniteUnitaryDatum₂ a K) (l : ℕ) (x : 𝒰.X) : Prop := ∃ Q b χ, Adm (PolarisedDeformation.kp K) ∅ Q b χ ∧
  (∀ w ∈ Q, ∀ P, Ov w P → (l : Zb) ∉ P) ∧ 𝒰.OccursAtLevel₃ Q b χ x
abbrev iwahoriLevelType (K : Fld) (a : ℕ) : TameTaylorWilesSystems.Pl K → Fin a → ℕ := fun _ i => i.val

variable {l : ℕ} [Fact l.Prime]
structure IsGal (𝒰 : DefiniteUnitaryDatum₂ a K) (ι : Ql l ≃+* ℂ) (r : 𝒰.X → Rep a (Ol l)) : Prop where
  cont : ∀ x, 𝒰.OccursAtTameParahoricLevel l x → IsRep (Gal K) (r x)
  pol : ∀ x, 𝒰.OccursAtTameParahoricLevel l x → PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen (r x))
  inert : ∀ x P, 𝒰.OccursAtTameParahoricLevel l x → P.IsMaximal → (l : Zb) ∉ P → ¬ PolarisedDeformation.Spl K P → Unram K P (r x)
  sph : ∀ x w P, 𝒰.OccursAtTameParahoricLevel l x → Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w a) 1 ≠ ⊥ → Unram K P (r x) ∧
    ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w a) 1,
      hkR (tr 𝒰.D w) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = ι (gen (r x) φ⁻¹).val.trace • f
  ps : ∀ x w P ϖ (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → ℂ) (u : ℕ → ℂ), 𝒰.OccursAtTameParahoricLevel l x →
    Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P → Unif ϖ → Monotone b → (∀ j, IsTameChar w (χ j)) →
    (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Par w b) (chB w b χ) ≠ ⊥ →
    ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩), f ≠ 0 →
    (∀ j ≤ a, u j ≠ 0 ∧ hkR (tr 𝒰.D w) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a)
      (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) →
    PSg w P (r x) ϖ (fun i y => ι.symm (χ ⟨b i, hb i⟩ y))
      fun i => ι.symm ((Ideal.absNorm w.asIdeal : ℂ) ^ i.val * u (i + 1) / u i)
def Cris (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) (ρb : Rep a (kl l)) : Prop :=
  ∀ x, 𝒰.OccursAtTameParahoricLevel l x → ∀ σ ∈ Lifts (Gal K) ρb, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (r x)) →
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ

structure Triv (Q : Finset (TameTaylorWilesSystems.Pl K)) (ρb : Rep a (kl l)) : Prop where
  gd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w
  ap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w'
  ne : ∀ w ∈ Q, ∀ P, Ov w P → (l : Zb) ∉ P
  q : ∀ w ∈ Q, ∀ P, Ov w P → loc K P ≤ Gal (cyc (l ^ 2))
  triv : ∀ w ∈ Q, ∀ P, Ov w P → ∀ g ∈ loc K P, ρb g = 1
structure Tgt (Q : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep a (Ol l)) : Prop where
  rep : IsRep (Gal K) R
  pol : PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen R)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
    (∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P' P) → Unram K P R
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P R
  uni : ∀ w ∈ Q, ∀ P, Ov w P → (∀ g ∈ Ine P ⊓ Gal K, ((gen R g).val - 1) ^ a = 0) ∧
    (a = 2 ∨ ∃ g ∈ Ine P ⊓ Gal K, ((gen R g).val - 1) ^ (a - 1) ≠ 0)

def IwahoriLevelLifting₂ : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) (Q : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep a (Ol l)) (x₀ : 𝒰.X),
  0 < a → PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.Lrg C l K → IsGal 𝒰 ι r → Cris 𝒰 r (red R) → PolarisedDeformation.Big K (red R) →
  Triv Q (red R) → Tgt Q R → 𝒰.OccursAtLevel₃ Q (iwahoriLevelType K a) 1 x₀ → HasSameResidualTraces K (red R) (r x₀) →
  ∃ x, 𝒰.OccursAtLevel₃ Q (iwahoriLevelType K a) 1 x ∧ AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (r x))
def CharacterChangeCongruence : Prop := ∀ (a l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) Q b (χ χ' : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ) (x : 𝒰.X),
  PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.Lrg (a + 2) l K → IsGal 𝒰 ι r → Adm (PolarisedDeformation.kp K) ∅ Q b χ → Adm (PolarisedDeformation.kp K) ∅ Q b χ' →
  (∀ w ∈ Q, ∀ P, Ov w P → (l : Zb) ∉ P) →
  (∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖ι.symm (χ w j y) - ι.symm (χ' w j y)‖ < 1) →
  𝒰.OccursAtLevel₃ Q b χ x → ∃ x', 𝒰.OccursAtLevel₃ Q b χ' x' ∧ HasSameResidualTraces K (red (r x)) (r x')
def IwahoriLevelMonotone : Prop := ∀ (a : ℕ) (K : Fld) [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ a K) (Q Q' : Finset (TameTaylorWilesSystems.Pl K)) (x : 𝒰.X),
  Q ⊆ Q' → 𝒰.OccursAtLevel₃ Q (iwahoriLevelType K a) 1 x → 𝒰.OccursAtLevel₃ Q' (iwahoriLevelType K a) 1 x
def AutomaticUnipotence : Prop := ∀ (a l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (P : Ideal Zb) (R : Rep a (Ol l)),
  l ≠ 2 → P.IsMaximal → (l : Zb) ∉ P → IsRep (loc K P) R →
  (∀ g ∈ loc K P, ∀ i j, ‖((gen R g).val - 1) i j‖ ≤ ‖(l : Ql l)‖) →
  ∀ g ∈ Ine P ⊓ Gal K, ((gen R g).val - 1) ^ a = 0
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing

noncomputable section
namespace RankTwoModularityLifting
def cb {ι : Type} {β : ι → Type} (Q : Finset ι) (f f' : ∀ i, β i) : ∀ i, β i := fun i => if i ∈ Q then f i else f' i
namespace T
def IharaAvoidanceRankTwo₂ : Prop := ∀ (l s q : ℕ) [Fact l.Prime] (E : Cf l) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin 2) (Fin 2) R.R), TameRingHypotheses q z n R Φ σ → (∀ j, n j = 1) → ∀ c, IsRegularTameRootsOfUnity q c →
  ∀ y ∈ PolarisedDeformation.V R (TypeIdealOfEigenvalues n (fun _ => 1) R σ), PolarisedDeformation.IharaAvoidanceHypotheses R (TypeIdealOfEigenvalues n (fun _ => 1) R σ) (PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ))) (2 ^ 2) y
def Core : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (Y : PolarisedDeformation.TameTypeData l a) (ρb : Rep a (kl l))
  (T : Finset (Ideal Zb)) (E : Cf l) (d : ℕ) (M₀ : Bool → PolarisedDeformation.HeckeModule E (Gal K) a (Fin d → OE E)) (σ : Rep a (Ol l)),
  PolarisedDeformation.Lrg C l K → Y.Ok K ∅ ρb → (∀ P ∈ Y.T, ∀ j, Y.n P j = 1) → Y.T ⊆ T → (∀ P ∈ T, P ∈ Y.U K ∨ (l : Zb) ∈ P) →
  RankTwoModularityLifting.LI.Res (PolarisedDeformation.kp K) K T E ρb → PolarisedDeformation.IsAdequateWithEigenvalues K E ρb → (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) →
  (∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E) → PolarisedDeformation.Sys (PolarisedDeformation.kp K) K T ρb (Y.S K) M₀ →
  PolarisedDeformation.GPt (PolarisedDeformation.kp K) K T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K true P σ) →
  (∀ P ∈ Y.T, a = 2 ∨ TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
  ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ true).r z))
def AutomorphicFormsComplexToAdic : Prop := ∀ (a l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒰 : DefiniteUnitaryDatum₂ a K)
  (r : 𝒰.X → Rep a (Ol l)) (T₀ : Finset (Ideal Zb)) (E : Cf l), IsGal 𝒰 ι r → PolarisedDeformation.Lrg (a + 2) l K →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P) →
  ∃ (D₀ : Fac (PolarisedDeformation.kp K) K T₀ a 𝒰.Γ 𝒰.U) (𝒜 : Aut D₀ 𝒰.Δ E fun _ => (1 : Matrix Unit Unit (OE E)))
    (e : 𝒜.X → 𝒰.X), (∀ x, 𝒜.r x = r (e x)) ∧ ∀ Q b (χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l),
      Adm (PolarisedDeformation.kp K) T₀ Q b χ → (∀ x, 𝒜.OccursAtLevel₂ Q b χ x → 𝒰.OccursAtTameParahoricLevel l (e x)) ∧
        (∀ x, 𝒜.OccursAtLevel₂ Q b χ x ↔ 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) (e x)) ∧
        ∀ y, 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) y → ∃ x, e x = y
def Up : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E₀ : Cf l) (F L : Fld) [NumberField L] (T₀ T : Finset (Ideal Zb))
  (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T₀ a Γ U) (n : Type) [Fintype n] [DecidableEq n]
  (τ₀ : Γ → Matrix n n (OE E₀)) (𝒜₀ : Aut D Δ E₀ τ₀) (Q : Finset (TameTaylorWilesSystems.Pl L)) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ), F ≤ L →
  (∀ w ∈ Q, Gd F T₀ w) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → PolarisedDeformation.GreenbergWilesCohomology.Out F T₀ P ∧ ∀ w ∈ Q, ¬ Ov w P) →
  ∃ D' : Fac F L T a Γ (D.lev Q b), ∀ (E : Cf l) (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E), E₀ ≤ E →
    Adm F T₀ Q b χ → ∃ (τ : Γ → Matrix n n (OE E)) (𝒜 : Aut D' Δ E τ) (e : 𝒜.X ≃ 𝒜₀.X),
      (∀ g i j, (τ g i j : Ql l) = ((∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹) : OE E) : Ql l) * τ₀ g i j) ∧
      (∀ x, 𝒜.r x = 𝒜₀.r (e x)) ∧ ∀ Q' b' (χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l), Adm F T Q' b' χ' →
        Disjoint Q Q' ∧ Adm F T₀ (Q ∪ Q') (cb Q b b') (cb Q (fun w j y => (χ w j y : Ql l)) χ') ∧
        ∀ x, 𝒜.OccursAtLevel₂ Q' b' χ' x ↔ 𝒜₀.OccursAtLevel₂ (Q ∪ Q') (cb Q b b') (cb Q (fun w j y => (χ w j y : Ql l)) χ') (e x)
def IwahoriInertiaDiagonal : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (n : Type) [Fintype n] [DecidableEq n]
  (τ : Γ → Matrix n n (OE E)) (𝒜 : Aut D Δ E τ) Q b (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l) (w : TameTaylorWilesSystems.Pl L)
  (P : Ideal Zb) (x : 𝒜.X), Adm F T Q b χ → w ∈ Q → Ov w P → (b w = fun i => i.val) →
  (∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ w i y ≠ χ w j y) → (∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) →
  Ideal.absNorm w.asIdeal ≡ 1 [MOD l] → 𝒜.OccursAtLevel₂ Q b χ x → ∃ X : GL (Fin a) (Ql l),
    ∀ g ∈ Ine P ⊓ Gal L, (cj X (gen (𝒜.r x)) g).val = Matrix.diagonal fun i => χ w i (rc w P g)
def Root : Prop := ∀ (a l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (P : Ideal Zb) (R : Rep a (Ol l)),
  P.IsMaximal → (l : Zb) ∉ P → IsRep (loc K P) R → (∀ g ∈ loc K P, red R g = 1) →
  (∀ g ∈ Ine P ⊓ Gal K, ∀ α, (gen R g).val.charpoly.IsRoot α → ∃ m : ℕ, α ^ l ^ m = 1) ∧
  ∀ τ k, GeneratesProLInertia l K P τ → ((gen R τ).val - 1) ^ k = 0 → ∀ g ∈ Ine P ⊓ Gal K, ((gen R g).val - 1) ^ k = 0
def Nil : Prop := ∀ (l a s : ℕ) [Fact l.Prime] (n : Fin s → ℕ) (σ : Matrix (Fin a) (Fin a) (Ql l)),
  (∀ j, n j = 1) → ∑ j, n j = a → ((σ - 1) ^ a = 0 → JordanTypeEquations n (fun _ => 1) σ ∧ ((σ - 1) ^ (a - 1) ≠ 0 → TameTaylorWilesSystems.Exact n σ)) ∧
  ((∀ α, σ.charpoly.IsRoot α → α = 1) → (σ - 1) ^ a = 0) ∧
  ∀ (α : Ql l) (m : ℕ), α ^ l ^ m = 1 → a + 1 < l → ‖α - 1‖ ^ a ≤ ‖(l : Ql l)‖ → α = 1
def G4 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (n : Type) [Fintype n]
  [DecidableEq n] (τ : Γ → Matrix n n (OE E)) (𝒜 : Aut D Δ E τ) Q b (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l)
  (w : TameTaylorWilesSystems.Pl L) (P : Ideal Zb) (x : 𝒜.X) (σ : Rep a (Ol l)), PolarisedDeformation.CM F L → FiniteDimensional ℚ_[l] E → a + 1 < l →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P) → Over E (Gal L) ρb → Irr (Gal L) ρb →
  Adm F T Q b χ → w ∈ Q → Ov w P → (b w = fun i => i.val) → (∀ j y, χ w j y = 1) →
  Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ 2] → (∀ g ∈ loc L P, ρb g = 1) → 𝒜.OccursAtLevel₂ Q b χ x → σ ∈ Lifts (Gal L) ρb →
  AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x)) → ∀ g ∈ Ine P ⊓ Gal L, ((gen σ g).val - 1) ^ a = 0
structure HasIwahoriTypeOver {l a : ℕ} [Fact l.Prime] {K : Fld} (Y : PolarisedDeformation.TameTypeData l a) (Q : Finset (TameTaylorWilesSystems.Pl K)) : Prop where
  one : ∀ P ∈ Y.T, ∀ j, Y.n P j = 1
  qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P
  qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P
def PatchingSystemsWithoutDivisionPlace : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E₀ : Cf l) (K : Fld) [NumberField K] (T₀ T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac (PolarisedDeformation.kp K) K T₀ a Γ U) (n : Type)
  [Fintype n] [DecidableEq n] (τ : Γ → Matrix n n (OE E₀)) (𝒜 : Aut D Δ E₀ τ) (Q : Finset (TameTaylorWilesSystems.Pl K))
  (Y : PolarisedDeformation.TameTypeData l a) (x₀ : 𝒜.X), FiniteDimensional ℚ_[l] E₀ → a + 1 < l → PolarisedDeformation.Cov l K T₀ ∅ → PolarisedDeformation.Cov l K T (Y.U K) →
  Y.T ⊆ T → Y.Ok K ∅ ρb → HasIwahoriTypeOver Y Q → Triv Q ρb →
  (∀ x Q' b χ, Adm (PolarisedDeformation.kp K) T₀ Q' b χ → 𝒜.OccursAtLevel₂ Q' b χ x → ∀ σ ∈ Lifts (Gal K) ρb,
    AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒜.r x)) → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) →
  𝒜.OccursAtLevel₂ Q (iwahoriLevelType K a) 1 x₀ → HasSameResidualTraces K ρb (𝒜.r x₀) →
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E, E₁ ≤ E → RankTwoModularityLifting.LI.Res (PolarisedDeformation.kp K) K T E ρb → PolarisedDeformation.IsAdequateWithEigenvalues K E ρb →
    ∃ (d : ℕ) (M₀ : Bool → PolarisedDeformation.HeckeModule E (Gal K) a (Fin d → OE E)), PolarisedDeformation.Sys (PolarisedDeformation.kp K) K T ρb (Y.S K) M₀ ∧
      ∀ z, ∃ x, 𝒜.OccursAtLevel₂ Q (iwahoriLevelType K a) 1 x ∧ AutomorphyLiftingStatement.Iso (Gal K) (gen ((M₀ true).r z)) (gen (𝒜.r x))
def TypesPlacesCoefficientFieldExist : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (Q : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep a (Ol l)),
  0 < a → PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.Lrg (a + 2) l K → PolarisedDeformation.Big K (red R) → Triv Q (red R) → Tgt Q R →
  ∃ (Y : PolarisedDeformation.TameTypeData l a) (T₀ T : Finset (Ideal Zb)), Y.Ok K ∅ (red R) ∧ HasIwahoriTypeOver Y Q ∧ PolarisedDeformation.Cov l K T₀ ∅ ∧
    PolarisedDeformation.Cov l K T (Y.U K) ∧ Y.T ⊆ T ∧ (∀ P ∈ T, P ∈ Y.U K ∨ (l : Zb) ∈ P) ∧
    PolarisedDeformation.GPt (PolarisedDeformation.kp K) K T (red R) (Fin.elim0 : Fin 0 → Ideal Zb) R ∧
    ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ → ∃ E, E₁ ≤ E ∧ RankTwoModularityLifting.LI.Res (PolarisedDeformation.kp K) K T E (red R) ∧
      PolarisedDeformation.IsAdequateWithEigenvalues K E (red R) ∧ (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) ∧ ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E
end T
end RankTwoModularityLifting
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th3
set_option linter.unusedSectionVars false

namespace RankTwoModularityLifting.DefiniteUnitaryCore
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem IA_Jc_van_sq (hI : T.IharaAvoidanceRankTwo₂) {s q : ℕ} {E : Cf l} {z : OE E} {n : Fin s → ℕ} {R : CompleteNoetherianLocalAlgebra E}
    {Φ σ : Matrix (Fin a) (Fin a) R.R} (ha : a = 2) (ts : _root_.TameTaylorWilesSystems.TameRingHypotheses q z n R Φ σ) (h1 : ∀ j, n j = 1)
    {c : Fin s → OE E} (rc : _root_.TameTaylorWilesSystems.IsRegularTameRootsOfUnity q c) {y : Pt R} (hy : y ∈ V R (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) R σ)) :
    _root_.PolarisedDeformation.IharaAvoidanceHypotheses R (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) R σ) (van R (V R (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c R σ))) (a ^ 2) y := by
  subst ha; exact hI l s q E z n R Φ σ ts h1 c rc y hy

theorem loc_Y' (hI : T.IharaAvoidanceRankTwo₂) (hTG : _root_.TameTaylorWilesSystems.T.TameGal) (hTD : _root_.TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : _root_.TameTaylorWilesSystems.T.Chi)
    (hIA : _root_.TameTaylorWilesSystems.T.ParahoricIharaAvoidance) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld}
    (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)} {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hT : P ∈ Y.T) (hla : a < l)
    (ov : Over E (loc K P) ρb) (c : Fin (Y.s P) → OE E) (hc : ∀ j, (c j : Ql l) = Y.c P j)
    (h1 : ∀ j, Y.n P j = 1) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R), LocalLiftingData₂ K Y P ρb Rv ρv Jf Jt Ix It (a ^ 2) ∧
      ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K true P σ' →
        (a = 2 ∨ _root_.TameTaylorWilesSystems.Exact (Y.n P) (gen σ' (Y.τ P)).val) → _root_.PolarisedDeformation.IharaAvoidanceHypotheses Rv It Ix (a ^ 2) x := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have : NumberField K := ⟨⟩
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  have hτ := hY.gen P hT
  have hτl : Y.τ P ∈ loc K P := th3.mem_loc_of_mem_inertia₂ hτ.1
  have tu := tame_univ hTG ⟨fK, hP, hl⟩ fE hτ hφ ov (hY.triv P hT) u
  have ts : _root_.TameTaylorWilesSystems.TameRingHypotheses (_root_.TameTaylorWilesSystems.residueFieldCard₃ K P) (1 : OE E) (Y.n P) Rv (ρv φ).val (ρv (Y.τ P)).val :=
    ⟨fE, hla, q_mod fK hP hl (hY.q P hT), isUnit_one, hY.sum P hT, tu⟩
  have rc : _root_.TameTaylorWilesSystems.IsRegularTameRootsOfUnity (_root_.TameTaylorWilesSystems.residueFieldCard₃ K P) c := ⟨fun j j' e => hY.inj P hT (by rw [← hc, ← hc, e]),
    fun j => ⟨Subtype.ext (by rw [SubmonoidClass.coe_pow, hc]; exact (hY.root P hT j).1),
      LocalLiftingRing.mem_lam.2 (by rw [AddSubgroupClass.coe_sub, hc, OneMemClass.coe_one]; exact (hY.root P hT j).2)⟩⟩
  set σ := (ρv (Y.τ P)).val
  set n := Y.n P
  have hm : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → σ.map x = (gen σ' (Y.τ P)).val :=
    fun x σ' hx => congrArg Units.val (hx _ hτl)
  have e1 : (fun j => ((1 : OE E) : Ql l)) = fun (_ : Fin (Y.s P)) => (1 : Ql l) := by
    funext j; exact OneMemClass.coe_one _
  have hcc : (fun j => (c j : Ql l)) = Y.c P := funext hc
  have hV : V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) = V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := V_van _
  have hkc := hTD l a (Y.s P) _ E 1 n Rv _ σ ts c fun j => (rc.2 j).2
  have hk1 := hTD l a (Y.s P) _ E 1 n Rv _ σ ts (fun _ => 1) fun j => by simp
  obtain ⟨hG, -⟩ := hChi l a (Y.s P) _ E 1 n Rv _ σ ts c rc
  have hF : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K false P σ' →
      x ∈ V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, hcc]; exact hS.2 hT
  have hTr : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K true P σ' →
      x ∈ V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, e1]; exact hS.2 hT
  refine ⟨Rv, ρv, _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ, _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)),
    _root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, ⟨u, cuts_of hY false fK hP fE u.1 fun x σ' hx _ hS => hF x σ' hx hS,
    cuts_of hY true fK hP fE u.1 fun x σ' hx _ hS => hTr x σ' hx hS,
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx),
    fun _ _ hJ _ => .inl hJ,
    (ca1.quotientKrullDim_antitone (sup_le_sup_right (ca1.le_van le_rfl) _)).trans hkc, hk1, quotientEllTorsionFree_van _,
    fun x hx x' β hβ => ?_, fun x σ' hx hS => (show x ∈ V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) by rw [hV]; exact hF x σ' hx hS),
    fun _ => (show IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))) by rw [hV]; exact hG),
    fun x σ' hx hS hE => hIA l a (Y.s P) _ E 1 n Rv _ σ ts c rc x (hTr x σ' hx hS)
      (by rw [hm x σ' hx]; exact hE hT), Nat.le_add_right _ _,
    fun _ _ _ _ => (show (V Rv (van Rv (V Rv (_root_.TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))).Nonempty by rw [hV]; exact hG.1)⟩,
    fun x σ' hx hS hE => ?_⟩
  · rw [hV] at hx ⊢
    rw [mem_V_Jc_iff_jordanTypeEquations] at hx ⊢
    have e := congrArg Units.val (hβ _ hτl)
    change σ.map x' = (β * Matrix.GeneralLinearGroup.map (x : Rv.R →+* Ql l) (ρv (Y.τ P)) * β⁻¹).val at e
    rw [e, Units.val_mul, Units.val_mul]
    exact jordanTypeEquations_conj β hx
  · rcases hE with h2 | h2
    · exact IA_Jc_van_sq hI h2 ts h1 rc (hTr x σ' hx hS)
    · exact hIA l a (Y.s P) _ E 1 n Rv _ σ ts c rc x (hTr x σ' hx hS) (by rw [hm x σ' hx]; exact h2)

theorem coreT {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (hCI : C.CopIrr) (hCF : C.CopFlat) {K : Fld}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep a (Rv P).R} {Jf Jt Ix It : ∀ P, Ideal (Rv P).R} {e : T → ℕ}
    (hLD : ∀ P : T, LocalLiftingData₂ K Y P.1 ρb (Rv P) (ρv P) (Jf P) (Jt P) (Ix P) (It P) (e P))
    {g h d : ℕ} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] R.R} {x : Fin g → R.R}
    {φ : PS E h →ₐ[OE E] R.R} {ψ : Bool → R.R →+* Matrix (Fin d) (Fin d) (PS E h)}
    (hcop : IsCop Rv g R f x) (hh : g + ∑ P, e P ≤ h) (hM : ∀ b, Mod R h d φ (ψ b))
    (hJf : loI f Jf ≤ RingHom.ker (ψ false)) (hJt : loI f Jt ≤ RingHom.ker (ψ true))
    (hcong : ∀ r i j, ψ true r i j - ψ false r i j ∈ maximalIdealExtension E (PS E h))
    {σ : Rep a (Ol l)} {y : Pt R}
    (hy : ∀ P : T, IsPt (loc K P.1) (ρv P) ((y.comp (f P) : (Rv P).R →ₐ[OE E] Ql l) : (Rv P).R →+* Ql l) σ)
    (hS : ∀ P : T, Y.S K true P.1 σ)
    (hia : ∀ P : T, _root_.PolarisedDeformation.IharaAvoidanceHypotheses (Rv P) (It P) (Ix P) (e P) (y.comp (f P))) :
    y ∈ V R (RingHom.ker (ψ true)) :=
  (C.suppL2 hCI hCF l E T Rv g R f x h d φ (ψ false) Jf Ix e fd hcop (hM false) hh hJf
    (fun P => (hLD P).boxF) fun P => ⟨(hLD P).kdF, (hLD P).tf, (hLD P).geometricallyIrreducible₂ ((hLD P).ne _ σ (hy P) (hS P))⟩).2
    (ψ true) Jt It (hM true) hJt (fun P => (hLD P).boxT) (fun P => (hLD P).kdT) hcong y hia

end RankTwoModularityLifting.DefiniteUnitaryCore
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace DefiniteUnitaryAutomorphy
variable {l a : ℕ} [Fact l.Prime] {Γ : Type} (ι : Ql l ≃+* ℂ)

instance i1 : RingHomInvPair (ι : Ql l →+* ℂ) (ι.symm : ℂ →+* Ql l) := .of_ringEquiv ι
instance i2 : RingHomInvPair (ι.symm : ℂ →+* Ql l) (ι : Ql l →+* ℂ) := .symm _ _

def Ψ : (Γ → Unit → Ql l) ≃ₛₗ[(ι : Ql l →+* ℂ)] (Γ → ℂ) where
  toFun f g := ι (f g ())
  invFun f g _ := ι.symm (f g)
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

def O : Submodule ℂ (Γ → ℂ) ≃o Submodule (Ql l) (Γ → Unit → Ql l) :=
  (Submodule.orderIsoMapComap (Ψ ι)).symm

theorem mem_O {S : Submodule ℂ (Γ → ℂ)} {f} : f ∈ O ι S ↔ Ψ ι f ∈ S := Iff.rfl

theorem O_ne {S S' : Submodule ℂ (Γ → ℂ)} : O ι S ⊓ O ι S' ≠ ⊥ ↔ S ⊓ S' ≠ ⊥ := by
  rw [← (O ι).map_inf, Ne, map_eq_bot_iff]

theorem tame_ι {A B : Type} [CommRing A] [CommRing B] (j : A ≃+* B) {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K}
    {χ : Fv w → A} (h : IsTameChar w χ) : IsTameChar w fun y => j (χ y) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩

theorem map_blockCharacter {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} (b : Fin a → ℕ) (χ : Fin a → Fv w → Ql l) :
    (fun g => ι (chB w b χ g)) = chB w b fun j y => ι (χ j y) := by
  funext g; simp [chB, map_prod]

variable {K : Fld} [NumberField K] [Group Γ] {U : Subgroup Γ} (D : Fac (PolarisedDeformation.kp K) K ∅ a Γ U)
  (T₀ : Finset (Ideal Zb))

theorem gd {w : TameTaylorWilesSystems.Pl K} (h : Gd (PolarisedDeformation.kp K) T₀ w) : Gd (PolarisedDeformation.kp K) ∅ w :=
  fun P hP => ⟨fun _ h' => absurd h' (Finset.notMem_empty _), (h P hP).2⟩

def fac : Fac (PolarisedDeformation.kp K) K T₀ a Γ U where
  i := D.i
  p := D.p
  pi w h := D.pi w (gd T₀ h)
  po w w' h h' := D.po w w' (gd T₀ h) (gd T₀ h')
  cm w h := D.cm w (gd T₀ h)
  pU w h := D.pU w (gd T₀ h)
  iU w h := D.iU w (gd T₀ h)

theorem tr_Ψ (w : TameTaylorWilesSystems.Pl K) (h : Gv w a) (f : Γ → Unit → Ql l) :
    Ψ ι ((fac D T₀).tr w (Ql l) Unit h f) = tr D w h (Ψ ι f) := rfl

theorem iso_iff (w : TameTaylorWilesSystems.Pl K) (H : Subgroup (Gv w a)) (ψ : Gv w a → Ql l) (f : Γ → Unit → Ql l) :
    f ∈ TameTaylorWilesSystems.Iso ((fac D T₀).tr w (Ql l) Unit) H ψ ↔ Ψ ι f ∈ TameTaylorWilesSystems.Iso (tr D w) H fun g => ι (ψ g) := by
  rw [S1.mem_Iso, S1.mem_Iso]
  refine forall₂_congr fun u _ => ?_
  rw [← (Ψ ι).injective.eq_iff, tr_Ψ, map_smulₛₗ]
  rfl

theorem iso_O (w : TameTaylorWilesSystems.Pl K) (H : Subgroup (Gv w a)) (ψ : Gv w a → Ql l) :
    TameTaylorWilesSystems.Iso ((fac D T₀).tr w (Ql l) Unit) H ψ = O ι (TameTaylorWilesSystems.Iso (tr D w) H fun g => ι (ψ g)) := by
  ext f; exact iso_iff ι D T₀ w H ψ f

theorem hecke_eigenvector_iff_map (w : TameTaylorWilesSystems.Pl K) (H H' : Subgroup (Gv w a)) (ψ : Gv w a → Ql l) (g : Gv w a)
    [Finite (H ⧸ cap H H' g)] (c : Ql l) (f : Γ → Unit → Ql l) :
    hkR ((fac D T₀).tr w (Ql l) Unit) H H' ψ g f = c • f ↔
      hkR (tr D w) H H' (fun g => ι (ψ g)) g (Ψ ι f) = ι c • Ψ ι f := by
  have h := S1.map_doubleCoset_hecke ι (tr D w) ((fac D T₀).tr w (Ql l) Unit) (Ψ ι).symm.toLinearMap
    (fun g y => by
      apply (Ψ ι).injective
      change Ψ ι ((Ψ ι).symm _) = Ψ ι ((fac D T₀).tr w (Ql l) Unit g ((Ψ ι).symm y))
      rw [tr_Ψ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
    H H' (fun g => ι (ψ g)) ψ (by simp) g (Ψ ι f)
  change (Ψ ι).symm _ = hkR _ _ _ _ _ ((Ψ ι).symm (Ψ ι f)) at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h, LinearEquiv.symm_apply_eq, map_smulₛₗ]
  rfl

theorem cd {Q : Finset (TameTaylorWilesSystems.Pl K)} {b : TameTaylorWilesSystems.Pl K → Fin a → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l}
    (hA : Adm (PolarisedDeformation.kp K) T₀ Q b χ) {u : Γ} (hu : u ∈ D.lev Q b) :
    (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u⁻¹)) * ∏ w ∈ Q, chB w (b w) (χ w) (D.p w u) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w hw => ?_
  have hp : D.p w u ∈ Par w (b w) := by
    have := (Subgroup.mem_inf.1 hu).2
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap] at this
    exact this w hw
  obtain ⟨h1, hm, -⟩ := (TameTaylorWilesSystems.finIdx _ w a (b w) (b w) 1).2.2 (Ql l) a (χ w) (hA.1 w hw).2.2.2
  rw [← hm _ (by simpa using inv_mem hp) _ hp, map_inv, inv_mul_cancel, h1]

theorem S_eq {Q : Finset (TameTaylorWilesSystems.Pl K)} {b : TameTaylorWilesSystems.Pl K → Fin a → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l}
    (hA : Adm (PolarisedDeformation.kp K) T₀ Q b χ) (Δ : Subgroup Γ) {τ : Γ → Matrix Unit Unit (Ql l)} (hτ : ∀ g, τ g = 1) :
    (fac D T₀).S Δ τ Q b χ = O ι (ParahoricCharacterForms D Δ Q b fun w j y => ι (χ w j y)) := by
  have e : ∀ (u : Γ) (x : Γ) (f : Γ → Unit → Ql l),
      ι (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u)) * ι (f x ()) =
        (∏ w ∈ Q, chB w (b w) (fun j y => ι (χ w j y)) (D.p w u)) * ι (f x ()) := fun u x f => by
    rw [map_prod]
    congr 1
    exact Finset.prod_congr rfl fun w _ => congrFun (map_blockCharacter ι (b w) (χ w)) _
  have hm : ∀ (c : Ql l) (u : Γ) (v : Unit → Ql l), (c • τ u) *ᵥ v = c • v := fun c u v => by
    rw [hτ, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext f
  rw [mem_O]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun δ hδ x => by simp [Ψ, h1 δ hδ x], fun u hu x => ?_⟩
    have h3 : ((∏ w ∈ Q, chB w (b w) (χ w) (D.p w u⁻¹)) • τ u) *ᵥ f (x * u) = f x := h2 u hu x
    rw [hm] at h3
    change ι (f (x * u) ()) = _ * ι (f x ())
    rw [← e u x f, ← map_mul, ← h3, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u)), cd D T₀ hA hu, one_mul]
  · intro hf
    obtain ⟨h1, h2⟩ : (∀ δ ∈ Δ, ∀ x, Ψ ι f (δ * x) = Ψ ι f x) ∧ ∀ u ∈ D.lev Q b, ∀ x, Ψ ι f (x * u) =
      (∏ w ∈ Q, chB w (b w) (fun j y => ι (χ w j y)) (D.p w u)) * Ψ ι f x := hf
    change (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ D.lev Q b, ∀ x,
      ((∏ w ∈ Q, chB w (b w) (χ w) (D.p w u⁻¹)) • τ u) *ᵥ f (x * u) = f x
    refine ⟨fun δ hδ x => funext fun _ => ι.injective (h1 δ hδ x), fun u hu x => ?_⟩
    have h4 : f (x * u) () = (∏ w ∈ Q, chB w (b w) (χ w) (D.p w u)) * f x () :=
      ι.injective (by rw [map_mul, e u x f]; exact h2 u hu x)
    rw [hm]
    funext t
    change _ * f (x * u) () = f x ()
    rw [h4, ← mul_assoc, cd D T₀ hA hu, one_mul]
end DefiniteUnitaryAutomorphy
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace DefiniteUnitaryAutomorphy
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) {𝒰 : DefiniteUnitaryDatum₂ a K}
  {T₀ : Finset (Ideal Zb)} {Q : Finset (TameTaylorWilesSystems.Pl K)} {b : TameTaylorWilesSystems.Pl K → Fin a → ℕ}
  {χ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → Ql l}

theorem small_U (𝒰 : DefiniteUnitaryDatum₂ a K) (E : Cf l) (hL : PolarisedDeformation.Lrg (a + 2) l K) : Small (OE E) 𝒰.Δ 𝒰.U := by
  refine ⟨𝒰.cls, fun x => ⟨UnitaryFormTowers.card_unit E fun hd => ?_, 𝒰.fin x⟩⟩
  have := 𝒰.fin x
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' l hd
  obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
  have ho : orderOf δ = l := by
    have h1 : orderOf (h : 𝒰.Γ) = l := by rw [Subgroup.orderOf_coe, hh]
    rw [← e] at h1
    rwa [orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective δ] at h1
  have h1 := 𝒰.tors δ hδ l Fact.out ho
  have h2 := A2.relIndex_cyc (l := l) (K := K) hL.2
  have := hL.1
  omega

theorem adm_ι (hA : Adm (PolarisedDeformation.kp K) T₀ Q b χ) : Adm (PolarisedDeformation.kp K) ∅ Q b fun w j y => ι (χ w j y) :=
  ⟨fun w hw => ⟨gd T₀ (hA.1 w hw).1, (hA.1 w hw).2.1, (hA.1 w hw).2.2.1,
    fun j => tame_ι ι ((hA.1 w hw).2.2.2 j)⟩, hA.2⟩

theorem occursAtTameParahoricLevel_of_occursAtLevel (hT : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P)
    (hA : Adm (PolarisedDeformation.kp K) T₀ Q b χ) {y : 𝒰.X} (hy : 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) y) : 𝒰.OccursAtTameParahoricLevel l y :=
  ⟨Q, b, _, adm_ι ι hA, fun w hw P hP => hT P hP.1 ((hA.1 w hw).1 P hP).1, hy⟩

theorem one_ι {w : TameTaylorWilesSystems.Pl K} : (fun g => ι ((1 : Gv w a → Ql l) g)) = 1 := by
  funext g; simp

theorem one_map (E : Cf l) : ((1 : Matrix Unit Unit (OE E)).map (↑) : Matrix Unit Unit (Ql l)) = 1 := by
  ext i j; simp

def aut (𝒰 : DefiniteUnitaryDatum₂ a K) (r : 𝒰.X → Rep a (Ol l)) (T₀ : Finset (Ideal Zb)) (E : Cf l) (h : IsGal 𝒰 ι r)
    (hL : PolarisedDeformation.Lrg (a + 2) l K) (hT : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P) :
    Aut (fac 𝒰.D T₀) 𝒰.Δ E fun _ => (1 : Matrix Unit Unit (OE E)) where
  X := {x // 𝒰.OccursAtTameParahoricLevel l x}
  V x := O ι (𝒰.V x.1)
  r x := r x.1
  rep := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm⟩
  inv _ _ _ _ := rfl
  small := small_U 𝒰 E hL
  stab x w hw g f hf := 𝒰.stab x.1 w (gd T₀ hw) g _ hf
  span Q b χ hA := by
    rw [S_eq ι 𝒰.D T₀ hA _ fun _ => one_map E]
    refine ((O ι).monotone (𝒰.span Q b _ (adm_ι ι hA))).trans ?_
    rw [(O ι).map_iSup]
    refine iSup_le fun x => ?_
    by_cases hx : 𝒰.OccursAtLevel₃ Q b (fun w j y => ι (χ w j y)) x
    · refine le_trans ?_ (le_iSup _ (⟨x, occursAtTameParahoricLevel_of_occursAtLevel ι hT hA hx⟩ : {x // 𝒰.OccursAtTameParahoricLevel l x}))
      rw [(O ι).map_inf]
    · rw [show 𝒰.V x ⊓ _ = ⊥ from not_not.1 hx, map_bot]
      exact bot_le
  cont x := h.cont x.1 x.2
  pol x := h.pol x.1 x.2
  inert x P hP hO hs := h.inert x.1 P x.2 hP (hT P hP hO) hs
  sph x w P hw hP hne := by
    rw [iso_O ι, one_ι] at hne
    obtain ⟨hu, hs⟩ := h.sph x.1 w P x.2 (gd T₀ hw) hP (hT P hP.1 (hw P hP).1) ((O_ne ι).1 hne)
    refine ⟨hu, fun ϖ φ hϖ hφ f hf => ?_⟩
    have := (TameTaylorWilesSystems.finIdx _ w a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a 1))).1
    rw [hecke_eigenvector_iff_map ι, one_ι]
    refine hs ϖ φ hϖ hφ (Ψ ι f) ⟨hf.1, ?_⟩
    have := (iso_iff ι 𝒰.D T₀ w _ 1 f).1 hf.2
    rwa [one_ι] at this
  ps x w P ϖ b hb χ u hw hP hϖ hm ht hd hne f hf hf0 hu := by
    rw [iso_O ι, map_blockCharacter] at hne
    have hf' := (iso_iff ι 𝒰.D T₀ w _ _ f).1 hf.2
    rw [map_blockCharacter] at hf'
    have := h.ps x.1 w P ϖ b hb (fun j y => ι (χ j y)) (fun j => ι (u j)) x.2 (gd T₀ hw) hP
      (hT P hP.1 (hw P hP).1) hϖ hm (fun j => tame_ι ι (ht j))
      (fun i j hij => by
        obtain ⟨y, hy, e⟩ := hd i j hij
        exact ⟨y, hy, fun e' => e (ι.injective e')⟩) ((O_ne ι).1 hne) (Ψ ι f) ⟨hf.1, hf'⟩
      (fun e => hf0 ((Ψ ι).injective (e.trans (map_zero _).symm)))
      (fun j hj => ⟨by simpa using (hu j hj).1, by
        have := (TameTaylorWilesSystems.finIdx _ w a (fun i => i.val) (fun i => i.val) (diagonalPowerOnSet ϖ (firstS a j))).1
        have := (hecke_eigenvector_iff_map ι 𝒰.D T₀ w _ _ _ _ _ f).1 (hu j hj).2
        rwa [map_blockCharacter] at this⟩)
    simpa [map_div₀] using this

end DefiniteUnitaryAutomorphy

end RankTwoModularityLifting
end
end
