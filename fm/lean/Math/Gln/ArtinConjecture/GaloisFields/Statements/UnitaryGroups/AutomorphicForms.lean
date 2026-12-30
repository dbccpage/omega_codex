import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Complex
namespace ArtinGalois.UGrpF

section blocks
variable {A : Type} [CommRing A] {N : ℕ}

def BlockDiagonalLevi (β : Fin N → ℕ) (A : Type) [CommRing A] : Subgroup (GL (Fin N) A) where
  carrier := {g | (∀ a b, β a ≠ β b → g.val a b = 0) ∧ (∀ a b, β a ≠ β b → (g⁻¹).val a b = 0)}
  one_mem' := ⟨fun a b h => by simp [one_apply, show a ≠ b from fun e => h (e ▸ rfl)],
    fun a b h => by simp [one_apply, show a ≠ b from fun e => h (e ▸ rfl)]⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun a b h => ?_, fun a b h => ?_⟩
    · simp only [Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : β a = β c
      · rw [hy.1 c b (hc ▸ h), mul_zero]
      · rw [hx.1 a c hc, zero_mul]
    · simp only [_root_.mul_inv_rev, Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : β a = β c
      · rw [hx.2 c b (hc ▸ h), mul_zero]
      · rw [hy.2 a c hc, zero_mul]
  inv_mem' {x} hx := ⟨hx.2, by simpa using hx.1⟩

def blockDiagonalElement (β : Fin N → ℕ) (B i : ℕ) (t : Aˣ) : GL (Fin N) A :=
  SymplecticTransfer.dg fun a => if β a = B ∧ ((Finset.univ.filter fun c : Fin N => β c = B ∧ c < a).card < i) then t else 1

theorem diaB_mem_levGL (β : Fin N → ℕ) (B i : ℕ) (t : Aˣ) : blockDiagonalElement β B i t ∈ BlockDiagonalLevi β A := by
  refine ⟨fun a b h => ?_, fun a b h => ?_⟩
  · simp [blockDiagonalElement, SymplecticTransfer.dg, diagonal_apply_ne _ (show a ≠ b from fun e => h (e ▸ rfl))]
  · simp [blockDiagonalElement, SymplecticTransfer.dg, diagonal_apply_ne _ (show a ≠ b from fun e => h (e ▸ rfl))]
end blocks

variable (Kp : Type) [Field Kp] [NumberField Kp]

structure AdelicGroupData where
  H : Type
  [grp : Group H]
  [top : TopologicalSpace H]
  [mea : MeasurableSpace H]
  N : ℕ
  β : Fin N → ℕ
  Γ : Subgroup H
  𝒩 : Set (Subgroup H)
  split : Set (RamanujanSelberg.Pl Kp)
  jS : (v : RamanujanSelberg.Pl Kp) → BlockDiagonalLevi β (v.adicCompletion Kp) → H
  LocalSubgroup₂ : RamanujanSelberg.Pl Kp → Subgroup H

attribute [instance] AdelicGroupData.grp AdelicGroupData.top AdelicGroupData.mea

variable {Kp}
namespace AdelicGroupData
variable (D : AdelicGroupData Kp)

def IsCusp (σ : Submodule ℂ (D.H → ℂ)) : Prop :=
  ∃ (μ : Measure D.H) (F : Set D.H), μ.IsHaarMeasure ∧ IsFundamentalDomain D.Γ F μ ∧ SymplecticTransfer.CuspRep D.Γ D.𝒩 μ F σ

def Cusp : Type := {σ : Submodule ℂ (D.H → ℂ) // D.IsCusp σ}

def SphAt (σ : Submodule ℂ (D.H → ℂ)) (v : RamanujanSelberg.Pl Kp) : Prop :=
  ∃ φ ∈ σ, φ ≠ 0 ∧ ∀ k ∈ D.LocalSubgroup₂ v, SymplecticTransfer.rt k φ = φ

def SphInert (σ : Submodule ℂ (D.H → ℂ)) : Prop := ∀ v, v ∉ D.split → D.SphAt σ v

def LeviIntegralPoints₂ (v : RamanujanSelberg.Pl Kp) : Subgroup (BlockDiagonalLevi D.β (v.adicCompletion Kp)) :=
  (RamanujanSelberg.KO v D.N).subgroupOf _

def hecke (v : RamanujanSelberg.Pl Kp) (t : BlockDiagonalLevi D.β (v.adicCompletion Kp)) (φ : D.H → ℂ) (g : D.H) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (D.LeviIntegralPoints₂ v) (t : _ ⧸ D.LeviIntegralPoints₂ v), φ (g * D.jS v h.out)

def Sat (v : RamanujanSelberg.Pl Kp) (φ : D.H → ℂ) (a : Multiset ℂ) : Prop :=
  ∃ aB : ℕ → Multiset ℂ, a = ∑ B ∈ Finset.univ.image D.β, aB B ∧
    (∀ B, (aB B).card = (Finset.univ.filter fun c => D.β c = B).card) ∧
    (∀ k ∈ D.LeviIntegralPoints₂ v, ∀ g, φ (g * D.jS v k) = φ g) ∧
    ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ B i, i ≤ (aB B).card → ∀ g,
      D.hecke v ⟨blockDiagonalElement D.β B i ϖ, diaB_mem_levGL _ _ _ _⟩ φ g =
        √(RamanujanSelberg.q v) ^ (i * ((aB B).card - i)) * (aB B).esymm i * φ g

def SatRep (σ : Submodule ℂ (D.H → ℂ)) (v : RamanujanSelberg.Pl Kp) (a : Multiset ℂ) : Prop := ∃ φ ∈ σ, φ ≠ 0 ∧ D.Sat v φ a
end AdelicGroupData

section infinite
variable {N : ℕ} {H : Type} [Group H]

def unitaryLieDerivative (j : unitaryGroup (Fin N) ℂ → H) (X : Matrix (Fin N) (Fin N) ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => open Classical in
    if h : (Matrix.isUnit_exp ((t : ℂ) • X)).unit.val ∈ unitaryGroup (Fin N) ℂ
      then φ (g * j ⟨_, h⟩) else 0) 0

def unitaryMatrixUnitDerivative (j : unitaryGroup (Fin N) ℂ → H) (a b : Fin N) (φ : H → ℂ) (g : H) : ℂ :=
  let E : Matrix (Fin N) (Fin N) ℂ := single a b 1
  unitaryLieDerivative j ((1 / 2 : ℂ) • (E - Eᴴ)) φ g + I * unitaryLieDerivative j ((-I / 2) • (E + Eᴴ)) φ g

def capelliU (j : unitaryGroup (Fin N) ℂ → H) (u : ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (σ.sign : ℤ) *
  (List.finRange N).foldr
    (fun b f x => unitaryMatrixUnitDerivative j (σ b) b f x + if σ b = b then (u + ((N : ℂ) - 1) / 2 - b.val) * f x else 0) φ g

def SmU (j : unitaryGroup (Fin N) ℂ → H) (φ : H → ℂ) : Prop :=
  ∀ g, ∃ Φ : (Fin N → Fin N → ℂ) → ℂ, ContDiff ℝ ⊤ Φ ∧ ∀ u : unitaryGroup (Fin N) ℂ, φ (g * j u) = Φ fun a b => u.val a b

def HasUnitaryInfinitesimalCharacter₂ (j : unitaryGroup (Fin N) ℂ → H) (φ : H → ℂ) (l : Multiset ℂ) : Prop := l.card = N ∧ SmU j φ ∧
  ∀ u g, capelliU j u φ g = (l.map (u + ·)).prod * φ g

def complexLieDerivative (j : GL (Fin N) ℂ → H) (X : Matrix (Fin N) (Fin N) ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : ℂ) • X)).unit)) 0
def dEC (j : GL (Fin N) ℂ → H) (a b : Fin N) (φ : H → ℂ) (g : H) : ℂ :=
  (complexLieDerivative j (single a b 1) φ g - I * complexLieDerivative j (single a b I) φ g) / 2
def capelliC (j : GL (Fin N) ℂ → H) (u : ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (σ.sign : ℤ) *
  (List.finRange N).foldr
    (fun b f x => dEC j (σ b) b f x + if σ b = b then (u + ((N : ℂ) - 1) / 2 - b.val) * f x else 0) φ g
def SmC (j : GL (Fin N) ℂ → H) (φ : H → ℂ) : Prop :=
  ∀ g, ∃ Φ : (Fin N → Fin N → ℂ) → ℂ, ContDiffOn ℝ ⊤ Φ {x | (Matrix.of x).det ≠ 0} ∧
    ∀ h : GL (Fin N) ℂ, φ (g * j h) = Φ h.val
def HasComplexInfinitesimalCharacter (j : GL (Fin N) ℂ → H) (φ : H → ℂ) (l : Multiset ℂ) : Prop := l.card = N ∧ SmC j φ ∧
  ∀ u g, capelliC j u φ g = (l.map (u + ·)).prod * φ g
end infinite

section matching
variable {K : Type} [Field K] [NumberField K]

structure Inf (D : AdelicGroupData Kp) where
  jR : {w : InfinitePlace Kp // w.IsReal} → unitaryGroup (Fin D.N) ℂ → D.H
  τR : {w : InfinitePlace Kp // w.IsReal} → K →+* ℂ
  complexPlaceEmbedding₃ : {w : InfinitePlace Kp // w.IsComplex} → GL (Fin D.N) ℂ → D.H
  τC : {w : InfinitePlace Kp // w.IsComplex} → K →+* ℂ

def InfOf (D : AdelicGroupData Kp) (I : Inf (K := K) D) (σ : Submodule ℂ (D.H → ℂ)) (P0 : RamanujanSelberg.Form K) : Prop :=
  (∃ φ ∈ σ, φ ≠ 0 ∧ (∀ w, SmU (I.jR w) φ) ∧ ∀ w, SmC (I.complexPlaceEmbedding₃ w) φ) ∧
  (∀ w l, RamanujanSelberg.HasInfinitesimalCharacter (I.τR w) P0.φ l → ∀ φ ∈ σ, SmU (I.jR w) φ → HasUnitaryInfinitesimalCharacter₂ (I.jR w) φ l) ∧
  (∀ w l, RamanujanSelberg.HasInfinitesimalCharacter (I.τC w) P0.φ l → ∀ φ ∈ σ, SmC (I.complexPlaceEmbedding₃ w) φ → HasComplexInfinitesimalCharacter (I.complexPlaceEmbedding₃ w) φ l) ∧
  ∀ w l, RamanujanSelberg.HasInfinitesimalCharacter ((starRingEnd ℂ).comp (I.τC w)) P0.φ l → ∀ φ ∈ σ, SmC (I.complexPlaceEmbedding₃ w) φ →
    HasComplexInfinitesimalCharacter (fun A => I.complexPlaceEmbedding₃ w (GeneralLinearGroup.map (starRingEnd ℂ) A)) φ l

def Match (D : AdelicGroupData Kp) (pw : RamanujanSelberg.Pl Kp → RamanujanSelberg.Pl K) (σ : Submodule ℂ (D.H → ℂ)) (P0 : RamanujanSelberg.Form K) : Prop :=
  ∀ᶠ v in cofinite, v ∈ D.split → ∃ a, RamanujanSelberg.Sat (pw v) P0.φ a ∧ D.SatRep σ v a
end matching
end ArtinGalois.UGrpF

namespace ArtinGalois.UGrpF
open ArtinGalois.UGrp IsDedekindDomain
section concrete
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))

def mA (g : UnitaryAdelicPoints₂ D) : Matrix (Fin n) (Fin n) (Q (A Kp) (algebraMap Kp (A Kp) D.d)) := (g : GL (Fin n) _).val

def coA (g : UnitaryAdelicPoints₂ D) : (Fin n → Fin n → A Kp × A Kp) × (Fin n → Fin n → A Kp × A Kp) :=
  (fun i j => ((mA D g i j).re, (mA D g i j).im), fun i j => ((mA D g⁻¹ i j).re, (mA D g⁻¹ i j).im))

def topA : TopologicalSpace (UnitaryAdelicPoints₂ D) := TopologicalSpace.induced (coA D) inferInstance

def herm (x y : Fin n → Q Kp D.d) : Q Kp D.d := ∑ i, ∑ j, star (x i) * D.H i j * y j

def perp (X : Set (Fin n → Q Kp D.d)) : Set (Fin n → Q Kp D.d) := {y | ∀ x ∈ X, herm D x y = 0}

def vA (x : Fin n → Q Kp D.d) : Fin n → Q (A Kp) (algebraMap Kp (A Kp) D.d) :=
  fun i => quadraticRingMap (algebraMap Kp (A Kp)) D.d (x i)

def adelicSpan₂ (X : Set (Fin n → Q Kp D.d)) : Submodule (Q (A Kp) (algebraMap Kp (A Kp) D.d))
    (Fin n → Q (A Kp) (algebraMap Kp (A Kp) D.d)) := Submodule.span _ (vA D '' X)

def IsoSub (X : Submodule (Q Kp D.d) (Fin n → Q Kp D.d)) : Prop := X ≠ ⊥ ∧ ∀ x ∈ X, ∀ y ∈ X, herm D x y = 0

def stabilizerUnipotentRadical (X : Submodule (Q Kp D.d) (Fin n → Q Kp D.d)) : Subgroup (UnitaryAdelicPoints₂ D) := Subgroup.closure
  {g | (∀ x ∈ X, mA D g *ᵥ vA D x = vA D x) ∧ (∀ y ∈ perp D X, mA D g *ᵥ vA D y - vA D y ∈ adelicSpan₂ D X) ∧
    ∀ z, mA D g *ᵥ z - z ∈ adelicSpan₂ D (perp D X)}

def Split (v : RamanujanSelberg.Pl Kp) : Prop := ∃ s : Kv v, s * s = pv v (algebraMap Kp (A Kp) D.d)

def sOf (v : RamanujanSelberg.Pl Kp) : Kv v := Classical.epsilon fun s : Kv v => s * s = pv v (algebraMap Kp (A Kp) D.d)

def prS (v : RamanujanSelberg.Pl Kp) (g : UnitaryLocalPoints D v) : Matrix (Fin n) (Fin n) (Kv v) :=
  fun i j => (ent D v g i j).re + (ent D v g i j).im * sOf D v

def jSv (v : RamanujanSelberg.Pl Kp) (B : GL (Fin n) (Kv v)) : UnitaryAdelicPoints₂ D := Classical.epsilon fun g : UnitaryAdelicPoints₂ D =>
  (∀ w, w ≠ v → loc D w g = 1) ∧ locInf D g = 1 ∧ prS D v (loc D v g) = B.val

def KOv (v : RamanujanSelberg.Pl Kp) : Subgroup (UnitaryAdelicPoints₂ D) := Subgroup.closure
  {g | (∀ w, w ≠ v → loc D w g = 1) ∧ locInf D g = 1 ∧ IsIntegralUnitaryPoint D v (loc D v g)}

def ud : AdelicGroupData Kp where
  H := UnitaryAdelicPoints₂ D
  top := topA D
  mea := @borel _ (topA D)
  N := n
  β := fun _ => 0
  Γ := (rat D).range
  𝒩 := {U | ∃ X, IsoSub D X ∧ U = stabilizerUnipotentRadical D X}
  split := {v | Split D v}
  jS v B := jSv D v ⟨B.1, (B⁻¹).1.1, by simp, by simp⟩
  LocalSubgroup₂ := KOv D

def entInf (g : UnitaryAdelicPoints₂ D) (w : InfinitePlace Kp) (i j : Fin n) : w.Completion × w.Completion :=
  (((locInf D g).1.val i j).re w, ((locInf D g).1.val i j).im w)

variable {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)

def Over (w : InfinitePlace Kp) (τ : K →+* ℂ) : Prop := ∀ x : Kp, τ (algebraMap Kp K x) = w.embedding x

def τOf (w : InfinitePlace Kp) : K →+* ℂ := Classical.epsilon (Over w)

def realPlaceInclusion (w : {w : InfinitePlace Kp // w.IsReal}) (u : unitaryGroup (Fin n) ℂ) : UnitaryAdelicPoints₂ D :=
  Classical.epsilon fun g : UnitaryAdelicPoints₂ D => (∀ v, loc D v g = 1) ∧
    (∀ w' : InfinitePlace Kp, w' ≠ w.1 → ∀ i j, entInf D g w' i j = ((1 : Matrix (Fin n) (Fin n) _) i j, 0)) ∧
    ∀ i j, ((InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (entInf D g w i j).1 : ℝ) : ℂ) +
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (entInf D g w i j).2 : ℝ) * τOf (K := K) w.1 E.δ =
        (u : Matrix (Fin n) (Fin n) ℂ) i j

def complexPlaceInclusion (w : {w : InfinitePlace Kp // w.IsComplex}) (B : GL (Fin n) ℂ) : UnitaryAdelicPoints₂ D :=
  Classical.epsilon fun g : UnitaryAdelicPoints₂ D => (∀ v, loc D v g = 1) ∧
    (∀ w' : InfinitePlace Kp, w' ≠ w.1 → ∀ i j, entInf D g w' i j = ((1 : Matrix (Fin n) (Fin n) _) i j, 0)) ∧
    ∀ i j, InfinitePlace.Completion.extensionEmbedding w.1 (entInf D g w i j).1 +
      InfinitePlace.Completion.extensionEmbedding w.1 (entInf D g w i j).2 * τOf (K := K) w.1 E.δ = B.val i j

def inf : Inf (K := K) (ud D) where
  jR := realPlaceInclusion D E
  τR w := τOf w.1
  complexPlaceEmbedding₃ := complexPlaceInclusion D E
  τC w := τOf w.1

def IsPlaceOfRoot (v : RamanujanSelberg.Pl Kp) (s : Kv v) (w : RamanujanSelberg.Pl K) : Prop :=
  ∀ (z : 𝓞 K) (x y : Kp), (z : K) = algebraMap Kp K x + algebraMap Kp K y * E.δ →
    (z ∈ w.asIdeal ↔ Valued.v ((x : Kv v) + (y : Kv v) * s) < 1)

def MatchE (σ : Submodule ℂ ((ud D).H → ℂ)) (P0 : RamanujanSelberg.Form K) : Prop :=
  ∀ᶠ v in cofinite, Split D v → ∀ w, IsPlaceOfRoot D E v (sOf D v) w → ∃ a, RamanujanSelberg.Sat w P0.φ a ∧ (ud D).SatRep σ v a

def IsConjugatePlaceUnderInvolution (w w' : RamanujanSelberg.Pl K) : Prop :=
  ∀ x y : 𝓞 K, (y : K) = E.c x → (x ∈ w.asIdeal ↔ y ∈ w'.asIdeal)

def IsRegularAlgebraicFormOfSetting (P0 : RamanujanSelberg.Form K) : Prop :=
  P0.n = n ∧ UnitaryTraceFormula.RegAlg P0 ∧
  (∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w P0.φ a ∧ ∀ w', IsConjugatePlaceUnderInvolution D E w w' → RamanujanSelberg.Sat w' P0.φ (a.map (·⁻¹))) ∧
  (∀ w, IsConjugatePlaceUnderInvolution D E w w → ∃ a, RamanujanSelberg.Sat w P0.φ a) ∧
  (∀ᶠ w in cofinite, IsConjugatePlaceUnderInvolution D E w w → ∀ a, RamanujanSelberg.Sat w P0.φ a → a.prod = 1) ∧
  ((∃ w : InfinitePlace Kp, w.IsReal) → ∃ (w : InfinitePlace Kp) (τ : K →+* ℂ) (l : Multiset ℂ), w.IsReal ∧
    Over w τ ∧ RamanujanSelberg.HasInfinitesimalCharacter τ P0.φ l ∧ ∀ x ∈ l, ∀ y ∈ l, x ≠ y → 2 ≤ ‖x - y‖)

def IsOddUnramifiedStandardSetting : Prop :=
  Odd n ∧ (∀ w : InfinitePlace K, w.IsComplex) ∧ D.H = 1 ∧
  ∀ 𝔓 : Ideal (𝓞 K), 𝔓.IsPrime → 𝔓 ≠ ⊥ → 𝔓.ramificationIdx (𝓞 Kp) = 1

def UnitaryDescentMultiplicityOne : Prop := IsOddUnramifiedStandardSetting (K := K) D → ∀ P0 : RamanujanSelberg.Form K, IsRegularAlgebraicFormOfSetting D E P0 →
  ∃ σ : Submodule ℂ ((ud D).H → ℂ), (ud D).IsCusp σ ∧ MatchE D E σ P0 ∧ InfOf (ud D) (inf D E) σ P0 ∧
    (ud D).SphInert σ ∧
    (∀ σ' : Submodule ℂ ((ud D).H → ℂ), (ud D).IsCusp σ' → MatchE D E σ' P0 → InfOf (ud D) (inf D E) σ' P0 →
      (ud D).SphInert σ' → σ' = σ) ∧
    ∀ v, Split D v → ∀ w a, IsPlaceOfRoot D E v (sOf D v) w → RamanujanSelberg.Sat w P0.φ a → (ud D).SatRep σ v a
end concrete
end ArtinGalois.UGrpF
