import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W]
open MC
open scoped Classical

instance (𝔣 : Frame W n S) : ArtinSoluble.CA.IsCNL (OO 𝔣.Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) from {}

variable (𝔱) in
structure ZetaOperatorFamily where
  W₀ : Type
  [ring : CommRing W₀] [algZ : Algebra ℤ_[p] W₀] [coef : IsCoef p W₀] [alg : Algebra W₀ W] [fin : Module.Finite W₀ W]
  𝒪 : OrdTh D.E W₀
  J : Type
  𝔨 : J → GlobalChoices₂ D.B
  𝔬 : ∀ j, FieldChoices (𝔨 j) 𝔱.𝔫
attribute [instance] ZetaOperatorFamily.ring ZetaOperatorFamily.algZ ZetaOperatorFamily.coef ZetaOperatorFamily.alg ZetaOperatorFamily.fin

namespace ZetaOperatorFamily
variable (𝔷 : ZetaOperatorFamily 𝔱)

abbrev Kind : Type := Option 𝔷.J × Bool
def X (κ : 𝔷.Kind) : D.K.Lev := κ.1.elim (wildLev D.K) fun j => (𝔷.𝔬 j).X

def terms (c : ThetaCoefficientIndex D.K) (m : ℕ) : ThetaCoefficientIndex D.K := { @Classical.epsilon (ℕ → ThetaCoefficientIndex D.K) ⟨fun _ => c⟩ (ThetaCoefficientIndex.Terms { c with k := 0 }) m with k := c.k }

def op₀ (n : ℕ) (S : D.K.Lev) (c : ThetaCoefficientIndex D.K) : Option 𝔷.J → (𝔱.fr n S).Ops 𝔱.𝔫
  | some j => (𝔷.𝔬 j).patchedTheta.seq (𝔱.fr n S) (terms c)
  | none => 𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) c.S fun i a =>
      if c.k = 0 ∧ 𝔱.𝔫.limCl (terms c i.2).S (fun _ => a) / (terms c i.2).g ∈ (terms c i.2).U then 1 else 0

def op (n : ℕ) (S : D.K.Lev) (l : 𝔷.Kind × ThetaCoefficientIndex D.K) : (𝔱.fr n S).Ops 𝔱.𝔫 :=
  bif l.1.2 then fun i => dualOp (𝔷.op₀ n S l.2 l.1.1 i) else 𝔷.op₀ n S l.2 l.1.1

def Reg (S : D.K.Lev) (κ : 𝔷.Kind) (T : D.K.Lev) (N : Subgroup T.LevelClassGroup) : Prop :=
  ∀ (B : Type) [CommRing B] [ArtinSoluble.CA.IsCNL B] [IsDomain B] [CharZero B] (g : 𝕋 (OO W) D.K 0 →+* B) val (μ ν : 𝔸 B T.LevelClassGroup), IsLocalHom g →
    hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g → (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val → (∀ U a k, co μ U a k = val (𝔷.op 0 S (κ, ⟨T, U, a, k⟩))) →
    (∀ (U : OpenSubgroup T.LevelClassGroup) a k, N ≤ U → co (μ * ν) U a k = 0) → ∀ (U : OpenSubgroup T.LevelClassGroup) a k, N ≤ U → co ν U a k = 0

structure Ok (r : Bool) (S : D.K.Lev) (l : 𝔷.Kind × ThetaCoefficientIndex D.K) : Prop where
  le : 𝔷.X l.1 ⊔ S ≤ l.2.S
  reg : r → ∃ N ∈ [⊥, CommGroup.torsion l.2.S.LevelClassGroup], N ≤ l.2.U.toSubgroup ∧ 𝔷.Reg S l.1 l.2.S N
  letter : ∀ n, (𝔱.fr n S).IsLetter (𝔷.op n S l)

abbrev zetaAlphabet (r : Bool) (S : D.K.Lev) : LevelAlphabet 𝔱 S := ⟨{l // 𝔷.Ok r S l}, fun n l => 𝔷.op n S l.1, fun n l => l.2.letter n⟩

def free (n : ℕ) (S : D.K.Lev) : Set ((𝔱.fr n S).Ops 𝔱.𝔫) := 𝔷.op n S '' {l | (𝔷.X l.1 ⊔ S).DeepLE l.2.S ∧ CommGroup.torsion l.2.S.LevelClassGroup ≤ l.2.U.toSubgroup}

abbrev Units (n : ℕ) (S : D.K.Lev) : Type := 𝔷.Kind → (𝔸 (OO (𝔱.fr n S).Λ) (wildLev D.K).H)ˣ

variable {𝔷} {r : Bool} {k B : Type} [CommRing k] [CommRing B] [ArtinSoluble.CA.IsCNL B]

def IsMeas (φ : B →+* k) (κ : 𝔷.Kind) (T : D.K.Lev) (a : (𝔷.zetaAlphabet r S).L → k) {ι : Type} [Fintype ι] (x : ι → k) (μ : ι → 𝔸 B T.LevelClassGroup) : Prop :=
  ∀ U g j h, a ⟨(κ, ⟨T, U, g, j⟩), h⟩ = ∑ i, x i * φ (co (μ i) U g j)

def Times (u : 𝔷.Units n S) (g : C.𝕋₃ (OO W) D.K →+* k) (a a' c : (𝔷.zetaAlphabet r S).L → k) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : ArtinSoluble.CA.IsCNL B) (g₀ : C.𝕋₃ (OO W) D.K →+* B) (φ : B →+* k) (f : OO (𝔱.fr n S).Λ →+* B) (_ : IsLocalHom f),
    Function.Surjective g₀ ∧ Function.Injective φ ∧ φ.comp g₀ = g ∧ (∀ z, f z = g₀ (C.in₀ _ _ ((𝔱.fr n S).ι z))) ∧ ∀ κ T, ∃ (m : ℕ) (x x' : Fin m → k) (μ μ' : _),
      IsMeas φ κ T a x μ ∧ IsMeas φ κ T a' x' μ' ∧
      IsMeas φ κ T c (fun i : Fin m × Fin m => x i.1 * x' i.2) fun i => glob (wildLev D.K) T (measureRingMap f (u κ).1) * μ i.1 * μ' i.2

def IsProd {V : Type} [AddCommGroup V] [Module k V] (u : 𝔷.Units n S) (g : C.𝕋₃ (OO W) D.K →+* k) (ρ₁ : (𝔷.zetaAlphabet r S).L → V) (θ : (𝔷.zetaAlphabet r S).L → k) (ρ : (𝔷.zetaAlphabet r S).L → V) : Prop :=
  ∀ f : V →ₗ[k] k, Times u g (f ∘ ρ₁) θ (f ∘ ρ)

variable (u : 𝔷.Units n S) (C : Cut n)

def HasFace (b : ℕ) (s : Bool) : Prop := ∀ r (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (t : Test) M f, t = .ord ∨ b + 2 * D.b ≤ C.k → ν.OnFace (C.c + b) (𝔷.zetaAlphabet r S) C t s M f →
  M.Simple → t.ideal W n (C.c + b) S ≤ RingHom.ker M.g → ∃ g : C.𝕋₃ (OO W) D.K →+* M.k, g.comp (C.in₀ _ _).toRingHom = M.g ∧
    C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g ∧ ν.Splits C f g ∧ (∃ j, (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j) ∧
    ∀ θ, (𝔷.zetaAlphabet r S).Only (g.comp (C.in₂ _ _).toRingHom) θ →
      ∃ (m : ℕ) (ρ₁ ρ : (𝔷.zetaAlphabet r S).L → Module.End M.k (Fin (m + 1) → M.k)),
        (𝔷.zetaAlphabet r S).OccursInTower (t.tower C.k b S 𝔱) ⟨M.k, Fin (m + 1) → M.k, g.comp (C.in₁ _ _).toRingHom, ρ₁⟩ ∧ IsProd u g ρ₁ θ ρ ∧
        ∃ (N : Submodule M.k (Fin (m + 1) → M.k)) (π : _ →ₗ[M.k] M.V), N.map π = ⊤ ∧ ∀ l, ∀ x ∈ N, ρ l x ∈ N ∧ π (ρ l x) = M.ρ l (π x)

def KatzConst : Prop := ∀ s, ∃ c : StageIndex₂ → W, (u (none, s)).1 = algebraMap (OO (𝔱.fr n S).Λ) _ (ultraLimitHom _ (MvPowerSeries.C ∘ c))

structure IsUnits (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) : Prop where
  katz : KatzConst u
  face : ∀ s, HasFace u C b s
  prod : ∀ r x, Nice (Cond.locus { zero := {C.edge} } 𝔶 S) x 𝔶 → Times u ((gen x).comp (C.data₃ (OO W) D.K).toRingHom)
    ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c C.k) ((gen x).comp (C.constituentSubMap (OO W) D.K).toRingHom))
    ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c' C.k') ((gen x).comp (C.other (OO W) D.K).toRingHom)) ((𝔷.zetaAlphabet r S).val 𝔶 (gen x))

def IsBd (b : ℕ) (d : (𝔷.zetaAlphabet true S).L → (𝔷.zetaAlphabet true S).L →₀ C.𝕋₃ (OO W) D.K) : Prop :=
  ∀ o b' (M : GeometricPointModule (C.𝕋₃ (OO W) D.K) (𝔷.zetaAlphabet true S).L) val, o = true ∨ b' = b → ends₃ (OO W) C S ≤ RingHom.ker M.g →
    (𝔷.zetaAlphabet true S).Occurs o b' (M.on (M.g.comp (C.in₁ _ _).toRingHom) M.ρ) →
    (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (M.g.comp (C.in₂ _ _).toRingHom) val → IsProd u M.g M.ρ (val ∘ (𝔷.zetaAlphabet true S).op C.k') (subst d M.g M.ρ)

end ZetaOperatorFamily
end ArtinAllFields.EF.RankInduction₂.Purity₃
