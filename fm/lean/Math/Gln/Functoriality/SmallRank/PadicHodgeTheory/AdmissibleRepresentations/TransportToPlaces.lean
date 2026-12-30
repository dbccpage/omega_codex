import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs

open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PadicHodge
noncomputable section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def Ind (j : Qb →+* Ql l) (P : Ideal Zb) : Prop := ∀ x : Zb, x ∈ P ↔ ‖j x‖ < 1
def res (j : Qb →+* Ql l) : Γ l →* G :=
  letI := j.toAlgebra
  (AlgEquiv.restrictNormalHom Qb).comp
    ⟨⟨fun γ => γ.restrictScalars ℚ, rfl⟩, fun _ _ => rfl⟩

theorem res_spec (j : Qb →+* Ql l) (γ : Γ l) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

def localGaloisComap (j : Qb →+* Ql l) (k : Fld) (P : Ideal Zb) : Subgroup (Γ l) := (loc k P).comap (res j)
def localPullbackRep (j : Qb →+* Ql l) (ρ : Rep n (Ol l)) : LRep l n := fun γ => gen ρ (res j γ)
def Loc (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) : Prop :=
  FiniteDimensional ℚ k ∧ P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsRep (loc k P) ρ

def cris (n : ℕ) : LocPred n := fun l _ k P ρ =>
  Loc l k P ρ ∧ ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j ρ)
def sst (n : ℕ) : LocPred n := fun l _ k P ρ =>
  Loc l k P ρ ∧ ∀ j, Ind j P → SSt (localGaloisComap j k P) (localPullbackRep j ρ)
def deRhamWithHodgeTateWeights (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l))
    (M : (Qb →+* Ql l) → Multiset ℤ) : Prop :=
  Loc l k P ρ ∧ ∀ j, Ind j P → DeR (localGaloisComap j k P) (localPullbackRep j ρ) ∧ HasHT (localGaloisComap j k P) (localPullbackRep j ρ) 1 (M j)
def eta (n : ℕ) : LocPred n := fun l _ k P ρ =>
  deRhamWithHodgeTateWeights n l k P ρ fun _ => Finset.univ.val.map fun i : Fin n => (i.val : ℤ)
def wd (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l))
    (V : WeilDeligneTheory.WeilDeligneRep₂ k P (Ql l) n) : Prop :=
  Loc l k P ρ ∧ ∀ j, Ind j P →
    IsWeilDeligneRepOf (localGaloisComap j k P) (localPullbackRep j ρ) (fun γ => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (res j γ)) V.N
def spP (n : ℕ) : LocPred n := fun l _ k P ρ =>
  sst n l k P ρ ∧ eta n l k P ρ ∧ ∃ V V', wd l k P ρ V ∧ V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist
def sp (n : ℕ) : LocPred n := fun l _ k P ρ =>
  ((l : Zb) ∈ P ∧ spP n l k P ρ) ∨ ((l : Zb) ∉ P ∧ WeilDeligneTheory.sp l k P ρ)
def pct (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l)) (q : ℕ)
    (θ : G → (Ql l)ˣ) : Prop :=
  (∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ cris n l k' P ρ) ∧ eta n l k P ρ ∧
    ∃ (V : WeilDeligneTheory.WeilDeligneRep₂ k P (Ql l) n) (X : GL (Fin n) (Ql l)), wd l k P ρ V ∧ V.N = 0 ∧
      ∀ g : WeilDeligneTheory.WW k P, (g : G) ∈ Ine P → X.val * V.ρ g * X⁻¹.val =
        Matrix.diagonal fun i : Fin n => ((θ g ^ q ^ i.val : (Ql l)ˣ) : Ql l)
def hw (l : ℕ) [Fact l.Prime] (P : Ideal Zb) (χ : G → (Ol l)ˣ) (g : G) : ℤ :=
  let j := (Classical.epsilon fun j : Qb →+* Ql l => Ind j P).comp (g : Qb →+* Qb)
  Classical.epsilon fun a : ℤ => ∃ k : Fld, FiniteDimensional ℚ k ∧ ∀ k' : Fld, k ≤ k' →
    FiniteDimensional ℚ k' → HasHT (localGaloisComap j k' P) (localPullbackRep j (TensorProductLifting.dg (n := 1) fun _ => χ)) 1 {a}
def isHodgeTateAboveEll (k : Fld) (r : Rep n (Ql l)) : Prop :=
  ∀ j : Qb →+* Ql l, IsHodgeTateLocal ((Gal k).comap (res j)) fun γ => r (res j γ)
def ht (k : Fld) (r : Rep n (Ql l)) (τ : k →+* Ql l) : Multiset ℤ :=
  Classical.epsilon fun M => ∀ j : Qb →+* Ql l, (∀ a : k, j a = τ a) →
    HasHT ((Gal k).comap (res j)) (fun γ => r (res j γ)) 1 M

end
end PadicHodge
