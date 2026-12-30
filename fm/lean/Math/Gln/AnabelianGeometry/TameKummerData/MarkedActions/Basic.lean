import Gln.AnabelianGeometry.TameKummerData.MarkedActionsRankTwo

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Ω : Type} [Field Ω]

def aIsTow (chi : G →* ℤ_[p]ˣ) (M : aMem p G Ω) (c : M.C.ι) (k : ℕ) (H' : Subgroup G)
    (ρ' ρ0' : G → (M.C.towerC p c k).End' p) : Prop :=
  H' ≤ M.H ∧ H'.FiniteIndex ∧ (∀ si ∈ H', (p : ℤ_[p]) ^ k ∣ (chi si : ℤ_[p]) - 1) ∧
  (M.C.towerC p c k).Marked chi H' ρ' ∧ (M.C.towerC p c k).Marked chi H' ρ0' ∧
  (∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
    M.C.towerEmb c k (ρ' si g) = M.ρ si (M.C.towerEmb c k g)) ∧
  (∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
    M.C.towerEmb c k (ρ0' si g) = M.ρ0 si (M.C.towerEmb c k g))

def towerMember (Lb : aLabels p G Ω) (M : aMem p G Ω) (c : M.C.ι) (k : ℕ) (H' : Subgroup G)
    (ρ' ρ0' : G → (M.C.towerC p c k).End' p) : aMem p G Ω :=
  ⟨M.C.towerC p c k, towerCuspLabels Lb M c k, H', ρ', ρ0'⟩

def actionsAgreeModSquare (M : aMem p G Ω) : Prop := S6Close M.C M.H M.ρ M.ρ0

def reachableActionPairs (chi : G →* ℤ_[p]ˣ) (Lb : aLabels p G Ω) (ρ ρ0 : G → twoFiniteCusps.End' p) : S6Class p G :=
  fun C H ρ' ρ0' => ∃ lab : C.ι → Ω, aReach chi Lb (aBase ρ ρ0) ⟨C, lab, H, ρ', ρ0'⟩

def aMatchedM {W0 : Type} [Field W0] [Algebra W0 Ω] (chi : G →* ℤ_[p]ˣ) (KD : cohomologyColimitData chi)
    (Fd : MField p Ω W0 KD.KK) (M : aMem p G Ω) : Prop :=
  ∀ D, aDatIs chi KD M.C M.lab M.H M.ρ D → MMatched Fd D

def aMatchedM0 {W0 : Type} [Field W0] [Algebra W0 Ω] (chi : G →* ℤ_[p]ˣ) (KD : cohomologyColimitData chi)
    (Fd : MField p Ω W0 KD.KK) (M : aMem p G Ω) : Prop :=
  ∀ D, aDatIs chi KD M.C M.lab M.H M.ρ0 D → MMatched Fd D

def aShape (p : ℕ) (P : Finset Ω) : Prop :=
  P.card ≤ 2 ∨ ∃ t ∈ P, 3 ≤ P.card ∧ ∀ x ∈ P, ∀ z : Ω, z ^ p = 1 → t + z * (x - t) ∈ P

def aSameOff {KK : Type} (D D' : MDatum Ω KK) : Prop :=
  D.P = D'.P ∧ ∀ w ∈ D.P, ∀ v ∈ D.P, w ≠ v → D.u w v = D'.u w v

end

end TameKummerData
