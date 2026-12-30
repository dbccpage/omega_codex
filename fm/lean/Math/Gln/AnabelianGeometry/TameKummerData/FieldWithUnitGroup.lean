import Mathlib

open Classical

namespace TameKummerData

structure MField (p : ℕ) (Ω W0 KK : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK] where
  mu : Subgroup Ωˣ
  br : Ωˣ →* KK
  eq_one_iff_mem_mu : ∀ x : Ωˣ, br x = 1 ↔ x ∈ mu
  mu_le : ∀ x ∈ mu, ∃ r : W0, algebraMap W0 Ω r = (x : Ω)
  neg_one_mem : (-1 : Ωˣ) ∈ mu
  pow_inj : ∀ x ∈ mu, x ^ p = 1 → x = 1
  cyclo : ∀ k : ℕ, Irreducible (Polynomial.cyclotomic (p ^ k) W0)

structure MDatum (Ω KK : Type) where
  P : Finset Ω
  u : Ω → Ω → KK

section
variable {p : ℕ} {Ω W0 KK : Type} [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK]

def IsSymmetricUnitDatum (D : MDatum Ω KK) : Prop :=
  ∀ e ∈ D.P, ∀ f ∈ D.P, D.u e f = D.u f e

def MMatched (Fd : MField p Ω W0 KK) (D : MDatum Ω KK) : Prop :=
  ∀ w ∈ D.P, ∀ v ∈ D.P, ∀ h : v - w ≠ 0, D.u w v = Fd.br (Units.mk0 (v - w) h)

def MMatchedAt (Fd : MField p Ω W0 KK) (D : MDatum Ω KK) (c : Ω) : Prop :=
  ∀ d ∈ D.P, ∀ h : d - c ≠ 0, D.u d c = Fd.br (Units.mk0 (d - c) h)

def ThreePointsFourAlternatives (Fd : MField p Ω W0 KK) (D : MDatum Ω KK) : Prop :=
  ∀ e ∈ D.P, ∀ f ∈ D.P, ∀ g ∈ D.P, e ≠ f → e ≠ g → f ≠ g →
    (∃ (y : Ωˣ) (h : 1 - (y : Ω) ≠ 0),
        D.u e f / D.u g f = Fd.br y ∧ D.u e g / D.u f g = Fd.br (Units.mk0 (1 - (y : Ω)) h))
      ∨ D.u e g / D.u f g = 1 ∨ D.u e f / D.u g f = 1 ∨ D.u e f / D.u g f = D.u e g / D.u f g

def AtMostOnePointOrIndependentPair (W0 : Type) [Field W0] [Algebra W0 Ω] (D : MDatum Ω KK) (c : Ω) : Prop :=
  (D.P.erase c).card ≤ 1 ∨
    ∃ d ∈ D.P, ∃ d' ∈ D.P, d ≠ c ∧ d' ≠ c ∧ ∀ r : W0, d - c ≠ algebraMap W0 Ω r * (d' - c)

structure MIsTower (Fd : MField p Ω W0 KK) (D : MDatum Ω KK) (c : Ω) (T : ℕ → MDatum Ω KK) :
    Prop where
  base_P : ∀ w, w ∈ (T 0).P ↔ w + c ∈ D.P
  base_u : ∀ w ∈ (T 0).P, ∀ v ∈ (T 0).P, (T 0).u w v = D.u (w + c) (v + c)
  cusps : ∀ k w, w ∈ (T k).P ↔ w ^ (p ^ k) ∈ (T 0).P
  k1 : ∀ k, ∀ w ∈ (T k).P, ∀ h : w ≠ 0, (T k).u w 0 = Fd.br (Units.mk0 w h)
  k2 : ∀ k, ∀ w ∈ (T k).P, ∀ v ∈ (T k).P, w ≠ 0 → v ≠ 0 → w ≠ v → ∀ w' : Ω, w' ^ p = w →
    (T k).u w v = ∏ v' ∈ (T (k + 1)).P.filter (fun v' => v' ^ p = v), (T (k + 1)).u w' v'
  k3 : ∀ k, ∀ v ∈ (T k).P, ∀ v' ∈ (T k).P, v ≠ 0 → v ^ (p ^ k) = v' ^ (p ^ k) →
    ∀ h : v - v' ≠ 0, (T k).u v v' = Fd.br (Units.mk0 (v - v') h)

def MatchingAscendsTower (p : ℕ) (Ω W0 KK : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK] : Prop :=
  ∀ (Fd : MField p Ω W0 KK) (D : MDatum Ω KK) (c : Ω) (T : ℕ → MDatum Ω KK),
    c ∈ D.P → MIsTower Fd D c T → (∀ k, IsSymmetricUnitDatum (T k) ∧ ThreePointsFourAlternatives Fd (T k)) →
    MMatched Fd D → AtMostOnePointOrIndependentPair W0 D c → ∀ k, MMatched Fd (T k)

def UnitDataAgreeOnPoints (D D' : MDatum Ω KK) : Prop :=
  D.P = D'.P ∧ ∀ w ∈ D.P, ∀ v ∈ D.P, D.u w v = D'.u w v

structure MSystem (Fd : MField p Ω W0 KK) where
  Good : MDatum Ω KK → Prop
  tow : MDatum Ω KK → Ω → ℕ → MDatum Ω KK
  sym : ∀ D, Good D → IsSymmetricUnitDatum D
  tri : ∀ D, Good D → ThreePointsFourAlternatives Fd D
  tower : ∀ D c, Good D → c ∈ D.P → MMatchedAt Fd D c → MIsTower Fd D c (tow D c)
  good_tow : ∀ D c k, Good D → c ∈ D.P → MMatchedAt Fd D c → Good (tow D c k)
  iter : ∀ D c k j, Good D → c ∈ D.P → MMatchedAt Fd D c →
    UnitDataAgreeOnPoints (tow (tow D c k) 0 j) (tow D c (k + j))

inductive MAbove {Fd : MField p Ω W0 KK} (S : MSystem Fd) (D : MDatum Ω KK) (c : Ω) :
    MDatum Ω KK → Prop
  | base (k : ℕ) (hk : 1 ≤ k) : MAbove S D c (S.tow D c k)
  | step (M : MDatum Ω KK) (c' : Ω) (k : ℕ) (hM : MAbove S D c M) (hc : c' ∈ M.P) :
      MAbove S D c (S.tow M c' k)

def MHereditary (p : ℕ) (Ω W0 KK : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK] :
    Prop :=
  ∀ (Fd : MField p Ω W0 KK) (S : MSystem Fd) (D : MDatum Ω KK) (c : Ω),
    S.Good D → c ∈ D.P → MMatched Fd D → AtMostOnePointOrIndependentPair W0 D c → ∀ M, MAbove S D c M → MMatched Fd M

end

def Block3 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (Ω W0 KK : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK] [IsAlgClosed Ω]
      [CharZero Ω], MatchingAscendsTower p Ω W0 KK ∧ MHereditary p Ω W0 KK

def Block3Witness : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∃ (KK : Type) (_ : CommGroup KK) (Fd : MField p ℂ ℚ KK) (S : MSystem Fd) (D : MDatum ℂ KK),
      S.Good D ∧ D.P = {0, 1} ∧ MMatched Fd D

end TameKummerData
