import Gln.AnabelianGeometry.TameKummerData.TwoUnits
import Gln.AnabelianGeometry.TameKummerData.FieldWithUnitGroup
import Gln.AnabelianGeometry.TameKummerData.DworkLemma
import Gln.AnabelianGeometry.TameKummerData.MetabelianMagnusModel
import Gln.AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def twoFiniteCusps : S6Cusps where
  ι := Fin 2
  ord := [0, 1]

def aCocyc (chi : G →* ℤ_[p]ˣ) (H : Subgroup G) (f : G → ℤ_[p]) : Prop :=
  ∀ s ∈ H, ∀ t ∈ H, f (s * t) = f s + (chi s : ℤ_[p]) * f t

structure finiteIndexCocycle (chi : G →* ℤ_[p]ˣ) where
  H : Subgroup G
  fin : H.FiniteIndex
  f : G → ℤ_[p]
  isCocycle₅ : aCocyc chi H f

def aRel (chi : G →* ℤ_[p]ˣ) (x y : finiteIndexCocycle chi) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ H ≤ x.H ∧ H ≤ y.H ∧
    ∃ t : ℤ_[p], ∀ s ∈ H, x.f s - y.f s = ((chi s : ℤ_[p]) - 1) * t

structure cohomologyColimitData (chi : G →* ℤ_[p]ˣ) where
  KK : Type
  [grp : CommGroup KK]
  cls : finiteIndexCocycle chi → KK
  cls_eq : ∀ x y, cls x = cls y ↔ aRel chi x y
  cls_mul : ∀ x y z : finiteIndexCocycle chi, z.H ≤ x.H → z.H ≤ y.H →
    (∀ s ∈ z.H, z.f s = x.f s + y.f s) → cls z = cls x * cls y

attribute [instance] cohomologyColimitData.grp

def isConjugatorCocycleClass (chi : G →* ℤ_[p]ˣ) (KD : cohomologyColimitData chi) (C : S6Cusps) (H : Subgroup G)
    (ρ : G → C.End' p) (e f : C.ι) (x : KD.KK) : Prop :=
  ∃ z : finiteIndexCocycle chi, z.H = H ∧ KD.cls z = x ∧
    ∀ si ∈ H, ∃ a ∈ F p C.ι,
      ρ si (gen e) = conj a (padicIntPow (gen e) (chi si : ℤ_[p])) ∧ z.f si = a [f]

def aDatIs {Ω : Type} (chi : G →* ℤ_[p]ˣ) (KD : cohomologyColimitData chi) (C : S6Cusps) (lab : C.ι → Ω)
    (H : Subgroup G) (ρ : G → C.End' p) (D : MDatum Ω KD.KK) : Prop :=
  D.P = Finset.univ.image lab ∧ ∀ e f : C.ι, e ≠ f → isConjugatorCocycleClass chi KD C H ρ e f (D.u (lab e) (lab f))

structure aMem (p : ℕ) [Fact p.Prime] (G Ω : Type) [Group G] where
  C : S6Cusps
  lab : C.ι → Ω
  H : Subgroup G
  ρ : G → C.End' p
  ρ0 : G → C.End' p

structure aLabels (p : ℕ) [Fact p.Prime] (G Ω : Type) [Group G] [Field Ω] where
  lt : (M : aMem p G Ω) → (c : M.C.ι) → (k : ℕ) → Fin (p ^ k) → {d : M.C.ι // d ≠ c} → Ω
  pow : ∀ M c k i d, lt M c k i d ^ (p ^ k) = M.lab d.1 - M.lab c
  inj : ∀ M c k d, M.lab d.1 ≠ M.lab c → Function.Injective (fun i => lt M c k i d)
  coh : ∀ M c k (i : Fin (p ^ (k + 1))) d (h : i.val % p ^ k < p ^ k),
    lt M c (k + 1) i d ^ p = lt M c k ⟨i.val % p ^ k, h⟩ d

def towerCuspLabels {Ω : Type} [Field Ω] (Lb : aLabels p G Ω) (M : aMem p G Ω) (c : M.C.ι) (k : ℕ) :
    (M.C.towerC p c k).ι → Ω :=
  fun q => match (q : Option (Fin (p ^ k) × {d : M.C.ι // d ≠ c})) with
    | none => 0
    | some r => Lb.lt M c k r.1 r.2

def aBase {Ω : Type} [Field Ω] (ρ ρ0 : G → twoFiniteCusps.End' p) : aMem p G Ω where
  C := twoFiniteCusps
  lab := fun i => ((i : Fin 2).val : Ω)
  H := ⊤
  ρ := ρ
  ρ0 := ρ0

inductive aReach {Ω : Type} [Field Ω] (chi : G →* ℤ_[p]ˣ) (Lb : aLabels p G Ω) (B : aMem p G Ω) :
    aMem p G Ω → Prop
  | base : aReach chi Lb B B
  | tow (M : aMem p G Ω) (hM : aReach chi Lb B M) (hcl : S6Close M.C M.H M.ρ M.ρ0)
      (c : M.C.ι) (k : ℕ) (H' : Subgroup G)
      (ρ' ρ0' : G → (M.C.towerC p c k).End' p) (hH : H' ≤ M.H) (hfin : H'.FiniteIndex)
      (hchi : ∀ si ∈ H', (p : ℤ_[p]) ^ k ∣ (chi si : ℤ_[p]) - 1)
      (hρ' : (M.C.towerC p c k).Marked chi H' ρ') (hρ0' : (M.C.towerC p c k).Marked chi H' ρ0')
      (hi : ∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
        M.C.towerEmb c k (ρ' si g) = M.ρ si (M.C.towerEmb c k g))
      (hi0 : ∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
        M.C.towerEmb c k (ρ0' si g) = M.ρ0 si (M.C.towerEmb c k g)) :
      aReach chi Lb B ⟨M.C.towerC p c k, towerCuspLabels Lb M c k, H', ρ', ρ0'⟩
  | reid (M : aMem p G Ω) (hM : aReach chi Lb B M) (α : M.C.End' p) (hα : α ∈ M.C.AA p)
      (ρ1 : G → M.C.End' p) (hρ1 : M.C.Marked chi M.H ρ1)
      (hi : ∀ si ∈ M.H, ∀ g ∈ F p M.C.ι, ρ1 si (α g) = α (M.ρ si g)) :
      aReach chi Lb B ⟨M.C, M.lab, M.H, ρ1, M.ρ0⟩
  | sub (M : aMem p G Ω) (hM : aReach chi Lb B M) (H' : Subgroup G) (hH : H' ≤ M.H)
      (hfin : H'.FiniteIndex) :
      aReach chi Lb B ⟨M.C, M.lab, H', M.ρ, M.ρ0⟩

structure aLocal (p : ℕ) [Fact p.Prime] {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]
    (KK : Type) [CommGroup KK] (Fd : MField p Ω W0 KK) where
  M : Type
  [nf : NormedField M]
  [cs : CompleteSpace M]
  [um : IsUltrametricDist M]
  B : S2Base p M
  L : ℕ → Type
  [levelNormedField : ∀ m, NormedField (L m)]
  [lna : ∀ m, NormedAlgebra M (L m)]
  [levelIsUltrametricDist : ∀ m, IsUltrametricDist (L m)]
  T : S2Tower p M B L
  M0 : Subfield M
  pi_mem : B.pi ∈ M0
  teich_mem : ∀ z ∈ B.teich, z ∈ M0
  io : M0 →+* Ω
  ka : S2Class p M → KK
  rep : ∀ (a : S2Class p M) (x : M0), RepresentsClassModTeichmuller B a (x : M) →
    ∀ h : io x ≠ 0, Fd.br (Units.mk0 (io x) h) = ka a

attribute [instance] aLocal.nf aLocal.cs aLocal.um aLocal.levelNormedField aLocal.lna aLocal.levelIsUltrametricDist

section hyps

variable {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]
variable (chi : G →* ℤ_[p]ˣ) (KD : cohomologyColimitData chi) (Fd : MField p Ω W0 KD.KK) (Lb : aLabels p G Ω)
variable (ρ ρ0 : G → twoFiniteCusps.End' p)

def referenceActionHypothesis : Prop :=
  ∀ M, aReach chi Lb (aBase (Ω := Ω) ρ ρ0) M →
    ∀ D, aDatIs chi KD M.C M.lab M.H M.ρ0 D → MMatched Fd D

def aNorm : Prop := isConjugatorCocycleClass chi KD twoFiniteCusps ⊤ ρ (0 : Fin 2) (1 : Fin 2) 1

def aHTame : Prop :=
  ∀ M, aReach chi Lb (aBase (Ω := Ω) ρ ρ0) M →
    ∀ D, aDatIs chi KD M.C M.lab M.H M.ρ D →
    ∀ e ∈ D.P, ∀ f ∈ D.P, ∀ g ∈ D.P, e ≠ f → e ≠ g → f ≠ g →
      ∃ (Lc : aLocal p KD.KK Fd) (a b : S2Class p Lc.M), a.u ∈ Lc.M0 ∧ b.u ∈ Lc.M0 ∧
        Lc.ka a = D.u e f / D.u g f ∧ Lc.ka b = D.u e g / D.u f g ∧ S2Tame Lc.T a b

def matchedTowerHypothesis : Prop :=
  ∀ M, aReach chi Lb (aBase (Ω := Ω) ρ ρ0) M → S6Close M.C M.H M.ρ M.ρ0 →
    ∀ (c : M.C.ι) (k : ℕ) (H' : Subgroup G) (ρ' ρ0' : G → (M.C.towerC p c k).End' p),
      H' ≤ M.H → H'.FiniteIndex → (∀ si ∈ H', (p : ℤ_[p]) ^ k ∣ (chi si : ℤ_[p]) - 1) →
      (M.C.towerC p c k).Marked chi H' ρ' → (M.C.towerC p c k).Marked chi H' ρ0' →
      (∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
        M.C.towerEmb c k (ρ' si g) = M.ρ si (M.C.towerEmb c k g)) →
      (∀ si ∈ H', ∀ g ∈ F p (M.C.towerC p c k).ι,
        M.C.towerEmb c k (ρ0' si g) = M.ρ0 si (M.C.towerEmb c k g)) →
      (∀ DM, aDatIs chi KD M.C M.lab M.H M.ρ DM → MMatchedAt Fd DM (M.lab c)) →
      ∀ D, aDatIs chi KD (M.C.towerC p c k) (towerCuspLabels Lb M c k) H' ρ' D →
      ∀ v ∈ D.P, ∀ v' ∈ D.P, v ≠ 0 → v ^ (p ^ k) = v' ^ (p ^ k) →
        ∀ h : v - v' ≠ 0, D.u v v' = Fd.br (Units.mk0 (v - v') h)

end hyps

def aFill (C : S6Cusps) (e f : C.ι) : NoncommPadicPowerSeries p C.ι → NoncommPadicPowerSeries p twoFiniteCusps.ι :=
  subst (fun q => if q = e then (gen (0 : Fin 2) : NoncommPadicPowerSeries p (Fin 2))
    else if q = f then (gen (1 : Fin 2) : NoncommPadicPowerSeries p (Fin 2)) else NoncommPadicPowerSeries.one)

def commutativeImage (f : NoncommPadicPowerSeries p (Fin 2)) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => ∑ v ∈ (Finset.univ : Finset (Fin (k 0 + k 1) → Fin 2)).filter
      (fun v => (Finset.univ.filter fun i => v i = 0).card = k 0), f (List.ofFn v)

def isMagnusMetabelianImage (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) (g : NoncommPadicPowerSeries p (Fin 2)) (m : D.Pr) : Prop :=
  ((m.1 : (MvPowerSeries (Fin 2) ℤ_[p])ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) = commutativeImage g ∧
    ∀ i : Fin 2, m.2 i = commutativeImage (fun w => g (w ++ [i]))

def aMuIs (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) (ρJ ρ0J : G → twoFiniteCusps.End' p) (si : G)
    (r : MvPowerSeries (Fin 2) ℤ_[p]) : Prop :=
  ∃ b : twoFiniteCusps.ι → NoncommPadicPowerSeries p twoFiniteCusps.ι, (∀ c, b c ∈ gam p twoFiniteCusps.ι 2) ∧
    (∀ g ∈ F p twoFiniteCusps.ι, ρJ si g = twoFiniteCusps.aut b (ρ0J si g)) ∧
    ∃ m0 m1 : D.Pr, isMagnusMetabelianImage D (b (0 : Fin 2)) m0 ∧ isMagnusMetabelianImage D (b (1 : Fin 2)) m1 ∧ r = D.mu (m0, m1)

def aGrp (chi : G →* ℤ_[p]ˣ) (I : Subgroup G) : Prop :=
  (∃ γ : G, ‖((chi γ : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 ∧ ∀ n : ℕ, 0 < n → (chi γ) ^ n ≠ 1) ∧
  (∀ s t : G, s * t * s⁻¹ * t⁻¹ ∈ I) ∧
  (∃ n : ℕ, 0 < n ∧ ∀ s : G, ∃ t ∈ I, chi t = chi s ^ n)

section hyps2

variable {Ω : Type} [Field Ω]
variable (chi : G →* ℤ_[p]ˣ) (Lb : aLabels p G Ω) (ρ ρ0 : G → twoFiniteCusps.End' p)

def senHypothesisThreeCuspQuotients (I : Subgroup G) (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) : Prop :=
  ∀ M, aReach chi Lb (aBase (Ω := Ω) ρ ρ0) M → ∀ e f : M.C.ι, e ≠ f →
    ∀ H'' : Subgroup G, H'' ≤ M.H → H''.FiniteIndex →
    ∀ ρJ ρ0J : G → twoFiniteCusps.End' p, twoFiniteCusps.Marked chi H'' ρJ → twoFiniteCusps.Marked chi H'' ρ0J →
    (∀ si ∈ H'', ∀ g ∈ F p M.C.ι, aFill M.C e f (M.ρ si g) = ρJ si (aFill M.C e f g)) →
    (∀ si ∈ H'', ∀ g ∈ F p M.C.ι, aFill M.C e f (M.ρ0 si g) = ρ0J si (aFill M.C e f g)) →
    S6Close twoFiniteCusps H'' ρJ ρ0J →
    ∀ mu : G → MvPowerSeries (Fin 2) ℤ_[p], (∀ si ∈ H'', aMuIs D ρJ ρ0J si (mu si)) →
    ∀ m : ℕ, ∃ S : Finset (PadicBivariateSeries p), ∀ s ∈ I, s ∈ H'' →
      ‖((chi s : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ∃ t ∈ S, InJ p m (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mu s) - t)

end hyps2

def ACoreI : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ), S6ChiInf chi →
  ∀ (KD : cohomologyColimitData chi) (Ω W0 : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [IsAlgClosed Ω]
    [CharZero Ω] (Fd : MField p Ω W0 KD.KK) (Lb : aLabels p G Ω) (ρ ρ0 : G → twoFiniteCusps.End' p),
    twoFiniteCusps.Marked chi ⊤ ρ → twoFiniteCusps.Marked chi ⊤ ρ0 →
    referenceActionHypothesis chi KD Fd Lb ρ ρ0 → aNorm chi KD ρ → aHTame chi KD Fd Lb ρ ρ0 →
    matchedTowerHypothesis chi KD Fd Lb ρ ρ0 →
    ∃! α, α ∈ twoFiniteCusps.AA p ∧ ∀ si : G, ∀ g ∈ F p twoFiniteCusps.ι, α (ρ si g) = ρ0 si (α g)

def ASenK3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ), S6ChiInf chi →
  ∀ (KD : cohomologyColimitData chi) (Ω W0 : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [IsAlgClosed Ω]
    [CharZero Ω] (Fd : MField p Ω W0 KD.KK) (Lb : aLabels p G Ω) (ρ ρ0 : G → twoFiniteCusps.End' p)
    (I : Subgroup G) (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])),
    (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0 →
    (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1 →
    twoFiniteCusps.Marked chi ⊤ ρ → twoFiniteCusps.Marked chi ⊤ ρ0 → aGrp chi I →
    referenceActionHypothesis chi KD Fd Lb ρ ρ0 → senHypothesisThreeCuspQuotients chi Lb ρ ρ0 I D → matchedTowerHypothesis chi KD Fd Lb ρ ρ0

def MarkedActionsRankTwoTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ), S6ChiInf chi →
  ∀ (KD : cohomologyColimitData chi) (Ω W0 : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [IsAlgClosed Ω]
    [CharZero Ω] (Fd : MField p Ω W0 KD.KK) (Lb : aLabels p G Ω) (ρ ρ0 : G → twoFiniteCusps.End' p)
    (I : Subgroup G) (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])),
    (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0 →
    (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1 →
    twoFiniteCusps.Marked chi ⊤ ρ → twoFiniteCusps.Marked chi ⊤ ρ0 → aGrp chi I →
    referenceActionHypothesis chi KD Fd Lb ρ ρ0 → aNorm chi KD ρ → aHTame chi KD Fd Lb ρ ρ0 →
    senHypothesisThreeCuspQuotients chi Lb ρ ρ0 I D →
    ∃! α, α ∈ twoFiniteCusps.AA p ∧ ∀ si : G, ∀ g ∈ F p twoFiniteCusps.ι, α (ρ si g) = ρ0 si (α g)

end

end TameKummerData
