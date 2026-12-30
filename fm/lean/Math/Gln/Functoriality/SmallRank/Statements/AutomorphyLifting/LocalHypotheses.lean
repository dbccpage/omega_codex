import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement

def ChebDen : Prop :=
  ∀ (N : Fld), FiniteDimensional ℚ N → GalOver ⊥ N → ∀ (g : G) (𝓛 𝓛' : Set ℕ), HasDirichletDensityOne 𝓛 → HasDirichletDensityOne 𝓛' →
    ∀ B : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∈ 𝓛 ∧ p ∈ 𝓛' ∧ p ∉ B ∧ ∃ P : Ideal Zb, P.IsMaximal ∧
      (p : Zb) ∈ P ∧ ∃ φ, IsFrob ⊥ P φ ∧ φ⁻¹ * g ∈ Gal N

def Hermite : Prop :=
  ∀ (k : Fld) (B : Finset ℕ) (n : ℕ), FiniteDimensional ℚ k → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ Ω : Fld, FiniteDimensional ℚ Ω → k ≤ Ω → k.relfinrank Ω ≤ n →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal Ω) → Ω ≤ N

def TameExists : Prop :=
  ∀ (P : Ideal Zb) (q t : ℕ), P.IsMaximal → q.Prime → t.Prime → q ≠ t → (q : Zb) ∈ P →
    ∃ θ : G → ℂˣ, Tame P t θ

def IndLift (m : ℕ) : Prop :=
  ∀ (t : ℕ) [Fact t.Prime] (P : Ideal Zb) (q : ℕ) (k : Fld) (θ : G → (Ql t)ˣ) (R : Rep m (Ol t))
    (φ : G) (β z : kl t), P.IsMaximal → q.Prime → (q : Zb) ∈ P → Dec P ≤ Gal k →
    orderOf (q : ZMod t) = m → Tame P t θ → IsRep (loc k P) R → Unram k P (red R) →
    IsFrob ⊥ P φ → β ≠ 0 → orderOf z = m → (∀ j : ℕ, (red R φ).val.charpoly.IsRoot (β * z ^ j)) →
    ∃ ρ : Rep m (Ol t), IsRep (loc k P) ρ ∧ Iso (loc k P) (red ρ) (red R) ∧ TypeAt k P ρ q θ

namespace World
variable {m : ℕ} (W : World m)

def Stable (X : LocPred m) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l)), k ≤ k' →
    FiniteDimensional ℚ k' → Iso (loc k' P) (gen ρ) (gen ρ') → X l k P ρ → X l k' P ρ'

structure GaloisRepCompatibility : Prop where
  rep : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal (W.fld π)) (W.r π l ι)
  polar : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] ι, Polar F E₀ (W.r π l ι)
  unr_ae : ∀ π, W.Pol π → ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → W.unr π P
  one_all : ∀ π π', W.Pol π → W.Pol π' → W.fld π ≤ W.fld π' →
    ∀ (l : ℕ) [Fact l.Prime] ι, Iso (Gal (W.fld π')) (gen (W.r π l ι)) (gen (W.r π' l ι)) →
    ∀ (l' : ℕ) [Fact l'.Prime] ι', Iso (Gal (W.fld π')) (gen (W.r π l' ι')) (gen (W.r π' l' ι'))
  unr_ne : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
    (W.unr π P ↔ Unram (W.fld π) P (gen (W.r π l ι)))
  unr_eq : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    (W.unr π P ↔ W.cris l (W.fld π) P (W.r π l ι))
  auxiliary_local_property : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → W.st π P →
    ((l : Zb) ∈ P → W.w0 π) → W.sp l (W.fld π) P (W.r π l ι)
  typeAwayFromL : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) q t θ, P.IsMaximal →
    (l : Zb) ∉ P → t.Prime → orderOf (q : ZMod t) = m → Tame P t θ → Dec P ≤ Gal (W.fld π) →
    (W.typ π P q θ ↔ TypeAt (W.fld π) P (W.r π l ι) q (pull ι θ))
  typeAtL : ∀ (l : ℕ) [Fact l.Prime], ∃ s : ℤˣ, ∀ π, W.Pol π → ∀ ι (P : Ideal Zb) q θ, P.IsMaximal →
    (l : Zb) ∈ P → W.w0 π → W.typ π P q θ →
    W.pct l (W.fld π) P (W.r π l ι) q fun g => pull ι θ g ^ (s : ℤ)
  w0_iff : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι, (W.w0 π ↔
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.eta l (W.fld π) P (W.r π l ι))
  w0_wt : ∀ π, W.w0 π → W.wt π = m - 1
  det_fin : ∀ F E₀ π, W.RC F E₀ π → W.w0 π → ∀ (l : ℕ) [Fact l.Prime] ι, ∃ n : ℕ, 0 < n ∧
    ∀ g ∈ Gal (F ⊔ E₀), ((gen (W.r π l ι) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1
  unr_same : ∀ F E₀ π P P', W.RC F E₀ π → Same F P P' → W.unr π P → W.unr π P'
  st_same : ∀ F E₀ π P P', W.RC F E₀ π → Same F P P' → W.st π P → W.st π P'
  typeConjugate₂ : ∀ F E₀ π P q θ g, W.RC F E₀ π → g ∈ Gal F → W.typ π P q θ →
    (g ∈ Gal E₀ → W.typ π (g • P) q fun x => θ (g⁻¹ * x * g)) ∧
    (g ∉ Gal E₀ → W.typ π (g • P) q fun x => (θ (g⁻¹ * x * g))⁻¹)
  act_rc : ∀ σ F E₀ π, W.RC F E₀ π → W.RC F E₀ (W.act σ π) ∧
    (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
      Iso (Gal (F ⊔ E₀)) (gen (W.r π l ι)) (gen (W.r (W.act σ π) l (ι.trans σ)))) ∧
    (W.w0 π → W.w0 (W.act σ π)) ∧ ∀ P, (W.unr π P → W.unr (W.act σ π) P) ∧
      (W.st π P → W.st (W.act σ π) P) ∧ ∀ q θ, W.typ π P q θ →
        W.typ (W.act σ π) P q fun x => Units.map σ.toRingHom.toMonoidHom (θ x)

structure Local (Q : ℕ → ℕ) : Prop where
  stable_potentiallyDiagonalisable : Stable W.pd
  stable_cris : Stable W.cris
  stable_eta : Stable W.eta
  stable_special₂ : Stable W.sp
  fontaineLaffaille_potDiagonalisable : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    UnramAt P (W.fld π) → W.unr π P → W.wt π + 2 ≤ l → W.pd l (W.fld π) P (W.r π l ι)
  ord_lift : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → loc k P ≤ Gal (cyc l) → ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, red ρ g = 1) ∧ W.pd l k P ρ ∧ W.cris l k P ρ ∧ W.eta l k P ρ
  st_lift : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → loc k P ≤ Gal (cyc l) → ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, red ρ g = 1) ∧ W.sp l k P ρ
  simB_eq : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', (l : Zb) ∈ P → W.simB l k P ρ ρ' →
    (W.pd l k P ρ' → W.pd l k P ρ) ∧ (W.cris l k P ρ' → W.cris l k P ρ) ∧
      (W.eta l k P ρ' → W.eta l k P ρ)
  typeAt_of_connects : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' q t θ, P.IsMaximal → (l : Zb) ∉ P →
    t.Prime → orderOf (q : ZMod t) = m → Tame P t θ → Dec P ≤ Gal k → W.simB l k P ρ ρ' →
    TypeAt k P ρ' q θ → TypeAt k P ρ q θ
  st_of_simB : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) ρ, P.IsMaximal →
    (l : Zb) ∉ P → W.sp l (F ⊔ E₀) P ρ → W.simB l (F ⊔ E₀) P (W.r π l ι) ρ → W.st π P
  st_irr : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb) (N : Fld),
    P.IsMaximal → (l : Zb) ∉ P → W.st π P → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    Irr (Gal N) (gen (W.r π l ι))
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  prop72 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' χ χ', FiniteDimensional ℚ k →
    P.IsMaximal → IsRep (loc k P) ρ → IsRep (loc k P) ρ' → Iso (loc k P) (red ρ) (red ρ') →
    Flag (loc k P) ρ χ → Flag (loc k P) ρ' χ' → (∃ n : ℕ, 0 < n ∧ ∀ g ∈ loc k P, χ g ^ n = 1) →
    (∃ n : ℕ, 0 < n ∧ ∀ g ∈ loc k P, χ' g ^ n = 1) → W.sim l k P ρ ρ'
  prop73 : ∀ (q : ℕ) [Fact q.Prime] (t : ℕ) (k : Fld) (P : Ideal Zb) ρ ρ' θ, t.Prime → t ≡ 1 [MOD m] →
    Q t < q → orderOf (q : ZMod t) = m → P.IsMaximal → (q : Zb) ∈ P → FiniteDimensional ℚ k →
    Dec P ≤ Gal k → Tame P t θ → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.pct q k P ρ q θ → W.pct q k P ρ' q θ → W.sim q k P ρ ρ'
  sim_unr : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ', k ≤ k' → FiniteDimensional ℚ k' →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → Unram k' P (gen ρ) → Unram k' P (gen ρ') → W.sim l k P ρ ρ'
  connects_of_fontaineLaffaille : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∈ P → UnramAt P k → m + 1 ≤ l → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    Iso (loc k P) (red ρ) (red ρ') → W.cris l k P ρ → W.cris l k P ρ' → W.eta l k P ρ →
    W.eta l k P ρ' → W.sim l k P ρ ρ'
  sim_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) ρ ρ' ρ'', k ≤ k' →
    FiniteDimensional ℚ k' → Iso (loc k' P) ρ' ρ'' → W.sim l k P ρ ρ' → W.sim l k' P ρ ρ''

end World
end AutomorphyLiftingStatement
