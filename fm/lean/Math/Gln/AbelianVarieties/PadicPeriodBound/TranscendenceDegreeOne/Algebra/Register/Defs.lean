import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part04

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.AW (VI)

structure Rc (A : Arith) (F : Fld) (k : ℕ) (ℛ 𝒞 : Type) [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] where
  pos : 0 < k
  ne : Nonempty 𝒞
  b : Base
  g : ModuleSystemFoundation A b F
  𝒮 : U.PrimeJetSystems A (2 * k)
  𝒮₁ : U.PrimeJetSystems A 1
  C : ℕ
  E : ℕ
  B : ℕ
  h : ℕ
  lam : ℕ
  CE : 0 < C ∧ 0 < E ∧ 2 ≤ h ∧ 4 * k + 2 ≤ lam
  Q : ℕ → ℕ
  Q_top : Tendsto Q b.U atTop
  Q₀ : ℕ → ℕ
  τ : ℕ → ℕ
  κ : ℕ → ℕ
  μ : 𝒞 → ℕ → ℕ
  μ_pos : ∀ s j, 0 < μ s j
  J : ℕ → ℕ
  [nJ : ∀ j, NeZero (J j)]
  J_top : Tendsto J b.U atTop
  num : ∀ᶠ j in (b.U : Filter ℕ), τ j = ⌊Real.log (Q j)⌋₊ ∧ b.H₀ j = τ j ^ h ∧ (κ j ^ (8 * E) ≤ Q₀ j ∧ Q₀ j ≤ Q j) ∧ Q j < (κ j + 1) ^ B ∧
    2 ^ 2 ^ J j ≤ τ j ∧ ∀ s, Q j ^ (2 * lam) ≤ μ s j ∧ μ s j ≤ Q j ^ (4 * lam)
  𝒬 : ℕ → Finset Nat.Primes
  𝓛 : ℕ → Finset Nat.Primes
  pr : ∀ p ∈ ({(Q, 𝒬), (fun j => Q j ^ lam, 𝓛)} : Set ((ℕ → ℕ) × (ℕ → Finset Nat.Primes))),
    (U.mo b F (fun j => 4 * p.1 j / Real.log (Real.log (Q j))) p.2).NeBot ∧ ∃ C' : ℕ, ∀ᶠ j in (b.U : Filter ℕ), U.PrimesInRange (p.1 j) (2 * p.1 j) (p.2 j) ∧
      p.1 j ≤ C' * Real.log (p.1 j) * (p.2 j).card ∧ Real.log (p.1 j) * (p.2 j).card ≤ 4 * p.1 j
  Ps : ∀ q : ℕ → ℕ, ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ),
    Real.log (card (Pm ((ℛ × Fin (J j)) × 𝒞 × Fin (J j)) (q j) (2 * k) (min (q j) (2 * Q j) ^ (2 * k - 1) * (Q₀ j / κ j ^ (2 * E))))) ≤ C * b.H₀ j
  nc : ∀ j, 𝒞 × Fin (J j) ↪ ℕ
attribute [instance] Rc.nJ
def big {L C R : Type} [DecidableEq C] [CommRing R] (h : Aff L C R) : Matrix (L × C) (L × C) R := h.a ⊗ₖ 1
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable (c : Rc A 𝕂 k ℛ 𝒞)
abbrev F (_ : Rc A 𝕂 k ℛ 𝒞) : Fld := 𝕂
abbrev UU : Filter ℕ := c.b.U
abbrev LevelRowIndex (j : ℕ) := ℛ × Fin (c.J j)
abbrev Co (j : ℕ) := 𝒞 × Fin (c.J j)
abbrev LevelAffineMap (j : ℕ) (R : Type) := Aff (c.LevelRowIndex j) (c.Co j) R
abbrev LevelEntryIndex (j : ℕ) := c.LevelRowIndex j × c.Co j
def lg (j : ℕ) : ℝ := Real.log (c.Q j)
def sc (i j : ℕ) : ℕ := c.Q₀ j / c.κ j ^ (i * c.E)
abbrev wt (q : ℕ → ℕ) (j : ℕ) : ℕ := min (q j) (2 * c.Q j) ^ (2 * k - 1) * (c.Q₀ j / c.κ j ^ (2 * c.E))
abbrev MonomialIndex (q : ℕ → ℕ) : ExponentialSizeIndexSets c.b := { ι := fun j => Pm (c.LevelEntryIndex j) (q j) (2 * k) (c.wt q j), small := c.Ps q }
def D₁ (j : ℕ) : ℕ := c.τ j ^ c.C
def a₀ (j : ℕ) : ℕ := c.τ j ^ (3 * c.C)
def mo (X : ℕ → ℕ) (𝒰 : ℕ → Finset Nat.Primes) : Filter (Win c.F) := U.mo c.b c.F (fun j => 4 * X j / Real.log (c.lg j)) 𝒰
abbrev most := c.mo c.Q c.𝒬
abbrev mostP := c.mo (fun j => c.Q j ^ c.lam) c.𝓛
def ξ (j : ℕ) (s : c.Co j) : NameSampleSpace → ℤ := iv (coord (c.μ s.1 j) (c.nc j s))
structure Pl where
  F : ℕ → Type
  K : ℕ → Type
  [fF : ∀ j, Field (F j)]
  [fK : ∀ j, Field (K j)]
  W : ∀ j, LeveledPartitionPartyModel (F j)
  S : Sys W c.b K
  f : ∀ j, 𝓞 (c.F.L j) →+* K j
attribute [instance] Pl.fF Pl.fK
abbrev K : c.Pl := { F := _, K := c.F.L, W := _, S := c.g.toGlobalLocalConeSystem.S, f := fun j => algebraMap (𝓞 (c.F.L j)) _ }
abbrev pl (v : Win c.F) : c.Pl := { F := _, K := fun j => (v j).k, W := _, S := c.g.toGlobalLocalConeSystem.Z v, f := fun j => (v j).ρ }
def Pl.pt {c : Rc A 𝕂 k ℛ 𝒞} (p : c.Pl) (ι : ExponentialSizeIndexSets c.b) {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) : p.S.X ι := p.S.par fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j)
abbrev red (v : Win c.F) {ι : ExponentialSizeIndexSets c.b} : c.K.S.X ι → (c.pl v).S.X ι := c.g.toGlobalLocalConeSystem.red v
abbrev BoundedElements₂ (H : ℕ → ℕ) (ι : ExponentialSizeIndexSets c.b) : Set (c.K.S.X ι) := c.g.toGlobalLocalConeSystem.K (fun j => max (c.b.H₀ j ^ 2) (H j)) ι
def WindowInRange (v : Win c.F) : Prop := ∀ᶠ j in c.UU, (v j).p ∈ c.𝒬 j
abbrev pw {c : Rc A 𝕂 k ℛ 𝒞} (v : Win c.F) (i j : ℕ) : ℕ := (v j).p.1 ^ i

section
variable {c} (v : Win c.F) {σ : Type} [Fintype σ]
abbrev WindowMonomialIndex := c.MonomialIndex fun j => (v j).p.1
abbrev Wt (j : ℕ) (R : Type) := WittVector (v j).p.1 R
def affM (j : ℕ) {R : Type} [CommRing R] (g : ℕ → c.LevelAffineMap j R) : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.aff (2 * k) (fun r => big (g r)) fun r e => (g r).b e.1 e.2)
def tauM (j : ℕ) {R : Type} [CommRing R] (h : c.LevelAffineMap j (Wt v j R)) : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) (big h) fun e => h.b e.1 e.2)
def gamM (j : ℕ) (R : Type) [CommRing R] : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R := matP _ _ (MumfordTateTateForms.AW.gam (v j).p.1 (2 * k) _ R)
def form (j : ℕ) (u : c.LevelEntryIndex j → ℤ) (e : c.LevelRowIndex j → ℤ) (ω : NameSampleSpace) : ℤ := ∑ y, e y.1 * u y * c.ξ j y.2 ω
abbrev Fm (c : Rc A 𝕂 k ℛ 𝒞) (σ : Type) := ∀ j, σ → c.LevelRowIndex j → ℤ
def Hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) (y : c.K.S.X (WindowMonomialIndex v)) : Prop := y ∈ c.BoundedElements₂ (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _ ∧ ∀ᶠ P in c.mostP,
  (c.pl P).S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j s e => ∏ y, ((s.1 y : ℕ) : (P j).k) ^ (e.1 y : ℕ)) (c.red P y) = (c.pl P).S.par (ι := WindowMonomialIndex v) fun j s =>
    zm c.𝒮₁ (P j).p (c.lg j) (c.Q j ^ (2 * k - 1 - r) * c.a₀ j) (c.Q j ^ (2 * k - 1 - r) * c.sc 4 j) (fun _ => 1) fun α =>
      form j (fun y => if h : r < 2 * k then (s.1 (y, ⟨r, h⟩) : ℕ) else 0) (e j α) + f j α
def hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (WindowMonomialIndex v) := @epsilon _ ⟨0⟩ (Hon v r e f)
def run (i d : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (WindowMonomialIndex v) := boxSum (fun r => hon v (i + r) e f) d
def node (j : ℕ) (e : (WindowMonomialIndex v).ι j) : c.LevelEntryIndex j → ℤ := MumfordTateTateForms.AW.node (v j).p.1 (2 * k) (fun _ d => d) fun y => e.1 y / pw v (2 * k - 1 - y.2) j
def jet (j : ℕ) (R : Type) [CommRing R] : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R := fun e' e =>
  (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) 1 (fun y => (node v j e' y : Wt v j R)) (.monomial e.mo 1)).coeff
    (Finsupp.equivFunOnFinite.symm fun y => e'.1 y % pw v (2 * k - 1 - y.2) j)
def zq (j : ℕ) (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) := zm c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) d V
def nz (d : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : (c.pl v).S.X (WindowMonomialIndex v) :=
  inv _ ((c.pl v).S.op (κ := WindowMonomialIndex v) fun j => jet v j _) ((c.pl v).S.par (ι := WindowMonomialIndex v) fun j s => zq v j d fun α => form j (node v j s) (e j α) + f j α)
variable (c)
def sg (ρ : ∀ j, σ → c.LevelRowIndex j) : c.Fm σ := fun j α => Pi.single (ρ j α) 1
def Adm (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := ∃ I : ℕ, ∀ᶠ j in c.UU, ∃ 𝓘 : Finset Name, (∀ α, DependsOn (f j α) (𝓘 : Set Name)) ∧
  ∀ s : c.Co j, I ≤ s.2 → nm (c.μ s.1 j) (c.nc j s) ∉ 𝓘
def FormSmallnessCondition (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := c.Adm f ∧ ∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧
  ∀ α, (∀ y, |e j α y| ≤ c.Q j ^ c.lam) ∧ ∀ ω, |f j α ω| ≤ c.Q j ^ (7 * c.lam)
end
structure CommutativeCoefficients₂ (R : ℕ → Type) [∀ j, CommRing (R j)] where
  ν : ExponentialSizeIndexSets c.b
  𝔞 : ℕ → Type
  [ring : ∀ j, CommRing (𝔞 j)]
  r : ∀ j, 𝔞 j →+* Matrix (ν.ι j) (ν.ι j) (R j)
attribute [instance] CommutativeCoefficients₂.ring
variable {c}
abbrev CommutativeCoefficients₂.on {R : ℕ → Type} [∀ j, CommRing (R j)] (o : c.CommutativeCoefficients₂ R) {M : ExponentialSizeIndexSets c.b} (t : Mat o.𝔞 M M) : Mat R (M.mul o.ν) (M.mul o.ν) := fun j => thr (o.r j) (t j)
def Alw (v : Win c.F) {σ 𝔞 : Type} [CommRing 𝔞] {j : ℕ} (N : Ideal (Wt v j 𝔞)) (d : σ → ℕ) (ρ : σ → c.LevelRowIndex j) (f : σ → NameSampleSpace → ℤ)
    (h : c.LevelAffineMap j (Wt v j 𝔞)) : Prop := (∀ α, h.a (ρ α) = Pi.single (ρ α) 1 ∧ h.b (ρ α) = 0) ∨ ∃ α y s u u',
  h = ⟨1 + single (ρ α) y u, single (ρ α) s u'⟩ ∧ u' ∈ VI _ _ (d α) ⊔ N ∧ (u ∈ VI _ _ (d α) ⊔ N ∨ ∃ α', y = ρ α' ∧ f α' = 0 ∧ u ∈ VI _ _ (d α - d α') ⊔ N)
structure RegK (v : Win c.F) (σ : Type) [Fintype σ] (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  ex : Hon v r e f (hon v r e f)
  ren : ∀ g : ℕ → Ren, (∀ j s, c.ξ j s ∘ (g j).1 = c.ξ j s) → c.Adm (fun j α => f j α ∘ (g j).1.symm) →
    c.K.S.ren g (hon v r e f) = hon v r e fun j α => f j α ∘ (g j).1.symm
  aff : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (g₀ : ∀ j, c.LevelAffineMap j ℤ) e' f', c.FormSmallnessCondition e' f' → IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) →
    (∀ᶠ j in c.UU, ∀ α, e' j α = e j α ᵥ* (g₀ j).a ∧ (∀ ω, f' j α ω = f j α ω + ∑ s, (e j α ᵥ* (g₀ j).b) s * c.ξ j s ω) ∧
      ∀ y, ((fun y => (e j α y : o.𝔞 j)) ᵥ* (fromCols (g j r).a (g j r).b - (fromCols (g₀ j).a (g₀ j).b).map (↑))) y ^ (c.Q j ^ (2 * k - 1 - r) * c.D₁ j) = 0) →
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e' f')
  span : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)), f = 0 → IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) → (∀ᶠ j in c.UU, ∀ α,
    (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).b = 0 ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).a ∈ Submodule.span (o.𝔞 j) (Set.range fun α y => (e j α y : o.𝔞 j))) →
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e f)
  spl : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (d : ∀ j, (c.LevelEntryIndex j → ℤ) → ℕ) y, IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) →
    y = c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _ * affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) → c.K.S.gr (ι := (WindowMonomialIndex v).mul o.ν) (fun j z => d j (node v j z.1)) 1 y = y
structure RegQ (v : Win c.F) (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  qi : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j (v j).k
  hat : (WindowMonomialIndex v).Lil fun j => Set.ncard {s | ¬∃ E : σ → NameSampleSpace → ZMod (pw v (2 * k) j), U.Hat (c.lg j) E fun α => form j (node v j s) (c.sg ρ j α) + f j α}
  ghost : ∀ i d, i + d ≤ 2 * k → c.FormSmallnessCondition (c.sg ρ) f → c.red v (c.K.S.op (κ := WindowMonomialIndex v) (fun j => gamM v j _) (run v i d (c.sg ρ) f)) = nz v (fun _ => d) (c.sg ρ) f
  int : ∀ (d : σ → ℕ) (g : ∀ j, c.LevelAffineMap j ℤ), (∀ α, d α ≤ 2 * k) → (∀ᶠ j in c.UU, ¬((v j).p.1 : ℤ) ∣ (g j).a.det) → c.Adm (fun j α ω => ∑ s, (g j).b (ρ j α) s * c.ξ j s ω) →
    (c.pl v).S.op (fun j => tauM v j (Aff.map (Int.castRingHom _) (g j))) (nz v d (c.sg ρ) f) =
      nz v d (fun j α => (g j).a (ρ j α)) fun j α ω => f j α ω + ∑ s, (g j).b (ρ j α) s * c.ξ j s ω
  ws : ∀ (d : σ → ℕ) (o : c.CommutativeCoefficients₂ (c.pl v).K) (C : ℕ) (ε : ∀ j, Fin C → o.𝔞 j) (h : ∀ j, c.LevelAffineMap j (Wt v j (o.𝔞 j))), (∀ α, d α ≤ 2 * k) → IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => tauM v j (h j)) →
    (∀ᶠ j in c.UU, (∀ i, ε j i ^ (C * pw v (2 * k - 1) j) = 0) ∧ Alw v (Ideal.span (Set.range fun i => WittVector.teichmuller _ (ε j i))) d (ρ j) (f j) (h j)) →
    (c.pl v).S.op (o.on (M := WindowMonomialIndex v) fun j => tauM v j (h j)) ((c.pl v).S.cp 1 (nz v d (c.sg ρ) f)) = (c.pl v).S.cp 1 (nz v d (c.sg ρ) f)
variable (c)
def Reg : Prop := (∀ v, c.WindowInRange v → ∀ (σ : Type) [Fintype σ], ∀ r < 2 * k, ∀ e f, c.FormSmallnessCondition e f → RegK v σ r e f) ∧
  ∀ᶠ v in c.most, ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) f, (∀ᶠ j in c.UU, Function.Injective (ρ j)) → c.Adm f → RegQ v σ ρ f
end Rc
def AllR (p : ∀ {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}, Rc A 𝕂 k ℛ 𝒞 → Prop) : Prop :=
  ∀ (k : ℕ) (A : Arith) (dg : Degree A) 𝒮 𝒮₁, ∀ᶠ C : ℕ in atTop, ∀ (𝕂 : Fld) (ℛ 𝒞 : Type) [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] (c : Rc A 𝕂 k ℛ 𝒞),
    c.g.dg = dg → c.𝒮 = 𝒮 → c.𝒮₁ = 𝒮₁ → c.C = C → p c
def RegisterStatement : Prop := AllR fun c => c.Reg

end TranscendenceDegreeOne.E
