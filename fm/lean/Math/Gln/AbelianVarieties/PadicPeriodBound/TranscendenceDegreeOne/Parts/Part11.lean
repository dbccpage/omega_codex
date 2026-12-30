import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Defs
import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsOfFlatSets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)

variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable (c : Rc A 𝕂 k ℛ 𝒞)
abbrev LP (i j : ℕ) : ℕ := c.Q j ^ (i * c.lam)
abbrev wa (r j : ℕ) : ℝ := c.Q j ^ r * c.a₀ j
abbrev wb (r j : ℕ) : ℝ := c.Q j ^ r * c.sc 4 j
structure Kit where
  H : ℕ → ℕ → ℝ
  bud : ∀ r, Bud c.b (H r)
  H_le : ∀ r < 2 * k, ∀ v ι, c.WindowInRange v → c.g.toGlobalLocalConeSystem.K (H r) ι ⊆ c.BoundedElements₂ (c.wt (pw v 1)) ι
  y : ∀ r, U.AtomData c.g.toGlobalLocalConeSystem (H r) c.lg (c.LP 10)
  atP : ∀ r < 2 * k, U.Shows c.g.toGlobalLocalConeSystem c.𝒮₁ c.mostP c.lg (c.wa r) (c.wb r) 1 (c.LP 10) (y r).y
  atQ : ∀ i d, i + d ≤ 2 * k → U.Shows c.g.toGlobalLocalConeSystem c.𝒮 c.most c.lg (c.a₀ ·) (c.sc 4 ·) d (c.LP 10) fun j V => JetTheory.boxSum (fun r => (y (i + r)).y j V) d
  C : ℕ
  C_le : C + 9 ≤ c.C
  cv : ∀ P, U.CvSys c.𝒮₁ C (c.g.toGlobalLocalConeSystem.Z P)
variable {c} {ι : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
abbrev Mdl (ι : ExponentialSizeIndexSets c.b) := ∀ (P : Win c.F) j, ι.ι j → (A.res (P j).p).M.F
def Rd (y : c.K.S.X ι) (z : Mdl ι) : Prop := y ∈ c.BoundedElements₂ (c.Q · ^ (2 * k + 1)) ι ∧ ∀ᶠ P in c.mostP, Tight _ (z P) ∧ c.red P y = (c.pl P).S.par (z P)
def At (r : ℕ) (V : U.IndexedVariables ι) (y : c.K.S.X ι) : Prop := Rd y fun P j s => U.zh c.𝒮₁ (P j).p (c.lg j) (c.wa r j) (c.wb r j) 1 (V j s)
def HatI (p : ℕ → Nat.Primes) (w : ℕ) (𝓘 : ℕ → Finset Name) (V : ∀ j, ι.ι j → σ → NameSampleSpace → ℤ) (E : ∀ j, ι.ι j → σ → NameSampleSpace → ZMod ((p j).1 ^ w)) : Prop :=
  (∀ j s, JetTheory.Unif (fun ω α => E j s α ω) ∧ JetTheory.Indep (fun ω α => E j s α ω) (JetTheory.CoordinateRestriction₂ (𝓘 j))) ∧
    ι.Lil fun j => Set.ncard {s | ¬U.Hat (c.lg j) (E j s) (V j s)}
def Has (V : U.IndexedVariables ι) : Prop := ∀ᶠ P in c.mostP, ∃ E, HatI (fun j => (P j).p) 1 (fun _ => ∅) (fun j s (_ : Unit) => V j s) E
def Bdd (𝓘 : ℕ → Finset Name) (V : U.IndexedVariables ι) : Prop := ∀ᶠ j in c.UU, ∀ s, DependsOn (V j s) (𝓘 j : Set Name) ∧ ∀ ω, |V j s ω| ≤ c.LP 9 j
variable (c) in
def star (G : ℕ → ℕ) (j : ℕ) : NameSampleSpace → ℤ := iv (coord (c.LP 10 j) (G j))
def Kit.st (κ : c.Kit) (r : ℕ) (V : U.IndexedVariables ι) : c.K.S.X ι := c.K.S.par fun j s => (κ.y r).y j (V j s)
variable (c) in
def lin (j : ℕ) (b : c.Co j → ℤ) (ω : NameSampleSpace) : ℤ := ∑ s, b s * c.ξ j s ω
variable (c) in
def Ad (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := ∃ b : ∀ j, σ → c.Co j → ℤ, c.Adm fun j α => f j α - c.lin j (b j α)
variable (c) in
def Sm' (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := c.Ad f ∧ ∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧
  ∀ α, (∀ y, |e j α y| ≤ c.LP 3 j) ∧ ∀ ω, |f j α ω| ≤ c.LP 8 j
variable (v : Win c.F)
def evM (j : ℕ) (R : Type) [CommRing R] : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R := fun s e => ∏ y, ((s.1 y : ℕ) : R) ^ (e.1 y : ℕ)
def ur (r j : ℕ) (s : (WindowMonomialIndex v).ι j) (y : c.LevelEntryIndex j) : ℤ := if h : r < 2 * k then (s.1 (y, ⟨r, h⟩) : ℕ) else 0
def gf (dg : Bool) (j : ℕ) (s : (WindowMonomialIndex v).ι j) (ε : c.LevelRowIndex j × Fin (2 * k) → ℤ) (ω : NameSampleSpace) : ℤ :=
  ∑ y, ε (y.1.1, y.2) * (s.1 y / if dg then pw v (2 * k - 1 - y.2) j else 1 : ℕ) * c.ξ j y.1.2 ω
def wd (i d : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (WindowMonomialIndex v) :=
  boxSum (fun r => hon v r (σ := {α // i α ≤ r ∧ r < i α + d α}) (fun j α => e j α.1) fun j α => f j α.1) (2 * k)
def Ind (p : ℕ → Nat.Primes) {τ : ℕ → Type} (e : ∀ j, σ → τ j → ℤ) : Prop := ∀ᶠ j in c.UU, LinearIndependent (ZMod (p j).1) fun α y => (e j α y : ZMod (p j).1)
structure Alg : Prop where
  ev : ∀ j (R : Type) [Field R], (∀ i : ℕ, 0 < i → i ≤ c.wt (pw v 1) j → (i : R) ≠ 0) → IsUnit (evM v j R)
  jetq : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j (v j).k
  jetK : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j (c.F.L j)
  gam : ∀ᶠ j in c.UU, IsUnit (gamM v j (c.F.L j))
  thin : ∀ d : ℕ → ℕ, (∀ᶠ j in c.UU, d j * c.τ j ≤ c.sc 2 j) →
    (WindowMonomialIndex v).Lil fun j => Set.ncard {s : (WindowMonomialIndex v).ι j | c.wt (pw v 1) j < ∑ y, pw v y.2 j * s.1 y + pw v (2 * k - 1) j * d j}
def HatS : Prop := ∀ (σ : Type) [Fintype σ] (p : ℕ → Nat.Primes) (w I : ℕ) (dg : Bool) ε (f : ℕ → σ → NameSampleSpace → ℤ) (𝓘 : ℕ → Finset Name), c.Ad f → Ind (c := c) p ε →
  (∀ᶠ j in c.UU, (p j).1 ^ w ≤ 2 * c.LP 1 j ∧ (if dg then c.Q j else c.LP 1 j) ≤ (p j).1 ∧ ∀ s : c.Co j, I ≤ s.2 → nm (c.μ s.1 j) (c.nc j s) ∉ 𝓘 j) →
  ∃ E, HatI (ι := WindowMonomialIndex v) p w 𝓘 (fun j s α => gf v dg j s (ε j α) + f j α) E
def StarS (κ : c.Kit) : Prop := ∀ r < 2 * k, ∀ ι (V : U.IndexedVariables ι) 𝓘 (G : ℕ → ℕ → ℕ), Has V → Bdd 𝓘 V →
  (∀ j, (∀ i, nm (c.LP 10 j) (G i j) ∉ 𝓘 j) ∧ Function.Injective (G · j)) → ∃ y ∈ c.g.toGlobalLocalConeSystem.K (κ.H r) ι, At r V y ∧
    Tendsto (sN fun i => κ.st r (fun j s => c.star (G i) j + V j s) ⊞₂ κ.st r fun j _ => c.star (G i) j) atTop (𝓝 y)
structure PartsDef9 (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  ex : Hon v r e f (hon v r e f)
  has : ∀ α, Has (ι := WindowMonomialIndex v) (fun j s => form j (ur v r j s) (e j α) + f j α) ∧ Has (ι := WindowMonomialIndex v) fun j s => form j (node v j s) (e j α) + f j α
  split : ∃ y, (∀ α, At (2 * k - 1 - r) (fun j s => form j (ur v r j s) (e j α) + f j α) (y α)) ∧
    c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => evM v j _) (hon v r e f) = finsetBoxSum Finset.univ y
  gl : ∀ (M : ℕ → Matrix σ σ ℤ) e' f', c.Sm' e' f' → (∀ᶠ j in c.UU, ∀ α, e' j α = ∑ γ, M j α γ • e j γ ∧ f' j α = ∑ γ, M j α γ • f j γ) →
    hon v r e' f' = hon v r e f
  ren : ∀ g : ℕ → Ren, (∀ j s, c.ξ j s ∘ (g j).1 = c.ξ j s) → c.Ad (fun j α => f j α ∘ (g j).1.symm) →
    c.K.S.ren g (hon v r e f) = hon v r e fun j α => f j α ∘ (g j).1.symm
structure AffS (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  aff : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (b : ∀ j, σ → c.Co j → ℤ) e' f', c.Sm' e' f' → IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) →
    (∀ᶠ j in c.UU, ∀ α, f' j α = f j α + c.lin j (b j α) ∧ ∀ y, (((fun y => (e j α y : o.𝔞 j)) ᵥ* fromCols (g j r).a (g j r).b) y -
      (Sum.elim (e' j α) (b j α) y : ℤ)) ^ (c.Q j ^ (2 * k - 1 - r) * c.D₁ j) = 0) →
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e' f')
  span : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)), IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) → (∀ᶠ j in c.UU, ∀ α, (∀ y, |e j α y| ≤ c.Q j ^ c.lam) ∧
    (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).b = 0 ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* ((g j r).a - 1) ∈
      Submodule.span (o.𝔞 j) ((fun α y => (e j α y : o.𝔞 j)) '' {γ | f j γ = 0})) →
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e f)
  spl : ∀ (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (d : ∀ j, (c.LevelEntryIndex j → ℤ) → ℕ) y, IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) →
    y = c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _ * affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) →
    c.K.S.gr (ι := (WindowMonomialIndex v).mul o.ν) (fun j z => d j (node v j z.1)) 1 y = y
  jet : ∃ y, (∀ α, At (2 * k - 1 - r) (fun j s => form j (node v j s) (e j α) + f j α) (y α)) ∧
    c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => jet v j _ * gamM v j _) (hon v r e f) = finsetBoxSum Finset.univ y
structure GhS (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  run : ∀ i d, i + d ≤ 2 * k → c.red v (c.K.S.op (κ := WindowMonomialIndex v) (fun j => gamM v j _) (run v i d e f)) = nz v (fun _ => d) e f
  wd : ∀ i d : σ → ℕ, (∀ α, i α + d α ≤ 2 * k) → c.red v (c.K.S.op (κ := WindowMonomialIndex v) (fun j => gamM v j _) (wd v i d e f)) = nz v d e f
def atm (r : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) (α : σ) : c.K.S.X (WindowMonomialIndex v) := hon v (r α) (σ := Unit) (fun j _ => e j α) fun j _ => f j α
omit v in
def Gen (r : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := (∀ α, r α < 2 * k) ∧ c.Ad f ∧ ∀ i, c.Sm' (σ := {α // r α = i}) (fun j α => e j α) fun j α => f j α
omit v in
variable (c) in
def Pv {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) : Prop := (∀ j, Loc (Y j)) ∧ ∃ (C : ℝ) (I : ℕ), ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j ∧
  ∃ 𝓘 : Finset Name, DependsOn (Y j) (𝓘 : Set Name) ∧ ∀ s : c.Co j, I ≤ s.2 → nm (c.μ s.1 j) (c.nc j s) ∉ 𝓘
structure RegX (r : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop where
  split : ∀ i < 2 * k, (∀ α, r α = i) → hon v i e f = finsetBoxSum Finset.univ (atm v r e f)
  flat : HadamardCones.Flat (Set.range (atm v r e f)) ∧ ∀ α γ, α ≠ γ → ip (atm v r e f α) (atm v r e f γ) = 0
  nrm : ∀ α, Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 (nrm (atm v r e f α) ^ 2))
  perp : HadamardCones.Perp (Set.range (atm v r e f)) {y | ∃ (Γ : ℕ → Type) (Y : ∀ j, NameSampleSpace → Γ j), c.Pv Y ∧ y = c.K.pt (WindowMonomialIndex v) Y}
  pos : ∀ α {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), (∀ j, Loc (Y j)) → (∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) → 0 ≤ ip (atm v r e f α) (c.K.pt (WindowMonomialIndex v) Y)
  shift : ∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) f', c.Pv Y → Gen r e f' → (∀ᶠ j in c.UU, ∀ α, JetTheory.FunOf (f' j α - f j α) (Y j)) →
    finsetBoxSum Finset.univ (atm v r e f') ⊞₂ c.K.pt (WindowMonomialIndex v) Y = finsetBoxSum Finset.univ (atm v r e f) ⊞₂ c.K.pt (WindowMonomialIndex v) Y
  small : ∀ f', Gen r e f' → (∀ α, Tendsto (fun j => JetTheory.H (f' j α - f j α) / c.lg j) c.UU (𝓝 0)) → atm v r e f' = atm v r e f
variable (c)
def AllK (p : ∀ (v : Win c.F) {σ : Type} [Fintype σ], ℕ → c.Fm σ → (ℕ → σ → NameSampleSpace → ℤ) → Prop) : Prop :=
  ∀ v, c.WindowInRange v → ∀ (σ : Type) [Fintype σ], ∀ r < 2 * k, ∀ (e : c.Fm σ) f, c.Sm' e f → p v r e f
def Gh : Prop := ∀ᶠ v in c.most, ∀ (σ : Type) [Fintype σ] (e : c.Fm σ) f, c.Sm' e f → Ind (c := c) (fun j => (v j).p) e → GhS v e f
structure Regs : Prop where
  reg : c.Reg
  alg : ∀ v, c.WindowInRange v → Alg v ∧ HatS v
  hon : c.AllK fun v _ _ r e f => PartsDef9 v r e f ∧ AffS v r e f
  gh : c.Gh
  x : ∀ v, c.WindowInRange v → ∀ (σ : Type) [Fintype σ] (r : σ → ℕ) e f, Gen r e f → RegX v r e f
end Rc
def PartsDef2 (p : ∀ {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} (c : Rc A 𝕂 k ℛ 𝒞), c.Kit → Prop) : Prop :=
  ∀ {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} (c : Rc A 𝕂 k ℛ 𝒞) κ, p c κ
open Rc
def PartsDef31 : Prop := AllR fun c => Nonempty c.Kit
def PartsDef26 : Prop := PartsDef2 fun c _ => ∀ v, c.WindowInRange v → Alg v
def PartsDef29 : Prop := PartsDef2 fun c _ => ∀ v, c.WindowInRange v → HatS v
def PartsDef32 : Prop := PartsDef2 fun _ κ => StarS κ
def PartsDef30 : Prop := PartsDef2 fun c _ => c.AllK fun v _ _ r e f => PartsDef9 v r e f
def PartsDef25 : Prop := PartsDef2 fun c _ => c.AllK fun v _ _ r e f => AffS v r e f
def PartsDef28 : Prop := PartsDef2 fun c _ => c.Gh
def RQStmt : Prop := PartsDef2 fun c _ => ∀ᶠ v in c.most, ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) f,
  (∀ᶠ j in c.UU, Function.Injective (ρ j)) → c.Adm f → RegQ v σ ρ f
def PartsDef33 : Prop := PartsDef2 fun c _ => ∀ v, c.WindowInRange v → ∀ (σ : Type) [Fintype σ] (r : σ → ℕ) e f, Gen r e f → RegX v r e f
def PartsDef34 : Prop := AllR fun c => c.Regs

theorem Rc.Adm.ad {c : Rc A 𝕂 k ℛ 𝒞} {σ : Type} [Fintype σ] {f : ℕ → σ → NameSampleSpace → ℤ} (h : c.Adm f) : c.Ad f :=
  ⟨0, by simpa [show ∀ j, c.lin j 0 = 0 from fun j => funext fun _ => by simp [lin]] using h⟩
theorem Rc.FormSmallnessCondition.sm' {c : Rc A 𝕂 k ℛ 𝒞} {σ : Type} [Fintype σ] {e : c.Fm σ} {f} (h : c.FormSmallnessCondition e f) : c.Sm' e f := ⟨h.1.ad, by
  filter_upwards [h.2, c.Q_top.eventually_ge_atTop 1] with j a q
  have p : ∀ i i', i ≤ i' → (c.Q j : ℤ) ^ i ≤ (c.Q j ^ i' : ℕ) := fun i i' l => by exact_mod_cast Nat.pow_le_pow_right q l
  exact ⟨a.1, fun α => ⟨fun y => ((a.2 α).1 y).trans (p _ _ (by omega)), fun ω => ((a.2 α).2 ω).trans (p _ _ (by omega))⟩⟩⟩
theorem reg_of (H : PartsDef30) (a : PartsDef25) (q : RQStmt) : PartsDef2 fun c _ => c.Reg := fun c κ =>
  ⟨fun v i σ _ r l e f s => have H := H c κ v i σ r l e f s.sm'; have a := a c κ v i σ r l e f s.sm'
    { ex := H.ex
      ren := fun g p p' => H.ren g p p'.ad
      aff := fun o g g₀ e' f' s' t h => a.aff o g (fun j α => e j α ᵥ* (g₀ j).b) e' f' s'.sm' t (h.mono fun j h α => ⟨funext (h α).2.1, fun y => by
        rw [← (h α).2.2 y, vecMul_sub, (h α).1]
        cases y <;> simp [vecMul, dotProduct]⟩)
      span := fun o g z t h => a.span o g t ((h.and s.2).mono fun j ⟨h, s⟩ α => ⟨(s.2 α).1, (h α).1, by
        rw [z, vecMul_sub, vecMul_one]
        simpa using sub_mem (h α).2 (Submodule.subset_span ⟨α, rfl⟩)⟩)
      spl := a.spl }, q c κ⟩
theorem parts_lemma125 (K : PartsDef31) (g : PartsDef26) (t : PartsDef29) (H : PartsDef30) (a : PartsDef25) (h : PartsDef28) (q : RQStmt) (x : PartsDef33) : PartsDef34 := fun k A dg 𝒮 𝒮₁ =>
  (K k A dg 𝒮 𝒮₁).mono fun _ K 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ e₃ e₄ => let ⟨κ⟩ := K 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄
  ⟨reg_of H a q c κ, fun v i => ⟨g c κ v i, t c κ v i⟩, fun v i σ _ r l e f s => ⟨H c κ v i σ r l e f s, a c κ v i σ r l e f s⟩, h c κ, x c κ⟩

end TranscendenceDegreeOne.E
