import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part01

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}

section
variable {R : Type} [CommRing R] {J : ℕ} [NeZero J]
abbrev BlockAffineMaps (n J : ℕ) (R : Type) := Aff (Le n J) (Co J) R
def ix (J : ℕ) [NeZero J] (i : ℕ) : Fin J := Fin.ofNat J i
def dm (u : R) (g : Matrix (Fin n) (Fin n) R) : Matrix (Option (Fin n)) (Option (Fin n)) R :=
  fun a a' => a.elim (a'.elim u fun _ => 0) fun a => a'.elim 0 (g a)
def lam (u : Fin n → R) : Matrix (Option (Fin n)) (Option (Fin n)) R := fun a a' => a.elim (a'.elim 0 u) fun _ => 0
def blockShear₂ (i i' : ℕ) (g : Matrix (Option (Fin n)) (Option (Fin n)) R) : BlockAffineMaps n J R := ⟨1 + g ⊗ₖ single (ix J i) (ix J i') 1, 0⟩
def trc (i : ℕ) (ξ : Fin 4 × ℕ) (u : Fin n → R) : BlockAffineMaps n J R := ⟨1, fun e s => if e.2 = ix J i ∧ s = (ξ.1, ix J ξ.2) then e.1.elim 0 u else 0⟩
def frm (u : R) (g : Matrix (Fin n) (Fin n) R) : BlockAffineMaps n J R := ⟨dm u g ⊗ₖ 1, 0⟩
def swp (i i' : ℕ) : BlockAffineMaps n J R := ⟨(1 : Matrix _ _ R) ⊗ₖ (Equiv.swap (ix J i) (ix J i')).permMatrix R, 0⟩
def Keeps (h : BlockAffineMaps n J R) (i i' : ℕ) : Prop := ∀ a, h.a (some a, ix J i) = Pi.single (some a, ix J i') 1 ∧ h.b (some a, ix J i) = 0
def Cen (h : BlockAffineMaps n J R) : Prop := h.b = 0 ∧ ∃ u u' : Matrix (Fin J) (Fin J) R, h.a = dm 0 1 ⊗ₖ u + dm 1 0 ⊗ₖ u'
def big (h : BlockAffineMaps n J R) : Matrix (Le n J × Co J) (Le n J × Co J) R := h.a ⊗ₖ 1
variable {σ : Type} [Fintype σ] {q w ν : ℕ}
def Pm.mo (e : Pm σ q w ν) : σ × Fin w →₀ ℕ := Finsupp.equivFunOnFinite.symm fun y => e.1 y
def matP (q ν : ℕ) (τ : MumfordTateTateForms.AW.Pu w σ R →ₐ[R] MumfordTateTateForms.AW.Pu w σ R) : Matrix (Pm σ q w ν) (Pm σ q w ν) R := fun d e => (τ (.monomial e.mo 1)).coeff d.mo
def thr {𝔞 ι μ : Type} [CommRing 𝔞] [Fintype μ] [DecidableEq μ] (r : 𝔞 →+* Matrix μ μ R) (t : Matrix ι ι 𝔞) : Matrix (ι × μ) (ι × μ) R := fun y z => r (t y.1 z.1) y.2 z.2
end

namespace Cx
variable (c : Cx A T x)
abbrev UU : Filter ℕ := c.b.U
abbrev V := Va m c.B c.Γ
abbrev Zn (j : ℕ) := ZMod (l ^ c.ν j)
abbrev G (j : ℕ) : Type := (T.Λ (c.ν j)).G
abbrev FirstLevelIndexType (j : ℕ) := (BlockAffineMaps n (c.J j) (c.Zn j))ˣ
abbrev FirstAmbientIndex : ExponentialSizeIndexSets c.b := { ι := c.G, fin := fun j => (T.Λ (c.ν j)).fin, small := c.Gs }
abbrev Fx : ExponentialSizeIndexSets c.b := { ι := c.FirstLevelIndexType, small := c.Fs }
abbrev SecondLevelIndexType (j : ℕ) := Le n (c.J j) × Co (c.J j)
def lg (j : ℕ) : ℝ := Real.log (c.Q j)
def sc (i j : ℕ) : ℕ := c.Q j / c.κ j ^ (i * c.E)
abbrev wt (q : ℕ → ℕ) (j : ℕ) : ℕ := min (q j) (2 * c.Q j) ^ (2 * k - 1) * (c.Q j / c.κ j ^ (2 * c.E))
abbrev ModulusAmbientIndex (q : ℕ → ℕ) : ExponentialSizeIndexSets c.b := { ι := fun j => Pm (c.SecondLevelIndexType j) (q j) (2 * k) (c.wt q j), small := c.Ps q }
def D (j : ℕ) : ℕ := c.Q j / c.τ j ^ 3
def D₁ (j : ℕ) : ℕ := c.τ j ^ c.C
def a₀ (j : ℕ) : ℕ := c.τ j ^ (3 * c.C)
def ρ (j : ℕ) : ℕ := ⌊(c.τ j : ℝ) ^ (1 / 200 : ℝ)⌋₊
def δ : ℝ := 4 * c.E / c.B
def lv (z v u : ℕ → ℕ) : MonomialBoxLevel c.b c.V where
  s j y := max 1 (min (y.elim (z j) (Sum.elim (fun _ => v j) fun _ => u j)) (c.top.s j y))
  pos _ _ := lt_max_of_lt_left one_pos
  small := c.top.small_of (fun _ _ => lt_max_of_lt_left one_pos) fun j y => max_le (c.top.pos j y) (min_le_right _ _)
def aD (p : ℕ → ℕ) (i : ℕ) : MonomialBoxLevel c.b c.V := c.lv (fun j => p j * (i * c.D j)) (fun j => p j * (c.τ j * c.D j)) fun j => p j * c.sc 1 j
def a₁ : MonomialBoxLevel c.b c.V := c.lv c.D₁ (c.ρ * c.D₁) 1
variable {c} in
def Wide (a : MonomialBoxLevel c.b c.V) : Prop := (∀ᶠ j in c.UU, c.D₁ j ≤ a.s j none ∧ ∀ y, a.s j y ≤ c.top.s j y) ∧
  ∀ i, Tendsto (fun j => a.n j / a.s j (some (.inl i))) c.UU (𝓝 0)
abbrev CombinedAmbientData := c.FirstAmbientIndex.mul c.Fx
abbrev AmbientAtLevel (M : ExponentialSizeIndexSets c.b) (a : MonomialBoxLevel c.b c.V) := amb (c.CombinedAmbientData.mul M) a
def mo (X : ℕ → ℕ) : Filter (Win c.F) := U.mo c.b c.F (fun j => 4 * X j / Real.log (c.lg j)) fun j => pr4 (X j)
abbrev most := c.mo c.Q
abbrev mostP := c.mo fun j => c.Q j ^ (4 * k + 2)
def Z (j : ℕ) (e : Le n (c.J j)) : NameSampleSpace → c.Zn j := coord (l ^ c.ν j) (c.nl j (.inl e))
def ξ (j : ℕ) (s : Co (c.J j)) : NameSampleSpace → ℤ := iv (coord (c.μ s.1 j) (c.nl j (.inr (.inl s))))
def un' (h : ∀ j, BlockAffineMaps n (c.J j) (c.Zn j)) (j : ℕ) : c.FirstLevelIndexType j := PeriodBoundGradedLattices.unitOrOne₂ (h j)

structure Pl where
  F : ℕ → Type
  K : ℕ → Type
  [fF : ∀ j, Field (F j)]
  [fK : ∀ j, Field (K j)]
  W : ∀ j, LeveledPartitionPartyModel (F j)
  S : Sys W c.b K
  f : ∀ j, ℤi →+* K j
attribute [instance] Pl.fF Pl.fK
abbrev K : c.Pl := { F := _, K := c.F.L, W := _, S := c.g.toGlobalLocalConeSystem.S, f := fun j => (algebraMap (𝓞 (c.F.L j)) _).comp (c.gi j).toRingHom }
abbrev pl (v : Win c.F) : c.Pl := { F := _, K := fun j => (v j).k, W := _, S := c.g.toGlobalLocalConeSystem.Z v, f := fun j => (v j).ρ.comp (c.gi j).toRingHom }
def b₁ (j : ℕ) (α : c.G j) : MvPolynomial (c.G j × c.G j) ℤ := .X ((c.fr j).b₀ α).1 * .X ((c.fr j).b₀ α).2
namespace Pl
variable {c} (p : c.Pl) {M : ExponentialSizeIndexSets c.b}
abbrev L (j : ℕ) := LL c.V (p.K j)
abbrev X (M : ExponentialSizeIndexSets c.b) (a : MonomialBoxLevel c.b c.V) := p.S.X (c.AmbientAtLevel M a)
def vK (j : ℕ) (i : Fin m) : LevelCoefficients c.V (p.K j) := algebraMap (MvPolynomial c.V (p.K j)) _ (.X (.inl i) + .C (p.f j (c.c i))) / 2 ^ c.a
def xL (j : ℕ) : Option (Fin m) → p.L j := zv (xv _ _ none) fun i => HahnSeries.C (p.vK j i)
def ser (j : ℕ) (t : ℕ → MvPolynomial (Fin m) ℤ) : p.L j := HahnSeries.ofPowerSeries ℤ _ (.mk fun r =>
  MvPolynomial.aeval (p.vK j) (t r) / (Δ.M * MvPolynomial.aeval (p.vK j) Δ.De) ^ (Δ.c * (r + 1)))
def tr (j : ℕ) (P : c.G j → MvPolynomial (c.G j × c.G j) ℤ) (a : Fin n → c.Zn j) : Matrix (c.G j) (c.G j) (p.L j) :=
  fun α α' => p.ser j ((c.fr j).t (c.b₁ j α * P α') a)
def Θ (M : ExponentialSizeIndexSets c.b) : LaurentMatrixFamily c.V p.K (c.CombinedAmbientData.mul M) (c.CombinedAmbientData.mul M) := fun j => ((∑ a, p.tr j (c.b₁ j) a) ⊗ₖ 1) ⊗ₖ 1
variable (a : MonomialBoxLevel c.b c.V)
def kk (h : ∀ j, c.FirstLevelIndexType j) : p.X M a → p.X M a := p.S.op fun j => mx _ fun y => (((y.1.1.1, y.1.1.2 * h j), y.1.2), y.2)
def sd (s : ∀ j, (Fin n → c.Zn j) → c.FirstLevelIndexType j) : p.X M a → p.X M a :=
  gate p.S a (p.Θ M) fun j => ∑ u, (p.tr j (c.b₁ j) u ⊗ₖ mx _ (· * s j u)) ⊗ₖ 1
def seed (i : ℕ) (ξ : Fin 4 × ℕ) : p.X M a → p.X M a := p.sd a fun _ u => PeriodBoundGradedLattices.unitOrOne₂ (trc i ξ u)
def tm {M' : ExponentialSizeIndexSets c.b} (t : LaurentMatrixFamily c.V p.K M' M) : p.X M a → p.X M' a := mv p.S a (ι := c.CombinedAmbientData.mul M) (κ := c.CombinedAmbientData.mul M') fun j => (1 : Matrix (c.CombinedAmbientData.ι j) (c.CombinedAmbientData.ι j) (p.L j)) ⊗ₖ t j
def Φ (q : ℕ → ℕ) (a' : MonomialBoxLevel c.b c.V) (y : p.X M a) : p.X M a' :=
  gate p.S a' (p.Θ M) (fun j => ((∑ u, p.tr j (c.b₁ j · ^ q j) u) ⊗ₖ 1) ⊗ₖ 1) (levelFrobenius p.S a a' y)
def ind : p.S.X (amb M a) → p.X M a := cop p.S c.CombinedAmbientData (fun _ y => ((y.2, y.1.1), y.1.2)) fun j y => c.π j y.2
def cn (y : p.S.X M) : p.X M a := p.ind a (p.S.cp 1 y)
def ex (M : ExponentialSizeIndexSets c.b) : p.X (one c.b) a → p.X M a := cop p.S M (fun _ y => ((y.1.1.1, y.2), y.1.2)) 1
def St (Γ : ∀ j, c.FirstLevelIndexType j → Prop) (y : p.X M a) : Prop := ∀ (a' : MonomialBoxLevel c.b c.V) (ν : ExponentialSizeIndexSets c.b) (φ : LaurentMatrixFamily c.V p.K ((c.CombinedAmbientData.mul M).mul ν) ((c.CombinedAmbientData.mul M).mul ν)),
  Fit a a' → LaurentMatrixAdmissible a' φ → (∀ᶠ j in c.UU, ∀ q q', (Matrix.of fun i i' => φ j (i, q) (i', q')) ∈ Submodule.span (p.L j)
    {φ | ∃ β u h, Γ j h ∧ φ = (p.tr j (c.b₁ j β * c.b₁ j ·) u ⊗ₖ mx _ (· * h)) ⊗ₖ 1 ∨ φ = (p.tr j (c.b₁ j) u ⊗ₖ mx _ (· * h)) ⊗ₖ 1 ∧ Γ j h}) →
  gate p.S a' (κ := (c.CombinedAmbientData.mul M).mul ν) (fun j => p.Θ M j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (p.L j))) φ (wid p.S a' ν (up p.S a a' y)) = wid p.S a' ν (up p.S a a' y)
def pt (ι : ExponentialSizeIndexSets c.b) {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) : p.S.X ι := p.S.par fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j)
def cell₃ (ι : ExponentialSizeIndexSets c.b) {σ : Type} (μ : ℕ → ℕ) (u : ∀ j, c.Zn j) (e : σ → Option (Fin n)) (i : ℕ) : p.S.X ι :=
  p.pt ι fun j ω s => (u j * c.Z j (e s, ix _ i) ω).val / μ j
def DistinguishedAmbientElement (M : ExponentialSizeIndexSets c.b) (i : ℕ) : p.X M a := p.cn a (p.cell₃ M 1 1 some i)
def sh (i i' : ℕ) : p.X M a → p.X M a := p.kk a (c.un' fun _ => blockShear₂ i i' (dm 0 1))
def off (i I : ℕ) : p.X M a → p.X M a := prj {g | ∃ i' ≥ I, g = p.sh a i i'}
end Pl
def kp (i : ℕ) (j : ℕ) (h : c.FirstLevelIndexType j) : Prop := Keeps h.1 i i
abbrev red (v : Win c.F) {ι : ExponentialSizeIndexSets c.b} : c.K.S.X ι → (c.pl v).S.X ι := c.g.toGlobalLocalConeSystem.red v
abbrev HeightIndexedElementSet (H : ℕ → ℕ) (ι : ExponentialSizeIndexSets c.b) : Set (c.K.S.X ι) := c.g.toGlobalLocalConeSystem.K (fun j => max (c.b.H₀ j ^ 2) (H j)) ι

def rt (s i : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * i / s)
def tor {s : Option c.V → ℕ} (e : Box s) : Option c.V → ℂ := fun y => y.elim (universalCoverComplexValue x + c.r * rt (s none) (e none)) fun y => rt (s (some y)) (e (some y))
def rd {M : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (θ : ∀ j, c.G j → c.FirstLevelIndexType j) (t : ∀ j, Matrix (Fin n) (Fin n) ℂ → Matrix (M.ι j) (M.ι j) ℂ) :
    Mat (fun _ => ℂ) (c.AmbientAtLevel M a) (c.AmbientAtLevel M a) := fun j y z =>
  let y' := c.sec (c.tor y.2 none, fun i => c.tor y.2 (some (.inl i)))
  if y.1.1.2 = z.1.1.2 * θ j y.1.1.1 then (c.fr j).val (c.b₁ j z.1.1.1) y.1.1.1 y' * (∏ v, c.tor y.2 v ^ (z.2 v : ℕ)) * t j (Δ.Y y') y.1.2 z.1.2 else 0
def fl (j : ℕ) (g : c.G j) : c.FirstLevelIndexType j := PeriodBoundGradedLattices.unitOrOne₂ (frm 1 g.1.1)
def jc (f : UniversalCover₂ Δ.x → ℂ) (β : Option (Fin m) → ℕ) : ℂ :=
  (Finset.univ.toList.flatMap fun i => List.replicate (β i) i).foldr pd f x / ∏ i, ((β i).factorial : ℂ)
def jj {M M' : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (θ : ∀ j, c.G j → M'.ι j → c.FirstLevelIndexType j) (t : Mat (fun _ => ℂ) M' M) : Mat (fun _ => ℂ) (c.AmbientAtLevel M' a) (c.AmbientAtLevel M a) := fun j y z =>
  if y.1.1.2 = z.1.1.2 * θ j y.1.1.1 y.1.2 then jc (x := x) (fun y' => (c.fr j).val (c.b₁ j z.1.1.1) y.1.1.1 y' * universalCoverComplexValue y' ^ (z.2 none : ℕ) *
    ∏ i, (2 ^ c.a * vv y' i - c.c i) ^ (z.2 (some (.inl i)) : ℕ)) (fun i => y.2 (i.map .inl)) * t j y.1.2 z.1.2 else 0
abbrev see (S : Sight c.b c.F) {ι κ : ExponentialSizeIndexSets c.b} (t : Mat (fun _ => ℂ) κ ι) (y : c.K.S.X ι) : (c.g.lk S).Y κ := (c.g.lk S).act (fun j _ => t j) ((c.g.lk S).red y)
def Car {M : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (t : ∀ j, Matrix (Fin n) (Fin n) ℂ → Matrix (M.ι j) (M.ι j) ℂ) (w : c.K.S.X M) (y : c.K.X M a) : Prop :=
  y ∈ c.HeightIndexedElementSet (a.s · none) _ ∧ Slow c.σ a.n fun S => ∀ a', Fit a a' → (∀ᶠ j in c.UU, a'.s j none = a.s j none) →
    c.see S (c.rd a' c.fl t) (up c.K.S a a' y) = (c.g.lk S).red (c.K.cn a' w)
def car {M : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (t : ∀ j, Matrix (Fin n) (Fin n) ℂ → Matrix (M.ι j) (M.ι j) ℂ) (w : c.K.S.X M) : c.K.X M a :=
  @epsilon _ ⟨0⟩ (c.Car a t w)
def hat (a : MonomialBoxLevel c.b c.V) (s : Fin 4) (i : ℕ) : c.K.X (one c.b) a := c.car a (fun _ _ => 1) (c.K.cell₃ _ (c.μ s) 1 some i)
end Cx

end JetModuleSystems.S
