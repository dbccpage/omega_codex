import Gln.GaussianModel.ArthurParameters.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Matrix
open Chevalley (exp matrixAt_exp)
open scoped AdeleRing Nat
variable {ι κ n E R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] [Field E] [NumberField E] [CommRing R] {C : Cartan ι}

structure Datum (C : Cartan ι) (κ : Type) [Fintype κ] where
  (root coroot : ι → κ → ℤ)
  pairing (i j) : root i ⬝ᵥ coroot j = C.A i j

structure Split (D : Datum C κ) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → κ → ℤ
  span_wt : Submodule.span ℤ (Set.range wt) = ⊤
  (e f : ι → Matrix n n ℤ)
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + D.root i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - D.root i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · ⬝ᵥ D.coroot i) else 0
  dvd_e (i k a b) : (k ! : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (k ! : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i

namespace Split
variable {D : Datum C κ} (G : Split D n) (v : HeightOneSpectrum (𝓞 E))

def torus (z : κ → Rˣ) : GL n R := Units.map (diagonalRingHom n R).toMonoidHom (MulEquiv.piUnits.symm fun a => ∏ k, z k ^ G.wt a k)

variable (R) in
def points : Subgroup (GL n R) := .closure (Set.range G.torus ∪ {g | ∃ i c, g.1 = exp (G.e i) c ∨ g.1 = exp (G.f i) c})

def IsUnipotent (g : GL n R) : Prop := g ∈ G.points R ∧ ∀ a b, (g.1 - 1) a b ≠ 0 → G.wt a - G.wt b ∈ AddSubsemigroup.closure (Set.range D.root)

theorem matrixAt_torus (z) : matrixAt v (G.torus z) ∈ Set.range G.torus := by
  let u : v.adicCompletion E →* 𝔸[E] := ⟨⟨fun x => 1 + adeleAt v (x - 1), by simp⟩, fun x y => by
    simp only [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by ring, map_add, map_mul]; ring⟩
  refine ⟨fun k => Units.map u (z k), Units.ext (Matrix.ext fun a b => ?_)⟩
  change diagonal (fun a => (∏ k, Units.map u (z k) ^ G.wt a k).1) a b =
    (1 : Matrix n n _) a b + adeleAt v (diagonal (fun a => (∏ k, z k ^ G.wt a k).1) a b - (1 : Matrix n n _) a b)
  simp only [← map_zpow, ← map_prod, Units.coe_map]
  by_cases e : a = b <;> simp [e, u, one_apply, -map_prod]

def place : G.points (v.adicCompletion E) →* G.points 𝔸[E] :=
  ((matrixAt v).comp (Subgroup.subtype _)).codRestrict _ fun x => (show G.points _ ≤ (G.points 𝔸[E]).comap (matrixAt v) from
    (Subgroup.closure_le _).2 fun _ h => Subgroup.subset_closure <| h.imp (fun ⟨z, e⟩ => e ▸ G.matrixAt_torus v z)
      fun ⟨i, _, h⟩ => ⟨i, _, h.imp (matrixAt_exp v) (matrixAt_exp v)⟩) x.2

variable (E) in
def rational : Subgroup (G.points 𝔸[E]) := ((G.points E).map (GeneralLinearGroup.map (algebraMap E 𝔸[E]))).subgroupOf _

variable (E) in
abbrev Space := G.points 𝔸[E] ⧸ G.rational E

instance (priority := high) : MeasurableSpace (G.Space E) := borel _

def integral : Subgroup (G.points (v.adicCompletion E)) :=
  ((G.points (v.adicCompletionIntegers E)).map (GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)))).subgroupOf _

def hecke (x : G.points (v.adicCompletion E)) (f : G.points (v.adicCompletion E) → ℂ) : ℂ :=
  ∑ᶠ y ∈ MulAction.orbit (G.integral v) (QuotientGroup.mk x : _ ⧸ G.integral v), f y.out

def IsPlaneWave (g : κ → ℂˣ) (f : G.points (v.adicCompletion E) → ℂ) : Prop :=
  ∃ ρ : ι → ℝ, (∀ j, ∑ i, ρ i * C.A i j = 1) ∧
    ∀ (x u) (μ : κ → ℤ) (ϖ : (v.adicCompletion E)ˣ), ∀ k ∈ G.integral v, G.IsUnipotent u → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
      x.1 = u * G.torus (ϖ ^ μ ·) * k.1 → f x = (∏ i, (g i : ℂ) ^ μ i) / ((v.asIdeal.absNorm : ℝ) ^ ∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ) : ℝ)

def InSpectrum (g : κ → ℂˣ) : Prop :=
  ∃ (m : Measure (G.Space E)) (f : _), SigmaFinite m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m ∧ G.IsPlaneWave v g f ∧
    ∀ S : Finset (G.points (v.adicCompletion E)), ∀ ε > 0, ∃ ψ : G.Space E → ℂ,
      Measurable ψ ∧ eLpNorm ψ 2 m = 1 ∧ (∀ k ∈ G.integral v, ∀ ω, ψ (G.place v k • ω) = ψ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω => G.hecke v x (fun y => ψ (G.place v y⁻¹ • ω)) - G.hecke v x f * ψ ω) 2 m < ε

def Arthur : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ), G.InSpectrum v g →
    (∀ μ, (∀ i, D.root i ⬝ᵥ μ = 0) → ‖∏ k, (g k : ℂ) ^ μ k‖ = 1) ∧
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ →
      HasArthurForm b v.asIdeal.absNorm fun i => ∏ k, g k ^ D.coroot i k

end Split

def ArthurRamanujanSplitReductive : Prop := ∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : Cartan ι),
  (∀ G : Chevalley C n, G.Arthur) ∧ ∀ (κ : Type) [Fintype κ] (D : Datum C κ) (G : Split D n), G.Arthur

end ArthurParameters
