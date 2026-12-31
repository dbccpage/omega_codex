import Mathlib
set_option autoImplicit false
open MeasureTheory Complex Filter Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AW

structure Places where
  V : Type
  q : V → ℕ
  split : V → Prop
def Places.P (B : Places) : Type := {p : B.V × Bool × ℕ+ // p.2.1 = true → B.split p.1}
structure Base extends Places where
  Form : Type
  rank : Form → ℕ
  cond : Form → ℝ
  star : Form → Form
  dat : Form → toPlaces.P → ℂ
  φ : toPlaces.P → ℂ
  d : ℕ
  C₀ : ℕ

namespace Places
variable {B : Places}
def pl (p : B.P) : B.V := p.1.1
def deg (p : B.P) : ℕ := p.1.2.2
def nm (p : B.P) : ℕ := B.q (pl p) ^ deg p
def bar (p : B.P) : B.P :=
  if h : B.split p.1.1 then ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ else p
def mu (p : B.P) : ℂ := if ¬ B.split (pl p) ∧ Odd (deg p) then 1 else 0
def sh (a : B.P → ℂ) (u : ℂ) : B.P → ℂ := fun p => a p * (nm p : ℂ) ^ (-u)
def st (a : B.P → ℂ) : B.P → ℂ := fun p => conj (a (bar p))
def pr (a a' : B.P → ℂ) : ℂ := ∑' p, a p * a' (bar p)
def nsq (a : B.P → ℂ) : ℝ := ∑' p, ‖a p‖ ^ 2
def D (a a' : B.P → ℂ) : ℂ := exp (pr a a')
def part (lo hi : ℝ) (a : B.P → ℂ) : B.P → ℂ := fun p => if lo < nm p ∧ (nm p : ℝ) ≤ hi then a p else 0
def above (lo : ℝ) (a : B.P → ℂ) : B.P → ℂ := fun p => if lo < nm p then a p else 0
def off (S : Finset B.V) (a : B.P → ℂ) : B.P → ℂ := fun p => if pl p ∈ S then 0 else a p
def len (μ : B.P →₀ ℕ) : ℕ := μ.prod fun p k => nm p ^ k
def mono (a : B.P → ℂ) (μ : B.P →₀ ℕ) : ℂ := μ.prod fun p k => a p ^ k
def fact (μ : B.P →₀ ℕ) : ℕ := μ.prod fun _ k => k.factorial
section series
variable {R : Type} [CommRing R] [Algebra ℂ R]
def powerSeriesExp (L : MvPowerSeries B.P R) : MvPowerSeries B.P R := fun μ =>
  ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k)
def lin (l : B.P → R) : MvPowerSeries B.P R := fun μ =>
  ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0
def quad : MvPowerSeries B.P R := fun μ =>
  ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then 1 else 0
def QuadraticExpSeries (l : B.P → R) : MvPowerSeries B.P R := powerSeriesExp (lin l - (1 / 2 : ℂ) • quad)
end series
def HasBoundedNormMultiplicity (B : Places) : Prop := (∀ v, 2 ≤ B.q v) ∧ ∃ M : ℕ, ∀ m, {p : B.P | nm p = m}.Finite ∧ {p : B.P | nm p = m}.ncard ≤ M
end Places
open Places

def η₀ (ν : ℝ) : ℝ := Real.smoothTransition (1 - ν)
def hat (η : ℝ → ℂ) (z : ℂ) : ℂ := ∫ ν : ℝ, η ν * exp (z * ν)
def kk (α : ℂ) : ℂ := hat (fun ν => η₀ ν) α
def cut {B : Places} {R : Type} [CommRing R] [Algebra ℂ R] (Φ : MvPowerSeries B.P R) (a : B.P → ℂ) (Y : ℝ) : R :=
  ∑ᶠ μ : B.P →₀ ℕ, ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ Φ

abbrev OddUnitaryGroup (n : ℕ) := Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ
def DegenerateAlternatingMatrix (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  of fun i j => if i.val + j.val = 2 * n + 1 then (if i < j then 1 else -1) else 0
def grp (n : ℕ) (sp : Prop) : Subgroup (OddUnitaryGroup n) where
  carrier := {g | if sp then g.val.det = 1 else
    g.valᵀ * DegenerateAlternatingMatrix n * g.val = DegenerateAlternatingMatrix n ∧ g.val *ᵥ Pi.single 0 1 = Pi.single 0 1}
  one_mem' := by by_cases h : sp <;> simp [h, -mulVec_single]
  mul_mem' := by
    intro a b ha hb
    by_cases h : sp
    · simp only [h, if_true, Set.mem_ofPred_eq] at *
      simp [ha, hb]
    · simp only [h, if_false, Set.mem_ofPred_eq] at *
      refine ⟨?_, ?_⟩
      · rw [Submonoid.coe_mul, transpose_mul]
        calc _ = b.valᵀ * (a.valᵀ * DegenerateAlternatingMatrix n * a.val) * b.val := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [ha.1, hb.1]
      · rw [Submonoid.coe_mul, ← mulVec_mulVec, hb.2, ha.2]
  inv_mem' := by
    intro a ha
    have e1 : a.val * (a⁻¹).val = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
    have e2 : (a⁻¹).val * a.val = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    by_cases h : sp
    · simp only [h, if_true, Set.mem_ofPred_eq] at *
      have := congrArg Matrix.det e1
      rwa [det_mul, ha, one_mul, det_one] at this
    · simp only [h, if_false, Set.mem_ofPred_eq] at *
      refine ⟨?_, ?_⟩
      · calc _ = (a⁻¹).valᵀ * (a.valᵀ * DegenerateAlternatingMatrix n * a.val) * (a⁻¹).val := by rw [ha.1]
          _ = (a.val * (a⁻¹).val)ᵀ * DegenerateAlternatingMatrix n * (a.val * (a⁻¹).val) := by
            simp only [transpose_mul, Matrix.mul_assoc]
          _ = _ := by rw [e1]; simp
      · calc _ = (a⁻¹).val *ᵥ (a.val *ᵥ Pi.single 0 1) := by rw [ha.2]
          _ = _ := by rw [mulVec_mulVec, e2, one_mulVec]
instance (n : ℕ) (sp : Prop) : MeasurableSpace (grp n sp) := borel _

structure TowerWithFamilies (B : Base) where
  n : ℕ
  S : Finset B.V
  hμ : (v : B.V) → Measure (grp n (B.split v))
  DD : B.Form → B.Form → ℂ → ℂ
  Fam : Type
  T : Fam → ℝ
  ζ : Fam → B.V → Circle
  Ω : Fam → Type
  mΩ : ∀ i, MeasurableSpace (Ω i)
  μΩ : ∀ i, Measure (Ω i)
  Bern : ∀ i, ℝ → Submodule ℂ (Ω i → ℂ)
  Mem : Fam → Type
  fin : ∀ i, Fintype (Mem i)
  ev : ∀ i, Mem i → Ω i × ((v : B.V) → grp n (B.split v))
  mass : ∀ i, Mem i → ℝ
  ω : Fam → B.Form → ℂ → ℂ
  Γ : ∀ i, B.Form → ℂ → ℕ+ → Ω i → ℂ
  good : ∀ i, Set (Mem i)
  L : ∀ i, Mem i → ℂ → ℂ
attribute [instance] TowerWithFamilies.mΩ TowerWithFamilies.fin

structure Consts where
  A : ℕ
  C₁ : ℝ
  C : ℝ
def Consts.R (c : Consts) : ℕ := 2 * c.A + 1
def Consts.ϑ (c : Consts) : ℝ := 1 / ((c.R : ℝ) ^ 2 + 1)
def Consts.y (c : Consts) : ℝ := c.ϑ / 20

namespace TowerWithFamilies
variable {B : Base} (W : TowerWithFamilies B)
def N : ℕ := 2 * W.n + 1
abbrev K : Type := (v : B.V) → grp W.n (B.split v)
abbrev Pt (i : W.Fam) : Type := W.Ω i × W.K
def μK : Measure W.K := Measure.infinitePi W.hμ
def X (i : W.Fam) : ℝ := W.T i ^ W.N
def 𝓛 (i : W.Fam) : ℝ := Real.log (W.T i)
def ι (i : W.Fam) : ℝ := 1 / W.𝓛 i
def dat (π : B.Form) : B.P → ℂ := off W.S (B.dat π)
def φ : B.P → ℂ := off W.S B.φ
def EventuallyWithUniformConstant (P : W.Fam → ℝ → Prop) : Prop := ∃ K T₀ : ℝ, 0 < K ∧ ∀ i, T₀ ≤ W.T i → P i K
def EventuallyUpToEpsilonPower (P : W.Fam → ℝ → Prop) : Prop := ∀ ε > (0 : ℝ), W.EventuallyWithUniformConstant fun i K => P i (K * W.T i ^ ε)
def tracePowerAtPrime (i : W.Fam) (p : B.P) (g : W.K) : ℂ :=
  if B.split (pl p) then
    (if p.1.2.1 then conj (((W.ζ i (pl p) : ℂ) • (g (pl p)).val.val) ^ deg p).trace
      else (((W.ζ i (pl p) : ℂ) • (g (pl p)).val.val) ^ deg p).trace)
  else ((g (pl p)).val.val ^ deg p).trace
def x (i : W.Fam) (p : B.P) (g : W.K) : ℂ := (W.tracePowerAtPrime i p g - mu p) / (Real.sqrt (deg p) : ℂ)
def LenK (i : W.Fam) (l : ℝ) : Submodule ℂ (W.K → ℂ) := Submodule.span ℂ
  {f | ∃ μ : B.P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ W.S) ∧ (len μ : ℝ) ≤ l ∧ f = fun g => mono (fun p => W.x i p g) μ}
def Len (i : W.Fam) (l : ℝ) : Submodule ℂ (W.Pt i → ℂ) := Submodule.span ℂ
  {f | ∃ l₁ l₂ : ℝ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ l₁ * l₂ ≤ l ∧ ∃ b ∈ W.Bern i l₁, ∃ h ∈ W.LenK i l₂, f = fun z => b z.1 * h z.2}
def integralLpNorm (p : ℝ) (f : W.K → ℂ) : ℝ := (∫ g, ‖f g‖ ^ p ∂W.μK) ^ (1 / p)
def nrm (i : W.Fam) (p : ℝ) (f : W.Pt i → ℂ) : ℝ := ⨆ o, W.integralLpNorm p fun g => f (o, g)
def NormalizedExponentialFunction (i : W.Fam) (a : B.P → ℂ) (g : W.K) : ℂ := exp (∑' p, a p * W.x i p g - pr a a / 2)
def meanTr (i : W.Fam) (f : W.K → ℂ) (t : ℕ) (a : B.P → ℂ) : ℂ := ∫ g, f g * W.NormalizedExponentialFunction i (part 0 t a) g ∂W.μK
def placewiseMean (i : W.Fam) (f : W.K → ℂ) (a : B.P → ℂ) : ℂ := limUnder atTop fun t => W.meanTr i f t a
def mean (i : W.Fam) (f : W.Pt i → ℂ) (a : B.P → ℂ) : ℂ := ∫ o, W.placewiseMean i (fun g => f (o, g)) a ∂W.μΩ i
def E₀ (i : W.Fam) (f : W.Pt i → ℂ) : ℂ := ∫ o, ∫ g, f (o, g) ∂W.μK ∂W.μΩ i
def E (i : W.Fam) (f : W.Pt i → ℂ) : ℂ := ∑ τ, (W.mass i τ : ℂ) * f (W.ev i τ)
def TotalGoodMass (i : W.Fam) : ℝ := ∑ τ, if τ ∈ W.good i then W.mass i τ else 0
def V (i : W.Fam) : MvPowerSeries B.P (W.Pt i → ℂ) := QuadraticExpSeries fun p z => W.x i p z.2
def DL (π π' : B.Form) (z : ℂ) : ℂ := if π = π' then W.DD π π' z * (z + 1) / z else W.DD π π' z
def Res (π : B.Form) : ℝ := ‖W.DD π π 0‖
abbrev Ptc (B : Base) := B.Form × ℂ
def hm (ξ : Ptc B) : B.P → ℂ := sh (W.dat (B.star ξ.1)) (-ξ.2)
def hp (ξ : Ptc B) : B.P → ℂ := sh (W.dat ξ.1) ξ.2
def chg (ξ : Ptc B) : B.P → ℂ := W.hm ξ - W.hp ξ
def pf (α : ℂ) (ξ ξ₁ : Ptc B) : ℂ :=
  W.DL (B.star ξ.1) ξ₁.1 (α - ξ.2 - ξ₁.2) * W.DL ξ.1 (B.star ξ₁.1) (α + ξ.2 + ξ₁.2) *
    (W.DL ξ.1 ξ₁.1 (α + ξ.2 - ξ₁.2))⁻¹ * (W.DL ξ₁.1 ξ.1 (α + ξ₁.2 - ξ.2))⁻¹
def J (cf : List (Ptc B)) : B.P → ℂ := (cf.map W.chg).sum
def Γs (i : W.Fam) (α : ℂ) (cf : List (Ptc B)) (o : W.Ω i) : ℂ :=
  (cf.map fun ξ => ∑' m : ℕ+, W.Γ i ξ.1 ξ.2 m o * ((m : ℕ) : ℂ) ^ (-α)).prod
variable (c : Consts)
def H (i : W.Fam) : ℝ := W.T i ^ c.C₁
def Pool (i : W.Fam) (π : B.Form) : Prop := B.rank π ≤ c.R ∧ B.cond π ≤ W.H c i
def χ (i : W.Fam) (s : ℂ) : ℂ := (Real.sqrt Real.pi : ℂ)⁻¹ * ∫ t in (-2 * W.H c i)..(2 * W.H c i), exp ((s - t * I) ^ 2)
def nu (i : W.Fam) (σ : ℝ) (Φ : List (Ptc B) → ℂ) : ℂ :=
  ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹ *
    ∑ᶠ (π : Fin m → B.Form) (_ : (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R),
      ∫ t in Set.univ.pi fun _ : Fin m => Set.Icc (-3 * W.H c i) (3 * W.H c i),
        (∏ a, ∏ b, if a < b then W.pf 0 (π a, σ + t a * I) (π b, σ + t b * I) else 1) *
        (∏ a, W.ω i (π a) (σ + t a * I) * W.χ c i (σ + t a * I)) * Φ (List.ofFn fun a => (π a, σ + t a * I))

structure A3 : Prop where
  prob : ∀ v, IsProbabilityMeasure (W.hμ v)
  inv : ∀ v, (W.hμ v).IsMulLeftInvariant
  probΩ : ∀ i, IsProbabilityMeasure (W.μΩ i)
  mono : ∀ i, Monotone (W.Bern i)
  one : ∀ i, 1 ∈ W.Bern i 1
  mul : ∀ i l l', 1 ≤ l → 1 ≤ l' → ∀ b ∈ W.Bern i l, ∀ b' ∈ W.Bern i l', b * b' ∈ W.Bern i (l * l')
  cj : ∀ i l, ∀ b ∈ W.Bern i l, star b ∈ W.Bern i l
  meas : ∀ i l, ∀ b ∈ W.Bern i l, Measurable b ∧ ∃ M, ∀ o, ‖b o‖ ≤ M
  dim : ∃ M : ℕ, ∀ i l, 1 ≤ l → Module.Finite ℂ (W.Bern i l) ∧ (Module.finrank ℂ (W.Bern i l) : ℝ) ≤ M * (1 + Real.log l) ^ M
  sup : ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ K * l * W.integralLpNorm 2 f
  l31 : ∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm p f ≤ K * l ^ ε * W.integralLpNorm 1 f
  l32 : ∀ M : ℝ, ∃ K, ∀ i, let ball := {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)}
    (∀ a ∈ ball, ‖W.placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
      TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop ball ∧
      ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖sh a x p‖ ^ 2) →
        ‖W.placewiseMean i f a‖ ≤ K * W.integralLpNorm 2 f * l ^ x * Real.exp (nsq (sh a x) / 2)

def HasBoundedRank (π : B.Form) : Prop := B.rank π ≤ c.R
structure A4 : Prop where
  rank : ∀ π, 1 ≤ B.rank π ∧ 1 ≤ B.cond π
  star : ∀ π, B.star (B.star π) = π ∧ B.rank (B.star π) = B.rank π ∧ B.cond (B.star π) = B.cond π ∧
    B.dat (B.star π) = st (B.dat π)
  count : ∃ K, ∀ Q ≥ (1 : ℝ), {π | B.rank π ≤ c.R ∧ B.cond π ≤ Q}.Finite ∧
    ({π | B.rank π ≤ c.R ∧ B.cond π ≤ Q}.ncard : ℝ) ≤ K * Q ^ c.C
  b41 : ∃ K, (∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧ ∀ p, ‖B.φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)
  hol : ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → AnalyticOnNhd ℂ (W.DD π π') {z | -c.ϑ ≤ z.re}
  summ : ∀ π, B.rank π ≤ c.R → ∀ x > (0 : ℝ), Summable fun p => ‖sh (W.dat π) x p‖ ^ 2
  eq : ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → ∀ z : ℂ, 0 < z.re → W.DL π π' z = D (sh (W.dat π) z) (st (W.dat π'))
  b42 : ∀ ε > (0 : ℝ), ∃ K, ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
    ‖W.DD π π' z‖ ≤ K * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + ε)
  b43 : ∀ E δ : ℝ, 0 < δ → ∃ T₀, ∀ T ≥ T₀, ∀ x ≥ Real.log T ^ (-10 : ℝ), nsq (sh W.φ x) ≤ δ * Real.log T ∧
    ∀ π, B.rank π ≤ c.R → B.cond π ≤ T ^ E → nsq (sh (W.dat π) x) ≤ δ * Real.log T
  maj : ∃ (b : ℕ → ℝ) (r : ℕ) (G : ℂ → ℂ) (K : ℝ), (r : ℝ) ≤ c.C ∧ (∀ m, ∑ᶠ (p) (_ : nm p = m), ‖W.φ p‖ ^ 2 ≤ b m) ∧ b 0 = 0 ∧ b 1 = 0 ∧
    AnalyticOnNhd ℂ G {z | -c.ϑ ≤ z.re} ∧ (∀ z : ℂ, -c.ϑ ≤ z.re → ‖G z‖ ≤ K * (1 + ‖z‖) ^ c.C) ∧
    ∀ z : ℂ, 0 < z.re → Summable (fun m : ℕ => b m * (m : ℝ) ^ (-z.re)) ∧
      G z = z ^ r * exp (∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-z))
  zero_repulsion : ∀ E : ℝ, ∃ T₀, ∀ T ≥ T₀, ∀ π π₁ π₂ z₁ z₂, (∀ ρ ∈ [π, π₁, π₂], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ T ^ E) →
    (∀ z ∈ [z₁, z₂], |z.im| ≤ T ^ E ∧ -Real.log T ^ (-2 : ℝ) ≤ z.re) → W.DD π π₁ z₁ = 0 → W.DD π π₂ z₂ = 0 →
    π₁ = π₂ ∧ z₁ = z₂ ∧ deriv (W.DD π π₁) z₁ ≠ 0
  pairing_lower_bound : ∀ E ε : ℝ, 0 < ε → ∃ T₀, ∀ T ≥ T₀, ∀ π π', (∀ ρ ∈ [π, π'], B.rank ρ ≤ c.R ∧ B.cond ρ ≤ T ^ E) →
    ∀ z : ℂ, |z.re| ≤ Real.log T ^ (-3 : ℝ) → |z.im| ≤ T ^ E → ∀ m : ℝ,
    ((∃ z₀ : ℂ, |z₀.im| ≤ T ^ E + 1 ∧ -Real.log T ^ (-2 : ℝ) ≤ z₀.re ∧ W.DD π π' z₀ = 0 ∧ m = min 1 ‖z - z₀‖) ∨
      (m = 1 ∧ ∀ z₀ : ℂ, |z₀.im| ≤ T ^ E + 1 → -Real.log T ^ (-2 : ℝ) ≤ z₀.re → W.DD π π' z₀ ≠ 0)) →
    T ^ (-ε) * m ≤ ‖W.DD π π' z‖ ∧ ‖W.DD π π' z‖ ≤ T ^ ε * m
  brumleyBound₂ : ∃ K > (0 : ℝ), ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R → ∀ t : ℝ,
    K * (B.cond π * B.cond π' * (1 + |t|)) ^ (-c.C) ≤ ‖W.DD π π' (t * I)‖

structure A5 : Prop where
  pos : ∀ i τ, 0 ≤ W.mass i τ
  ωhol : ∀ i π, B.rank π ≤ c.R → AnalyticOnNhd ℂ (W.ω i π) {s | 0 < s.re ∧ s.re ≤ 2 * c.y}
  ωbd : W.EventuallyUpToEpsilonPower fun i K => ∀ π, B.rank π ≤ c.R → B.cond π ≤ 3 * W.H c i → ∀ s : ℂ, 0 < s.re → s.re ≤ 2 * c.y →
    |s.im| ≤ 3 * W.H c i →
    ‖W.ω i π s‖ ≤ K * W.T i ^ (c.C * s.re) * W.X i ^ (-(B.rank π : ℝ) * s.re) / (W.Res π * s.re ^ 2)
  ωcj : ∀ i π s, B.rank π ≤ c.R → 0 < s.re → s.re ≤ 2 * c.y → W.ω i (B.star π) (conj s) = conj (W.ω i π s)
  Γlen : ∃ K ≥ (1 : ℝ), ∀ i π s (m : ℕ+), B.rank π ≤ c.R → W.Γ i π s m ∈ W.Bern i (K * (m : ℕ))
  Γhol : ∀ i π m o, B.rank π ≤ c.R → Differentiable ℂ fun s => W.Γ i π s m o
  Γbd : ∃ K, ∀ i π s, B.rank π ≤ c.R → ∀ x : ℝ, -c.ϑ / 2 ≤ x - |s.re| → ∃ g : ℕ+ → ℝ,
    (∀ m o, ‖W.Γ i π s m o‖ * ((m : ℕ) : ℝ) ^ (-x) ≤ g m) ∧ Summable g ∧ ∑' m, g m ≤ K
  Γcj : ∀ i π s m o, B.rank π ≤ c.R → W.Γ i (B.star π) (conj s) m o = conj (W.Γ i π s m o)
  kuz : W.EventuallyWithUniformConstant fun i K => ∀ f ∈ W.Len i (W.X i ^ c.A), ∀ σ, W.ι i ≤ σ → σ ≤ c.y →
    ‖W.E i f - W.nu c i σ (fun cf => W.mean i (fun z => f z * W.Γs i 0 cf z.1) (W.J cf))‖ ≤
      K * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 f

structure G1 : Prop where
  ent : ∀ i, ∀ τ ∈ W.good i, Differentiable ℂ (W.L i τ)
  eq : ∀ i, ∀ τ ∈ W.good i, ∀ u : ℂ, 1 < u.re →
    W.L i τ u = exp (∑' p, sh W.φ u p * (W.tracePowerAtPrime i p (W.ev i τ).2 / (Real.sqrt (deg p) : ℂ)))
  bd : ∀ M : ℕ, 1 ≤ M → ∃ K, ∀ i, ∀ τ ∈ W.good i, ∀ u : ℂ, -(M : ℝ) ≤ u.re →
    ‖W.L i τ u‖ ≤ K * (W.X i * (1 + ‖u‖) ^ W.N) ^ (B.C₀ * M)

structure Ax : Prop where
  pl : B.toPlaces.HasBoundedNormMultiplicity
  A1 : 1 ≤ c.A ∧ 1 ≤ c.C₁ ∧ 1 ≤ c.C ∧ B.d ≤ c.R
  T1 : ∀ i, 2 ≤ W.T i
  a3 : W.A3 c
  a4 : W.A4 c
  a5 : W.A5 c
  g1 : W.G1
  pt : ∀ i, (∀ o o' : W.Ω i, o = o') ∧ ∀ π s m o, W.Γ i π s m o = if m = 1 then 1 else 0
def Often : Prop := ∀ ε > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ i, x ≤ W.𝓛 i ∧ W.𝓛 i ≤ 2 * x ∧ W.T i ^ (-ε) ≤ W.TotalGoodMass i
end TowerWithFamilies

def Base.OftenGood (B : Base) : Prop :=
  ∀ A₀ : ℕ, ∃ c : Consts, A₀ ≤ c.A ∧ ∀ N₀ : ℕ, ∃ W : TowerWithFamilies B, N₀ ≤ W.N ∧ W.Ax c ∧ W.Often
end ArtinGalois.AW
