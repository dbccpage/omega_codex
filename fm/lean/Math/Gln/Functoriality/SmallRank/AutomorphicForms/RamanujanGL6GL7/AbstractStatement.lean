import Mathlib
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
def pw (t : Multiset ℂ) (m : ℕ) : ℂ := (t.map (· ^ m)).sum
def tens (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
def cj (t : Multiset ℂ) : Multiset ℂ := t.map conj
def sc (c : ℂ) (t : Multiset ℂ) : Multiset ℂ := t.map (c * ·)
def e2 (t : Multiset ℂ) : Multiset ℂ := (t.powersetCard 2).map Multiset.prod
def s2 (η : ℂ) (t : Multiset ℂ) : Multiset ℂ := t.map (· ^ 2) + e2 t + sc η (e2 t)
def eul (t : Multiset ℂ) (x : ℂ) : ℂ := (t.map fun a => 1 - a * x).prod
def lev (t : Multiset ℂ) (r : ℝ) : Multiset ℂ := (t.filter fun a => ‖a‖ = r).map (· / (r : ℂ))
def IsUnitaryMultiset (U : Multiset ℂ) : Prop := ∀ a ∈ U, ‖a‖ = 1
section
variable {P : Type} (q : P → ℝ)
def PlaceNormCondition : Prop := (∀ v, 2 ≤ q v) ∧ ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)
def IsPartialEulerProduct (T : P → Multiset ℂ) (S : Finset P) (f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ z : ℂ, x₀ < z.re →
  HasProd (fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-z)))⁻¹) (f z)
def Ord (T : P → Multiset ℂ) (s₀ : ℝ) (m : ℕ) : Prop := ∀ᶠ S : Finset P in atTop, ∃ (f : ℂ → ℂ) (c : ℂ), IsPartialEulerProduct q T S f ∧
  DifferentiableOn ℂ f {s | s₀ < s.re} ∧ c ≠ 0 ∧ Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * f s) (𝓝[>] s₀) (𝓝 c)
def Reg (T : P → Multiset ℂ) (m : ℕ) : Prop := Ord q T 1 m ∧ ∀ s₁, 1 < s₁ → Ord q T s₁ 0
def Ent (T : P → Multiset ℂ) : Prop := ∀ᶠ S : Finset P in atTop, ∃ f, IsPartialEulerProduct q T S f ∧ Differentiable ℂ f
def SummableCondition (φ : P → ℝ) (s₀ : ℝ) : Prop := ∀ s, s₀ < s → Summable fun v => φ v * q v ^ (-s)
def Mean (φ : P → ℝ) (s₀ m : ℝ) : Prop := SummableCondition q φ s₀ ∧
  Tendsto (fun s => (∑' v, φ v * q v ^ (-s)) / Real.log (s - s₀)⁻¹) (𝓝[>] s₀) (𝓝 m)
def Bd (T : P → Multiset ℂ) (f : ℝ) : Prop := ∀ᶠ v in cofinite, ∀ a ∈ T v, ‖a‖ ≤ q v ^ f
end
structure Sys where
  P : Type
  C : Type
  q : P → ℝ
  η : P → ℂ
  sa : C → P → Multiset ℂ
  rk : C → ℕ
  du : C → C
  o : C
  plc : PlaceNormCondition q
  eta : ∀ᶠ v in cofinite, η v = 1 ∨ η v = -1
  pos : ∀ ρ, 0 < rk ρ
  loc : ∀ ρ, ∀ᶠ v in cofinite, (sa ρ v).card = rk ρ ∧ (∀ a ∈ sa ρ v, a ≠ 0 ∧ ‖a‖ ^ 2 < q v) ∧
    cj (sa ρ v) = (sa ρ v).map (·⁻¹) ∧ sa (du ρ) v = cj (sa ρ v)
  dd : ∀ ρ, du (du ρ) = ρ
  one : ∀ᶠ v in cofinite, sa o v = {1}
  rs : ∀ ρ ρ', Reg q (fun v => tens (sa ρ v) (cj (sa ρ' v))) (if ρ = ρ' then 1 else 0)
  twistedRankinSelbergRegular : ∀ ρ ρ', Reg q (fun v => sc (η v) (tens (sa ρ v) (sa ρ' v))) 0
  twistedSquareRegular : ∀ ρ, ∃ a ≤ 1, Reg q (fun v => s2 (η v) (sa ρ v)) a ∧ (a = 1 → du ρ = ρ)
  ent : ∀ ρ, 2 ≤ rk ρ → Ent q (sa ρ)
  ex : ∀ ρ, ∃ X : Multiset ℝ, ∀ᶠ v in cofinite, (sa ρ v).map (‖·‖) = X.map (q v ^ ·)
  ten : ∀ ρ, ∃ Y : Multiset (C × ℝ),
    (∀ᶠ v in cofinite, (Y.bind fun p => sc (q v ^ p.2 : ℝ) (sa p.1 v)) = tens (sa ρ v) (cj (sa ρ v))) ∧ ∀ f, 0 ≤ f →
      (Bd q (sa ρ) f → ∀ p ∈ Y, |p.2| ≤ f) ∧ ∀ p ∈ Y, (∀ p' ∈ Y, p'.2 ≤ p.2) → Bd q (sa p.1) f → p.2 ≤ f
namespace Sys
variable (A : Sys)
def saI (Y : Multiset (A.C × ℝ)) (v : A.P) : Multiset ℂ := Y.bind fun p => sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)
def localParameterMultiset (Z : Multiset A.C) (v : A.P) : Multiset ℂ := Z.bind fun ρ => A.sa ρ v
def IsShiftedDecomposition (ρ : A.C) (Y : Multiset (A.C × ℝ)) : Prop := ∀ᶠ v in cofinite, A.saI Y v = tens (A.sa ρ v) (cj (A.sa ρ v))
def mem (Y : Multiset (A.C × ℝ)) (e : ℝ) : Multiset A.C := (Y.filter fun p => p.2 = e).map Prod.fst
def ip (M N : Multiset A.C) : ℕ := (M.map fun ρ => N.count ρ).sum
def sd (M : Multiset A.C) : ℕ := (M.filter fun ρ => A.du ρ = ρ).card
def J (φ : A.P → ℝ) (v : A.P) : ℝ := if A.η v = -1 then φ v else 0
def Sh (ρ : A.C) (e : ℝ) (U : Multiset ℂ) (w : Multiset ℂ) (v : A.P) : Prop := U.card = 3 ∧ IsUnitaryMultiset U ∧ IsUnitaryMultiset w ∧
  A.sa ρ v = sc (A.q v ^ e : ℝ) U + w + sc (A.q v ^ (-e) : ℝ) U
def Pure (ρ : A.C) (e : ℝ) : Prop := 0 < e ∧ ∀ᶠ v in cofinite, ∃ U, A.Sh ρ e U 0 v
end Sys
def OrdC : Prop := ∀ (P : Type) (q : P → ℝ), PlaceNormCondition q → ∀ (T T' : P → Multiset ℂ) (s₀ : ℝ) (m m' : ℕ),
  (Ord q T s₀ m → (∀ᶠ v in cofinite, T v = T' v) → Ord q T' s₀ m) ∧ Ord q (fun _ => 0) s₀ 0 ∧
  (Ord q T s₀ m → Ord q T' s₀ m' → Ord q (fun v => T v + T' v) s₀ (m + m')) ∧
  (∀ x : ℝ, Ord q T s₀ m → Ord q (fun v => sc (q v ^ x : ℝ) (T v)) (s₀ + x) m) ∧
  (Ord q T s₀ m → Ord q T s₀ m' → m = m') ∧ (Ord q T s₀ m → Ent q T → m = 0) ∧
  (Ent q T → (∀ᶠ v in cofinite, T v = T' v) → Ent q T') ∧ Ent q (fun _ => 0) ∧
  (Ent q T → Ent q T' → Ent q fun v => T v + T' v) ∧ ∀ x : ℝ, Ent q T → Ent q fun v => sc (q v ^ x : ℝ) (T v)
def OrdI : Prop := ∀ A : Sys, ∃ a : A.C → ℕ, (∀ ρ, a ρ ≤ 1 ∧ (a ρ = 1 → A.du ρ = ρ)) ∧
  ∀ (Y : Multiset (A.C × ℝ)) (e : ℝ), (∀ p ∈ Y, p.2 ≤ e) →
  Ord A.q (fun v => tens (A.saI Y v) (cj (A.saI Y v))) (1 + 2 * e) (A.ip (A.mem Y e) (A.mem Y e)) ∧
  Ord A.q (fun v => tens (A.saI Y v) (A.saI Y v)) (1 + 2 * e) (A.ip (A.mem Y e) ((A.mem Y e).map A.du)) ∧
  Ord A.q (fun v => sc (A.η v) (tens (A.saI Y v) (cj (A.saI Y v)))) (1 + 2 * e) 0 ∧
  ∃ c, Ord A.q (fun v => s2 (A.η v) (A.saI Y v)) (1 + 2 * e) c ∧
    2 * c + A.sd (A.mem Y e) = 2 * ((A.mem Y e).map a).sum + A.ip (A.mem Y e) ((A.mem Y e).map A.du)
def LandauLemmaDifference : Prop := ∀ (P : Type) (q : P → ℝ) (T T' : P → Multiset ℂ) (a b c : P → ℕ → ℝ) (s₀ r θ : ℝ) (m m' N : ℕ), PlaceNormCondition q → 0 ≤ r →
  (∀ᶠ v in cofinite, (T v).card ≤ N ∧ (T' v).card ≤ N ∧ (∀ α ∈ T v + T' v, ‖α‖ ≤ q v ^ θ) ∧ ∀ j, 0 < j →
    pw (T v) j = a v j ∧ pw (T' v) j = b v j ∧ 0 ≤ b v j ∧ 0 ≤ c v j ∧ a v j = r * b v j + c v j ∧ (Even j → c v j = 0)) →
  Ord q T s₀ m → Ord q T' s₀ m' →
  (∀ j : ℕ, 0 < j → (∀ s : ℝ, s₀ < s → Summable fun v => c v j * q v ^ (-(j * s))) ∧ ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] s₀,
    ∑' v, c v j * q v ^ (-(j * s)) ≤ j * (m - r * m' + ε) * Real.log (s - s₀)⁻¹) ∧
  (θ - s₀ < -1 / 3 → Mean q (fun v => c v 1) s₀ (m - r * m'))
def MeanC : Prop := ∀ (P : Type) (q : P → ℝ), PlaceNormCondition q → ∀ (φ ψ : P → ℝ) (s₀ m m' : ℝ),
  (Mean q φ s₀ m → (∀ᶠ v in cofinite, φ v = ψ v) → Mean q ψ s₀ m) ∧
  (Mean q φ s₀ m → Mean q ψ s₀ m' → Mean q (fun v => φ v + ψ v) s₀ (m + m')) ∧
  (∀ c, Mean q φ s₀ m → Mean q (fun v => c * φ v) s₀ (c * m)) ∧
  (Mean q φ s₀ m → Mean q ψ s₀ m' → (∀ᶠ v in cofinite, φ v ≤ ψ v) → m ≤ m') ∧
  (∀ x, Mean q φ s₀ m → Mean q (fun v => q v ^ x * φ v) (s₀ + x) m) ∧
  (Mean q φ s₀ m → (∀ᶠ v in cofinite, 0 ≤ φ v) → Tendsto ψ cofinite (𝓝 1) → Mean q (fun v => ψ v * φ v) s₀ m) ∧
  ((Summable fun v => φ v * q v ^ (-s₀)) → Mean q φ s₀ 0) ∧ Tendsto q cofinite atTop
def MeanA : Prop := ∀ A : Sys, (∀ (Z : Multiset A.C) (e : ℝ), e < 1 / 3 → Bd A.q (A.localParameterMultiset Z) e →
    Mean A.q (A.J fun v => ‖pw (A.localParameterMultiset Z v) 1‖ ^ 2) 1 (A.ip Z Z / 2)) ∧ Mean A.q (A.J fun _ => 1) 1 (1 / 2) ∧
  ∀ ρ, SummableCondition A.q (A.J fun v => ‖pw (A.sa ρ v) 1‖ ^ 2) 1 ∧
    (∀ f, 0 ≤ f → Bd A.q (A.sa ρ) f → SummableCondition A.q (A.J fun v => ‖pw (A.sa ρ v) 2‖ ^ 2) (1 + 2 * f)) ∧
    (∀ s : ℝ, 1 < s → Summable fun v => A.J (fun v => ‖pw (A.sa ρ v) 3‖ ^ 2) v * A.q v ^ (-(3 * s))) ∧ ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ∑' v, A.J (fun v => ‖pw (A.sa ρ v) 3‖ ^ 2) v * A.q v ^ (-(3 * s)) ≤ 3 * (1 / 2 + ε) * Real.log (s - 1)⁻¹
def MeanB : Prop := ∀ (A : Sys) (π : A.C) (Y : Multiset (A.C × ℝ)) (e : ℝ), e < 1 / 3 → Bd A.q (A.sa π) e → A.IsShiftedDecomposition π Y →
  (∀ p ∈ Y, p.2 ≤ e) → A.ip (A.mem Y e) (A.mem Y e) = A.ip (A.mem Y e) ((A.mem Y e).map A.du) ∧
  Mean A.q (A.J fun v => ‖pw (A.sa π v) 1‖ ^ 4) (1 + 2 * e) (A.ip (A.mem Y e) (A.mem Y e) / 2) ∧
  ∃ a : A.C → ℕ, (∀ ρ, a ρ ≤ 1 ∧ (a ρ = 1 → A.du ρ = ρ)) ∧
    Mean A.q (A.J fun v => ‖pw (A.sa π v) 2‖ ^ 2) (1 + 2 * e) ((((A.mem Y e).map a).sum : ℕ) - A.sd (A.mem Y e) / 2)
def dd (V : Multiset ℂ) : ℝ := ‖pw V 1‖ ^ 2 + ‖pw V 2‖ ^ 2
def Div3 : Prop := ∃ ε > 0, ∀ U V : Multiset ℂ, U.card = 3 → IsUnitaryMultiset U → V ≤ tens U (cj U) →
  ‖pw U 1‖ ^ 2 + ‖pw V 1‖ ^ 2 < ε → 3 ∣ V.card
def Z4 : Prop := ∀ U V : Multiset ℂ, U.card = 3 → IsUnitaryMultiset U → V ≤ tens U (cj U) → V.card = 3 ∨ V.card = 6 → dd V = 0 →
  ∃ a ∈ U, ∃ b ∈ U, a ^ 2 + a * b + b ^ 2 = 0
def P4 : Prop := ∀ ε > 0, ∃ K : ℝ, ∀ U V : Multiset ℂ, U.card = 3 → IsUnitaryMultiset U → V ≤ tens U (cj U) →
  V.card = 3 ∨ V.card = 6 ∨ V.card = 9 →
  |‖pw U 1‖ ^ 4 + ‖pw U 2‖ ^ 2 - 4 * ‖pw U 1‖ ^ 2| ≤ ε * ‖pw U 1‖ ^ 2 + K * dd V
def P5 : Prop := ∀ ε > 0, ∃ K : ℝ, ∀ U V : Multiset ℂ, U.card = 3 → IsUnitaryMultiset U → V ≤ tens U (cj U) → V.card = 3 → cj U = U → cj V = V →
  |‖pw U 1‖ ^ 4 - 4 * ‖pw U 1‖ ^ 2| ≤ ε * ‖pw U 1‖ ^ 2 + K * dd V
def P7 : Prop := (∀ U : Multiset ℂ, U.card = 3 → IsUnitaryMultiset U →
  ‖pw U 1‖ * (2 - ‖pw U 1‖) ≤ ‖pw U 2‖ ∧ 3 - 18 * ‖pw U 1‖ ≤ ‖pw U 3‖) ∧
  ∀ U : Multiset ℂ, U.card = 1 ∨ U.card = 2 → IsUnitaryMultiset U → 1 ≤ dd U
def TopR : Prop := ∀ (A : Sys) (ρ : A.C) (f : ℝ), 0 < f → Bd A.q (A.sa ρ) f →
  (∀ᶠ v in cofinite, lev (A.sa ρ v) (A.q v ^ f) = 0) ∨ ∀ᶠ v in cofinite, 3 ≤ (lev (A.sa ρ v) (A.q v ^ f)).card
def Shape : Prop := ∀ (A : Sys) (ρ : A.C), (A.rk ρ ≤ 6 → Bd A.q (A.sa ρ) 0 ∨ ∃ e, A.Pure ρ e) ∧
  (A.rk ρ = 7 → Bd A.q (A.sa ρ) 0 ∨ ∃ e > 0, ∀ᶠ v in cofinite, ∃ U u, A.Sh ρ e U {u} v)
def Str6 : Prop := ∀ (A : Sys) (π : A.C) (e : ℝ), A.Pure π e → e < 1 / 4 ∧ ∃ (Y : Multiset (A.C × ℝ)) (n : A.C → ℕ) (r : ℕ)
  (U V : A.P → Multiset ℂ), A.IsShiftedDecomposition π Y ∧ (∀ p ∈ Y, p.2 ≤ e) ∧ 0 < r ∧ r + ((A.mem Y e).map n).sum = 9 ∧
  (∀ ρ ∈ A.mem Y e, 3 ≤ n ρ ∧ (n ρ = 3 → A.Pure ρ e)) ∧
  (∀ᶠ v in cofinite, A.Sh π e (U v) 0 v ∧ (V v).card = r ∧
    V v + ((A.mem Y e).bind fun ρ => lev (A.sa ρ v) (A.q v ^ e)) = tens (U v) (cj (U v))) ∧
  Summable fun v => A.J (fun v => A.q v ^ (2 * e) * dd (V v)) v * A.q v ^ (-1 : ℝ)
def NoPure : Prop := ∀ (A : Sys) (π : A.C) (e : ℝ), ¬ A.Pure π e
def AbstractTemperednessRankSix : Prop := ∀ (A : Sys) (ρ : A.C), A.rk ρ ≤ 6 → Bd A.q (A.sa ρ) 0
def TopShiftCountLeThree : Prop := ∀ (A : Sys) (π : A.C) (e : ℝ), 0 < e → (∀ᶠ v in cofinite, ∃ U u, A.Sh π e U {u} v) →
  e < 1 / 3 ∧ ∃ Y, A.IsShiftedDecomposition π Y ∧ (∀ p ∈ Y, p.2 ≤ e) ∧ (A.mem Y e).card ≤ 3
def AbstractTemperednessRankSeven : Prop := ∀ (A : Sys) (π κ : A.C) (c : A.P → ℂ), A.rk π = 7 →
  (∀ᶠ v in cofinite, (A.sa π v).map (fun z => c v * z⁻¹) = A.sa π v ∧ A.sa κ v = {(A.sa π v).prod / c v ^ 3}) → Bd A.q (A.sa π) 0
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerProductOrders
variable {P : Type} {q : P → ℝ} {T T' : P → Multiset ℂ} {S : Finset P} {f g : ℂ → ℂ}

theorem eul_add (s t : Multiset ℂ) (x : ℂ) : eul (s + t) x = eul s x * eul t x := by
  simp [eul]

theorem eul_sc (r : ℂ) (t : Multiset ℂ) (x : ℂ) : eul (sc r t) x = eul t (r * x) := by
  simp only [eul, sc, Multiset.map_map, Function.comp_def]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  ring

theorem isPartialEulerProduct_congr (h : ∀ v, v ∉ S → T v = T' v) (hf : IsPartialEulerProduct q T S f) : IsPartialEulerProduct q T' S f := by
  obtain ⟨x₀, hx⟩ := hf
  refine ⟨x₀, fun z hz => ?_⟩
  have e : (fun v : {v // v ∉ S} => (eul (T' v) ((q v : ℂ) ^ (-z)))⁻¹)
      = fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-z)))⁻¹ := by
    funext v
    rw [h v v.2]
  rw [e]
  exact hx z hz

theorem ev_sub (h : ∀ᶠ v in cofinite, T v = T' v) :
    ∀ᶠ S : Finset P in atTop, ∀ v, v ∉ S → T v = T' v := by
  have hfin : {v | ¬ T v = T' v}.Finite := eventually_cofinite.1 h
  filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS v hv
  by_contra hne
  exact hv (hS (hfin.mem_toFinset.2 hne))

theorem isPartialEulerProduct_add (hf : IsPartialEulerProduct q T S f) (hg : IsPartialEulerProduct q T' S g) :
    IsPartialEulerProduct q (fun v => T v + T' v) S (fun z => f z * g z) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  refine ⟨max x y, fun z hz => ?_⟩
  have h := (hx z (lt_of_le_of_lt (le_max_left _ _) hz)).mul
    (hy z (lt_of_le_of_lt (le_max_right _ _) hz))
  have e : (fun v : {v // v ∉ S} => (eul (T v + T' v) ((q v : ℂ) ^ (-z)))⁻¹)
      = fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-z)))⁻¹ * (eul (T' v) ((q v : ℂ) ^ (-z)))⁻¹ := by
    funext v
    rw [eul_add, mul_inv]
  rw [e]
  exact h

theorem isPartialEulerProduct_shift (hq : ∀ v, 0 < q v) (x : ℝ) (hf : IsPartialEulerProduct q T S f) :
    IsPartialEulerProduct q (fun v => sc (q v ^ x : ℝ) (T v)) S (fun z => f (z - x)) := by
  obtain ⟨x₀, h⟩ := hf
  refine ⟨x₀ + x, fun z hz => ?_⟩
  have h1 := h (z - x) (by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith)
  have e : (fun v : {v // v ∉ S} => (eul (sc (q v ^ x : ℝ) (T v)) ((q v : ℂ) ^ (-z)))⁻¹)
      = fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-(z - x))))⁻¹ := by
    funext v
    have hne : (q v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hq v).ne'
    rw [eul_sc, Complex.ofReal_cpow (hq v).le, ← Complex.cpow_add _ _ hne]
    congr 3
    ring
  rw [e]
  exact h1

theorem isPartialEulerProduct_zero : IsPartialEulerProduct q (fun _ => 0) S (fun _ => 1) := by
  refine ⟨0, fun z _ => ?_⟩
  simp [eul, hasProd_one]

theorem eqOn_of_isPartialEulerProduct (s₀ : ℝ) (hf : IsPartialEulerProduct q T S f) (hg : IsPartialEulerProduct q T S g)
    (df : DifferentiableOn ℂ f {s | s₀ < s.re}) (dg : DifferentiableOn ℂ g {s | s₀ < s.re}) :
    Set.EqOn f g {s | s₀ < s.re} := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  have hU : IsOpen {s : ℂ | s₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {s : ℂ | s₀ < s.re} := (convex_halfSpace_re_gt s₀).isPreconnected
  have hR : s₀ < max s₀ (max x y) + 1 := by
    have := le_max_left s₀ (max x y)
    linarith
  have hR' : max x y < max s₀ (max x y) + 1 := by
    have := le_max_right s₀ (max x y)
    linarith
  have hz : ((max s₀ (max x y) + 1 : ℝ) : ℂ) ∈ {s : ℂ | s₀ < s.re} := by
    simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hR
  have hev : f =ᶠ[𝓝 ((max s₀ (max x y) + 1 : ℝ) : ℂ)] g := by
    have hn : {s : ℂ | max x y < s.re} ∈ 𝓝 ((max s₀ (max x y) + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hR')
    filter_upwards [hn] with z hz
    have hz' : max x y < z.re := hz
    exact (hx z (lt_of_le_of_lt (le_max_left _ _) hz')).unique
      (hy z (lt_of_le_of_lt (le_max_right _ _) hz'))
  exact (df.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (dg.analyticOnNhd hU) hc hz hev

theorem tendsto_base (s₀ : ℝ) : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ)) (𝓝[>] s₀) (𝓝 0) := by
  have h : Continuous fun s : ℝ => ((s - s₀ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  have h1 := h.tendsto s₀
  simp only [sub_self, Complex.ofReal_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem pow_not_lt {s₀ : ℝ} {h : ℝ → ℂ} {m m' : ℕ} {c c' : ℂ} (hc' : c' ≠ 0) (hlt : m < m')
    (h1 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * h s) (𝓝[>] s₀) (𝓝 c))
    (h2 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m' * h s) (𝓝[>] s₀) (𝓝 c')) : False := by
  have h3 := ((tendsto_base s₀).pow (m' - m)).mul h1
  have e : (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ (m' - m) * (((s - s₀ : ℝ) : ℂ) ^ m * h s))
      = fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m' * h s := by
    funext s
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [e, zero_pow (Nat.sub_pos_of_lt hlt).ne', zero_mul] at h3
  exact hc' (tendsto_nhds_unique h2 h3)

theorem pow_uniq {s₀ : ℝ} {h : ℝ → ℂ} {m m' : ℕ} {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h1 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * h s) (𝓝[>] s₀) (𝓝 c))
    (h2 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m' * h s) (𝓝[>] s₀) (𝓝 c')) : m = m' := by
  rcases lt_trichotomy m m' with hl | hl | hl
  · exact (pow_not_lt hc' hl h1 h2).elim
  · exact hl
  · exact (pow_not_lt hc hl h2 h1).elim

theorem ord_congr {s₀ : ℝ} {m : ℕ} (h : Ord q T s₀ m) (e : ∀ᶠ v in cofinite, T v = T' v) :
    Ord q T' s₀ m := by
  filter_upwards [h, ev_sub e] with S hS hs
  obtain ⟨f, c, h1, h2⟩ := hS
  exact ⟨f, c, isPartialEulerProduct_congr hs h1, h2⟩

theorem ord_zero {s₀ : ℝ} : Ord q (fun _ => 0) s₀ 0 := by
  refine Eventually.of_forall fun S => ⟨fun _ => 1, 1, isPartialEulerProduct_zero, differentiableOn_const _, one_ne_zero, ?_⟩
  simp

theorem ord_add {s₀ : ℝ} {m m' : ℕ} (h : Ord q T s₀ m) (h' : Ord q T' s₀ m') :
    Ord q (fun v => T v + T' v) s₀ (m + m') := by
  filter_upwards [h, h'] with S hS hS'
  obtain ⟨f, c, l, d, c0, t⟩ := hS
  obtain ⟨g, b, l', d', b0, t'⟩ := hS'
  refine ⟨fun z => f z * g z, c * b, isPartialEulerProduct_add l l', d.mul d', mul_ne_zero c0 b0, ?_⟩
  have e : (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ (m + m') * (f s * g s))
      = fun s : ℝ => (((s - s₀ : ℝ) : ℂ) ^ m * f s) * (((s - s₀ : ℝ) : ℂ) ^ m' * g s) := by
    funext s
    rw [pow_add]
    ring
  rw [e]
  exact t.mul t'

theorem diff_shift {s₀ x : ℝ} (d : DifferentiableOn ℂ f {s | s₀ < s.re}) :
    DifferentiableOn ℂ (fun z => f (z - x)) {s | s₀ + x < s.re} := by
  have hm : Set.MapsTo (fun z : ℂ => z - x) {s | s₀ + x < s.re} {s | s₀ < s.re} := by
    intro z hz
    have hz' : s₀ + x < z.re := hz
    show s₀ < (z - x).re
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  exact d.comp (differentiable_id.sub_const _).differentiableOn hm

theorem ord_shift (hq : ∀ v, 0 < q v) {s₀ : ℝ} {m : ℕ} (x : ℝ) (h : Ord q T s₀ m) :
    Ord q (fun v => sc (q v ^ x : ℝ) (T v)) (s₀ + x) m := by
  filter_upwards [h] with S hS
  obtain ⟨f, c, l, d, c0, t⟩ := hS
  refine ⟨fun z => f (z - x), c, isPartialEulerProduct_shift hq x l, diff_shift d, c0, ?_⟩
  have hmap : Tendsto (fun s : ℝ => s - x) (𝓝[>] (s₀ + x)) (𝓝[>] s₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Continuous fun s : ℝ => s - x := by fun_prop
      have h1 : Tendsto (fun s : ℝ => s - x) (𝓝 (s₀ + x)) (𝓝 s₀) := by
        have h2 := h0.tendsto (s₀ + x)
        simpa using h2
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s₀ + x < s := hs
      show s₀ < s - x
      linarith
  have h2 := t.comp hmap
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply]
  have e1 : s - x - s₀ = s - (s₀ + x) := by ring
  rw [e1]
  push_cast
  rfl

theorem ord_uniq {s₀ : ℝ} {m m' : ℕ} (h : Ord q T s₀ m) (h' : Ord q T s₀ m') : m = m' := by
  obtain ⟨S, hS, hS'⟩ := (h.and h').exists
  obtain ⟨f, c, l, d, c0, t⟩ := hS
  obtain ⟨g, b, l', d', b0, t'⟩ := hS'
  have e := eqOn_of_isPartialEulerProduct s₀ l l' d d'
  have t2 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m' * f s) (𝓝[>] s₀) (𝓝 b) := by
    refine t'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s₀ < s := hs
    rw [e (show (s : ℂ) ∈ {s : ℂ | s₀ < s.re} by simpa using hs')]
  exact pow_uniq c0 b0 t t2

theorem ord_ent {s₀ : ℝ} {m : ℕ} (h : Ord q T s₀ m) (h' : Ent q T) : m = 0 := by
  obtain ⟨S, hS, hS'⟩ := (h.and h').exists
  obtain ⟨f, c, l, d, c0, t⟩ := hS
  obtain ⟨g, l', d'⟩ := hS'
  have e := eqOn_of_isPartialEulerProduct s₀ l l' d d'.differentiableOn
  have t2 : Tendsto (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) ^ m * g s) (𝓝[>] s₀) (𝓝 c) := by
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s₀ < s := hs
    rw [e (show (s : ℂ) ∈ {s : ℂ | s₀ < s.re} by simpa using hs')]
  have hg : Tendsto (fun s : ℝ => g s) (𝓝[>] s₀) (𝓝 (g s₀)) :=
    ((d'.continuous.comp Complex.continuous_ofReal).tendsto s₀).mono_left nhdsWithin_le_nhds
  by_contra hm
  have h3 := ((tendsto_base s₀).pow m).mul hg
  rw [zero_pow hm, zero_mul] at h3
  exact c0 (tendsto_nhds_unique t2 h3)

theorem ent_congr (h : Ent q T) (e : ∀ᶠ v in cofinite, T v = T' v) : Ent q T' := by
  filter_upwards [h, ev_sub e] with S hS hs
  obtain ⟨f, h1, h2⟩ := hS
  exact ⟨f, isPartialEulerProduct_congr hs h1, h2⟩

theorem ent_zero : Ent q (fun _ => 0) :=
  Eventually.of_forall fun _ => ⟨fun _ => 1, isPartialEulerProduct_zero, differentiable_const _⟩

theorem ent_add (h : Ent q T) (h' : Ent q T') : Ent q fun v => T v + T' v := by
  filter_upwards [h, h'] with S hS hS'
  obtain ⟨f, l, d⟩ := hS
  obtain ⟨g, l', d'⟩ := hS'
  exact ⟨fun z => f z * g z, isPartialEulerProduct_add l l', d.mul d'⟩

theorem ent_shift (hq : ∀ v, 0 < q v) (x : ℝ) (h : Ent q T) :
    Ent q fun v => sc (q v ^ x : ℝ) (T v) := by
  filter_upwards [h] with S hS
  obtain ⟨f, l, d⟩ := hS
  exact ⟨fun z => f (z - x), isPartialEulerProduct_shift hq x l, d.comp (differentiable_id.sub_const _)⟩

end EulerProductOrders

theorem ordC' : OrdC := by
  intro P q hP T T' s₀ m m'
  have hq : ∀ v, 0 < q v := fun v => by linarith [hP.1 v]
  exact ⟨EulerProductOrders.ord_congr, EulerProductOrders.ord_zero, EulerProductOrders.ord_add, fun x h => EulerProductOrders.ord_shift hq x h,
    EulerProductOrders.ord_uniq, EulerProductOrders.ord_ent, EulerProductOrders.ent_congr, EulerProductOrders.ent_zero, EulerProductOrders.ent_add,
    fun x h => EulerProductOrders.ent_shift hq x h⟩
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerProductOrders

theorem tens_add_left (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by
  simp [tens, Multiset.add_bind]
theorem tens_add_right (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.bind_add]
theorem tens_zero_left (t : Multiset ℂ) : tens 0 t = 0 := by simp [tens]
theorem tens_zero_right (s : Multiset ℂ) : tens s 0 = 0 := by simp [tens]
theorem tens_cons (a : ℂ) (s t : Multiset ℂ) : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by
  simp [tens]
theorem sc_add (c : ℂ) (s t : Multiset ℂ) : sc c (s + t) = sc c s + sc c t := by simp [sc]
theorem sc_zero (c : ℂ) : sc c 0 = 0 := by simp [sc]
theorem sc_cons (c a : ℂ) (t : Multiset ℂ) : sc c (a ::ₘ t) = (c * a) ::ₘ sc c t := by simp [sc]
theorem conjMultiset_add₄ (s t : Multiset ℂ) : cj (s + t) = cj s + cj t := by simp [cj]
theorem conjMultiset_zero : cj 0 = 0 := by simp [cj]
theorem sc_sc (a b : ℂ) (t : Multiset ℂ) : sc a (sc b t) = sc (a * b) t := by
  simp only [sc, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun x _ => by ring
theorem sc_comm (a b : ℂ) (t : Multiset ℂ) : sc a (sc b t) = sc b (sc a t) := by
  rw [sc_sc, sc_sc, mul_comm]
theorem conjMultiset_scale_ofReal₂ (r : ℝ) (s : Multiset ℂ) : cj (sc r s) = sc r (cj s) := by
  simp only [sc, cj, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun x _ => by simp

theorem tens_sc (x y : ℂ) (s t : Multiset ℂ) : tens (sc x s) (sc y t) = sc (x * y) (tens s t) := by
  induction s using Multiset.induction_on with
  | empty => simp [tens, sc]
  | cons a s ih =>
    rw [sc_cons, tens_cons, tens_cons, ih, sc_add]
    congr 1
    simp only [sc, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun b _ => by ring

theorem e2_zero : e2 0 = 0 := by
  show ((0 : Multiset ℂ).powersetCard (1 + 1)).map Multiset.prod = 0
  rw [Multiset.powersetCard_zero_right]
  simp

theorem e2_cons (a : ℂ) (s : Multiset ℂ) : e2 (a ::ₘ s) = e2 s + s.map (a * ·) := by
  show ((a ::ₘ s).powersetCard (1 + 1)).map Multiset.prod = (s.powersetCard (1 + 1)).map Multiset.prod + _
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one, Multiset.map_map,
    Multiset.map_map]
  simp [Function.comp_def]

theorem e2_add (s t : Multiset ℂ) : e2 (s + t) = e2 s + e2 t + tens s t := by
  induction s using Multiset.induction_on with
  | empty => simp [e2_zero, tens_zero_left]
  | cons a s ih =>
    rw [Multiset.cons_add, e2_cons, ih, e2_cons, tens_cons, Multiset.map_add]
    abel

theorem e2_sc (x : ℂ) (t : Multiset ℂ) : e2 (sc x t) = sc (x ^ 2) (e2 t) := by
  induction t using Multiset.induction_on with
  | empty => simp [e2_zero, sc_zero]
  | cons a t ih =>
    rw [sc_cons, e2_cons, e2_cons, ih, sc_add]
    congr 1
    simp only [sc, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun b _ => by ring

theorem s2_zero (η : ℂ) : s2 η 0 = 0 := by simp [s2, e2_zero, sc_zero]

theorem s2_add (η : ℂ) (s t : Multiset ℂ) :
    s2 η (s + t) = s2 η s + s2 η t + tens s t + sc η (tens s t) := by
  simp only [s2, e2_add, sc_add, Multiset.map_add]
  abel

theorem s2_sc (η x : ℂ) (t : Multiset ℂ) : s2 η (sc x t) = sc (x ^ 2) (s2 η t) := by
  have h : (sc x t).map (· ^ 2) = sc (x ^ 2) (t.map (· ^ 2)) := by
    simp only [sc, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun b _ => by ring
  simp only [s2, e2_sc, sc_add, h, sc_comm η (x ^ 2)]

variable {A : Sys}

theorem hq (A : Sys) : ∀ v, 0 < A.q v := fun v => by linarith [A.plc.1 v]

theorem shiftedParameters_zero (v : A.P) : A.saI 0 v = 0 := by simp [Sys.saI]
theorem shiftedParameters_cons (p : A.C × ℝ) (Y : Multiset (A.C × ℝ)) (v : A.P) :
    A.saI (p ::ₘ Y) v = sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v) + A.saI Y v := by simp [Sys.saI]
theorem shiftedParameters_singleton (p : A.C × ℝ) (v : A.P) :
    A.saI {p} v = sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v) := by simp [Sys.saI]

theorem reg_congr {T T' : A.P → Multiset ℂ} {m : ℕ} (r : Reg A.q T m)
    (e : ∀ᶠ v in cofinite, T v = T' v) : Reg A.q T' m :=
  ⟨ord_congr r.1 e, fun s h => ord_congr (r.2 s h) e⟩

theorem shiftReg {T : A.P → Multiset ℂ} {m : ℕ} (r : Reg A.q T m) {x y e : ℝ} (hx : x ≤ e) (hy : y ≤ e) :
    Ord A.q (fun v => sc (((A.q v ^ x : ℝ) : ℂ) * ((A.q v ^ y : ℝ) : ℂ)) (T v)) (1 + 2 * e)
      (if x = e ∧ y = e then m else 0) := by
  have e1 : ∀ v, (((A.q v ^ x : ℝ) : ℂ) * ((A.q v ^ y : ℝ) : ℂ)) = ((A.q v ^ (x + y) : ℝ) : ℂ) := by
    intro v
    rw [Real.rpow_add (hq A v)]
    push_cast
    rfl
  simp only [e1]
  split_ifs with hc
  · have h1 := ord_shift (hq A) (x + y) r.1
    rwa [show (1 : ℝ) + (x + y) = 1 + 2 * e by rw [hc.1, hc.2]; ring] at h1
  · have hlt : x + y < 2 * e := by
      by_contra hn
      exact hc ⟨by linarith, by linarith⟩
    have h1 := ord_shift (hq A) (x + y) (r.2 (1 + 2 * e - (x + y)) (by linarith))
    rwa [show 1 + 2 * e - (x + y) + (x + y) = 1 + 2 * e by ring] at h1

def BiA (B : A.P → Multiset ℂ → Multiset ℂ → Multiset ℂ) : Prop :=
  (∀ v s s' t, B v (s + s') t = B v s t + B v s' t) ∧ (∀ v s t t', B v s (t + t') = B v s t + B v s t') ∧
  (∀ v t, B v 0 t = 0) ∧ ∀ v s, B v s 0 = 0

theorem bi_right {B : A.P → Multiset ℂ → Multiset ℂ → Multiset ℂ} (hB : BiA B) {s₀ : ℝ}
    (s : A.P → Multiset ℂ) (w : A.C × ℝ → ℕ) {Y' : Multiset (A.C × ℝ)}
    (base : ∀ p' ∈ Y', Ord A.q (fun v => B v (s v) (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))) s₀ (w p')) :
    Ord A.q (fun v => B v (s v) (A.saI Y' v)) s₀ (Y'.map w).sum := by
  induction Y' using Multiset.induction_on with
  | empty =>
    simp only [shiftedParameters_zero, hB.2.2.2, Multiset.map_zero, Multiset.sum_zero]
    exact ord_zero
  | cons p Y ih =>
    have e : (fun v => B v (s v) (A.saI (p ::ₘ Y) v))
        = fun v => B v (s v) (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) + B v (s v) (A.saI Y v) := by
      funext v
      rw [shiftedParameters_cons, hB.2.1]
    rw [e, Multiset.map_cons, Multiset.sum_cons]
    exact ord_add (base p (Multiset.mem_cons_self _ _))
      (ih fun p' h => base p' (Multiset.mem_cons_of_mem h))

theorem bi {B : A.P → Multiset ℂ → Multiset ℂ → Multiset ℂ} (hB : BiA B) {s₀ : ℝ}
    (w : A.C × ℝ → A.C × ℝ → ℕ) {Y Y' : Multiset (A.C × ℝ)}
    (base : ∀ p ∈ Y, ∀ p' ∈ Y', Ord A.q (fun v => B v (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))
      (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))) s₀ (w p p')) :
    Ord A.q (fun v => B v (A.saI Y v) (A.saI Y' v)) s₀ (Y.map fun p => (Y'.map (w p)).sum).sum := by
  induction Y using Multiset.induction_on with
  | empty =>
    simp only [shiftedParameters_zero, hB.2.2.1, Multiset.map_zero, Multiset.sum_zero]
    exact ord_zero
  | cons p Y ih =>
    have e : (fun v => B v (A.saI (p ::ₘ Y) v) (A.saI Y' v))
        = fun v => B v (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (A.saI Y' v) + B v (A.saI Y v) (A.saI Y' v) := by
      funext v
      rw [shiftedParameters_cons, hB.1]
    rw [e, Multiset.map_cons, Multiset.sum_cons]
    exact ord_add (bi_right hB _ (w p) (base p (Multiset.mem_cons_self _ _)))
      (ih fun p h => base p (Multiset.mem_cons_of_mem h))

theorem biA1 : BiA (A := A) fun _ s t => tens s (cj t) :=
  ⟨fun _ _ _ _ => tens_add_left _ _ _, fun _ s t t' => by simp only [conjMultiset_add₄, tens_add_right],
    fun _ _ => tens_zero_left _, fun _ s => by simp only [conjMultiset_zero, tens_zero_right]⟩
theorem biA2 : BiA (A := A) fun _ s t => tens s t :=
  ⟨fun _ _ _ _ => tens_add_left _ _ _, fun _ _ _ _ => tens_add_right _ _ _,
    fun _ _ => tens_zero_left _, fun _ _ => tens_zero_right _⟩
theorem biA3 : BiA (A := A) fun v s t => sc (A.η v) (tens s (cj t)) :=
  ⟨fun _ _ _ _ => by simp only [tens_add_left, sc_add],
    fun _ s t t' => by simp only [conjMultiset_add₄, tens_add_right, sc_add],
    fun _ _ => by simp only [tens_zero_left, sc_zero],
    fun _ s => by simp only [conjMultiset_zero, tens_zero_right, sc_zero]⟩
theorem biA4 : BiA (A := A) fun v s t => sc (A.η v) (tens s t) :=
  ⟨fun _ _ _ _ => by simp only [tens_add_left, sc_add],
    fun _ _ _ _ => by simp only [tens_add_right, sc_add],
    fun _ _ => by simp only [tens_zero_left, sc_zero],
    fun _ _ => by simp only [tens_zero_right, sc_zero]⟩

end EulerProductOrders
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerProductOrders
variable {A : Sys}

def W (e : ℝ) (f : A.C → A.C → ℕ) (p p' : A.C × ℝ) : ℕ :=
  if p.2 = e ∧ p'.2 = e then f p.1 p'.1 else 0

theorem mem_zero (e : ℝ) : A.mem 0 e = 0 := by simp [Sys.mem]
theorem mem_cons_eq {p : A.C × ℝ} {e : ℝ} (Y : Multiset (A.C × ℝ)) (h : p.2 = e) :
    A.mem (p ::ₘ Y) e = p.1 ::ₘ A.mem Y e := by
  simp [Sys.mem, Multiset.filter_cons_of_pos, h]
theorem mem_cons_ne {p : A.C × ℝ} {e : ℝ} (Y : Multiset (A.C × ℝ)) (h : ¬ p.2 = e) :
    A.mem (p ::ₘ Y) e = A.mem Y e := by
  simp [Sys.mem, Multiset.filter_cons_of_neg, h]

theorem inner_sum (g : A.C → ℕ) (Y' : Multiset (A.C × ℝ)) (e : ℝ) :
    ((A.mem Y' e).map g).sum = (Y'.map fun p' => if p'.2 = e then g p'.1 else 0).sum := by
  induction Y' using Multiset.induction_on with
  | empty => simp [mem_zero]
  | cons p Y ih =>
    by_cases h : p.2 = e
    · simp [mem_cons_eq Y h, ih, h]
    · simp [mem_cons_ne Y h, ih, h]

theorem sum_W (f : A.C → A.C → ℕ) (Y Y' : Multiset (A.C × ℝ)) (e : ℝ) :
    ((A.mem Y e).map fun ρ => ((A.mem Y' e).map (f ρ)).sum).sum
      = (Y.map fun p => (Y'.map (W e f p)).sum).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp [mem_zero]
  | cons p Y ih =>
    by_cases h : p.2 = e
    · rw [mem_cons_eq Y h, Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons,
        Multiset.sum_cons, inner_sum]
      congr 2
      apply Multiset.map_congr rfl
      intro p' _
      simp [W, h]
    · have z : (Y'.map (W e f p)).sum = 0 := by
        have e0 : W e f p = fun _ => 0 := by
          funext p'
          simp [W, h]
        rw [e0]
        simp
      rw [mem_cons_ne Y h, ih, Multiset.map_cons, Multiset.sum_cons, z, zero_add]

theorem count_sum {α : Type} (ρ : α) (N : Multiset α) :
    N.count ρ = (N.map fun σ => if ρ = σ then 1 else 0).sum := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons σ N ih => rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih, add_comm]

theorem ip_mem_eq_sum_map_W (Y Y' : Multiset (A.C × ℝ)) (e : ℝ) : A.ip (A.mem Y e) (A.mem Y' e)
    = (Y.map fun p => (Y'.map (W e (fun ρ σ => if ρ = σ then 1 else 0) p)).sum).sum := by
  rw [← sum_W]
  simp only [Sys.ip]
  congr 1
  apply Multiset.map_congr rfl
  intro ρ _
  exact count_sum ρ _

theorem ip_mem_dual_eq_sum (Y Y' : Multiset (A.C × ℝ)) (e : ℝ) : A.ip (A.mem Y e) ((A.mem Y' e).map A.du)
    = (Y.map fun p => (Y'.map (W e (fun ρ σ => if ρ = A.du σ then 1 else 0) p)).sum).sum := by
  rw [← sum_W]
  simp only [Sys.ip]
  congr 1
  apply Multiset.map_congr rfl
  intro ρ _
  rw [count_sum, Multiset.map_map]
  rfl

theorem b1 {e : ℝ} (p p' : A.C × ℝ) (hp : p.2 ≤ e) (hp' : p'.2 ≤ e) :
    Ord A.q (fun v => tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (cj (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))))
      (1 + 2 * e) (W e (fun ρ σ => if ρ = σ then 1 else 0) p p') := by
  have e1 : (fun v => tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (cj (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))))
      = fun v => sc (((A.q v ^ p.2 : ℝ) : ℂ) * ((A.q v ^ p'.2 : ℝ) : ℂ))
          (tens (A.sa p.1 v) (cj (A.sa p'.1 v))) := by
    funext v
    rw [conjMultiset_scale_ofReal₂, tens_sc]
  rw [e1]
  exact shiftReg (A.rs p.1 p'.1) hp hp'

theorem regular_tensor₂ (ρ ρ' : A.C) :
    Reg A.q (fun v => tens (A.sa ρ v) (A.sa ρ' v)) (if ρ = A.du ρ' then 1 else 0) := by
  refine reg_congr (A.rs ρ (A.du ρ')) ?_
  filter_upwards [A.loc (A.du ρ')] with v hv
  have h := hv.2.2.2
  rw [A.dd] at h
  rw [h]

theorem regular_twisted_tensor_conj (ρ ρ' : A.C) :
    Reg A.q (fun v => sc (A.η v) (tens (A.sa ρ v) (cj (A.sa ρ' v)))) 0 := by
  refine reg_congr (A.twistedRankinSelbergRegular ρ (A.du ρ')) ?_
  filter_upwards [A.loc ρ'] with v hv
  rw [hv.2.2.2]

theorem b2 {e : ℝ} (p p' : A.C × ℝ) (hp : p.2 ≤ e) (hp' : p'.2 ≤ e) :
    Ord A.q (fun v => tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v)))
      (1 + 2 * e) (W e (fun ρ σ => if ρ = A.du σ then 1 else 0) p p') := by
  have e1 : (fun v => tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v)))
      = fun v => sc (((A.q v ^ p.2 : ℝ) : ℂ) * ((A.q v ^ p'.2 : ℝ) : ℂ))
          (tens (A.sa p.1 v) (A.sa p'.1 v)) := by
    funext v
    rw [tens_sc]
  rw [e1]
  exact shiftReg (regular_tensor₂ p.1 p'.1) hp hp'

theorem b3 {e : ℝ} (p p' : A.C × ℝ) (hp : p.2 ≤ e) (hp' : p'.2 ≤ e) :
    Ord A.q (fun v => sc (A.η v) (tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))
      (cj (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))))) (1 + 2 * e) 0 := by
  have e1 : (fun v => sc (A.η v) (tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))
      (cj (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v)))))
      = fun v => sc (((A.q v ^ p.2 : ℝ) : ℂ) * ((A.q v ^ p'.2 : ℝ) : ℂ))
          (sc (A.η v) (tens (A.sa p.1 v) (cj (A.sa p'.1 v)))) := by
    funext v
    rw [conjMultiset_scale_ofReal₂, tens_sc, sc_comm]
  rw [e1]
  have h := shiftReg (regular_twisted_tensor_conj p.1 p'.1) hp hp'
  rwa [ite_self] at h

theorem b4 {e : ℝ} (p p' : A.C × ℝ) (hp : p.2 ≤ e) (hp' : p'.2 ≤ e) :
    Ord A.q (fun v => sc (A.η v) (tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))
      (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v)))) (1 + 2 * e) 0 := by
  have e1 : (fun v => sc (A.η v) (tens (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))
      (sc (A.q v ^ p'.2 : ℝ) (A.sa p'.1 v))))
      = fun v => sc (((A.q v ^ p.2 : ℝ) : ℂ) * ((A.q v ^ p'.2 : ℝ) : ℂ))
          (sc (A.η v) (tens (A.sa p.1 v) (A.sa p'.1 v))) := by
    funext v
    rw [tens_sc, sc_comm]
  rw [e1]
  have h := shiftReg (A.twistedRankinSelbergRegular p.1 p'.1) hp hp'
  rwa [ite_self] at h

theorem t1 {Y Y' : Multiset (A.C × ℝ)} {e : ℝ} (h : ∀ p ∈ Y, p.2 ≤ e) (h' : ∀ p ∈ Y', p.2 ≤ e) :
    Ord A.q (fun v => tens (A.saI Y v) (cj (A.saI Y' v))) (1 + 2 * e) (A.ip (A.mem Y e) (A.mem Y' e)) := by
  rw [ip_mem_eq_sum_map_W]
  exact bi (biA1 (A := A)) (W e _) fun p hp p' hp' => b1 p p' (h p hp) (h' p' hp')

theorem t2 {Y Y' : Multiset (A.C × ℝ)} {e : ℝ} (h : ∀ p ∈ Y, p.2 ≤ e) (h' : ∀ p ∈ Y', p.2 ≤ e) :
    Ord A.q (fun v => tens (A.saI Y v) (A.saI Y' v)) (1 + 2 * e)
      (A.ip (A.mem Y e) ((A.mem Y' e).map A.du)) := by
  rw [ip_mem_dual_eq_sum]
  exact bi (biA2 (A := A)) (W e _) fun p hp p' hp' => b2 p p' (h p hp) (h' p' hp')

theorem t3 {Y Y' : Multiset (A.C × ℝ)} {e : ℝ} (h : ∀ p ∈ Y, p.2 ≤ e) (h' : ∀ p ∈ Y', p.2 ≤ e) :
    Ord A.q (fun v => sc (A.η v) (tens (A.saI Y v) (cj (A.saI Y' v)))) (1 + 2 * e) 0 := by
  have h1 := bi (biA3 (A := A)) (s₀ := 1 + 2 * e) (Y := Y) (Y' := Y') (fun _ _ => 0)
    fun p hp p' hp' => b3 p p' (h p hp) (h' p' hp')
  convert h1 using 1
  simp

theorem t4 {Y Y' : Multiset (A.C × ℝ)} {e : ℝ} (h : ∀ p ∈ Y, p.2 ≤ e) (h' : ∀ p ∈ Y', p.2 ≤ e) :
    Ord A.q (fun v => sc (A.η v) (tens (A.saI Y v) (A.saI Y' v))) (1 + 2 * e) 0 := by
  have h1 := bi (biA4 (A := A)) (s₀ := 1 + 2 * e) (Y := Y) (Y' := Y') (fun _ _ => 0)
    fun p hp p' hp' => b4 p p' (h p hp) (h' p' hp')
  convert h1 using 1
  simp

theorem multisetInner_cons_left (ρ : A.C) (M N : Multiset A.C) : A.ip (ρ ::ₘ M) N = N.count ρ + A.ip M N := by
  simp [Sys.ip]
theorem multisetInner_zero_left (N : Multiset A.C) : A.ip 0 N = 0 := by simp [Sys.ip]
theorem multisetInner_singleton_left (ρ : A.C) (N : Multiset A.C) : A.ip {ρ} N = N.count ρ := by simp [Sys.ip]

theorem ip_cons_right_eq_count_add (ρ : A.C) (M N : Multiset A.C) : A.ip M (ρ ::ₘ N) = M.count ρ + A.ip M N := by
  induction M using Multiset.induction_on with
  | empty => simp [Sys.ip]
  | cons σ M ih =>
    rw [multisetInner_cons_left, ih, multisetInner_cons_left, Multiset.count_cons, Multiset.count_cons]
    by_cases h : σ = ρ
    · rw [if_pos h, if_pos h.symm]
      omega
    · rw [if_neg h, if_neg (Ne.symm h)]
      omega

theorem ip_cons_map_du (ρ : A.C) (M : Multiset A.C) : A.ip (ρ ::ₘ M) ((ρ ::ₘ M).map A.du)
    = (if ρ = A.du ρ then 1 else 0) + 2 * (M.map A.du).count ρ + A.ip M (M.map A.du) := by
  have inj : Function.Injective A.du := fun a b h => by rw [← A.dd a, h, A.dd]
  have hc : M.count (A.du ρ) = (M.map A.du).count ρ := by
    have h1 := Multiset.count_map_eq_count' A.du M inj (A.du ρ)
    rw [A.dd] at h1
    exact h1.symm
  rw [Multiset.map_cons, multisetInner_cons_left, ip_cons_right_eq_count_add, Multiset.count_cons, hc]
  omega

theorem sd_cons (ρ : A.C) (M : Multiset A.C) :
    A.sd (ρ ::ₘ M) = (if A.du ρ = ρ then 1 else 0) + A.sd M := by
  by_cases h : A.du ρ = ρ
  · simp [Sys.sd, Multiset.filter_cons_of_pos, h, add_comm]
  · simp [Sys.sd, Multiset.filter_cons_of_neg, h]

theorem s2_ord (a : A.C → ℕ) (ha : ∀ ρ, Reg A.q (fun v => s2 (A.η v) (A.sa ρ v)) (a ρ)) (e : ℝ)
    (Y : Multiset (A.C × ℝ)) (hY : ∀ p ∈ Y, p.2 ≤ e) :
    ∃ c, Ord A.q (fun v => s2 (A.η v) (A.saI Y v)) (1 + 2 * e) c ∧
      2 * c + A.sd (A.mem Y e) = 2 * ((A.mem Y e).map a).sum + A.ip (A.mem Y e) ((A.mem Y e).map A.du) := by
  induction Y using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · simp only [shiftedParameters_zero, s2_zero]
      exact ord_zero
    · simp [mem_zero, Sys.sd, Sys.ip]
  | cons p Y ih =>
    have hY' : ∀ p' ∈ Y, p'.2 ≤ e := fun p' h => hY p' (Multiset.mem_cons_of_mem h)
    obtain ⟨c, hc, hc'⟩ := ih hY'
    have hp : p.2 ≤ e := hY p (Multiset.mem_cons_self _ _)
    have hs : ∀ p' ∈ ({p} : Multiset (A.C × ℝ)), p'.2 ≤ e := fun p' h => by
      rw [Multiset.mem_singleton] at h
      rw [h]
      exact hp
    have h1 : Ord A.q (fun v => s2 (A.η v) (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v))) (1 + 2 * e)
        (if p.2 = e then a p.1 else 0) := by
      have h := shiftReg (ha p.1) hp hp
      have e1 : (fun v => s2 (A.η v) (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)))
          = fun v => sc (((A.q v ^ p.2 : ℝ) : ℂ) * ((A.q v ^ p.2 : ℝ) : ℂ)) (s2 (A.η v) (A.sa p.1 v)) := by
        funext v
        rw [s2_sc, sq]
      rw [e1]
      simpa only [and_self] using h
    have h2 := t2 hs hY'
    have h3 := t4 hs hY'
    have e2 : (fun v => s2 (A.η v) (A.saI (p ::ₘ Y) v))
        = fun v => s2 (A.η v) (sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v)) + s2 (A.η v) (A.saI Y v)
          + tens (A.saI {p} v) (A.saI Y v) + sc (A.η v) (tens (A.saI {p} v) (A.saI Y v)) := by
      funext v
      rw [shiftedParameters_cons, s2_add, shiftedParameters_singleton]
    refine ⟨(if p.2 = e then a p.1 else 0) + c + A.ip (A.mem {p} e) ((A.mem Y e).map A.du) + 0, ?_, ?_⟩
    · rw [e2]
      exact ord_add (ord_add (ord_add h1 hc) h2) h3
    · by_cases h : p.2 = e
      · have m1 : A.mem {p} e = {p.1} := by
          rw [← Multiset.cons_zero, mem_cons_eq _ h, mem_zero, Multiset.cons_zero]
        rw [if_pos h, m1, multisetInner_singleton_left, mem_cons_eq Y h, sd_cons, ip_cons_map_du, Multiset.map_cons, Multiset.sum_cons]
        by_cases hd : A.du p.1 = p.1
        · rw [if_pos hd, if_pos hd.symm]
          omega
        · rw [if_neg hd, if_neg (Ne.symm hd)]
          omega
      · have m1 : A.mem {p} e = 0 := by
          rw [← Multiset.cons_zero, mem_cons_ne _ h, mem_zero]
        rw [if_neg h, m1, multisetInner_zero_left, mem_cons_ne Y h]
        omega

end EulerProductOrders

theorem ordI' : OrdI := by
  intro A
  choose a ha using A.twistedSquareRegular
  exact ⟨a, fun ρ => ⟨(ha ρ).1, (ha ρ).2.2⟩, fun Y e hY => ⟨EulerProductOrders.t1 hY hY, EulerProductOrders.t2 hY hY,
    EulerProductOrders.t3 hY hY, EulerProductOrders.s2_ord a (fun ρ => (ha ρ).2.1) e Y hY⟩⟩
end CyclicBaseChange.RamanujanGL6
end
end
section
namespace CyclicBaseChange.RamanujanGL6
theorem ordC : OrdC := ordC'
theorem ordI (_h : OrdC) : OrdI := ordI'
end CyclicBaseChange.RamanujanGL6
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace EulerLogMeans
variable {P : Type} {q : P → ℝ} {φ ψ : P → ℝ} {s₀ m m' : ℝ}

theorem L_top (s₀ : ℝ) : Tendsto (fun s : ℝ => Real.log (s - s₀)⁻¹) (𝓝[>] s₀) atTop := by
  have h : Tendsto (fun s : ℝ => s - s₀) (𝓝[>] s₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
        (continuous_id.sub continuous_const).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.2 (sub_pos.2 (Set.mem_Ioi.1 hs))
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

theorem bd_div {g : ℝ → ℝ} {s₀ K : ℝ} (hg : ∀ᶠ s in 𝓝[>] s₀, |g s| ≤ K) :
    Tendsto (fun s => g s / Real.log (s - s₀)⁻¹) (𝓝[>] s₀) (𝓝 0) := by
  have h0 : Tendsto (fun s => K / Real.log (s - s₀)⁻¹) (𝓝[>] s₀) (𝓝 0) :=
    (L_top s₀).const_div_atTop K
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hg, (L_top s₀).eventually_gt_atTop 0] with s h1 h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
  gcongr

theorem q1 (hP : PlaceNormCondition q) (v : P) : 1 ≤ q v := by linarith [hP.1 v]
theorem q0 (hP : PlaceNormCondition q) (v : P) : 0 < q v := by linarith [hP.1 v]

theorem mean_zero (hP : PlaceNormCondition q) (h : Summable fun v => φ v * q v ^ (-s₀)) : Mean q φ s₀ 0 := by
  have b : ∀ s, s₀ < s → ∀ v, ‖φ v * q v ^ (-s)‖ ≤ |φ v * q v ^ (-s₀)| := fun s hs v => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (q0 hP v) _),
      abs_of_pos (Real.rpow_pos_of_pos (q0 hP v) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (q1 hP v) (by linarith)) (abs_nonneg _)
  refine ⟨fun s hs => Summable.of_norm_bounded h.abs (b s hs), ?_⟩
  refine bd_div (K := ∑' v, |φ v * q v ^ (-s₀)|) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact tsum_of_norm_bounded h.abs.hasSum (b s hs)

theorem mean_add (h1 : Mean q φ s₀ m) (h2 : Mean q ψ s₀ m') :
    Mean q (fun v => φ v + ψ v) s₀ (m + m') := by
  refine ⟨fun s hs => ((h1.1 s hs).add (h2.1 s hs)).congr fun v => by ring, ?_⟩
  refine (h1.2.add h2.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← add_div, ← (h1.1 s hs).tsum_add (h2.1 s hs)]
  congr 2
  funext v
  ring

theorem mean_smul (c : ℝ) (h1 : Mean q φ s₀ m) : Mean q (fun v => c * φ v) s₀ (c * m) := by
  refine ⟨fun s hs => ((h1.1 s hs).mul_left c).congr fun v => by ring, ?_⟩
  refine (h1.2.const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 2
  funext v
  ring

theorem mean_congr (hP : PlaceNormCondition q) (h : Mean q φ s₀ m) (e : ∀ᶠ v in cofinite, φ v = ψ v) :
    Mean q ψ s₀ m := by
  have f : (Function.support fun v => (ψ v - φ v) * q v ^ (-s₀)).Finite := by
    refine (eventually_cofinite.1 e).subset fun v hv c => hv ?_
    simp [show φ v = ψ v from c]
  have := mean_add h (mean_zero hP (summable_of_finite_support f))
  rw [add_zero] at this
  convert this using 2 with v
  ring

theorem mean_le (hP : PlaceNormCondition q) (h : Mean q φ s₀ m) (h' : Mean q ψ s₀ m')
    (e : ∀ᶠ v in cofinite, φ v ≤ ψ v) : m ≤ m' := by
  have g : Mean q (fun v => max (ψ v) (φ v)) s₀ m' :=
    mean_congr hP h' (e.mono fun v hv => (max_eq_left hv).symm)
  refine le_of_tendsto_of_tendsto h.2 g.2 ?_
  filter_upwards [self_mem_nhdsWithin, (L_top s₀).eventually_gt_atTop 0] with s hs hl
  refine div_le_div_of_nonneg_right ?_ hl.le
  refine (h.1 s hs).tsum_le_tsum (fun v => ?_) (g.1 s hs)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos (q0 hP v) _).le

theorem mean_shift (hP : PlaceNormCondition q) (x : ℝ) (h : Mean q φ s₀ m) :
    Mean q (fun v => q v ^ x * φ v) (s₀ + x) m := by
  have e : ∀ (s : ℝ) (v : P), q v ^ x * φ v * q v ^ (-s) = φ v * q v ^ (-(s - x)) := fun s v => by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (q0 hP v)]
    ring
  refine ⟨fun s hs => (h.1 (s - x) (by linarith)).congr fun v => (e s v).symm, ?_⟩
  have T : Tendsto (fun s : ℝ => s - x) (𝓝[>] (s₀ + x)) (𝓝[>] s₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s - x) (𝓝 (s₀ + x)) (𝓝 (s₀ + x - x)) :=
        (continuous_id.sub continuous_const).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : s₀ + x < s := hs
      show s₀ < s - x
      linarith
  refine (h.2.comp T).congr fun s => ?_
  simp only [Function.comp, e]
  congr 3
  ring

theorem mean_mul (hP : PlaceNormCondition q) (h : Mean q φ s₀ m) (h0 : ∀ᶠ v in cofinite, 0 ≤ φ v)
    (hψ : Tendsto ψ cofinite (𝓝 1)) : Mean q (fun v => ψ v * φ v) s₀ m := by
  have ha : Mean q (fun v => |φ v|) s₀ m := mean_congr hP h (h0.mono fun v hv => (abs_of_nonneg hv).symm)
  have near : ∀ η > (0 : ℝ), ∀ᶠ v in cofinite, |ψ v - 1| < η := fun η hη => by
    have := (Metric.tendsto_nhds.1 hψ) η hη
    simpa [Real.dist_eq] using this
  set D : P → ℝ := fun v => (ψ v - 1) * φ v with hD
  have sD : ∀ s, s₀ < s → Summable fun v => D v * q v ^ (-s) := fun s hs => by
    refine Summable.of_norm_bounded_eventually ((ha.1 s hs).mul_left 1) ?_
    filter_upwards [near 1 one_pos] with v hv
    have p := Real.rpow_pos_of_pos (q0 hP v) (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos p, hD]
    simp only [abs_mul]
    have := mul_le_mul_of_nonneg_right hv.le (abs_nonneg (φ v))
    nlinarith [mul_le_mul_of_nonneg_right this p.le]
  have M : Mean q D s₀ 0 := by
    refine ⟨sD, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    set B := |m| + 1 with hB
    have B0 : 0 < B := by positivity
    set η := ε / (2 * B) with hη
    have η0 : 0 < η := by positivity
    set D₁ : P → ℝ := fun v => if |ψ v - 1| < η then 0 else D v with hD₁
    set D₂ : P → ℝ := fun v => if |ψ v - 1| < η then D v else 0 with hD₂
    have e12 : ∀ v, D v = D₁ v + D₂ v := fun v => by
      simp only [hD₁, hD₂]; split_ifs <;> simp
    have b2 : ∀ v, |D₂ v| ≤ η * |φ v| := fun v => by
      simp only [hD₂]
      split_ifs with c
      · simp only [hD, abs_mul]
        exact mul_le_mul_of_nonneg_right c.le (abs_nonneg _)
      · simpa using mul_nonneg η0.le (abs_nonneg (φ v))
    have f1 : (Function.support fun v => D₁ v * q v ^ (-s₀)).Finite := by
      refine (eventually_cofinite.1 (near η η0)).subset fun v hv c => hv ?_
      simp [hD₁, show |ψ v - 1| < η from c]
    have m1 := mean_zero hP (summable_of_finite_support f1)
    have n2 : ∀ (s : ℝ) (v : P), ‖D₂ v * q v ^ (-s)‖ ≤ η * (|φ v| * q v ^ (-s)) := fun s v => by
      have p := Real.rpow_pos_of_pos (q0 hP v) (-s)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos p, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (b2 v) p.le
    have e1 := (Metric.tendsto_nhds.1 m1.2) (ε / 4) (by positivity)
    have e2 := (Metric.tendsto_nhds.1 ha.2) 1 one_pos
    filter_upwards [e1, e2, self_mem_nhdsWithin, (L_top s₀).eventually_gt_atTop 0] with s a1 a2 hs hl
    have s2 : Summable fun v => D₂ v * q v ^ (-s) := Summable.of_norm_bounded ((ha.1 s hs).mul_left η) (n2 s)
    have t : ∑' v, D v * q v ^ (-s) = ∑' v, D₁ v * q v ^ (-s) + ∑' v, D₂ v * q v ^ (-s) := by
      rw [← (m1.1 s hs).tsum_add s2]
      congr 1
      funext v
      rw [e12 v]; ring
    have u : |∑' v, D₂ v * q v ^ (-s)| ≤ η * ∑' v, |φ v| * q v ^ (-s) := by
      rw [← tsum_mul_left]
      exact tsum_of_norm_bounded ((ha.1 s hs).mul_left η).hasSum (n2 s)
    rw [Real.dist_eq, sub_zero] at a1
    rw [Real.dist_eq] at a2
    rw [Real.dist_eq, sub_zero]
    have a3 : (∑' v, |φ v| * q v ^ (-s)) / Real.log (s - s₀)⁻¹ < B := by
      have := (abs_lt.1 a2).2
      have := le_abs_self m
      rw [hB]; linarith
    have a4 : |∑' v, D₂ v * q v ^ (-s)| / Real.log (s - s₀)⁻¹ < ε / 2 := by
      have : η * B = ε / 2 := by rw [hη]; field_simp
      rw [← this]
      calc _ ≤ (η * ∑' v, |φ v| * q v ^ (-s)) / Real.log (s - s₀)⁻¹ := by gcongr
        _ = η * ((∑' v, |φ v| * q v ^ (-s)) / Real.log (s - s₀)⁻¹) := by ring
        _ < η * B := by gcongr
    rw [t, add_div]
    refine (abs_add_le _ _).trans_lt ?_
    have a5 : |(∑' v, D₂ v * q v ^ (-s)) / Real.log (s - s₀)⁻¹| = |∑' v, D₂ v * q v ^ (-s)| / Real.log (s - s₀)⁻¹ := by
      rw [abs_div, abs_of_pos hl]
    rw [a5]
    linarith
  have := mean_add h M
  rw [add_zero] at this
  convert this using 2 with v
  simp only [hD]
  ring

theorem q_top (hP : PlaceNormCondition q) : Tendsto q cofinite atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have h := (hP.2 2 one_lt_two).tendsto_cofinite_zero
  set B' := max B 1 with hB
  have b1 : 0 < B' := by positivity
  have := h.eventually (gt_mem_nhds (Real.rpow_pos_of_pos b1 (-2)))
  filter_upwards [this] with v hv
  by_contra c
  have c' : q v ≤ B' := ((not_le.1 c).le).trans (le_max_left _ _)
  have := Real.rpow_le_rpow_of_nonpos (q0 hP v) c' (show (-2 : ℝ) ≤ 0 by norm_num)
  linarith

end EulerLogMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PointwisePositivity

abbrev Pos := Fin 3 × Fin 3
def Tor : Set (Fin 3 → ℂ) := {u | ∀ i, ‖u i‖ = 1}
def TripleMultiset (u : Fin 3 → ℂ) : Multiset ℂ := {u 0, u 1, u 2}
def rr (u : Fin 3 → ℂ) (p : Pos) : ℂ := u p.1 * conj (u p.2)
def TriplePositionMultiset (u : Fin 3 → ℂ) (I : Finset Pos) : Multiset ℂ := I.val.map (rr u)

theorem isCompact_Tor : IsCompact Tor := by
  have : Tor = Set.pi Set.univ (fun _ => Metric.sphere (0:ℂ) 1) := by
    ext u; simp [Tor, Set.mem_pi]
  rw [this]; exact isCompact_univ_pi (fun _ => isCompact_sphere _ _)

theorem gc {X : Type} [TopologicalSpace X] {T : Set X} (hT : IsCompact T) {L d : X → ℝ}
    (hL : Continuous L) (hd : Continuous d) (d0 : ∀ u ∈ T, 0 ≤ d u) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u ∈ T, d u = 0 → |L u| < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ T, |L u| ≤ δ + K * d u := by
  have hD : IsCompact (T ∩ {u | δ ≤ |L u|}) :=
    hT.inter_right (isClosed_le continuous_const hL.abs)
  rcases (T ∩ {u | δ ≤ |L u|}).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun u hu => ?_⟩
    have : u ∉ T ∩ {u | δ ≤ |L u|} := by rw [he]; exact Set.notMem_empty u
    have h2 : ¬ δ ≤ |L u| := fun h3 => this ⟨hu, h3⟩
    linarith [not_le.mp h2]
  · obtain ⟨u0, hu0, hmin⟩ := hD.exists_isMinOn hne hd.continuousOn
    obtain ⟨u1, hu1, hmax⟩ := hD.exists_isMaxOn hne hL.abs.continuousOn
    have hm : 0 < d u0 := by
      rcases (d0 u0 hu0.1).lt_or_eq with h1 | h1
      · exact h1
      · have := h u0 hu0.1 h1.symm
        exact absurd hu0.2 (not_le.mpr this)
    have hB : 0 ≤ |L u1| := abs_nonneg _
    refine ⟨|L u1| / d u0, by positivity, fun u hu => ?_⟩
    have hK : 0 ≤ |L u1| / d u0 * d u := mul_nonneg (by positivity) (d0 u hu)
    by_cases hc : δ ≤ |L u|
    · have h1 : |L u| ≤ |L u1| := hmax ⟨hu, hc⟩
      have h2 : d u0 ≤ d u := hmin ⟨hu, hc⟩
      have h3 : |L u1| ≤ |L u1| / d u0 * d u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left h2 hB
      linarith
    · linarith [not_le.mp hc]

theorem exists_uniform_const_of_fintype {α : Type} [Fintype α] (Q : α → ℝ → Prop) (mono : ∀ a K K', K ≤ K' → Q a K → Q a K')
    (h : ∀ a, ∃ K, 0 ≤ K ∧ Q a K) : ∃ K, 0 ≤ K ∧ ∀ a, Q a K := by
  choose K hK hQ using h
  refine ⟨∑ a, K a, Finset.sum_nonneg fun a _ => hK a, fun a => mono a _ _ ?_ (hQ a)⟩
  exact Finset.single_le_sum (f := K) (fun a _ => hK a) (Finset.mem_univ a)

theorem le_map {α β : Type} (f : α → β) (M : Multiset α) : ∀ V : Multiset β, V ≤ M.map f →
    ∃ M' ≤ M, V = M'.map f := by
  induction M using Multiset.induction_on with
  | empty => intro V h; exact ⟨0, le_rfl, by simpa using h⟩
  | cons a M ih =>
    intro V h
    rw [Multiset.map_cons] at h
    by_cases hm : f a ∈ V
    · obtain ⟨V', rfl⟩ := Multiset.exists_cons_of_mem hm
      obtain ⟨M', h1, h2⟩ := ih V' ((Multiset.cons_le_cons_iff _).mp h)
      exact ⟨a ::ₘ M', (Multiset.cons_le_cons_iff _).mpr h1, by simp [h2]⟩
    · obtain ⟨M', h1, h2⟩ := ih V ((Multiset.le_cons_of_notMem hm).mp h)
      exact ⟨M', h1.trans (Multiset.le_cons_self _ _), h2⟩

theorem univ_val_map_vec_three (x y z : ℂ) : (Finset.univ : Finset (Fin 3)).val.map ![x, y, z] = {x, y, z} := by
  simp [Fin.univ_val_map, List.ofFn_succ]
  rfl

theorem tens_eq (u : Fin 3 → ℂ) : tens (TripleMultiset u) (cj (TripleMultiset u)) = (Finset.univ : Finset Pos).val.map (rr u) := by
  have hU : TripleMultiset u = (Finset.univ : Finset (Fin 3)).val.map u := by
    have := univ_val_map_vec_three (u 0) (u 1) (u 2)
    have h2 : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
    rw [h2] at this; exact this.symm
  rw [hU, tens, cj, Multiset.map_map, Multiset.bind_map]
  have hp : (Finset.univ : Finset Pos).val = (Finset.univ : Finset (Fin 3)).val.bind
      fun a => (Finset.univ : Finset (Fin 3)).val.map (Prod.mk a) := rfl
  rw [hp, Multiset.map_bind]
  simp [Multiset.map_map, rr, Function.comp_def]

theorem rep {U V : Multiset ℂ} (hc : U.card = 3) (hU : IsUnitaryMultiset U) (hV : V ≤ tens U (cj U)) :
    ∃ u ∈ Tor, ∃ I, U = TripleMultiset u ∧ V = TriplePositionMultiset u I := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp hc
  have hUm : ({x, y, z} : Multiset ℂ) = TripleMultiset ![x, y, z] := rfl
  refine ⟨![x, y, z], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hU x (by simp)
    · exact hU y (by simp)
    · exact hU z (by simp)
  · rw [hUm, tens_eq] at hV
    obtain ⟨M', h1, h2⟩ := le_map _ _ _ hV
    exact ⟨⟨M', Multiset.nodup_of_le h1 (Finset.univ : Finset Pos).nodup⟩, hUm, h2⟩

theorem card_triplePositionMultiset (u : Fin 3 → ℂ) (I : Finset Pos) : (TriplePositionMultiset u I).card = I.card := by simp [TriplePositionMultiset]
theorem pw_Vm_eq_sum (u : Fin 3 → ℂ) (I : Finset Pos) (m : ℕ) : pw (TriplePositionMultiset u I) m = ∑ p ∈ I, rr u p ^ m := by
  simp only [pw, TriplePositionMultiset, Multiset.map_map]; rfl
theorem pw_Um_eq_add_pow (u : Fin 3 → ℂ) (m : ℕ) : pw (TripleMultiset u) m = u 0 ^ m + u 1 ^ m + u 2 ^ m := by
  simp [pw, TripleMultiset, add_assoc]
theorem pw3 (a b c : ℂ) (m : ℕ) : pw {a, b, c} m = a ^ m + b ^ m + c ^ m := by
  simp [pw, add_assoc]

theorem mul_conj_eq_one_of_norm_eq_one {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem norm_positionValue_eq_one {u : Fin 3 → ℂ} (hu : u ∈ Tor) (p : Pos) : ‖rr u p‖ = 1 := by
  simp [rr, hu p.1, hu p.2]

theorem continuous_defect_triplePosition (I : Finset Pos) : Continuous fun u : Fin 3 → ℂ => dd (TriplePositionMultiset u I) := by
  simp only [dd, pw_Vm_eq_sum, rr]
  fun_prop

theorem cont_g (m : ℕ) : Continuous fun u : Fin 3 → ℂ => pw (TripleMultiset u) m := by
  simp only [pw_Um_eq_add_pow]
  fun_prop

theorem e2_id {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b * c) * conj (a + b + c) := by
  have h1 := mul_conj_eq_one_of_norm_eq_one ha
  have h2 := mul_conj_eq_one_of_norm_eq_one hb
  have h3 := mul_conj_eq_one_of_norm_eq_one hc
  simp only [map_add]
  linear_combination (2 * b * c) * h1 + (2 * a * c) * h2 + (2 * a * b) * h3

theorem n3 {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) : ‖a + b + c‖ ≤ 3 := by
  calc ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
    _ = 3 := by rw [ha, hb, hc]; norm_num

theorem p7a {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a + b + c‖ * (2 - ‖a + b + c‖) ≤ ‖a ^ 2 + b ^ 2 + c ^ 2‖ := by
  rw [e2_id ha hb hc]
  set g := a + b + c
  have he : ‖2 * (a * b * c) * conj g‖ = 2 * ‖g‖ := by
    simp [ha, hb, hc]
  have := norm_sub_norm_le (2 * (a * b * c) * conj g) (g ^ 2)
  rw [he, norm_pow, norm_sub_rev] at this
  nlinarith

theorem p7b {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    3 - 18 * ‖a + b + c‖ ≤ ‖a ^ 3 + b ^ 3 + c ^ 3‖ := by
  have h3 := n3 ha hb hc
  have h1 := mul_conj_eq_one_of_norm_eq_one ha
  have h2 := mul_conj_eq_one_of_norm_eq_one hb
  have h4 := mul_conj_eq_one_of_norm_eq_one hc
  have hid : 3 * (a * b * c) = a ^ 3 + b ^ 3 + c ^ 3 - (a + b + c) ^ 3
      + 3 * (a + b + c) * ((a * b * c) * conj (a + b + c)) := by
    simp only [map_add]
    linear_combination (-3 * (a + b + c) * b * c) * h1 + (-3 * (a + b + c) * a * c) * h2
      + (-3 * (a + b + c) * a * b) * h4
  set g := a + b + c
  have hn : ‖3 * (a * b * c)‖ = 3 := by simp [ha, hb, hc]
  have hx : ‖3 * g * ((a * b * c) * conj g)‖ = 3 * ‖g‖ ^ 2 := by
    simp [ha, hb, hc]; ring
  have hy := norm_add₃_le (a := a ^ 3 + b ^ 3 + c ^ 3) (b := -g ^ 3) (c := 3 * g * ((a * b * c) * conj g))
  rw [← sub_eq_add_neg, ← hid, hn, hx, norm_neg, norm_pow] at hy
  have g0 := norm_nonneg g
  nlinarith [mul_nonneg g0 g0, mul_nonneg (mul_nonneg g0 g0) (sub_nonneg.mpr h3), mul_nonneg g0 (sub_nonneg.mpr h3)]

theorem p7c : ∀ U : Multiset ℂ, U.card = 1 ∨ U.card = 2 → IsUnitaryMultiset U → 1 ≤ dd U := by
  intro U hc hU
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
    have ha : ‖a‖ = 1 := hU a (by simp)
    simp [dd, pw, ha]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    have ha : ‖a‖ = 1 := hU a (by simp)
    have hb : ‖b‖ = 1 := hU b (by simp)
    have h1 : pw {a, b} 1 = a + b := by simp [pw]
    have h2 : pw {a, b} 2 = (a + b) ^ 2 - 2 * (a * b) := by simp [pw]; ring
    simp only [dd, h1, h2]
    set g := a + b
    have he : ‖2 * (a * b)‖ = 2 := by simp [ha, hb]
    have := norm_sub_norm_le (2 * (a * b)) (g ^ 2)
    rw [he, norm_pow, norm_sub_rev] at this
    have g0 := norm_nonneg g
    have p0 := norm_nonneg (g ^ 2 - 2 * (a * b))
    by_cases hg : 1 ≤ ‖g‖ ^ 2
    · nlinarith [sq_nonneg ‖g ^ 2 - 2 * (a * b)‖]
    · have : 1 ≤ ‖g ^ 2 - 2 * (a * b)‖ := by linarith [not_le.mp hg]
      nlinarith [sq_nonneg ‖g‖]

end PointwisePositivity
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PointwisePositivity

theorem good_of {x y θ : ℂ} (h : x = θ * y) (hθ : θ ^ 2 + θ + 1 = 0) : x ^ 2 + x * y + y ^ 2 = 0 := by
  subst h; linear_combination y ^ 2 * hθ

theorem tri {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a + b + c = 0) :
    ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 ∧ b = ω * a ∧ c = ω ^ 2 * a := by
  have h1 := mul_conj_eq_one_of_norm_eq_one ha
  have h2 := mul_conj_eq_one_of_norm_eq_one hb
  have h3 := mul_conj_eq_one_of_norm_eq_one hc
  have hc' : c = -(a + b) := by linear_combination h
  have hcc : conj c = -(conj a + conj b) := by rw [hc']; simp [map_add]
  have key : (b * conj a) ^ 2 + b * conj a + 1 = 0 := by
    rw [hcc, hc'] at h3
    linear_combination (b * conj a) * h3 + (-(b * conj a) - b * conj b) * h1 + (-(b * conj a) - 1) * h2
  have hb' : b = b * conj a * a := by linear_combination (-b) * h1
  refine ⟨b * conj a, key, hb', ?_⟩
  rw [hc']
  linear_combination (-a) * key - hb'

theorem six {v0 v1 v2 v3 v4 v5 ω : ℂ} (h0 : ‖v0‖ = 1) (h1 : ‖v1‖ = 1) (h2 : ‖v2‖ = 1) (h3 : ‖v3‖ = 1)
    (h4 : ‖v4‖ = 1) (h5 : ‖v5‖ = 1) (s1 : v0 + v1 + v2 + v3 + v4 + v5 = 0)
    (s2' : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2 = 0) (hω : ω ^ 3 = 1) :
    ω * v0 = v0 ∨ ω * v0 = v1 ∨ ω * v0 = v2 ∨ ω * v0 = v3 ∨ ω * v0 = v4 ∨ ω * v0 = v5 := by
  have n0 : v0 ≠ 0 := by intro h; simp [h] at h0
  have n1 : v1 ≠ 0 := by intro h; simp [h] at h1
  have n2 : v2 ≠ 0 := by intro h; simp [h] at h2
  have n3 : v3 ≠ 0 := by intro h; simp [h] at h3
  have n4 : v4 ≠ 0 := by intro h; simp [h] at h4
  have n5 : v5 ≠ 0 := by intro h; simp [h] at h5
  have c0 := Complex.inv_eq_conj h0
  have c1 := Complex.inv_eq_conj h1
  have c2 := Complex.inv_eq_conj h2
  have c3 := Complex.inv_eq_conj h3
  have c4 := Complex.inv_eq_conj h4
  have c5 := Complex.inv_eq_conj h5
  have w1 : v0⁻¹ + v1⁻¹ + v2⁻¹ + v3⁻¹ + v4⁻¹ + v5⁻¹ = 0 := by
    have := congrArg conj s1
    simp only [map_add, map_zero] at this
    rw [c0, c1, c2, c3, c4, c5]; exact this
  have w2 : (v0⁻¹) ^ 2 + (v1⁻¹) ^ 2 + (v2⁻¹) ^ 2 + (v3⁻¹) ^ 2 + (v4⁻¹) ^ 2 + (v5⁻¹) ^ 2 = 0 := by
    have := congrArg conj s2'
    simp only [map_add, map_zero, map_pow] at this
    rw [c0, c1, c2, c3, c4, c5]; exact this
  have e1 : v0 + v1 + v2 + v3 + v4 + v5 = 0 := by linear_combination s1
  have e2' : v0*v1 + v0*v2 + v0*v3 + v0*v4 + v0*v5 + v1*v2 + v1*v3 + v1*v4 + v1*v5 + v2*v3 + v2*v4 + v2*v5 + v3*v4 + v3*v5 + v4*v5 = 0 := by linear_combination (1 / 2 : ℂ) * (v0 + v1 + v2 + v3 + v4 + v5) * s1 - (1 / 2 : ℂ) * s2'
  have f2 : v0⁻¹*v1⁻¹ + v0⁻¹*v2⁻¹ + v0⁻¹*v3⁻¹ + v0⁻¹*v4⁻¹ + v0⁻¹*v5⁻¹ + v1⁻¹*v2⁻¹ + v1⁻¹*v3⁻¹ + v1⁻¹*v4⁻¹ + v1⁻¹*v5⁻¹ + v2⁻¹*v3⁻¹ + v2⁻¹*v4⁻¹ + v2⁻¹*v5⁻¹ + v3⁻¹*v4⁻¹ + v3⁻¹*v5⁻¹ + v4⁻¹*v5⁻¹ = 0 := by
    linear_combination (1 / 2 : ℂ) * (v0⁻¹ + v1⁻¹ + v2⁻¹ + v3⁻¹ + v4⁻¹ + v5⁻¹) * w1 - (1 / 2 : ℂ) * w2
  have e5 : v0*v1*v2*v3*v4 + v0*v1*v2*v3*v5 + v0*v1*v2*v4*v5 + v0*v1*v3*v4*v5 + v0*v2*v3*v4*v5 + v1*v2*v3*v4*v5 = 0 := by
    have : v0*v1*v2*v3*v4 + v0*v1*v2*v3*v5 + v0*v1*v2*v4*v5 + v0*v1*v3*v4*v5 + v0*v2*v3*v4*v5 + v1*v2*v3*v4*v5 = (v0*v1*v2*v3*v4*v5) * (v0⁻¹ + v1⁻¹ + v2⁻¹ + v3⁻¹ + v4⁻¹ + v5⁻¹) := by
      field_simp
      ring
    rw [this, w1, mul_zero]
  have e4 : v0*v1*v2*v3 + v0*v1*v2*v4 + v0*v1*v2*v5 + v0*v1*v3*v4 + v0*v1*v3*v5 + v0*v1*v4*v5 + v0*v2*v3*v4 + v0*v2*v3*v5 + v0*v2*v4*v5 + v0*v3*v4*v5 + v1*v2*v3*v4 + v1*v2*v3*v5 + v1*v2*v4*v5 + v1*v3*v4*v5 + v2*v3*v4*v5 = 0 := by
    have : v0*v1*v2*v3 + v0*v1*v2*v4 + v0*v1*v2*v5 + v0*v1*v3*v4 + v0*v1*v3*v5 + v0*v1*v4*v5 + v0*v2*v3*v4 + v0*v2*v3*v5 + v0*v2*v4*v5 + v0*v3*v4*v5 + v1*v2*v3*v4 + v1*v2*v3*v5 + v1*v2*v4*v5 + v1*v3*v4*v5 + v2*v3*v4*v5 = (v0*v1*v2*v3*v4*v5) * (v0⁻¹*v1⁻¹ + v0⁻¹*v2⁻¹ + v0⁻¹*v3⁻¹ + v0⁻¹*v4⁻¹ + v0⁻¹*v5⁻¹ + v1⁻¹*v2⁻¹ + v1⁻¹*v3⁻¹ + v1⁻¹*v4⁻¹ + v1⁻¹*v5⁻¹ + v2⁻¹*v3⁻¹ + v2⁻¹*v4⁻¹ + v2⁻¹*v5⁻¹ + v3⁻¹*v4⁻¹ + v3⁻¹*v5⁻¹ + v4⁻¹*v5⁻¹) := by
      field_simp
      ring
    rw [this, f2, mul_zero]
  have hP : ∀ t : ℂ, (t - v0) * (t - v1) * (t - v2) * (t - v3) * (t - v4) * (t - v5)
      = t ^ 6 - (v0*v1*v2 + v0*v1*v3 + v0*v1*v4 + v0*v1*v5 + v0*v2*v3 + v0*v2*v4 + v0*v2*v5 + v0*v3*v4 + v0*v3*v5 + v0*v4*v5 + v1*v2*v3 + v1*v2*v4 + v1*v2*v5 + v1*v3*v4 + v1*v3*v5 + v1*v4*v5 + v2*v3*v4 + v2*v3*v5 + v2*v4*v5 + v3*v4*v5) * t ^ 3 + v0*v1*v2*v3*v4*v5 := by
    intro t
    linear_combination (-t ^ 5) * e1 + t ^ 4 * e2' + t ^ 2 * e4 - t * e5
  have a0 := hP v0
  have a1 := hP (ω * v0)
  rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul] at a0
  have hz : (ω * v0 - v0) * (ω * v0 - v1) * (ω * v0 - v2) * (ω * v0 - v3) * (ω * v0 - v4) * (ω * v0 - v5) = 0 := by
    rw [a1, a0.symm.symm]
    have h6 : ω ^ 6 = 1 := by rw [show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω]; simp
    have e : (ω * v0) ^ 6 - (v0*v1*v2 + v0*v1*v3 + v0*v1*v4 + v0*v1*v5 + v0*v2*v3 + v0*v2*v4 + v0*v2*v5 + v0*v3*v4 + v0*v3*v5 + v0*v4*v5 + v1*v2*v3 + v1*v2*v4 + v1*v2*v5 + v1*v3*v4 + v1*v3*v5 + v1*v4*v5 + v2*v3*v4 + v2*v3*v5 + v2*v4*v5 + v3*v4*v5) * (ω * v0) ^ 3 + v0*v1*v2*v3*v4*v5
      = v0 ^ 6 - (v0*v1*v2 + v0*v1*v3 + v0*v1*v4 + v0*v1*v5 + v0*v2*v3 + v0*v2*v4 + v0*v2*v5 + v0*v3*v4 + v0*v3*v5 + v0*v4*v5 + v1*v2*v3 + v1*v2*v4 + v1*v2*v5 + v1*v3*v4 + v1*v3*v5 + v1*v4*v5 + v2*v3*v4 + v2*v3*v5 + v2*v4*v5 + v3*v4*v5) * v0 ^ 3 + v0*v1*v2*v3*v4*v5 := by
      rw [mul_pow, mul_pow, hω, h6, one_mul, one_mul]
    rw [e]
  simp only [mul_eq_zero, sub_eq_zero] at hz
  tauto

theorem exists_sq_add_self_add_one_eq_zero : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
  exact ⟨(-1 + z) / 2, by linear_combination (1 / 4 : ℂ) * hz⟩

theorem pairF {x y y' θ : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (hθ : θ ^ 2 + θ + 1 = 0)
    (h : x * conj y' = θ * (x * conj y)) : y ^ 2 + y * y' + y' ^ 2 = 0 := by
  have h1 := mul_conj_eq_one_of_norm_eq_one hx
  have h2 := mul_conj_eq_one_of_norm_eq_one hy
  have h3 := mul_conj_eq_one_of_norm_eq_one hy'
  refine good_of (θ := θ) ?_ hθ
  linear_combination (y * y' * conj x) * h + (-y * (y' * conj y') + θ * y' * (y * conj y)) * h1 + (-y) * h3 + (θ * y') * h2

theorem pairing_sq_add_mul_add_sq_eq_zero_of_cubeRoot {x x' y θ : ℂ} (hy : ‖y‖ = 1) (hθ : θ ^ 2 + θ + 1 = 0)
    (h : x' * conj y = θ * (x * conj y)) : x' ^ 2 + x' * x + x ^ 2 = 0 := by
  have h2 := mul_conj_eq_one_of_norm_eq_one hy
  refine good_of (θ := θ) ?_ hθ
  linear_combination y * h + (-x' + θ * x) * h2

theorem fin_three_distinct_cases : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide

theorem prod_fin_three_of_distinct (f : Fin 3 → ℂ) (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    f i * f j * f k = f 0 * f 1 * f 2 := by
  rcases fin_three_distinct_cases i j k h1 h2 h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem core {u : Fin 3 → ℂ} (hu : u ∈ Tor) {p q s : Pos} {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0)
    (hq : rr u q = ω * rr u p) (hs : rr u s = ω ^ 2 * rr u p) :
    ∃ i j, u i ^ 2 + u i * u j + u j ^ 2 = 0 := by
  have hω2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by linear_combination (ω ^ 2 - ω + 1) * hω
  have hsq : rr u s = ω * rr u q := by rw [hs, hq]; ring
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨s1, s2⟩ := s
  simp only [rr] at hq hs hsq
  by_cases c1 : p1 = q1
  · subst c1; exact ⟨p2, q2, pairF (hu _) (hu _) (hu _) hω hq⟩
  by_cases c2 : p2 = q2
  · subst c2; exact ⟨q1, p1, pairing_sq_add_mul_add_sq_eq_zero_of_cubeRoot (hu _) hω hq⟩
  by_cases c3 : p1 = s1
  · subst c3; exact ⟨p2, s2, pairF (hu _) (hu _) (hu _) hω2 hs⟩
  by_cases c4 : p2 = s2
  · subst c4; exact ⟨s1, p1, pairing_sq_add_mul_add_sq_eq_zero_of_cubeRoot (hu _) hω2 hs⟩
  by_cases c5 : q1 = s1
  · subst c5; exact ⟨q2, s2, pairF (hu _) (hu _) (hu _) hω hsq⟩
  by_cases c6 : q2 = s2
  · subst c6; exact ⟨s1, q1, pairing_sq_add_mul_add_sq_eq_zero_of_cubeRoot (hu _) hω hsq⟩
  have P1 := prod_fin_three_of_distinct u p1 q1 s1 c1 c3 c5
  have P2 : conj (u p2) * conj (u q2) * conj (u s2) = conj (u 0) * conj (u 1) * conj (u 2) :=
    prod_fin_three_of_distinct (fun i => conj (u i)) p2 q2 s2 c2 c4 c6
  have hall : (u 0 * u 1 * u 2) * (conj (u 0) * conj (u 1) * conj (u 2)) = 1 := by
    have h0 := mul_conj_eq_one_of_norm_eq_one (hu 0)
    have h1 := mul_conj_eq_one_of_norm_eq_one (hu 1)
    have h2 := mul_conj_eq_one_of_norm_eq_one (hu 2)
    calc _ = (u 0 * conj (u 0)) * (u 1 * conj (u 1)) * (u 2 * conj (u 2)) := by ring
      _ = 1 := by rw [h0, h1, h2]; norm_num
  set r := u p1 * conj (u p2) with hr
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h3 : r ^ 3 = 1 := by
    have : r * (u q1 * conj (u q2)) * (u s1 * conj (u s2)) = 1 := by
      rw [← hall, ← P1, ← P2, hr]; ring
    rw [hq, hs] at this
    linear_combination this - r ^ 3 * hω3
  have hf : (r - 1) * (r ^ 2 + r + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp hf with h | h
  · have hr1 : r = 1 := by linear_combination h
    rw [hr1, mul_one] at hq
    refine ⟨q1, q2, good_of (θ := ω) ?_ hω⟩
    have := mul_conj_eq_one_of_norm_eq_one (hu q2)
    linear_combination (u q2) * hq - (u q1) * this
  · refine ⟨p1, p2, good_of (θ := r) ?_ h⟩
    have := mul_conj_eq_one_of_norm_eq_one (hu p2)
    rw [hr]
    linear_combination (- u p1) * this

theorem z4core {u : Fin 3 → ℂ} (hu : u ∈ Tor) (I : Finset Pos) (hc : I.card = 3 ∨ I.card = 6)
    (h1 : pw (TriplePositionMultiset u I) 1 = 0) (h2 : pw (TriplePositionMultiset u I) 2 = 0) :
    ∃ i j, u i ^ 2 + u i * u j + u j ^ 2 = 0 := by
  have hn : ∀ x ∈ TriplePositionMultiset u I, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_positionValue_eq_one hu p
  have hm : ∀ x ∈ TriplePositionMultiset u I, ∃ p : Pos, rr u p = x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨p, rfl⟩
  have hcard := card_triplePositionMultiset u I
  generalize TriplePositionMultiset u I = V at *
  rcases hc with hc | hc
  · obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp (hcard.trans hc)
    obtain ⟨ω, hω, e1, e2⟩ := tri (hn x (by simp)) (hn y (by simp)) (hn z (by simp))
      (by rw [pw3] at h1; simpa using h1)
    obtain ⟨p, hp⟩ := hm x (by simp)
    obtain ⟨q, hq⟩ := hm y (by simp)
    obtain ⟨s, hs⟩ := hm z (by simp)
    exact core hu (p := p) (q := q) (s := s) hω (by rw [hp, hq, e1]) (by rw [hp, hs, e2])
  · obtain ⟨l, rfl⟩ := Quot.exists_rep V
    obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hω6 : (ω ^ 2) ^ 3 = 1 := by rw [show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3]; simp
    have hlen : l.length = 6 := by
      have := hcard.trans hc
      simpa using this
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, l⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hn' : ∀ x ∈ [v0, v1, v2, v3, v4, v5], ‖x‖ = 1 := fun x hx => hn x (by simpa using hx)
    have hm' : ∀ x ∈ [v0, v1, v2, v3, v4, v5], ∃ p : Pos, rr u p = x := fun x hx => hm x (by simpa using hx)
    have s1 : v0 + v1 + v2 + v3 + v4 + v5 = 0 := by
      have := h1
      simp [pw, add_assoc] at this
      linear_combination this
    have s2' : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2 = 0 := by
      have := h2
      simp [pw, add_assoc] at this
      linear_combination this
    have N : ∀ i, i ∈ [v0, v1, v2, v3, v4, v5] → ‖i‖ = 1 := hn'
    have t1 := six (N v0 (by simp)) (N v1 (by simp)) (N v2 (by simp)) (N v3 (by simp)) (N v4 (by simp)) (N v5 (by simp)) s1 s2' hω3
    have t2 := six (N v0 (by simp)) (N v1 (by simp)) (N v2 (by simp)) (N v3 (by simp)) (N v4 (by simp)) (N v5 (by simp)) s1 s2' hω6
    have m1 : ω * v0 ∈ [v0, v1, v2, v3, v4, v5] := by
      rcases t1 with h | h | h | h | h | h <;> rw [h] <;> simp
    have m2 : ω ^ 2 * v0 ∈ [v0, v1, v2, v3, v4, v5] := by
      rcases t2 with h | h | h | h | h | h <;> rw [h] <;> simp
    obtain ⟨p, hp⟩ := hm' v0 (by simp)
    obtain ⟨q, hq⟩ := hm' _ m1
    obtain ⟨s, hs⟩ := hm' _ m2
    exact core hu (p := p) (q := q) (s := s) hω (by rw [hp, hq]) (by rw [hp, hs])

end PointwisePositivity
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PointwisePositivity

theorem im_ne_zero_of_sq_add_self_add_one_eq_zero {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω.im ≠ 0 := by
  intro h
  have := congrArg Complex.re hω
  simp [pow_two, h] at this
  nlinarith [sq_nonneg (ω.re + 1 / 2)]

theorem cnt {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {a b c : ℕ} (h : (a : ℂ) * 1 + b * ω + c * ω ^ 2 = 0) :
    3 ∣ a + b + c := by
  have h1 : (((a : ℝ) - c : ℝ) : ℂ) + (((b : ℝ) - c : ℝ) : ℂ) * ω = 0 := by
    push_cast
    linear_combination h - (c : ℂ) * hω
  have hi := congrArg Complex.im h1
  have hr := congrArg Complex.re h1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.zero_im,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.zero_re, zero_add,
    zero_mul, add_zero, sub_zero] at hi hr
  have hb : (b : ℝ) - c = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (im_ne_zero_of_sq_add_self_add_one_eq_zero hω)
  have ha : (a : ℝ) - c = 0 := by rw [hb] at hr; simpa using hr
  have e1 : a = c := by exact_mod_cast sub_eq_zero.mp ha
  have e2 : b = c := by exact_mod_cast sub_eq_zero.mp hb
  subst e1; subst e2
  exact ⟨b, by ring⟩

theorem div_core {u : Fin 3 → ℂ} (hu : u ∈ Tor) (I : Finset Pos) (h1 : u 0 + u 1 + u 2 = 0)
    (h2 : ∑ p ∈ I, rr u p = 0) : 3 ∣ I.card := by
  obtain ⟨ω, hω, e1, e2⟩ := tri (hu 0) (hu 1) (hu 2) h1
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hn : ‖ω‖ = 1 := by
    have := hu 1
    rw [e1, norm_mul, hu 0, mul_one] at this
    exact this
  have hc : conj ω = ω ^ 2 := by
    have := mul_conj_eq_one_of_norm_eq_one hn
    linear_combination (ω ^ 2) * this - conj ω * hω3
  have h0 := mul_conj_eq_one_of_norm_eq_one (hu 0)
  let w : Fin 3 → ℂ := ![1, ω, ω ^ 2]
  let d : Pos → Fin 3 := fun p => p.1 - p.2
  have hw : ∀ i, u i = w i * u 0 := by
    intro i; fin_cases i
    · simp [w]
    · simpa [w] using e1
    · simpa [w] using e2
  have hww : ∀ p : Pos, w p.1 * conj (w p.2) = w (d p) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [w, d, hc, Matrix.cons_val] <;> grind
  have hr : ∀ p, rr u p = w (d p) := by
    intro p
    rw [← hww p, rr, hw p.1, hw p.2, map_mul]
    linear_combination (w p.1 * conj (w p.2)) * h0
  have hs : ∑ p ∈ I, w (d p) = ∑ k, ((I.filter fun p => d p = k).card : ℂ) * w k := by
    rw [← Finset.sum_fiberwise I d]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => w k) (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
    simp
  have hcard := Finset.card_eq_sum_card_fiberwise (s := I) (f := d) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun p _ => hr p), hs, Fin.sum_univ_three] at h2
  rw [hcard, Fin.sum_univ_three]
  exact cnt hω (by simpa [w] using h2)

theorem powerSumDefect_nonneg (V : Multiset ℂ) : 0 ≤ dd V := by unfold dd; positivity

theorem powerSum_eq_zero_of_defect_eq_zero {V : Multiset ℂ} (h : dd V = 0) : pw V 1 = 0 ∧ pw V 2 = 0 := by
  unfold dd at h
  have a := sq_nonneg ‖pw V 1‖
  have b := sq_nonneg ‖pw V 2‖
  constructor
  · have : ‖pw V 1‖ ^ 2 = 0 := by linarith
    simpa using this
  · have : ‖pw V 2‖ ^ 2 = 0 := by linarith
    simpa using this

theorem div3' : Div3 := by
  let dI : Finset Pos → (Fin 3 → ℂ) → ℝ := fun I u => ‖pw (TripleMultiset u) 1‖ ^ 2 + ‖pw (TriplePositionMultiset u I) 1‖ ^ 2
  have hd0 : ∀ I u, 0 ≤ dI I u := fun I u => by simp only [dI]; positivity
  have hcont : ∀ I, Continuous (dI I) := by
    intro I
    have h1 := cont_g 1
    have h2 : Continuous fun u : Fin 3 → ℂ => pw (TriplePositionMultiset u I) 1 := by
      simp only [pw_Vm_eq_sum, rr]; fun_prop
    simp only [dI]; fun_prop
  have step : ∀ I : Finset Pos, ∃ K : ℝ, 0 ≤ K ∧ (¬ 3 ∣ I.card → ∀ u ∈ Tor, (1 : ℝ) ≤ 1 / 2 + K * dI I u) := by
    intro I
    by_cases h3 : 3 ∣ I.card
    · exact ⟨0, le_rfl, fun h => absurd h3 h⟩
    · obtain ⟨K, hK, hb⟩ := gc (L := fun _ => 1) isCompact_Tor continuous_const (hcont I) (fun u _ => hd0 I u)
        (δ := 1 / 2) (by norm_num) (by
          intro u hu h0
          exfalso
          simp only [dI] at h0
          have a := sq_nonneg ‖pw (TripleMultiset u) 1‖
          have b := sq_nonneg ‖pw (TriplePositionMultiset u I) 1‖
          have x : ‖pw (TripleMultiset u) 1‖ ^ 2 = 0 := by linarith
          have y : ‖pw (TriplePositionMultiset u I) 1‖ ^ 2 = 0 := by linarith
          have x' : pw (TripleMultiset u) 1 = 0 := by simpa using x
          have y' : pw (TriplePositionMultiset u I) 1 = 0 := by simpa using y
          rw [pw_Um_eq_add_pow] at x'
          rw [pw_Vm_eq_sum] at y'
          exact h3 (div_core hu I (by simpa using x') (by simpa using y')))
      exact ⟨K, hK, fun _ u hu => by simpa using hb u hu⟩
  obtain ⟨K, hK, hall⟩ := exists_uniform_const_of_fintype (fun I K => ¬ 3 ∣ I.card → ∀ u ∈ Tor, (1 : ℝ) ≤ 1 / 2 + K * dI I u)
    (fun I K K' hKK h hn u hu => by
      have := h hn u hu
      have := mul_le_mul_of_nonneg_right hKK (hd0 I u)
      linarith) step
  refine ⟨1 / (2 * (K + 1)), by positivity, fun U V hc hU hV hlt => ?_⟩
  obtain ⟨u, hu, I, rfl, rfl⟩ := rep hc hU hV
  rw [card_triplePositionMultiset]
  by_contra h3
  have h1 := hall I h3 u hu
  have hlt' : dI I u < 1 / (2 * (K + 1)) := hlt
  have hK1 : 0 < K + 1 := by linarith
  rw [lt_div_iff₀ (by positivity)] at hlt'
  nlinarith [hd0 I u]

theorem abs_norm_pow_four_add_sub_le {g e : ℂ} (he : ‖e‖ = 1) :
    |‖g‖ ^ 4 + ‖g ^ 2 - 2 * e * conj g‖ ^ 2 - 4 * ‖g‖ ^ 2| ≤ ‖g‖ ^ 2 * (2 * ‖g‖ ^ 2 + 4 * ‖g‖) := by
  have h := Complex.normSq_sub (g ^ 2) (2 * e * conj g)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have n1 : ‖g ^ 2‖ = ‖g‖ ^ 2 := norm_pow _ _
  have n2 : ‖2 * e * conj g‖ = 2 * ‖g‖ := by simp [he]
  have n3' : ‖g ^ 2 * conj (2 * e * conj g)‖ = 2 * ‖g‖ ^ 3 := by
    simp [he]; ring
  have hR := Complex.abs_re_le_norm (g ^ 2 * conj (2 * e * conj g))
  rw [n3'] at hR
  rw [n1, n2] at h
  rw [h]
  set R := (g ^ 2 * conj (2 * e * conj g)).re
  obtain ⟨r1, r2⟩ := abs_le.mp hR
  rw [abs_le]
  constructor <;> nlinarith

theorem L0 {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a ^ 2 + a * b + b ^ 2 = 0) :
    ‖a + b + c‖ ^ 4 + ‖a ^ 2 + b ^ 2 + c ^ 2‖ ^ 2 = 4 * ‖a + b + c‖ ^ 2 := by
  have ht : ‖a + b‖ = 1 := by
    have h1 : (a + b) ^ 2 = a * b := by linear_combination h
    have h2 : ‖a + b‖ ^ 2 = 1 := by
      rw [← norm_pow, h1, norm_mul, ha, hb]; norm_num
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a + b‖ - 1)]
  have hp : a ^ 2 + b ^ 2 + c ^ 2 = (c - (a + b)) * (a + b + c) := by linear_combination 2 * h
  have hpl := parallelogram_law_with_norm ℝ c (a + b)
  rw [hc, ht, add_comm c (a + b)] at hpl
  rw [hp, norm_mul]
  set G := ‖a + b + c‖
  set D := ‖c - (a + b)‖
  have : G * G + D * D = 4 := by linarith
  linear_combination (G ^ 2) * this

theorem sum_fin_three_of_distinct (f : Fin 3 → ℂ) (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  rcases fin_three_distinct_cases i j k h1 h2 h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem third {u : Fin 3 → ℂ} (hu : u ∈ Tor) {i j : Fin 3} (h : u i ^ 2 + u i * u j + u j ^ 2 = 0) :
    ∃ k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have : i ≠ j := by
    rintro rfl
    have : u i = 0 := by
      have h3 : 3 * u i ^ 2 = 0 := by linear_combination h
      simpa using h3
    have h1 := hu i
    rw [this] at h1
    simp at h1
  have h2 : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, a, b⟩ := h2 i j this
  exact ⟨k, this, a, b⟩

theorem Lzero {u : Fin 3 → ℂ} (hu : u ∈ Tor) (hg : ∃ i j, u i ^ 2 + u i * u j + u j ^ 2 = 0) :
    ‖pw (TripleMultiset u) 1‖ ^ 4 + ‖pw (TripleMultiset u) 2‖ ^ 2 - 4 * ‖pw (TripleMultiset u) 1‖ ^ 2 = 0 := by
  obtain ⟨i, j, h⟩ := hg
  obtain ⟨k, a, b, c⟩ := third hu h
  have l := L0 (hu i) (hu j) (hu k) h
  rw [sum_fin_three_of_distinct u i j k a b c, sum_fin_three_of_distinct (fun x => u x ^ 2) i j k a b c] at l
  simp only [pw_Um_eq_add_pow, pow_one]
  linarith

theorem sum_all (u : Fin 3 → ℂ) : ∑ p : Pos, rr u p = (u 0 + u 1 + u 2) * conj (u 0 + u 1 + u 2) := by
  simp only [rr, Fintype.sum_prod_type, Fin.sum_univ_three, map_add]
  ring

theorem p4' : P4 := by
  intro ε hε
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 * η ^ 2 + 4 * η ≤ ε := by
    refine ⟨min 1 (ε / 6), by positivity, min_le_left _ _, ?_⟩
    have a : min 1 (ε / 6) ≤ 1 := min_le_left _ _
    have b : min 1 (ε / 6) ≤ ε / 6 := min_le_right _ _
    have c : 0 < min 1 (ε / 6) := by positivity
    nlinarith
  let T : Set (Fin 3 → ℂ) := Tor ∩ {u | η ≤ ‖pw (TripleMultiset u) 1‖}
  have hT : IsCompact T := isCompact_Tor.inter_right
    (isClosed_le continuous_const (cont_g 1).norm)
  let L : (Fin 3 → ℂ) → ℝ := fun u => ‖pw (TripleMultiset u) 1‖ ^ 4 + ‖pw (TripleMultiset u) 2‖ ^ 2 - 4 * ‖pw (TripleMultiset u) 1‖ ^ 2
  have hL : Continuous L := by
    have h1 := cont_g 1
    have h2 := cont_g 2
    simp only [L]; fun_prop
  have step : ∀ I : Finset Pos, ∃ K : ℝ, 0 ≤ K ∧ (I.card = 3 ∨ I.card = 6 ∨ I.card = 9 →
      ∀ u ∈ T, |L u| ≤ ε * η ^ 2 + K * dd (TriplePositionMultiset u I)) := by
    intro I
    by_cases hok : I.card = 3 ∨ I.card = 6 ∨ I.card = 9
    · obtain ⟨K, hK, hb⟩ := gc (L := L) hT hL (continuous_defect_triplePosition I) (fun u _ => powerSumDefect_nonneg _)
        (δ := ε * η ^ 2) (by positivity) (by
          intro u hu h0
          obtain ⟨e1, e2⟩ := powerSum_eq_zero_of_defect_eq_zero h0
          have hpos : 0 < ε * η ^ 2 := by positivity
          rcases hok with h | h | h
          · have := Lzero hu.1 (z4core hu.1 I (Or.inl h) e1 e2)
            simp only [L]; rw [this]; simpa using hpos
          · have := Lzero hu.1 (z4core hu.1 I (Or.inr h) e1 e2)
            simp only [L]; rw [this]; simpa using hpos
          · exfalso
            have hI : I = Finset.univ := Finset.eq_univ_of_card _ (by rw [h]; rfl)
            subst hI
            rw [pw_Vm_eq_sum] at e1
            simp only [pow_one] at e1
            rw [sum_all, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e1
            have h2 := hu.2
            simp only [Set.mem_ofPred_eq, pw_Um_eq_add_pow, pow_one] at h2
            have : ‖u 0 + u 1 + u 2‖ ^ 2 = 0 := by exact_mod_cast e1
            have : ‖u 0 + u 1 + u 2‖ = 0 := by simpa using this
            linarith)
      exact ⟨K, hK, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => absurd h hok⟩
  obtain ⟨K, hK, hall⟩ := exists_uniform_const_of_fintype (fun I K => I.card = 3 ∨ I.card = 6 ∨ I.card = 9 →
      ∀ u ∈ T, |L u| ≤ ε * η ^ 2 + K * dd (TriplePositionMultiset u I))
    (fun I K K' hKK h hn u hu => by
      have := h hn u hu
      have := mul_le_mul_of_nonneg_right hKK (powerSumDefect_nonneg (TriplePositionMultiset u I))
      linarith) step
  refine ⟨K, fun U V hc hU hV hcard => ?_⟩
  obtain ⟨u, hu, I, rfl, rfl⟩ := rep hc hU hV
  rw [card_triplePositionMultiset] at hcard
  have hdd := mul_nonneg hK (powerSumDefect_nonneg (TriplePositionMultiset u I))
  by_cases hg : η ≤ ‖pw (TripleMultiset u) 1‖
  · have h1 := hall I hcard u ⟨hu, hg⟩
    have h2 : η ^ 2 ≤ ‖pw (TripleMultiset u) 1‖ ^ 2 := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 hε.le
    simp only [L] at h1
    linarith
  · have hg' := (not_le.mp hg).le
    have hb := abs_norm_pow_four_add_sub_le (g := pw (TripleMultiset u) 1) (e := u 0 * u 1 * u 2) (by simp [hu 0, hu 1, hu 2])
    have hp : pw (TripleMultiset u) 2 = pw (TripleMultiset u) 1 ^ 2 - 2 * (u 0 * u 1 * u 2) * conj (pw (TripleMultiset u) 1) := by
      simp only [pw_Um_eq_add_pow, pow_one]; exact e2_id (hu 0) (hu 1) (hu 2)
    rw [← hp] at hb
    set x := ‖pw (TripleMultiset u) 1‖
    have x0 : 0 ≤ x := norm_nonneg _
    have h4 : 2 * x ^ 2 + 4 * x ≤ ε := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
    nlinarith

end PointwisePositivity
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PointwisePositivity

theorem ru {r : ℂ} (h : ‖r‖ = 1) (hc : conj r = r) : r = 1 ∨ r = -1 := by
  have h1 := mul_conj_eq_one_of_norm_eq_one h
  rw [hc] at h1
  have : (r - 1) * (r + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem sw (a b c : ℂ) : ({a, b, c} : Multiset ℂ) = {b, a, c} := by
  simp only [Multiset.insert_eq_cons]
  exact Multiset.cons_swap a b _

theorem sw2 (a b c : ℂ) : ({a, b, c} : Multiset ℂ) = {a, c, b} := by
  simp only [Multiset.insert_eq_cons]
  rw [show ({c} : Multiset ℂ) = c ::ₘ 0 from rfl, show ({b} : Multiset ℂ) = b ::ₘ 0 from rfl,
    Multiset.cons_swap b c]

theorem rot (a b c : ℂ) : ({a, b, c} : Multiset ℂ) = {c, a, b} := (sw2 a b c).trans (sw a c b)

theorem exists_real_conj_pair_of_all_real {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ra : conj a = a)
    (rb : conj b = b) (rc : conj c = c) :
    ∃ s β, conj s = s ∧ ({a, b, c} : Multiset ℂ) = {s, β, conj β} := by
  have key : a = b ∨ a = c ∨ b = c := by
    rcases ru ha ra with h | h <;> rcases ru hb rb with h' | h' <;> rcases ru hc rc with h'' | h'' <;>
      simp [h, h', h'']
  rcases key with h | h | h
  · exact ⟨c, a, rc, by rw [ra, ← h]; exact rot a a c⟩
  · exact ⟨b, a, rb, by rw [ra, ← h]; exact sw a b a⟩
  · exact ⟨a, b, ra, by rw [rb, ← h]⟩

theorem cst {U : Multiset ℂ} (hc : U.card = 3) (hU : IsUnitaryMultiset U) (hs : cj U = U) :
    ∃ s β, conj s = s ∧ U = {s, β, conj β} := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hc
  have ha : ‖a‖ = 1 := hU a (by simp)
  have hb : ‖b‖ = 1 := hU b (by simp)
  have hcn : ‖c‖ = 1 := hU c (by simp)
  have hsum : conj a + conj b + conj c = a + b + c := by
    have := congrArg Multiset.sum hs
    simp [cj] at this
    linear_combination this
  have ma : conj a ∈ ({a, b, c} : Multiset ℂ) := by
    rw [← hs]; exact Multiset.mem_map_of_mem _ (by simp)
  have mb : conj b ∈ ({a, b, c} : Multiset ℂ) := by
    rw [← hs]; exact Multiset.mem_map_of_mem _ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ma mb
  rcases ma with h | h | h
  · rcases mb with h' | h' | h'
    · have e : b = a := by
        have := congrArg conj h'
        rw [Complex.conj_conj, h] at this
        exact this
      have : conj c = c := by rw [h, h'] at hsum; linear_combination hsum + e
      exact exists_real_conj_pair_of_all_real ha hb hcn h (by rw [h', e]) this
    · have : conj c = c := by rw [h, h'] at hsum; linear_combination hsum
      exact exists_real_conj_pair_of_all_real ha hb hcn h h' this
    · exact ⟨a, b, h, by rw [h']⟩
  · have h' : conj b = a := by rw [← h, Complex.conj_conj]
    have : conj c = c := by rw [h, h'] at hsum; linear_combination hsum
    exact ⟨c, a, this, by rw [h]; exact rot a b c⟩
  · have h' : conj c = a := by rw [← h, Complex.conj_conj]
    have : conj b = b := by rw [h, h'] at hsum; linear_combination hsum
    exact ⟨b, a, this, by rw [h]; exact sw a b c⟩

theorem memW {s b x : ℂ} (hs : s * s = 1) (hcs : conj s = s) (hb : ‖b‖ = 1)
    (hx : x ∈ tens {s, b, conj b} (cj {s, b, conj b})) :
    x = 1 ∨ x = s * b ∨ x = conj (s * b) ∨ x = (s * b) ^ 2 ∨ x = conj (s * b) ^ 2 := by
  have h1 := mul_conj_eq_one_of_norm_eq_one hb
  have e : conj (s * b) = s * conj b := by simp [hcs]
  rw [e]
  simp only [tens, cj, Multiset.mem_bind, Multiset.mem_map] at hx
  obtain ⟨p, hp, q, ⟨q', hq', rfl⟩, rfl⟩ := hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp hq'
  rcases hp with h | h | h <;> rcases hq' with h' | h' | h' <;> rw [h, h'] <;>
    (try rw [hcs]) <;> (try rw [Complex.conj_conj])
  · exact Or.inl hs
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination (-b ^ 2) * hs))))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination (-(conj b) ^ 2) * hs))))
  · exact Or.inl (by linear_combination h1)

theorem tr_re (β : ℂ) : (1 : ℂ) + β + conj β = ((1 + 2 * β.re : ℝ) : ℂ) := by
  have := Complex.add_conj β
  push_cast at this ⊢
  linear_combination this

theorem small {U V : Multiset ℂ} (hc : U.card = 3) (hU : IsUnitaryMultiset U) (hV : V ≤ tens U (cj U)) (hVc : V.card = 3)
    (hcU : cj U = U) (hcV : cj V = V) (h0 : 0 < ‖pw U 1‖) (h1 : ‖pw U 1‖ < 1) : ‖pw U 1‖ ≤ ‖pw V 1‖ := by
  obtain ⟨s, b, hsr, rfl⟩ := cst hc hU hcU
  have hsn : ‖s‖ = 1 := hU s (by simp)
  have hbn : ‖b‖ = 1 := hU b (by simp)
  have hss : s * s = 1 := by have := mul_conj_eq_one_of_norm_eq_one hsn; rwa [hsr] at this
  have hvn : ‖s * b‖ = 1 := by simp [hsn, hbn]
  have hW : ∀ x ∈ V, x = 1 ∨ x = s * b ∨ x = conj (s * b) ∨ x = (s * b) ^ 2 ∨ x = conj (s * b) ^ 2 :=
    fun x hx => memW hss hsr hbn (Multiset.mem_of_le hV hx)
  have hVn : IsUnitaryMultiset V := by
    intro x hx
    rcases hW x hx with h | h | h | h | h
    · simp [h]
    · rw [h]; exact hvn
    · rw [h, Complex.norm_conj]; exact hvn
    · rw [h, norm_pow, hvn]; norm_num
    · rw [h, norm_pow, Complex.norm_conj, hvn]; norm_num
  obtain ⟨ρ, β, hρ, rfl⟩ := cst hVc hVn hcV
  have hρ1 : ρ ∈ ({ρ, β, conj β} : Multiset ℂ) := by simp
  have hβ1 : β ∈ ({ρ, β, conj β} : Multiset ℂ) := by simp
  have hWρ := hW ρ hρ1
  have hWβ := hW β hβ1
  obtain ⟨v, hv⟩ : ∃ v, v = s * b := ⟨_, rfl⟩
  rw [← hv] at hWρ hWβ hvn
  have hcv : conj v = s * conj b := by rw [hv]; simp [hsr]
  have hg : pw {s, b, conj b} 1 = s * ((1 + 2 * v.re : ℝ) : ℂ) := by
    rw [pw3, ← tr_re, hcv, hv]
    simp only [pow_one]
    linear_combination (-(b + conj b)) * hss
  have gn : ‖pw {s, b, conj b} 1‖ = |1 + 2 * v.re| := by
    rw [hg, norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [gn] at h0 h1 ⊢
  obtain ⟨c, hc'⟩ : ∃ c, c = v.re := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = v.im := ⟨_, rfl⟩
  have hcy : c * c + y * y = 1 := by
    have := Complex.normSq_eq_norm_sq v
    rw [hvn, Complex.normSq_apply] at this
    rw [hc', hy']; simpa using this
  have i2 : (v ^ 2).im = 2 * (c * y) := by rw [hc', hy']; simp [pow_two, Complex.mul_im]; ring
  have i3 : (conj v ^ 2).im = -(2 * (c * y)) := by rw [hc', hy']; simp [pow_two, Complex.mul_im]; ring
  have r2 : (v ^ 2).re = c * c - y * y := by rw [hc', hy']; simp [pow_two, Complex.mul_re]
  have r3 : (conj v ^ 2).re = c * c - y * y := by rw [hc', hy']; simp [pow_two, Complex.mul_re]
  rw [← hc'] at h0 h1 ⊢
  obtain ⟨l1, l2⟩ := abs_lt.mp h1
  have c1 : -1 < c := by linarith
  have c2 : c < 0 := by linarith
  have hy : y ≠ 0 := by
    intro h
    rw [h] at hcy
    nlinarith
  have hcy0 : c * y ≠ 0 := mul_ne_zero c2.ne hy
  have hρim : ρ.im = 0 := Complex.conj_eq_iff_im.mp hρ
  have hρe : ρ = 1 := by
    rcases hWρ with h | h | h | h | h
    · exact h
    · exfalso; rw [h, ← hy'] at hρim; exact hy hρim
    · exfalso; rw [h, Complex.conj_im, ← hy'] at hρim; exact hy (by linarith)
    · exfalso; rw [h, i2] at hρim; exact hcy0 (by linarith)
    · exfalso; rw [h, i3] at hρim; exact hcy0 (by linarith)
  subst hρe
  rw [pw3]
  simp only [pow_one]
  rw [tr_re, Complex.norm_real, Real.norm_eq_abs]
  have b4 : |1 + 2 * c| ≤ |1 + 2 * (c * c - y * y)| := by
    have e : 1 + 2 * (c * c - y * y) = (2 * c - 1) * (1 + 2 * c) := by linear_combination (-2) * hcy
    rw [e, abs_mul]
    have : 1 ≤ |2 * c - 1| := le_trans (by linarith) (neg_le_abs _)
    exact le_mul_of_one_le_left (abs_nonneg _) this
  rcases hWβ with h | h | h | h | h
  · rw [h]; simp only [Complex.one_re]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 + 2 * 1)]
    linarith
  · rw [h, ← hc']
  · rw [h, Complex.conj_re, ← hc']
  · rw [h, r2]; exact b4
  · rw [h, r3]; exact b4

theorem five {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a ^ 2 + a * b + b ^ 2 = 0)
    (rg : conj (a + b + c) = a + b + c) (re : conj (a * b * c) = a * b * c) (hg : 1 ≤ ‖a + b + c‖) :
    ‖a + b + c‖ = 2 := by
  have h1 : (a + b) ^ 2 = a * b := by linear_combination h
  have ht : ‖a + b‖ = 1 := by
    have h2 : ‖a + b‖ ^ 2 = 1 := by
      rw [← norm_pow, h1, norm_mul, ha, hb]; norm_num
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a + b‖ - 1)]
  obtain ⟨t, htd⟩ : ∃ t, t = a + b := ⟨_, rfl⟩
  rw [← htd] at h1 ht
  have ecg : a + b + c = t + c := by rw [htd]
  rw [ecg] at rg hg ⊢
  have ee : a * b * c = t ^ 2 * c := by rw [h1]
  rw [ee] at re
  have tt := mul_conj_eq_one_of_norm_eq_one ht
  have cc := mul_conj_eq_one_of_norm_eq_one hc
  simp only [map_add] at rg
  have hz : (t + c) * (1 - c * t) = 0 := by
    linear_combination (c * t) * rg - t * cc - c * tt
  have gne : t + c ≠ 0 := by
    intro h0
    rw [h0] at hg
    simp at hg
    linarith
  have hct : c * t = 1 := by
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 gne
    · linear_combination -h0
  have et : t ^ 2 * c = t := by linear_combination t * hct
  rw [et] at re
  have t2 : t * t = 1 := by rw [re] at tt; exact tt
  have ect : c = t := by linear_combination (-c) * t2 + t * hct
  rw [ect, ← two_mul, norm_mul, ht]
  norm_num

theorem p5' : P5 := by
  intro ε hε
  let T : Set (Fin 3 → ℂ) := Tor ∩ {u | conj (pw (TripleMultiset u) 1) = pw (TripleMultiset u) 1 ∧
    conj (u 0 * u 1 * u 2) = u 0 * u 1 * u 2 ∧ 1 ≤ ‖pw (TripleMultiset u) 1‖}
  have hcl : IsClosed {u : Fin 3 → ℂ | conj (pw (TripleMultiset u) 1) = pw (TripleMultiset u) 1 ∧
      conj (u 0 * u 1 * u 2) = u 0 * u 1 * u 2 ∧ 1 ≤ ‖pw (TripleMultiset u) 1‖} := by
    have c1 := cont_g 1
    have c2 : Continuous fun u : Fin 3 → ℂ => u 0 * u 1 * u 2 := by fun_prop
    simp only [Set.ofPred_and]
    exact (isClosed_eq (Complex.continuous_conj.comp c1) c1).inter
      ((isClosed_eq (Complex.continuous_conj.comp c2) c2).inter (isClosed_le continuous_const c1.norm))
  have hT : IsCompact T := isCompact_Tor.inter_right hcl
  let L : (Fin 3 → ℂ) → ℝ := fun u => ‖pw (TripleMultiset u) 1‖ ^ 4 - 4 * ‖pw (TripleMultiset u) 1‖ ^ 2
  have hL : Continuous L := by
    have h1 := cont_g 1
    simp only [L]; fun_prop
  have hp1 : ∀ u : Fin 3 → ℂ, pw (TripleMultiset u) 1 = u 0 + u 1 + u 2 := fun u => by simp [pw_Um_eq_add_pow]
  have step : ∀ I : Finset Pos, ∃ K : ℝ, 0 ≤ K ∧ (I.card = 3 → ∀ u ∈ T, |L u| ≤ ε + K * dd (TriplePositionMultiset u I)) := by
    intro I
    by_cases hok : I.card = 3
    · obtain ⟨K, hK, hb⟩ := gc (L := L) hT hL (continuous_defect_triplePosition I) (fun u _ => powerSumDefect_nonneg _) hε.le (by
          intro u hu h0
          obtain ⟨e1, e2⟩ := powerSum_eq_zero_of_defect_eq_zero h0
          obtain ⟨i, j, hgood⟩ := z4core hu.1 I (Or.inl hok) e1 e2
          obtain ⟨k, a, b, c⟩ := third hu.1 hgood
          obtain ⟨t1, t2, t3⟩ := hu.2
          rw [hp1] at t1 t3
          have hf := five (hu.1 i) (hu.1 j) (hu.1 k) hgood (by rw [sum_fin_three_of_distinct u i j k a b c]; exact t1)
            (by rw [prod_fin_three_of_distinct u i j k a b c]; exact t2) (by rw [sum_fin_three_of_distinct u i j k a b c]; exact t3)
          rw [sum_fin_three_of_distinct u i j k a b c] at hf
          simp only [L]
          rw [hp1, hf]
          norm_num
          exact hε)
      exact ⟨K, hK, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => absurd h hok⟩
  obtain ⟨K, hK, hall⟩ := exists_uniform_const_of_fintype (fun I K => I.card = 3 → ∀ u ∈ T, |L u| ≤ ε + K * dd (TriplePositionMultiset u I))
    (fun I K K' hKK h hn u hu => by
      have := h hn u hu
      have := mul_le_mul_of_nonneg_right hKK (powerSumDefect_nonneg (TriplePositionMultiset u I))
      linarith) step
  refine ⟨K + 4, fun U V hc hU hV hVc hcU hcV => ?_⟩
  have sm := small hc hU hV hVc hcU hcV
  obtain ⟨u, hu, I, rfl, rfl⟩ := rep hc hU hV
  rw [card_triplePositionMultiset] at hVc
  have hdd := powerSumDefect_nonneg (TriplePositionMultiset u I)
  have hKd := mul_nonneg hK hdd
  obtain ⟨x, hx⟩ : ∃ x, x = ‖pw (TripleMultiset u) 1‖ := ⟨_, rfl⟩
  rw [← hx] at sm ⊢
  have x0 : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  by_cases h1 : 1 ≤ x
  · have hs := congrArg Multiset.sum hcU
    have hq := congrArg Multiset.prod hcU
    simp only [cj, TripleMultiset, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_singleton] at hs hq
    have hb := hall I hVc u ⟨hu, by
      refine ⟨?_, ?_, ?_⟩
      · rw [hp1]; simp only [map_add]; linear_combination hs
      · simp only [map_mul]; linear_combination hq
      · rw [← hx]; exact h1⟩
    simp only [L] at hb
    rw [← hx] at hb
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have : ε ≤ ε * x ^ 2 := le_mul_of_one_le_right hε.le hx2
    nlinarith
  · have h1' := not_le.mp h1
    rcases x0.lt_or_eq with hp | hz
    · have hle := sm hp h1'
      have h2 : x ^ 2 ≤ dd (TriplePositionMultiset u I) := by
        unfold dd
        have : x ^ 2 ≤ ‖pw (TriplePositionMultiset u I) 1‖ ^ 2 := by gcongr
        have := sq_nonneg ‖pw (TriplePositionMultiset u I) 2‖
        linarith
      have h3 : |x ^ 4 - 4 * x ^ 2| ≤ 4 * x ^ 2 := by
        rw [abs_le]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        constructor <;> nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sq_nonneg x),
          mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
      nlinarith [sq_nonneg x]
    · rw [← hz]
      norm_num
      nlinarith

end PointwisePositivity
end CyclicBaseChange.RamanujanGL6
end
end
