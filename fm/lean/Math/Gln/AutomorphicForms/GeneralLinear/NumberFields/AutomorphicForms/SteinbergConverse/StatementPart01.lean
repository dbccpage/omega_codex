import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

def layers {V : Type} [AddCommGroup V] (e : Fin m → V → V) : ℕ → V → V
  | 0, x => x
  | t + 1, x => (Finset.univ.filter fun i : Fin m => i.val % 2 = t % 2).toList.foldr (fun i y => y - e i y) (layers e t x)
def Next (i j : Fin m) : Prop := (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val
def St_layer : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m : ℕ) (e : Fin m → Module.End ℂ V) (ε : ℝ),
  Even m → 4 ≤ m → 0 ≤ ε → ε ≤ 1 / 8 → (∀ i, (e i).IsSymmetric ∧ e i * e i = e i) →
  (∀ i j, if Next i j then ∀ x, e i x = 0 → e j (e i (e j x)) = (ε ^ 2 : ℂ) • e j x else Commute (e i) (e j)) →
  ∀ x, (∀ i, Odd i.val → e i x = 0) → ∀ t, ∑ i, ‖e i (layers (e · ·) t x)‖ ≤ (4 * ε) ^ t * ∑ i, ‖e i x‖ ∧
    ∀ t' ≥ t, ‖layers (e · ·) t' x - layers (e · ·) t x‖ ≤ 2 * (4 * ε) ^ t * ∑ i, ‖e i x‖
section
variable (v : Pl k) {H : Type} [Group H]
def lay (j : AdicGeneralLinear v m →* H) : ℕ → (H → ℂ) → H → ℂ := layers (eP v j)
def IsLocalWhittakerFunction (W : AdicGeneralLinear v m → ℂ) : Prop := ∀ y g, Uni y → W (y * g) = psi (ev v (sup 0 y)) * W g
def unit (U : Set (AdicGeneralLinear v m)) (g : AdicGeneralLinear v m) : ℂ := if h : ∃ y, Uni y ∧ y⁻¹ * g ∈ U then psi (ev v (sup 0 h.choose)) else 0
def K0 (m : ℕ) (τ : v.adicCompletion k) : Set (AdicGeneralLinear v m) := {x | x ∈ KO v m ∧ ∀ b : Fin m, b.val + 1 < m → ‖lastRow₄ x b‖ ≤ ‖τ‖}
def low : AdicGeneralLinear v n →* AdicGeneralLinear v (n + 1) := (MulAut.conj (ConverseTheoremPreliminaries.wl (n + 1))).toMonoidHom.comp
  ((up n.le_succ).comp (MulAut.conj (ConverseTheoremPreliminaries.wl n)).toMonoidHom)
def hk (j : AdicGeneralLinear v m →* H) (t : AdicGeneralLinear v m) (φ : H → ℂ) (g : H) : ℂ := ∑ᶠ x ∈ MulAction.orbit (KO v m) (t : _ ⧸ KO v m), φ (g * j x.out)
def Eq1At (j : AdicGeneralLinear v (n + 1) →* H) (a : Multiset ℂ) (φ : H → ℂ) (g : H) : Prop :=
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n + 1, hk v j (blockScalarDiagonal i ϖ) φ g = √(q v) ^ (i * (n + 1 - i)) * a.esymm i * φ g
def KirillovCondition (U : Set (AdicGeneralLinear v m)) (μ : AdicGeneralLinear v m →₀ ℂ) : Prop := (∀ y ∈ μ.support, Uni y) ∧
  ∃ ξ : AdicGeneralLinear v m → ℂ, ξ 1 = 1 ∧ ∀ W, IsLocalWhittakerFunction v W → Fix v (.id _) U W → ∀ p, IsUnipotentFromRow (m - 1) p → act μ W p = W 1 * ξ p
def wv (h : n + 1 < m) (p : AdicGeneralLinear v m → ℂ) (g : AdicGeneralLinear v (n + 1)) : ℂ := (‖g.val.det‖ ^ (n / 2 - (m + 1) : ℝ) : ℝ) * p (up h.le g)
def Sph (h : n + 1 < m) (a : Multiset ℂ) (p : AdicGeneralLinear v m → ℂ) : Prop := Fix v (.id _) (KO v m) p ∧ p 1 = 1 ∧ (∀ g, p g ≠ 0 → ‖lastRow₄ g‖ = 1) ∧
  (∀ ϖ, Unif v ϖ → ∀ r : ℕ, wv v h p (blockScalarDiagonal n (ϖ ^ r)) = (a.prod / √(q v) ^ n) ^ r) ∧ ∀ g, ‖lastRow₄ g‖ ≤ 1 → Eq1At v (.id _) a (wv v h p) g
structure IwahoriBraidRelations (m : ℕ) : Prop where
  grp : (∃ I : OpenSubgroup (AdicGeneralLinear v m), ↑I = iwahoriSet₅ v m) ∧ IsCompact (iwahoriSet₅ v m) ∧ ∀ i, iwahoriSet₅ v m ⊆ para v i ∧ ∃ J : Subgroup (AdicGeneralLinear v m), ↑J = para v i
  fin : ∀ i, ∃ e : AdicGeneralLinear v m →₀ ℂ, ↑e.support ⊆ para v i ∧ ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ, eP v j i φ = act (e.mapDomain j) φ
  lay : ∃ C : ℝ, ∀ t : ℕ, ∃ μ : AdicGeneralLinear v m →₀ ℂ, (∀ x ∈ μ.support, ‖x.val.det‖ = 1 ∧ ∀ a b, ‖x.inv a b‖ ≤ C * q v ^ (t / m : ℝ)) ∧
    ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ, Fix v j (iwahoriSet₅ v m) φ → lay v j t φ = act (μ.mapDomain j) φ ∧ Fix v j (iwahoriSet₅ v m) (lay v j t φ)
  rel : ∀ φ : AdicGeneralLinear v m → ℂ, Fix v (.id _) (iwahoriSet₅ v m) φ → ∀ i, letI e := eP (m := m) v (.id _)
    Fix v (.id _) (para v i) (e i φ) ∧ (Fix v (.id _) (para v i) φ → e i φ = φ) ∧
    ∀ j, if Next i j then e i φ = 0 → e j (e i (e j φ)) = (q v / (q v + 1) ^ 2 : ℝ) • e j φ else e i (e j φ) = e j (e i φ)
end
variable (k)
def St_braid : Prop := ∀ (v : Pl k) m, Even m → 4 ≤ m → IwahoriBraidRelations v m
def SteinbergTwistSinglePlace : Prop := ∀ (v : Pl k) m, Even m → 4 ≤ m → IsUnramifiedCharacterOff 1 {v}ᶜ → 256 ≤ q v → letI f := unit v (iwahoriSet₅ v m)
  IsLocalWhittakerFunction v f ∧ Fix v (.id _) (iwahoriSet₅ v m) f ∧ f 1 = 1 ∧ (∀ i : Fin m, i.val ≠ 0 → eP v (.id _) i f = 0) ∧ ∀ t, ‖lay v (.id _) t f 1 - 1‖ ≤ 1 / 2
def SteinbergKirillov : Prop := ∀ (v : Pl k) m, ∀ U ∈ 𝓝 (1 : AdicGeneralLinear v m), ∃ μ, KirillovCondition v U μ
def SteinbergHeckeEigenfunction : Prop := ∀ (v : Pl k) n m (h : n + 1 < m) (a : ℕ → ℂ) (p : ℕ → AdicGeneralLinear v m → ℂ), IsUnramifiedCharacterOff 1 {v}ᶜ → p 0 = unit v (KO v m) →
  (∀ i g, p (i + 1) g = Arcs.intAt fun x => if ∀ j l, ‖x.val j l‖ ≤ 1 then (a i / q v ^ (m + 1)) ^ (Arcs.ordAt x.val.det).toNat * p i (g * x⁻¹) else 0) →
  Sph v h ((Multiset.range n).map a) (p n)
def St_fac : Prop := ∀ (v : Pl k) n ϖ, Unif v ϖ → ∃ B : Finset (AdicGeneralLinear v (n + 1)), (B.card : ℝ) = q v ^ n ∧
  (∀ x ∈ B, x.val 0 0 = ϖ ∧ ‖x.val 0‖ ≤ 1 ∧ ∀ i ≠ 0, x.val i = Pi.single i 1) ∧ ∀ (a : Multiset ℂ) φ, Fix v (.id _) (KO v (n + 1)) φ →
  (∀ g : AdicGeneralLinear v (n + 1), ‖lastRow₄ g‖ ≤ 1 → Eq1At v (.id _) a φ g) → ∀ g, ‖lastRow₄ g‖ ≤ 1 → ∀ i, ∀ j ≤ n + 1,
    letI A (F : AdicGeneralLinear v (n + 1) → ℂ) (y) := ∑ x ∈ B, F (y * x)
    (if j ≤ n then q v ^ j.choose 2 * A^[i] (hk v (low v) (blockScalarDiagonal j ϖ) φ) g else 0) =
      ∑ l ∈ Finset.range (j + 1), (-1) ^ l * √(q v) ^ ((j - l) * n) * a.esymm (j - l) * A^[i + l] φ g
variable {k}

def ht (x : Fin n → Ad k) : ℝ := (∏ w : InfinitePlace k, ‖fun i => (x i).1 w‖ ^ w.mult) * ∏ᶠ v : Pl k, ‖fun i => pv v (x i)‖
def Thick (g : G k n) (r : ℝ) : Prop := ∀ ξ : NonzeroVector k n, r ≤ ht (ra ξ.1 ᵥ* g.val)
def lastColumn (g : G k (n + 1)) : Fin (n + 1) → Ad k := fun i => g.inv i (Fin.last n)
def Prim (x : Fin n → Ad k) : Prop := ∀ᶠ v in cofinite, ‖fun i => pv v (x i)‖ = 1
def Depth (p : ℕ) (Ω : Set (G k m)) (A : G k m → ℂ) : Prop := Continuous A ∧ IsInvariantRationalUnipotentFromRow p A ∧ IsCompact Ω ∧
  (∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → A (y * g) = psi (sup p y) * A g) ∧ ∀ g, A g ≠ 0 → ∃ γ, IsUnipotentFromRow p γ ∧ rat γ * g ∈ Ω
def MemScalarMulPartialMirabolic (l : ℕ) (γ : GL (Fin m) k) : Prop := ∃ c : kˣ, IsUnipotentFromRow l (blockScalarDiagonal m c * γ)
variable (k m) in
abbrev RationalCosetSpace (p : ℕ) : Type := Quotient (QuotientGroup.rightRel (Subgroup.closure {γ : GL (Fin m) k | IsUnipotentFromRow p γ}))
def ser (p l : ℕ) (A : G k m → ℂ) (g : G k m) : ℂ := ∑ᶠ γ : RationalCosetSpace k m p, if MemScalarMulPartialMirabolic l γ.out then A (rat γ.out * g) else 0
def ModulusSumsBounded (p : ℕ) (A : G k m → ℂ) (B : ℝ≥0∞) : Prop := ∀ g, ∑' γ : RationalCosetSpace k m p, ‖A (rat γ.out * g)‖ₑ ≤ B
def cv {X : Type} [MeasurableSpace X] (ν : Measure X) (κ : X → ℂ) (j : X → G k m) (f : G k m → ℂ) (g : G k m) : ℂ := ∫ x, κ x * f (g * j x) ∂ν
variable (k)
structure St_ht : Prop where
  prim : ∀ n (g : G k n), (∀ ξ : Fin n → k, ξ ≠ 0 → Prim (ra ξ ᵥ* g.val) ∧ 0 < ht (ra ξ ᵥ* g.val) ∧ Prim (g.val *ᵥ ra ξ) ∧ 0 < ht (g.val *ᵥ ra ξ)) ∧
    (0 < n → Prim (lastRow₄ g))
  mono : ∀ a b (x : Fin a → Ad k) (z : Fin b → Ad k) (C : ℝ) (T : Finset (Pl k)) (c : Pl k → ℝ), Prim x → Prim z → 0 ≤ C → (∀ v, 0 ≤ c v) →
    (∀ w : InfinitePlace k, ‖fun i => (x i).1 w‖ ≤ C * ‖fun i => (z i).1 w‖) → (∀ v, ‖fun i => pv v (x i)‖ ≤ (if v ∈ T then c v else 1) * ‖fun i => pv v (z i)‖) →
    ht x ≤ C ^ Module.finrank ℚ k * (∏ v ∈ T, c v) * ht z
  le : ∀ a (x : Fin a → Ad k) (C : ℝ) (T : Finset (Pl k)) (c : Pl k → ℝ), Prim x → 0 ≤ C → (∀ i, ‖pinf (x i)‖ ≤ C) →
    (∀ v, ‖fun i => pv v (x i)‖ ≤ if v ∈ T then c v else 1) → ht x ≤ C ^ Module.finrank ℚ k * ∏ v ∈ T, c v
  smul : ∀ (z : (Ad k)ˣ), (Prim (fun _ : Fin 1 => z.val) ∧ ht (fun _ : Fin 1 => z.val) = Real.exp (ln z)) ∧
    ∀ a (x : Fin a → Ad k), Prim x → Prim (z.val • x) ∧ ht (z.val • x) = Real.exp (ln z) * ht x
  main : ∀ n ≥ 1, ∃ C > (0 : ℝ), ∀ (g : G k (n + 1)) (ξ : Fin (n + 1) → k), ξ ≠ 0 →
    (∀ y t j, Uni y → g = y * dg t → ξ j ≠ 0 → ((∀ i < j, ξ i = 0) → Real.exp (ln (t j)) ≤ ht (ra ξ ᵥ* g.val)) ∧
      ((∀ i > j, ξ i = 0) → Real.exp (-ln (t j)) ≤ ht (g.inv *ᵥ ra ξ))) ∧
    (∀ c : k, c ≠ 0 → ht (g.inv *ᵥ ra (c • ξ)) = ht (g.inv *ᵥ ra ξ)) ∧ 1 ≤ C * hh g ^ Module.finrank ℚ k * ht (ra ξ ᵥ* g.val) ∧
    (∀ v (x : AdicGeneralLinear v (n + 1)) c, (∀ a b, ‖x.val a b‖ ≤ c) → ht (ra ξ ᵥ* (g * finitePlaceEmbedding v x).val) ≤ c * ht (ra ξ ᵥ* g.val) ∧
      ht ((finitePlaceEmbedding v x * g).val *ᵥ ra ξ) ≤ c * ht (g.val *ᵥ ra ξ)) ∧
    (ξ (Fin.last n) ≠ 0 → 1 ≤ C * ht (ra ξ ᵥ* g.val) * ht (lastColumn g)) ∧ ht (lastColumn g) ≤ C * Real.exp (-lnd g) * ∏ i : Fin n, ht (g.val i.castSucc) ∧
    (lnd g ≤ 0 → Thick g (Real.exp (lnd g / n)) → Grand.Cusp.height g ≤ Real.exp (-lnd g))
structure ConvolutionProperties : Prop where
  one : ∀ m (X : Type) [MeasurableSpace X] (ν : Measure X) [SFinite ν] (κ : X → ℂ) (j : X → G k m) f, Integrable κ ν → Measurable j → Arcs.Bc f →
    Arcs.Bc (cv ν κ j f) ∧ (∀ p B, ModulusSumsBounded p f B → ModulusSumsBounded p (cv ν κ j f) ((∫⁻ x, ‖κ x‖ₑ ∂ν) * B)) ∧
    (Arcs.Aut f → Arcs.Aut (cv ν κ j f) ∧ Arcs.n2 (cv ν κ j f) ≤ (∫⁻ x, ‖κ x‖ₑ ∂ν) * Arcs.n2 f) ∧
    (∀ μ : G k m →₀ ℂ, (∀ x, ∀ y ∈ μ.support, Commute (j x) y) → cv ν κ j (act μ f) = act μ (cv ν κ j f)) ∧
    ∀ (Y : Type) [MeasurableSpace Y] (ν' : Measure Y) [SFinite ν'] (κ' : Y → ℂ) (j' : Y → G k m), Integrable κ' ν' → Measurable j' →
      (∀ x y, Commute (j x) (j' y)) → cv ν κ j (cv ν' κ' j' f) = cv ν' κ' j' (cv ν κ j f)
  act : ∀ m (μ : G k m →₀ ℂ), ∃ C : ℝ≥0, ∀ f, Arcs.Bc f → Arcs.Bc (act μ f) ∧ (∀ p B, ModulusSumsBounded p f B → ModulusSumsBounded p (act μ f) (C * B)) ∧
    (Arcs.Aut f → Arcs.Aut (act μ f) ∧ Arcs.n2 (act μ f) ≤ C * Arcs.n2 f)
structure St_ser : Prop where
  fin : ∀ m p (Ω C : Set (G k m)) A, Depth p Ω A → IsCompact C → {γ : RationalCosetSpace k m p | ∃ g ∈ C, A (rat γ.out * g) ≠ 0}.Finite
  bound : ∀ m (Ω : Set (G k m)), ∃ C : ℝ, ∀ p A (B : ℝ), Depth p Ω A → (∀ g, ‖A g‖ ≤ B) →
    ModulusSumsBounded p A (.ofReal (C * B)) ∧ Arcs.n2 (ser p m A) ^ 2 ≤ .ofReal (C * B ^ 2) * Measure.haar (Ω ∩ Function.support A)
  inv : ∀ m p (Ω : Set (G k m)) A, Depth p Ω A → Arcs.Bc A ∧ Arcs.Aut (ser p m A) ∧ ∀ l ≥ p, Arcs.Bc (ser p l A) ∧ (∀ γ g, MemScalarMulPartialMirabolic l γ → ser p l A (rat γ * g) = ser p l A g) ∧
    (l + 1 < m → step 1 (l + 1) (ser p (l + 1) A) = ser p l A) ∧ (l < m → co 1 l (ser p (m - 1) A) = ser p l A)
  cv : ∀ m p (Ω C : Set (G k m)) A (X : Type) [MeasurableSpace X] (ν : Measure X) (κ : X → ℂ) (j : X → G k m), Depth p Ω A → Integrable κ ν → Measurable j →
    IsCompact C → (∀ x, κ x ≠ 0 → j x ∈ C) → Depth p (Ω * C⁻¹) (cv ν κ j A) ∧ ∀ l, ser p l (cv ν κ j A) = cv ν κ j (ser p l A)
  act : ∀ m p (Ω : Set (G k m)) A (μ : G k m →₀ ℂ), Depth p Ω A → Depth p (Ω * (μ.support : Set _)⁻¹) (act μ A) ∧ ∀ l, ser p l (act μ A) = act μ (ser p l A)
def St_line : Prop := ∀ n m (h : n + 1 < m) (u : Pl k) (τ : u.adicCompletion k) (Δ r : ℝ) Ω A, ∀ p ≤ n, Depth p Ω A →
  (∀ g : G k m, A g ≠ 0 → ht (lastRow₄ g) ≤ Δ ∧ ∀ b : Fin m, b.val + 1 < m → ‖lastRow₄ (gv u g) b‖ ≤ ‖τ‖ * ‖lastRow₄ (gv u g)‖) → r ≤ 1 → Δ * ‖τ‖ < r →
  ∀ g : G k (n + 1), Thick g r → co 1 n (ser p m A) (up h.le g) = ser p n A (up h.le g)
def St_point : Prop := ∀ n ≥ 1, ∃ s : ℕ, ∀ m (h : n + 1 < m), ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (u : Pl k) τ (b F : G k m → ℂ) (B r : ℝ) (g : G k (n + 1)),
  Continuous b → (∀ x, ‖b x‖ ≤ B) → ∫ x, ‖b x‖ ∂Measure.haar ≤ 1 → (∀ x, b x ≠ 0 → Near Set.univ ε 1 x ∧ gv u x ∈ K0 u m τ) →
  Arcs.Aut F → r ≤ 1 → C * ‖τ‖ < r → Thick g r →
  ‖co 1 n (Arcs.act b F) (up h.le g)‖ₑ ^ 2 ≤ .ofReal (C * B * Grand.Cusp.height g ^ s * Real.exp ((m - n - 1 : ℝ) * lnd g)) * Arcs.n2 F ^ 2

variable {k}
def dl (n : ℕ) : ℝ := 1 / (8 * n ^ 2)
structure Series (S : Finset (Pl k)) (a : Sys k) (V : G k (n + 1) → ℂ) : Prop where
  unit : 1 ≤ n ∧ ∀ v ∉ S, (a v).card = n ∧ ∀ z ∈ a v, ‖z‖ = 1
  v1 : Continuous V ∧ IsInvariantRationalUnipotentFromRow n V ∧ (∀ v ∉ S, Fix v (finitePlaceEmbedding v) (KO v (n + 1)) V) ∧ ∃ C B : ℝ, ∀ g, ‖V g‖ ≤ C * Real.exp (-B * lnd g)
  v2 : ∀ v ∉ S, ∀ g, ‖lastRow₄ (gv v g)‖ ≤ 1 → Eq1At v (finitePlaceEmbedding v) (a v) V g
  v3 : ∃ c > (0 : ℝ), ∀ v ∉ S, ∀ ϖ, Unif v ϖ → ∀ r : ℕ, ∃ y, Uni y ∧ c ≤ √(q v) ^ (n * r) * ‖V (y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r)))‖
  v4 : ∃ C : ℝ, ∀ g, lnd g ≤ 0 → Thick g (Real.exp ((1 - dl n / 4) * lnd g / n)) → ‖V g‖ ≤ C * Real.exp (2 * lnd g)
def Ready (v : Pl k) (g : G k (n + 1)) : Prop := ‖lastRow₄ (gv v g)‖ ≤ 1 ∧ Thick g (Real.exp ((1 + dl n / 4) * lnd g / n)) ∧
  ∀ ξ : NonzeroVector k (n + 1), ht (ra ξ.1 ᵥ* g.val) ≤ Real.exp ((1 / n - dl n) * lnd g) → pv v ((ra ξ.1 ᵥ* g.val) 0) = 0
variable (k)
def St_ready : Prop := ∀ n S a (V : G k (n + 1) → ℂ), Series S a V → ∀ v ∉ S, ∀ ϖ, Unif v ϖ → ∃ x : ℝ, ∀ g, lnd g ≤ x → Ready v g → ∀ j ≤ n,
  ‖hk v ((finitePlaceEmbedding v).comp (low v)) (blockScalarDiagonal j ϖ) V g - √(q v) ^ (j * (n + 1 - j)) * (a v).esymm j * V g‖ ≤ Real.exp (lnd g)
def St_cusp : Prop := ∀ n S a (V : G k (n + 1) → ℂ), Series S a V → ∀ v ∉ S, ∀ ϖ, Unif v ϖ → ∃ C : ℝ, ∀ᶠ r : ℕ in atTop, ∃ y, Uni y ∧
  1 ≤ C * √(q v) ^ (n * r) * ‖V (y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r)))‖ ∧ ht (lastColumn (y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r)))) ≤ C * q v ^ (r / 4 : ℝ)
def HasEigenfunction (n : ℕ) (a : Sys k) : Prop := ∃ (Ψ : G k n → ℂ) (r : ℕ) (S : Finset (Pl k)),
  Ψ ≠ 0 ∧ HasModerateGrowthOfOrder r Ψ ∧ IsInvariantRationalUnipotentFromRow n Ψ ∧ ∀ v ∉ S, Sat v Ψ (a v)
def St_limit : Prop := ∀ n S a (V : G k (n + 1) → ℂ), Series S a V → HasEigenfunction k n a
def St_langlands : Prop := ∀ n a, HasEigenfunction k n a → ∃ Y : RealIsobaricSum k, ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)

end GeneralLinearForms.Steinberg
