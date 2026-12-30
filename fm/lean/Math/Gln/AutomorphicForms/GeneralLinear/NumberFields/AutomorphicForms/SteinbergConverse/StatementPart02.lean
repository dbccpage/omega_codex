import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open RamanujanBound.Change (Spectral.L2 Spectral.Op Spectral.Rep Spectral.right Spectral.cusp)
open scoped Matrix.Norms.Operator
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

section
variable (S : Finset (Pl k))
def cut : Ad k →ₙ+* Ad k where
  toFun x := (x.1, ⟨fun v => if v ∈ S then 0 else x.2 v, x.2.2.mono fun v h => by dsimp only; split_ifs; exacts [zero_mem _, h]⟩)
  map_zero' := Prod.ext rfl (Subtype.ext (funext fun v => ite_self _))
  map_add' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v + y.2 v) = (if v ∈ S then 0 else x.2 v) + (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
  map_mul' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v * y.2 v) = (if v ∈ S then 0 else x.2 v) * (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
def off : G k m →* G k m := emb (cut S)
def opD (κ : G k m → ℂ) : (G k m → ℂ) → G k m → ℂ := cv .haar κ (off S)
def opS (κ : G k m → ℂ) : (G k m → ℂ) → G k m → ℂ := cv .haar κ fun y => (off S y)⁻¹
end
def cz (ζ : (Ad k)ˣ → ℂ) : (G k m → ℂ) → G k m → ℂ := cv .haar ζ (blockScalarDiagonal m)
def near (η : ℝ → ℂ) (x : ℝ) (κ : G k m → ℂ) (y : G k m) : ℂ := η (-lnd y - x) * κ y
def IsBiInvariantIntegralFinite (κ : G k m → ℂ) : Prop := ∀ x y, Near Set.univ 0 1 x → κ (x * y) = κ y ∧ κ (y * x) = κ y
def Fac (v : Pl k) (p : AdicGeneralLinear v m → ℂ) (f : G k m → ℂ) : Prop := ∀ g x, gv v g = 1 → f (g * finitePlaceEmbedding v x) = p x * f g
def WhA (f : G k m → ℂ) : Prop := ∀ y g, Uni y → f (y * g) = psi (sup 0 y) * f g
def Line (u : Pl k) (τ : u.adicCompletion k) (g : G k m) : Prop := ∀ b : Fin m, b.val + 1 < m → ‖lastRow₄ (gv u g) b‖ ≤ ‖τ‖ * ‖lastRow₄ (gv u g)‖

variable (k) in
structure Data (n : ℕ) where
  (S L : Finset (Pl k))
  (u₀ u : Pl k)
  (δ ϖ : (u₀.adicCompletion k)ˣ)
  ℓ : ℕ
  a : ℕ → Pl k → ℂ
  big : 256 ≤ ℓ ∧ L.card ≤ Module.finrank ℚ k ∧ (∀ v, v ∈ L ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) ∧ ∀ v ∈ L, q v = ℓ ∧ IsUnramifiedCharacterOff 1 {v}ᶜ
  sets : L ⊆ S ∧ u₀ ∈ S \ L ∧ u ∈ S \ L ∧ u ≠ u₀ ∧ IsUnramifiedCharacterOff 1 (S : Set (Pl k))
  typ : HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ
  norm : ∀ i v, ‖a i v‖ = if v ∈ S then 0 else 1
namespace Data
variable (D : Data k n)
def sys : Sys k := fun v => (Multiset.range n).map (D.a · v)
def Hyp (m : ℕ) : Prop := ∀ θ > (1 : ℝ), Arcs.Hyp (fun i v => conj (D.a i v)) n θ m {α | JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m D.ℓ α}
def RightConditionsAtPlaces (τ : D.u.adicCompletion k) (φ : G k m → ℂ) : Prop := Eqv D.u₀ D.δ D.ϖ φ ∧ (∀ v ∈ D.L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ) ∧
  Fix D.u (finitePlaceEmbedding D.u) (K0 D.u m τ) φ ∧ ∀ v ∈ D.S, v ∉ D.L → v ≠ D.u → v ≠ D.u₀ → Fix v (finitePlaceEmbedding v) (KO v m) φ
def Unr (φ : G k m → ℂ) : Prop := ∀ v ∉ D.S, Fix v (finitePlaceEmbedding v) (KO v m) φ
def OddK (φ : G k m → ℂ) : Prop := ∀ v ∈ D.L, ∀ i : Fin m, Odd i.val → eP v (finitePlaceEmbedding v) i φ = 0
def FixU (M : (Ad k)ˣ) (τ : D.u.adicCompletion k) (φ : G k m → ℂ) : Prop :=
  ∀ y g, IsTrivialOffPlaces D.S y → Cong (D.S.erase D.u) M y → gv D.u y ∈ K0 D.u m τ → φ (g * y) = φ g
def LL (t : ℕ) (φ : G k m → ℂ) : G k m → ℂ := D.L.toList.foldr (fun v => lay v (finitePlaceEmbedding v) t) φ
structure Kern (h : n + 1 < m) (ε : ℝ) (κ : G k m → ℂ) : Prop where
  good : Continuous κ ∧ Integrable κ .haar ∧ IsBiInvariantIntegralFinite κ ∧ κ 1 ≠ 0 ∧ ∀ t, ∃ Ω, IsCompact Ω ∧ ∀ y, κ y ≠ 0 → -lnd y ≤ t → y ∈ Ω
  supp : ∀ y, κ y ≠ 0 → ‖(glInfiniteComponent y).val - 1‖ ≤ ε ∧ (∀ v a b, ‖(gv v y).val a b‖ ≤ 1) ∧ (∀ v ∈ D.S, gv v y ∈ KO v m) ∧
    (|lnd y| ≤ 1 / 2 → Near Set.univ ε 1 y ∧ κ y = ‖κ y‖)
  ops : ∃ Φ, Arcs.Bump Φ ∧ ∀ f, Arcs.Bc f → Arcs.ops (fun i v => conj (D.a i v)) Φ (m + 1) 0 n f = Arcs.act (fun y => conj (κ y)) f
  fac : ∀ v ∉ D.S, ∃ p, Sph v h (D.sys v) p ∧ ∀ f, Arcs.Bc f → Fac v (unit v (KO v m)) f → Fac v p (opS D.S κ f)
structure Loc (F : D.u.adicCompletion k → G k m → ℂ) (μ : G k m →₀ ℂ) (Λ : ℕ → G k m →₀ ℂ) (M : (Ad k)ˣ) : Prop where
  on : (∀ y ∈ μ.support, IsTrivialOffPlaces D.L y) ∧ ∀ t, ∀ y ∈ (Λ t).support, IsTrivialOffPlaces D.L y
  lay : ∀ t τ φ, D.RightConditionsAtPlaces τ φ → D.LL t φ = act (Λ t) φ ∧ D.RightConditionsAtPlaces τ (act (Λ t) φ)
  lev : IsModulus₂ D.S M ∧ ∀ τ φ, D.RightConditionsAtPlaces τ φ → D.FixU M τ (act μ φ)
  fn : ∀ τ ≠ 0, ‖τ‖ ≤ 1 → Continuous (F τ) ∧ (∀ g, ‖F τ g‖ ≤ 1) ∧ (∀ g x, F τ (g * off D.S x) = F τ g) ∧
    (∀ y g, Uni y → IsTrivialOffPlaces D.S y → F τ (y * g) = psi (sup 0 y) * F τ g) ∧ D.RightConditionsAtPlaces τ (F τ) ∧ D.OddK (F τ)
  cpt : ∃ Ω : Set (G k m), IsCompact Ω ∧ (∀ x ∈ Ω, IsTrivialOffPlaces D.S x ∧ gv D.u x ∈ KO D.u m ∧ lnd x = 0) ∧ ∀ τ ≠ 0, ‖τ‖ ≤ 1 → ∀ g, F τ g ≠ 0 →
    ∃ y, ∃ x ∈ Ω, Uni y ∧ gv D.u x ∈ K0 D.u m τ ∧ ∀ v ∈ D.S, gv v g = gv v (y * x)
  kirillovEstimate : ∃ (c : ℕ → ℂ) (C : ℝ), ∀ t, 1 ≤ C * ‖c t‖ ∧ ∀ τ ≠ 0, ‖τ‖ ≤ 1 →
    (∀ z p, IsUnipotentFromRow (m - 1) p → act μ (act (Λ t) (F τ)) (blockScalarDiagonal m z * p) = c t * act μ (F 1) (blockScalarDiagonal m z * p)) ∧
    ∀ g, act μ (act (Λ t) (F τ)) g ≠ 0 → Line D.u τ g ∧ lnd (off D.S g) = lnd g ∧
      ∀ v ∈ D.S, ‖lastRow₄ (gv v g)‖ ≤ C * if v ∈ D.L then (D.ℓ : ℝ) ^ (t / m : ℝ) else 1
  cen : ∀ z, act μ (F 1) (blockScalarDiagonal m z) = if ∀ v ∈ D.S, ‖pv v z.val‖ = 1 then 1 else 0
end Data
def Beta (ε : ℝ) (β : G k m → ℂ) : Prop := Continuous β ∧ HasCompactSupport β ∧ IsBiInvariantIntegralFinite β ∧ β 1 ≠ 0 ∧ ∫ y, ‖β y‖ ∂.haar ≤ 1 ∧
  ∀ y, β y = ‖β y‖ ∧ (β y ≠ 0 → Near Set.univ ε 1 y ∧ |lnd y| ≤ ε)
def Seed (ε : ℝ) (f : G k m → ℂ) : Prop := Continuous f ∧ (∀ g, ‖f g‖ ≤ 1) ∧ WhA f ∧ Lev Set.univ 1 f ∧ 0 < (f 1).re ∧
  (∀ g, f g ≠ 0 → |lnd g| ≤ ε ∧ ∃ y, Uni y ∧ Near Set.univ ε 1 (y * g)) ∧
  ∀ z x y, Near Set.univ ε 1 x → Near Set.univ ε 1 y → 0 ≤ (f (blockScalarDiagonal m z * x * y⁻¹)).re
def Zeta (ε : ℝ) (ζ : (Ad k)ˣ → ℂ) : Prop := Continuous ζ ∧ HasCompactSupport ζ ∧ ζ 1 ≠ 0 ∧ (∀ z, ζ z = ‖ζ z‖ ∧ (ζ z ≠ 0 → |ln z| ≤ ε)) ∧
  ∀ (F : (Ad k)ˣ → ℂ) w, Continuous F → (∀ (c : kˣ) z, F (Units.map (algebraMap k (Ad k)).toMonoidHom c * z) = F z) → ln w = 0 →
    ∫ z, ζ z * F (w * z) ∂.haar = ∫ z, ζ z * F z ∂.haar
structure ConverseChoices (D : Data k n) (h : n + 1 < m) (ε : ℝ) where
  (κ β f₀ : G k m → ℂ)
  ζ : (Ad k)ˣ → ℂ
  F : D.u.adicCompletion k → G k m → ℂ
  μ : G k m →₀ ℂ
  Λ : ℕ → G k m →₀ ℂ
  M : (Ad k)ˣ
  small : 0 < ε ∧ (m + 2) * ε ≤ 1 / 4
  kern : D.Kern h ε κ
  loc : D.Loc F μ Λ M
  beta : Beta ε β
  seed : Seed ε f₀
  zeta : Zeta ε ζ
def ConverseSeries (h : n + 1 < m) (ζ : (Ad k)ˣ → ℂ) (E : G k m → ℂ) (g : G k (n + 1)) : ℂ :=
  Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * ser 0 n (cz ζ E) (up h.le g)
namespace ConverseChoices
variable {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε)
def f (τ : D.u.adicCompletion k) (g : G k m) : ℂ := X.F τ g * X.f₀ (off D.S g)
def T (κ φ : G k m → ℂ) : G k m → ℂ := opD D.S X.β (act X.μ (opS D.S κ φ))
def E : G k m → ℂ := X.T X.κ (X.f 1)
def V : G k (n + 1) → ℂ := ConverseSeries h X.ζ X.E
def Base : Prop := ∃ Ω, ∀ τ ≠ 0, ‖τ‖ ≤ 1 → Depth 0 Ω (X.f τ) ∧ (∀ g, ‖X.f τ g‖ ≤ 1) ∧ (∀ x ∈ Ω, X.f τ x ≠ 0 → gv D.u x ∈ K0 D.u m τ) ∧
  D.RightConditionsAtPlaces τ (X.f τ) ∧ D.Unr (X.f τ) ∧ D.OddK (X.f τ)
def Same : Prop := ∃ (c : ℕ → ℂ) (C : ℝ), ∀ t, 1 ≤ C * ‖c t‖ ∧ ∀ τ ≠ 0, ‖τ‖ ≤ 1 → ∀ (η : ℝ → ℂ) x, Continuous η → HasCompactSupport η → (∀ s, |s| ≤ 1 → η s = 1) →
  letI A := X.T (near η x X.κ) (act (X.Λ t) (X.f τ))
  (∀ g, A g ≠ 0 → ht (lastRow₄ g) ≤ C * (D.ℓ : ℝ) ^ (Module.finrank ℚ k * t / m : ℝ) ∧ Line D.u τ g) ∧
    ∀ z p, IsUnipotentFromRow (m - 1) p → |lnd (blockScalarDiagonal m z * p) + x| ≤ 1 / 2 → A (blockScalarDiagonal m z * p) = c t * X.E (blockScalarDiagonal m z * p)
def Key (s : ℕ) : Prop := ∀ c > (0 : ℝ), ∀ σ : ℝ, ∃ C > (0 : ℝ), ∀ (g : G k (n + 1)) (t : ℕ) (τ : D.u.adicCompletion k) (r : ℝ), lnd g ≤ 0 → r ≤ 1 → Thick g r → ‖τ‖ ≤ 1 →
  Real.exp ((1 - c) * lnd g) ≤ ‖τ‖ ^ n → C * (D.ℓ : ℝ) ^ (Module.finrank ℚ k * t / m : ℝ) * ‖τ‖ < r →
  ‖X.V g‖ ≤ C * Grand.Cusp.height g ^ s * (Real.exp (-2 * lnd g) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) + Real.exp (σ * lnd g))
end ConverseChoices
structure WhittakerIntegrandConditions (h : n + 1 < m) (S : Finset (Pl k)) (a : Sys k) (ε : ℝ) (E : G k m → ℂ) : Prop where
  fn : Arcs.Bc E ∧ WhA E ∧ ∃ B : ℝ≥0, ModulusSumsBounded 0 E B
  cpt : ∀ t, ∃ Ω, IsCompact Ω ∧ ∀ g, E g ≠ 0 → |lnd g| ≤ t → ∃ γ, IsUnipotentFromRow 0 γ ∧ rat γ * g ∈ Ω
  fac : ∀ v ∉ S, ‖(a v).prod‖ = 1 ∧ ∃ p, Sph v h (a v) p ∧ Fac v p E
  pos : 0 < (E 1).re ∧ ∀ z, |ln z| ≤ ε → 0 ≤ (E (blockScalarDiagonal m z)).re
def Rels (S : Finset (Pl k)) (R : Set (G k m →₀ ℂ)) : Prop := ∀ μ ∈ R, ∀ y ∈ μ.support, lnd y = 0 ∧ ∀ x, Commute y (off S x)
def IsCuspidalLevelRelationVector (M : (Ad k)ˣ) (R : Set (G k m →₀ ℂ)) (w : Spectral.L2 m k) : Prop :=
  w ∈ Spectral.cusp m k ∧ (∀ y, Near Set.univ 0 M y → Spectral.right y w = w) ∧ ∀ μ ∈ R, (μ.sum fun y c => c • Spectral.right y w) = 0
def InF (M : (Ad k)ˣ) (R : Set (G k m →₀ ℂ)) (α : Pl k → Fin m → ℂ) (φ : G k m → ℂ) : Prop := Arcs.InClass α φ ∧ Lev Set.univ M φ ∧ ∀ μ ∈ R, act μ φ = 0

variable (k)
def St_total : Prop := ∀ m ≥ 1, ∀ (S : Finset (Pl k)) M (R : Set (G k m →₀ ℂ)) w, IsModulus₂ S M → Rels S R → IsCuspidalLevelRelationVector M R w → w ∈ (Submodule.span ℂ {w | ∃ (η : ℝ → ℂ) (α : _) (φ : _),
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ InF M R α φ ∧ Spectral.Rep w fun g => η (lnd g) * φ g}).topologicalClosure
def St_supA : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) ε κ (η : ℝ → ℂ), D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η →
  ∃ C > (0 : ℝ), ∀ x ≥ (0 : ℝ), ∀ α φ, Arcs.InClass α φ → D.Unr φ → Arcs.IsUniformlyBoundedBy φ 1 →
    Arcs.IsUniformlyBoundedBy (opD D.S (fun y => conj (near η x κ y)) φ) (C * Real.exp ((1 - m) / 2 * x)) ∧ Arcs.IsUniformlyBoundedBy (opS D.S (near η x κ) φ) (C * Real.exp ((1 - m) / 2 * x))
def St_supB : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) ε κ (η : ℝ → ℂ) M (c σ : ℝ), D.Hyp m → D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η →
  IsModulus₂ D.S M → 0 < c → ∃ C > (0 : ℝ), ∀ x ≥ (0 : ℝ), ∀ τ α φ, ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m D.ℓ α → Arcs.InClass α φ →
    D.FixU M τ φ → Arcs.IsUniformlyBoundedBy φ 1 → Arcs.IsUniformlyBoundedBy (opD D.S (fun y => conj (near η x κ y)) φ) (C * Real.exp (-σ * x))
def St_norm : Prop := ∀ m ≥ 1, ∀ (S : Finset (Pl k)) (κ : G k m → ℂ), Continuous κ → HasCompactSupport κ → IsBiInvariantIntegralFinite κ → (∀ y, κ y ≠ 0 → ∀ v ∈ S, gv v y ∈ KO v m) →
  ∃ T : Spectral.Op m k, (∀ w f, Arcs.Bc f → Spectral.Rep w f → Spectral.Rep (T w) (opS S κ f)) ∧ ∀ M R (A B : ℝ), IsModulus₂ S M → Rels S R → 0 < A → 0 < B →
    (∀ α φ, InF M R α φ → Arcs.IsUniformlyBoundedBy φ 1 → Arcs.IsUniformlyBoundedBy (opD S (fun y => conj (κ y)) φ) A ∧ Arcs.IsUniformlyBoundedBy (opS S κ φ) B) → ∀ w, IsCuspidalLevelRelationVector M R w → ‖T w‖ ≤ √(A * B) * ‖w‖
def St_op : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n) ε κ (η : ℝ → ℂ) (c σ : ℝ), Even m → 4 ≤ m → D.Hyp m → D.Kern h ε κ → ContDiff ℝ ∞ η → HasCompactSupport η → 0 < c →
  ∃ C : ℝ, ∀ x ≥ (0 : ℝ), ∀ τ (t : ℕ) (φ : G k m → ℂ), ‖τ‖ ≤ 1 → Real.exp ((c - 1) * x) ≤ ‖τ‖ ^ n → Arcs.Aut φ → Arcs.n2 φ < ⊤ →
    (∀ z g, ln z = 0 → φ (blockScalarDiagonal m z * g) = φ g) → D.RightConditionsAtPlaces τ φ → D.Unr φ → D.OddK φ →
    Arcs.n2 (opS D.S (near η x κ) (D.LL t φ)) ≤ .ofReal (C * (Real.exp ((1 - m) / 2 * x) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) + Real.exp (-σ * x))) * Arcs.n2 φ
def St_kern : Prop := ∀ n ≥ 1, ∀ m (h : n + 1 < m) (D : Data k n), ∀ ε > 0, ∃ κ, D.Kern h ε κ
def St_loc : Prop := ∀ n m (D : Data k n), Even m → 4 ≤ m → ∃ (F : _ → G k m → ℂ) (μ : _) (Λ : _) (M : _), D.Loc F μ Λ M
def St_seed : Prop := ∀ m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ β : G k m → ℂ, Beta ε β) ∧ ∃ f : G k m → ℂ, Seed ε f
def St_zeta : Prop := ∀ ε > 0, ∃ ζ : (Ad k)ˣ → ℂ, Zeta ε ζ
def St_bump : Prop := ∀ n m (D : Data k n) M ε (β : G k m → ℂ) (Ω : Set (G k m)), IsModulus₂ D.S M → Beta ε β → IsCompact Ω → ∃ C : ℝ, ∀ τ ≠ 0, ‖τ‖ ≤ 1 → ∃ (b : G k m → ℂ) (B : ℝ),
  Continuous b ∧ (∀ x, ‖b x‖ ≤ B) ∧ ∫ x, ‖b x‖ ∂.haar ≤ 1 ∧ (∀ x, b x ≠ 0 → Near Set.univ ε 1 x ∧ gv D.u x ∈ K0 D.u m τ) ∧
  .ofReal B * Measure.haar (Ω ∩ {x | gv D.u x ∈ K0 D.u m τ}) ≤ .ofReal C ∧ ∀ F, Arcs.Bc F → D.FixU M τ F → Arcs.act b F = opD D.S β F
def St_base : Prop := ∀ n m (h : n + 1 < m) (D : Data k n) ε (X : ConverseChoices D h ε), X.Base
def St_same : Prop := ∀ n m (h : n + 1 < m) (D : Data k n) ε (X : ConverseChoices D h ε), X.Same
def SteinbergWhittaker : Prop := ∀ n m (h : n + 1 < m) (D : Data k n) ε (X : ConverseChoices D h ε), WhittakerIntegrandConditions h D.S D.sys ε X.E
def St_V : Prop := ∀ n m (h : n + 1 < m) (S : Finset (Pl k)) a ε ζ (E : G k m → ℂ), WhittakerIntegrandConditions h S a ε E → Zeta ε ζ → letI V := ConverseSeries h ζ E
  (Continuous V ∧ IsInvariantRationalUnipotentFromRow n V ∧ (∀ v ∉ S, Fix v (finitePlaceEmbedding v) (KO v (n + 1)) V) ∧ ∃ C B : ℝ, ∀ g, ‖V g‖ ≤ C * Real.exp (-B * lnd g)) ∧
  (∀ v ∉ S, ∀ g, ‖lastRow₄ (gv v g)‖ ≤ 1 → Eq1At v (finitePlaceEmbedding v) (a v) V g) ∧
  ∃ c > (0 : ℝ), ∀ v ∉ S, ∀ ϖ, Unif v ϖ → ∀ r : ℕ, ∃ y, Uni y ∧ c ≤ √(q v) ^ (n * r) * ‖V (y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r)))‖
def St_key : Prop := ∀ n ≥ 1, ∃ s : ℕ, ∀ m (h : n + 1 < m), Even m → 4 ≤ m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (D : Data k n) (X : ConverseChoices D h ε), D.Hyp m → X.Key s
def ConverseThickness : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ D : Data k n, D.Hyp m → ∃ V : G k (n + 1) → ℂ, Series D.S D.sys V

end GeneralLinearForms.Steinberg
