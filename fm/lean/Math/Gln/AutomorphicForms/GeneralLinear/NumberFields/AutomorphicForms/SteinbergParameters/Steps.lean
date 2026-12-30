import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement
import Gln.GaussianModel.SteinbergRankThree.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi)
open SteinbergRankThree.Statement (Adeles)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def piI (v : Pl k) (n : ℕ) (j : ℤ) : Set (AdicGeneralLinear v n) :=
  {g | ‖g.val.det‖ = q v ^ (-j) ∧ ∀ a b, ‖g.val a b‖ ≤ q v ^ (((a.val : ℝ) - b.val - j) / n + b.val - a.val)}
def Eis (v : Pl k) (p : (v.adicCompletion k)[X]) : Prop := p.Monic ∧ ‖p.coeff 0‖ = (q v)⁻¹ ∧ ∀ i < p.natDegree, ‖p.coeff i‖ < 1
structure IwahoriCosetRules (v : Pl k) (n : ℕ) : Prop where
  zero : piI v n 0 = iwahoriSet₅ v n
  one : 1 ∈ iwahoriSet₅ v n
  mul : ∀ i j, ∀ x ∈ piI v n i, ∀ y ∈ piI v n j, x * y ∈ piI v n (i + j)
  inv : ∀ i, ∀ x ∈ piI v n i, x⁻¹ ∈ piI v n (-i)
  ex : ∀ ϖ, Unif v ϖ → ∃ P ∈ piI v n 1, P ^ n = blockScalarDiagonal n ϖ
  top : ∀ i, IsCompact (piI v n i) ∧ IsOpen (piI v n i)
  eis : ∀ x ∈ piI v n 1, Eis v x.val.charpoly
  irr : ∀ p, Eis v p → Irreducible p
  into : ∀ x : AdicGeneralLinear v n, Eis v x.val.charpoly → ∃ g, g⁻¹ * x * g ∈ piI v n 1
  rigid : ∀ x ∈ piI v n 1, ∀ g, g⁻¹ * x * g ∈ piI v n 1 → ∃ j, g ∈ piI v n j

variable (S : Finset (Pl k))
def cut : Ad k →ₙ+* Ad k where
  toFun x := (x.1, ⟨fun v => if v ∈ S then 0 else x.2 v, x.2.2.mono fun v h => by dsimp only; split_ifs; exacts [zero_mem _, h]⟩)
  map_zero' := Prod.ext rfl (Subtype.ext (funext fun v => ite_self _))
  map_add' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v + y.2 v) = (if v ∈ S then 0 else x.2 v) + (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
  map_mul' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v * y.2 v) = (if v ∈ S then 0 else x.2 v) * (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
def off : G k n →* G k n := emb (cut S)
theorem ordAt_mul {v : Pl k} (x y : (v.adicCompletion k)ˣ) : Arcs.ordAt (x * y).val = Arcs.ordAt x.val + Arcs.ordAt y.val := by
  simp [Arcs.ordAt, WithZero.log_mul, add_comm]
def ordersOn₂ : (Ad k)ˣ →* Multiplicative (S → ℤ) := MonoidHom.mk' (fun z => .ofAdd fun v => Arcs.ordAt (Units.map (pv v.1).toMonoidHom z).val) fun x y => by
  simp only [map_mul, ordAt_mul]; rfl
variable (n)
abbrev AwayPartTimesOrders : Type := (off (n := n) S).range × Multiplicative (S → ℤ)
instance : MeasurableSpace (AwayPartTimesOrders n S) := borel _
def nu : G k n →* AwayPartTimesOrders n S := (off S).rangeRestrict.prod ((ordersOn₂ S).comp GeneralLinearGroup.det)
def G1 : Subgroup (G k n) := .closure {g | ∀ v ∈ S, ∃ j, gv v g ∈ piI v n j}
def U1 : Set (AwayPartTimesOrders n S) := {y | y.2 = .ofAdd 1}
def AwayCentralizerSubgroup (T : Finset (Pl k)) : Subgroup (G k n) := (off S).range ⊓ .centralizer {a | IsTrivialOff T a}
variable (k) in
def realScalarOfLogDet (t : ℝ) : G k n := blockScalarDiagonal n (zr k (t / n))
structure IwahoriNormaliserMapRules [AdeleTopologyProperties k] : Prop where
  cut : ∀ x, pinf (cut S x) = pinf x ∧ (∀ v, pv v (cut S x) = if v ∈ S then 0 else pv v x) ∧ cut S x = cut S 1 * x
  off : ∀ g : G k n, glInfiniteComponent (off S g) = glInfiniteComponent g ∧ (∀ v, gv v (off S g) = if v ∈ S then 1 else gv v g) ∧ (g ∈ (off S).range ↔ ∀ v ∈ S, gv v g = 1)
  ord : ∀ (g : G k n) (v : S) (j : ℤ), (nu n S g).2.toAdd v = j ↔ ‖(gv v.1 g).val.det‖ = q v.1 ^ (-j)
  mem : ∀ g, g ∈ G1 n S ↔ ∀ v ∈ S, ∃ j, gv v g ∈ piI v n j
  locallyCompactBorelGroups : LocallyCompactBorelGroup (G k n) ∧ LocallyCompactBorelGroup (AwayPartTimesOrders n S)
  ovr : Over (nu n S) (G1 n S)
  lnd : ∃ l : AwayPartTimesOrders n S → ℝ, Continuous l ∧ ∀ g, l (nu n S g) = lnd g
  zz : (∀ t, RankinSelbergDefinitions.lnd (realScalarOfLogDet k n t) = t) ∧ (∀ s t, realScalarOfLogDet k n (s + t) = realScalarOfLogDet k n s * realScalarOfLogDet k n t) ∧ Continuous (realScalarOfLogDet k n) ∧ ∀ z (g : G k n), Commute (blockScalarDiagonal n z) g
  approx : ∀ z : (Ad k)ˣ, ∃ (ξ : kˣ) (y : (Ad k)ˣ), (∀ v ∈ S, pv v y.val = 1) ∧
    nu n S (blockScalarDiagonal n z) = nu n S (blockScalarDiagonal n (Units.map (algebraMap k (Ad k)).toMonoidHom ξ)) * nu n S (blockScalarDiagonal n y)
def IsEisensteinOnPlaces (γ : GL (Fin n) k) : Prop := ∀ v ∈ S, Eis v (γ.val.charpoly.map (algebraMap k _))

variable (D : Type) [DivisionRing D] [Algebra k D]
variable (k) in
def ofD : Dˣ →* (Adeles k D)ˣ := Units.map (Adeles.of k D).toMonoidHom
structure Away where
  θ : Adeles k D →ₗ[Ad k] Matrix (Fin n) (Fin n) (Ad k)
  σ : Matrix (Fin n) (Fin n) (Ad k) →ₗ[Ad k] Adeles k D
  mul : (∀ x y, θ (x * y) = θ x * θ y) ∧ ∀ x y, σ (x * y) = σ x * σ y
  one : θ 1 = cut S 1 • 1 ∧ σ 1 = cut S 1 • 1
  inv : (∀ x, θ (σ x) = cut S 1 • x) ∧ ∀ x, σ (θ x) = cut S 1 • x
structure Model extends Away n S D where
  r : (Adeles k D)ˣ →* AwayPartTimesOrders n S
  cont : Continuous r
  onto : Function.Surjective r
  fst : ∀ x, (r x).1.1.val = 1 + θ (x.val - 1)
  snd : ∀ x, cut S 1 • (x.val - 1) = x.val - 1 → (r x).2 = 1
  scal : ∀ z, r (Units.map (algebraMap (Ad k) _).toMonoidHom z) = nu n S (blockScalarDiagonal n z)
  disc : Disc (r.comp (ofD k D))
  cpt : ∃ K, IsCompact K ∧ ∀ x, ∃ δ t, r (ofD k D δ) * nu n S (realScalarOfLogDet k n t) * x ∈ K
  reducedNorm₂ : ∀ δ, ∃ γ : GL (Fin n) k, (r (ofD k D δ)).1.1.val.det = (off S (rat γ)).val.det ∧ (r (ofD k D δ)).2 = (nu n S (rat γ)).2
  fwd : ∀ γ, IsEisensteinOnPlaces n S γ → ∃ δ, IsConj (nu n S (rat γ)) (r (ofD k D δ))
  bwd : ∀ δ, r (ofD k D δ) ∈ U1 n S → ∃ γ, IsEisensteinOnPlaces n S γ ∧ IsConj (nu n S (rat γ)) (r (ofD k D δ))
  cls : ∀ δ δ₁, r (ofD k D δ) ∈ U1 n S → IsConj (r (ofD k D δ)) (r (ofD k D δ₁)) → IsConj δ δ₁
  existsPolynomialOfCommute : ∀ δ d, r (ofD k D δ) ∈ U1 n S → Commute d δ → ∃ p : k[X], d.val = aeval δ.val p
variable {n S D}
def IsLatticeEmbedding (j : GL (Fin n) k × Multiplicative ℤ →* G k n) : Prop := ∀ γ a, j (γ, a) = rat γ * realScalarOfLogDet k n a.toAdd
def IsDivisionLatticeMap (X : Model n S D) (j : Dˣ × Multiplicative ℤ →* AwayPartTimesOrders n S) : Prop := ∀ δ a, j (δ, a) = X.r (ofD k D δ) * nu n S (realScalarOfLogDet k n a.toAdd)

variable (k) [AdeleTopologyProperties k]
def IwahoriCosetRulesAllPlaces : Prop := ∀ (v : Pl k), ∀ n ≥ 1, IwahoriCosetRules v n
def St_sign : Prop := ∀ (v : Pl k), ∀ n ≥ 2, ∀ α β g (φ : G k n → ℂ), RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 v) → Arcs.IsLocal v α β g →
  Arcs.InClass α φ → φ ≠ 0 → (∀ z x, φ (x * finitePlaceEmbedding v (blockScalarDiagonal n z)) = φ x) → Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) φ → (∀ i, eP v (finitePlaceEmbedding v) i φ = 0) →
  ∃ ζ ≠ (0 : ℂ), ∀ w : G k n → ℂ, Arcs.InClass α w → (∀ z x, w (x * finitePlaceEmbedding v (blockScalarDiagonal n z)) = w x) → Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) w →
    ∀ P ∈ piI v n 1, ∀ x, w (x * finitePlaceEmbedding v P) = ζ * w x
def St_nu : Prop := ∀ n ≥ 1, ∀ S : Finset (Pl k), IwahoriNormaliserMapRules n S
def St_match : Prop := ∀ n ≥ 1, ∀ (S : Finset (Pl k)) (D : Type) [DivisionRing D] [Algebra k D] (X : Model n S D) j j', S.Nonempty → IsLatticeEmbedding j → IsDivisionLatticeMap X j' →
  Match j j' (nu n S) (G1 n S) (U1 n S) ∧ Function.Injective j' ∧ Disc j' ∧ ∃ K, IsCompact K ∧ ∀ x, ∃ δ, j' δ * x ∈ K
def St_test : Prop := ∀ n ≥ 2, ∀ (S : Finset (Pl k)) j u δ ϖ (φ : G k n → ℂ), IsLatticeEmbedding j → u ∉ S → HasAddCharConductorMaximalIdeal u δ → Unif u ϖ → Continuous φ → φ ≠ 0 →
  ConverseTheoremPreliminaries.IsPositiveScalarInvariant φ → Eqv u δ ϖ φ → (∀ v ∈ S, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v n) φ) → ∃ (h : AwayPartTimesOrders n S → ℂ) (D : Set (G k n)),
    Side j Measure.haar D (lift (nu n S) (G1 n S) h) ∧ Continuous h ∧ HasCompactSupport h ∧ (∀ y, h y ≠ 0 → y.2 = 1) ∧
    (∃ g, ∫ y, lift (nu n S) (G1 n S) h y * φ (g * y) ∂Measure.haar ≠ 0) ∧
    (∀ c x, InJ u δ c x → ∀ y, h ((nu n S (finitePlaceEmbedding u x))⁻¹ * y) = chi u δ ϖ c x * h y) ∧
    (∃ M, ∀ κ, Near Set.univ 0 M κ → ∀ y, h ((nu n S κ)⁻¹ * y) = h y) ∧ ∀ᶠ v in cofinite, ∀ y, h (nu n S y) ≠ 0 → gv v y ∈ KO v n
def St_like : Prop := ∀ n (v : Pl k) (φ w : G k n → ℂ) a, RamanujanBound.Statement.HasSatake v φ a → Like (finitePlaceEmbedding v) φ (finitePlaceEmbedding v) w → RamanujanBound.Statement.HasSatake v w a
structure St_cls : Prop where
  cusp : ∀ n (w : G k n → ℂ), Continuous w → (∃ C, ∀ g, ‖w g‖ ≤ C) → IsCuspidalFunction₂ w → Grand.Cusp.IsCusp w
  near : ∀ n, ∀ U ∈ 𝓝 (1 : G k n), ∃ m ≠ 0, ∀ κ ∈ RamanujanBound.Cusp.Spectrum.principal n m k, κ ∈ U ∧ glInfiniteComponent κ = 1
  far : ∀ n, ∀ m ≠ 0, ∃ T : Finset (Pl k), ∀ κ : G k n, glInfiniteComponent κ = 1 → (∀ v ∈ T, gv v κ = 1) → (∀ v, gv v κ ∈ KO v n) → κ ∈ RamanujanBound.Cusp.Spectrum.principal n m k
  ram : ∀ n α (φ : G k n → ℂ), Arcs.InClass α φ → φ ≠ 0 → ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1

end GeneralLinearForms.JacquetLanglandsSteinberg
