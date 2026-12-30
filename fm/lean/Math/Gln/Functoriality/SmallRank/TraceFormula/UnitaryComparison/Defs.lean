import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

section hecke
variable {G : Type} [Group G]
def dc (U : Subgroup G) (g : G) : Set (G ⧸ U) := {c | ∃ u ∈ U, c = ((u * g : G) : G ⧸ U)}
def av {X : Type} [AddCommMonoid X] [Module ℂ X] (U : Subgroup G) (g : G) (F : G → X) : X :=
  ((dc U g).ncard : ℂ)⁻¹ • ∑ᶠ c ∈ dc U g, F c.out
def hk (U : Subgroup G) (g : G) (f : G → ℂ) (y : G) : ℂ := av U g fun x => f (x⁻¹ * y)
structure Seq (G : Type) where
  g : ℕ → G
  ξ : ℕ → ℂ
def Seq.A (s : Seq G) (U : Subgroup G) (m : ℕ) (f : G → ℂ) (y : G) : ℂ :=
  f y - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖s.ξ i‖) ^ 2)⁻¹ *
    (hk U (s.g i)⁻¹ (fun x => hk U (s.g i) f x - s.ξ i * f x) y -
      conj (s.ξ i) * (hk U (s.g i) f y - s.ξ i * f y))
def Seq.Van (s : Seq G) (U : Subgroup G) (T : (G → ℂ) → ℂ) (f : G → ℂ) : Prop :=
  ∃ t : ℕ → ℂ, (∀ m, Tendsto (fun r => T ((s.A U m)^[r] f)) atTop (𝓝 (t m))) ∧ Tendsto t atTop (𝓝 0)
def Seq.Eig {X : Type} [AddCommMonoid X] [Module ℂ X] (s : Seq G) (U : Subgroup G) (F : G → X) : Prop :=
  ∀ i x, av U (s.g i) (fun y => F (x * y)) = s.ξ i • F x
end hecke

section ana
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
def Bd (Γ : Subgroup H) (φ : H → ℂ) : Prop := ∀ Q : Set H, IsCompact Q → ∃ M : ℝ, ∀ x ∈ Q, ∀ y ∈ Q,
  Summable (fun δ : Γ => ‖φ (x * δ * y)‖) ∧ ∑' δ : Γ, ‖φ (x * δ * y)‖ ≤ M
def Fac (Γ : Subgroup H) (μ : Measure H) (φ : H → ℂ) : Prop := Continuous φ ∧ Bd Γ φ ∧
  ∃ (r : ℕ) (a κ : Fin r → H → ℂ), (∀ j, Continuous (a j) ∧ Bd Γ (a j) ∧ Measurable (κ j) ∧
    (∃ M : ℝ, ∀ x, ‖κ j x‖ ≤ M) ∧ ∃ Q, IsCompact Q ∧ ∀ x ∉ Q, κ j x = 0) ∧
    ∀ g, φ g = ∑ j, ∫ y, κ j y * a j (g * y) ∂μ
end ana

structure Bump (n : ℕ) where
  Ψ : (Fin n → Fin n → ℂ) → ℝ
  sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ
  cs : HasCompactSupport Ψ
  nn : ∀ a, 0 ≤ Ψ a
  pos : ∀ a ∈ tsupport Ψ, ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ Matrix.of a *ᵥ v).re
  one : Ψ (fun i j => (1 : Matrix (Fin n) (Fin n) ℂ) i j) ≠ 0
def Bump.φ {n : ℕ} (b : Bump n) (N : ℕ) (x : GL (Fin n) ℂ) : ℂ :=
  b.Ψ (fun i j => (x.val + x.valᴴ) i j) * (conj x.val.det)⁻¹ ^ N

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

variable (E) in
structure Lev where
  M : Pl E → ℕ
  pos : ∀ w, 0 < M w
  cj : ∀ w, M (conjPlace E w) = M w
  fin : {w | M w ≠ 1}.Finite
variable (E) in
structure Half where
  W : Set (Pl E)
  spec : ∀ w, conjPlace E w ≠ w ↔ w ∈ W ∨ conjPlace E w ∈ W
  disj : ∀ w ∈ W, conjPlace E w ∉ W
def Lev.erase (L : Lev E) (w : Pl E) (hw : conjPlace E w = w) : Lev E where
  M := Function.update L.M w 1
  pos u := by by_cases h : u = w <;> simp [h, L.pos]
  cj u := by
    by_cases h : u = w
    · simp [h, hw]
    · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (by rw [← cPl_cPl u, e, hw]), L.cj]
  fin := L.fin.subset fun u h => by by_cases e : u = w <;> simp_all

variable (Z : Setup n B C S) (L : Lev E)
def LocalCongruenceUnits (w : Pl E) : Subgroup (LocalAlgebraAt B w)ˣ where
  carrier := {x | x.val ∈ Z.F.O w ∧ (x⁻¹).val ∈ Z.F.O w ∧ ∃ y ∈ Z.F.O w, x.val - 1 = L.M w • y}
  one_mem' := ⟨one_mem _, one_mem _, 0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro x x' ⟨a, b, y, c, d⟩ ⟨a', b', y', c', d'⟩
    refine ⟨mul_mem a a', by rw [mul_inv_rev]; exact mul_mem b' b, x * y' + y, add_mem (mul_mem a c') c, ?_⟩
    rw [smul_add, ← mul_smul_comm, ← d, ← d', Units.val_mul]; noncomm_ring
  inv_mem' := by
    rintro x ⟨a, b, y, c, d⟩
    refine ⟨b, a, -((x⁻¹).val * y), neg_mem (mul_mem b c), ?_⟩
    rw [smul_neg, ← mul_smul_comm, ← d, mul_sub, Units.inv_mul]; noncomm_ring
def FiniteAdelicCongruenceUnits : Subgroup (FiniteAdelicUnits E B) := ⨅ w, (LocalCongruenceUnits Z L w).comap (prF w)
def UL : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := ⨅ w, (LocalCongruenceUnits Z L w).comap (prG C w)
def UnitaryLevelSubgroup₂ : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := Z.F.K ⊓ ⨅ w ∉ S, (LocalCongruenceUnits Z L w).comap (prG C w)
structure Test (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) : Prop where
  l : ∀ u ∈ UL Z L, ∀ g, f (u * g) = f g
  r : ∀ u ∈ UL Z L, ∀ g, f (g * u) = f g
  fin : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ g, f g ≠ 0 → ∃ x ∈ X, x⁻¹ * g ∈ UL Z L
  inert : ∀ g, f g ≠ 0 → ∀ w, conjPlace E w = w → prG C w g ∈ LocalCongruenceUnits Z L w
def lift (C : AdConj E) (h : Half E) (y : FiniteAdelicUnits E B) : FiniteAdelicUnitaryGroup₄ B C := Classical.epsilon fun g =>
  (∀ w ∈ h.W, prG C w g = prF w y) ∧ ∀ w, conjPlace E w = w → prG C w g = 1
def finiteAdelicTestFunction (h : Half E) (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) (y : FiniteAdelicUnits E B) : ℂ :=
  if ∀ w ∉ h.W, prF w y ∈ LocalCongruenceUnits Z L w then f (lift C h y) else 0
variable (A : Arch n (E := E) B)
def archimedeanTestFunction (b : Bump n) (N : ℕ) (i₀ : A.I) (x : A.I → GL (Fin n) ℂ) : ℂ :=
  ∏ i, b.φ N (x i) + ∏ i, b.φ N (Function.update x i₀ (-x i₀) i)
def phi (b : Bump n) (N : ℕ) (i₀ : A.I) (φf : FiniteAdelicUnits E B → ℂ) (x : AdelicAlgebraUnits A) : ℂ := archimedeanTestFunction A b N i₀ x.1 * φf x.2
def dgF (C : AdConj E) (x : FiniteAdelicUnits E B) : FiniteAdelicUnits E B :=
  ⟨dag B (adc C) x.val, dag B (adc C) (x⁻¹).val, by rw [← adjointInvolution_mul, Units.inv_mul, dagger_one],
    by rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]⟩
def dgI (x : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨x.valᴴ, (x⁻¹).valᴴ, by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]⟩
variable {A} in
def dgH (C : AdConj E) (x : AdelicAlgebraUnits A) : AdelicAlgebraUnits A := (fun i => dgI (x.1 i), dgF C x.2)
variable {A} in
def twTr (C : AdConj E) (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)) (φ : AdelicAlgebraUnits A → ℂ) : ℂ :=
  ∫ x in D, ∑' δ : Gam A, φ (dgH C x * δ * x) ∂μ
structure Dom where
  μ : Measure (AdelicAlgebraUnits A)
  D : Set (AdelicAlgebraUnits A)
  haar : μ.IsHaarMeasure
  ms : MeasurableSet D
  fd : IsFundamentalDomain (Gam A) D μ
  cpt : ∃ Q, IsCompact Q ∧ D ⊆ Q
def IsCl (X : Finset (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∀ g, ∃! a, a ∈ X ∧ ∃ γ : unitary B, ∃ u ∈ UL Z L, g = jG B C γ * a * u
def chi (N : ℕ) (γ : unitary B) : ℂ := ∏ i, (1 + A.ψ i γ).det ^ N
def gTr (X : Finset (FiniteAdelicUnitaryGroup₄ B C)) (χ : unitary B → ℂ) (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) : ℂ :=
  ∑ a ∈ X, (Nat.card {γ : unitary B // a⁻¹ * jG B C γ * a ∈ UL Z L} : ℂ)⁻¹ *
    ∑ᶠ γ : unitary B, f (a⁻¹ * jG B C γ * a) * χ γ
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
def f0 (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) (g : FiniteAdelicUnitaryGroup₄ B C) : ℂ := if g ∈ UnitaryLevelSubgroup₂ Z L then (τ g).trace else 0
def HasForm (ρ : unitary B →* Matrix κ κ ℂ) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∃ F : FiniteAdelicUnitaryGroup₄ B C → Matrix κ κ' ℂ, F ≠ 0 ∧ (∀ γ g, F (jG B C γ * g) = ρ γ * F g) ∧
    (∀ u ∈ UnitaryLevelSubgroup₂ Z L, ∀ g, F (g * u) * (τ u)ᵀ = F g) ∧ s.Eig (UL Z L) F
def IsAdmissibleType (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) : Prop :=
  (∀ g, (∀ w ∈ S, prG C w g = 1) → τ g = 1) ∧ ∀ u ∈ UL Z L, τ u = 1
def IsAdmissibleHeckeSequence (h : Half E) (w : ℕ → Pl E) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∀ i, w i ∈ h.W ∧ w i ∉ S ∧ L.M (w i) = 1 ∧ s.g i ∈ LocalUnitarySubgroup₂ B C (w i)
def up (C : AdConj E) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : FiniteAdelicUnits E B := Classical.epsilon fun y =>
  prF w y = prG C w g ∧ ∀ u, u ≠ w → prF u y = 1
def Iso (d : Dom A) (w : ℕ → Pl E) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) {w₀ : Pl E} (ψ : Spl B n w₀)
    (ρ : Rp (AutomorphicComparison.GLv (Fin n) w₀)) : Prop :=
  ∀ σ, SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ → ∀ v ∈ σ, v ≠ 0 → (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ x, v (x * (1, j)) = v x) →
    (∀ i x, av (FiniteAdelicCongruenceUnits Z L) (up C (w i) (s.g i)) (fun y => v (x * (1, y))) = s.ξ i * v x) →
    (∀ i x, av (FiniteAdelicCongruenceUnits Z L) (dgF C (up C (w i) (s.g i)))⁻¹ (fun y => v (x * (1, y))) = s.ξ i * v x) →
    IsLocalComponentSplitPlace σ ψ ρ
end
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

structure Soft : Prop where
  tgF : IsTopologicalGroup (FiniteAdelicUnits E B)
  t2F : T2Space (FiniteAdelicUnits E B)
  tg : IsTopologicalGroup (AdelicAlgebraUnits A)
  lc : LocallyCompactSpace (AdelicAlgebraUnits A)
  t2 : T2Space (AdelicAlgebraUnits A)
  sc : SecondCountableTopology (AdelicAlgebraUnits A)
  cnt : Countable (Gam A)
  disc : ∀ Q : Set (AdelicAlgebraUnits A), IsCompact Q → (Q ∩ Gam A).Finite
  J_open : ∀ L, IsOpen (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B))
  J_cpt : ∀ L, IsCompact (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B))
  U_open : ∀ L, IsOpen (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C))
  U_cpt : ∀ L, IsCompact (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C))
  U_basis : ∀ V ∈ 𝓝 (1 : FiniteAdelicUnitaryGroup₄ B C), ∃ L, (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ V
  continuousLocalProjection : ∀ w, Continuous (prF (E := E) (B := B) w)
  extF : ∀ x y : FiniteAdelicUnits E B, (∀ w, prF w x = prF w y) → x = y
  ae : ∀ L (x : FiniteAdelicUnits E B), {w | prF w x ∉ LocalCongruenceUnits Z L w}.Finite
  glue : ∀ L (y : ∀ w, (LocalAlgebraAt B w)ˣ), {w | y w ∉ LocalCongruenceUnits Z L w}.Finite → ∃ x : FiniteAdelicUnits E B, ∀ w, prF w x = y w
  inc : ∀ w, ∃ j : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnits E B, Continuous j ∧ (∀ x, prF w (j x) = x) ∧ ∀ x u, u ≠ w → prF u (j x) = 1
  continuousInvolution : Continuous (dgH (A := A) C)
  involutionInvolution : ∀ x : AdelicAlgebraUnits A, dgH C (dgH C x) = x
  dg_mul : ∀ x y : AdelicAlgebraUnits A, dgH C (x * y) = dgH C y * dgH C x
  involutionRational : ∀ b : Bˣ, dgH C (rationalToAdelicUnits A b) = rationalToAdelicUnits A (star b)
  involutionTwo : dgH C (two A) = two A
  involutionMemCongruenceUnits : ∀ L w (x : FiniteAdelicUnits E B), prF w x ∈ LocalCongruenceUnits Z L w → prF (conjPlace E w) (dgF C x) ∈ LocalCongruenceUnits Z L (conjPlace E w)
  involutionLocal : ∀ w (x y : FiniteAdelicUnits E B), prF w x = prF w y → prF (conjPlace E w) (dgF C x) = prF (conjPlace E w) (dgF C y)
  lift : ∀ (h : Half E) (y : FiniteAdelicUnits E B), (∀ w ∈ h.W, prG C w (lift C h y) = prF w y) ∧
    ∀ w, conjPlace E w = w → prG C w (lift C h y) = 1
  extW : ∀ (h : Half E) (g g' : FiniteAdelicUnitaryGroup₄ B C), (∀ w, w ∈ h.W ∨ conjPlace E w = w → prG C w g = prG C w g') → g = g'
  up : ∀ w g, prF w (up (B := B) C w g) = prG C w g ∧ ∀ u, u ≠ w → prF u (up C w g) = 1
  cl : ∀ L, ∃ X, IsCl Z L X
  stab : ∀ L (a : FiniteAdelicUnitaryGroup₄ B C), Finite {γ : unitary B // a⁻¹ * jG B C γ * a ∈ UL Z L}
structure Cpt : Prop where
  dom : Nonempty (Dom A)
  right : ∀ μ : Measure (AdelicAlgebraUnits A), μ.IsHaarMeasure → μ.IsMulRightInvariant
  dg : ∀ μ : Measure (AdelicAlgebraUnits A), μ.IsHaarMeasure → μ.map (dgH (A := A) C) = μ

def HermitianCongruenceUnitsAreNorms : Prop := ∀ L, ∀ h ∈ FiniteAdelicCongruenceUnits Z L, dgF C h = h → ∃ j ∈ FiniteAdelicCongruenceUnits Z L, h = dgF C j * j
def FinitePlacesTestFunction (L : Lev E) (hf : Half E) (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) (h γ : FiniteAdelicUnits E B) : ℂ :=
  if h ∈ FiniteAdelicCongruenceUnits Z L ∧ ∀ w, conjPlace E w = w → prF w γ ∈ LocalCongruenceUnits Z L w then f (lift C hf γ) else 0
def PointwiseFundamentalLemma : Prop := ∀ (L : Lev E) (hf : Half E) (γ : Bˣ), γ ≠ -1 → ∃ d : FiniteAdelicUnits E B,
  d.val ∈ Algebra.adjoin (Ad E) {(rationalToFiniteAdelicUnits γ : FiniteAdelicUnits E B).val} ∧
  ∀ h : FiniteAdelicUnits E B, dgF C h = h → dgF C (rationalToFiniteAdelicUnits γ) * h * rationalToFiniteAdelicUnits γ = h → dgF C (h * d) * rationalToFiniteAdelicUnits γ = h * d ∧
    ∀ f, Test Z L f → ∀ x, finiteAdelicTestFunction Z L hf f (dgF C x * (h * d) * x) =
      FinitePlacesTestFunction Z L hf f (dgF C x * h * x) (x⁻¹ * rationalToFiniteAdelicUnits γ * x)
def Land : Prop := ∀ h : Bˣ, star h = h → (∃ x : FiniteAdelicUnits E B, rationalToFiniteAdelicUnits h = dgF C x * x) →
  (∀ i, (A.ψ i h).PosDef) → ∃ b : Bˣ, h = star b * b
variable (C) in
def Idx : Prop := ∀ (K : Type) [Field K] [Algebra E K] [StarRing K] [StarModule E K] [FiniteDimensional E K],
  Odd (Module.finrank E K) → (∀ (φ : K →+* ℂ) x, φ (star x) = conj (φ x)) →
  ∀ s : FiniteAdelicUnits E K, dgF C s = s → ∀ (ε : (K →+* ℂ) → ℝ), (∀ φ, ε φ ≠ 0) →
  (∀ φ φ', InfinitePlace.mk φ = InfinitePlace.mk φ' → ε φ = ε φ') → ∀ v : InfinitePlace E,
  ∃ (t : Kˣ) (k : FiniteAdelicUnits E K) (η : ℝ), star t = t ∧ (η = 1 ∨ η = -1) ∧ s = rationalToFiniteAdelicUnits t * (dgF C k * k) ∧
    ∀ φ : K →+* ℂ, 0 < (φ t).re * ε φ * if InfinitePlace.mk (φ.comp (algebraMap E K)) = v then η else 1
variable (C) in
def Rec : Prop := ∀ a : E, star a = a → (∃ y : (Ad E)ˣ, algebraMap E (Ad E) a = C.c y * y) →
  ∀ v : InfinitePlace E, ¬ ∀ φ : E →+* ℂ, 0 < (φ a).re * if InfinitePlace.mk φ = v then -1 else 1

variable (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E) (d : Dom A)
def Phi (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) (h γ : AdelicAlgebraUnits A) : ℂ :=
  (∏ i, b.Ψ (fun p q => (h.1 i).val p q) * (h.1 i).val.det⁻¹ ^ N * (1 + (γ.1 i).val).det ^ N) *
    FinitePlacesTestFunction Z L hf f h.2 γ.2
variable (B) in
def HermitianUnitaryPairs : Type := {p : Bˣ × Bˣ // star p.1 = p.1 ∧ star p.2 * p.1 * p.2 = p.1}
def TwistedConjugateTestFunction (f : FiniteAdelicUnitaryGroup₄ B C → ℂ) (p : HermitianUnitaryPairs B) (x : AdelicAlgebraUnits A) : ℂ :=
  Phi Z A b N L hf f (dgH C x * rationalToAdelicUnits A p.1.1 * x) (x⁻¹ * rationalToAdelicUnits A p.1.2 * x)
variable {A} in
def Dom.all (d : Dom A) : Set (AdelicAlgebraUnits A) := ⋃ k : ℤ, (fun x => two A ^ k * x) '' d.D
def TestFunctionIntegrability : Prop := ∀ f, Test Z L f → Continuous (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) →
  Bd (Gam A) (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) →
  ∫⁻ x in d.all, ∑' p, ‖TwistedConjugateTestFunction Z A b N L hf f p x‖ₑ ∂d.μ < ⊤ ∧
  twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) = 2 * ∫ x in d.all, ∑' p, TwistedConjugateTestFunction Z A b N L hf f p x ∂d.μ
def ClassOrbitalIntegralIdentity : Prop := ∀ X, IsCl Z L X → ∃ c : ℂ, c ≠ 0 ∧ ∀ f, Test Z L f →
  ∫⁻ x in d.all, ∑' p, ‖TwistedConjugateTestFunction Z A b N L hf f p x‖ₑ ∂d.μ < ⊤ →
  ∫ x in d.all, ∑' p, TwistedConjugateTestFunction Z A b N L hf f p x ∂d.μ = c * gTr Z L X (chi A N) f
def TestFunctionsAreConvolutionSums : Prop := ∃ N₀, ∀ N ≥ N₀, ∀ (i₀ : A.I) (L : Lev E) (μ : Measure (AdelicAlgebraUnits A)), μ.IsHaarMeasure →
  ∀ φf : FiniteAdelicUnits E B → ℂ, (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ y, φf (j * y) = φf y ∧ φf (y * j) = φf y) →
    (∃ X : Finset (FiniteAdelicUnits E B), ∀ y, φf y ≠ 0 → ∃ x ∈ X, x⁻¹ * y ∈ FiniteAdelicCongruenceUnits Z L) → Fac (Gam A) μ (phi A b N i₀ φf)
def TestAt : Prop := (∀ f, Test Z L f → (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ y, finiteAdelicTestFunction Z L hf f (j * y) = finiteAdelicTestFunction Z L hf f y ∧
    finiteAdelicTestFunction Z L hf f (y * j) = finiteAdelicTestFunction Z L hf f y) ∧
    ∃ X : Finset (FiniteAdelicUnits E B), ∀ y, finiteAdelicTestFunction Z L hf f y ≠ 0 → ∃ x ∈ X, x⁻¹ * y ∈ FiniteAdelicCongruenceUnits Z L) ∧
  (∀ w s m f, IsAdmissibleHeckeSequence L hf (S := S) w s → Test Z L f → Test Z L (s.A (UL Z L) m f)) ∧
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ), IsAdmissibleType Z L τ → Test Z L (f0 Z L τ)
def SpecAt : Prop := ∀ (w₀ : Pl E) (hw : conjPlace E w₀ = w₀) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w₀)), SymplecticTransfer.Admis ρ.π → ρ.Sph →
  (∀ y y' : ρ.Y, y ≠ 0 → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin n), ρ.π k y = y) → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin n), ρ.π k y' = y') →
    ∃ a : ℂ, y' = a • y) →
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) w s, IsAdmissibleType Z L τ →
  IsAdmissibleHeckeSequence L hf (S := S) w s → Iso Z L A d w s (Z.F.ψ w₀ (Z.nS hw)) ρ →
  Fac (Gam A) d.μ (phi A b N i₀ (finiteAdelicTestFunction Z L hf (f0 Z L τ))) →
  Fac (Gam A) d.μ (phi A b N i₀ (finiteAdelicTestFunction Z (L.erase w₀ hw) hf (f0 Z (L.erase w₀ hw) τ))) →
  s.Van (UL Z (L.erase w₀ hw)) (fun f => twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z (L.erase w₀ hw) hf f)))
    (f0 Z (L.erase w₀ hw) τ) →
  s.Van (UL Z L) (fun f => twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f))) (f0 Z L τ)
def FinAt : Prop := ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  (ρ : unitary B →* Matrix κ κ ℂ) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) X w s, (∀ γ, (ρ γ)ᴴ * ρ γ = 1) →
  IsAdmissibleType Z L τ → IsCl Z L X → IsAdmissibleHeckeSequence L hf (S := S) w s →
  (s.Van (UL Z L) (gTr Z L X fun γ => (ρ γ).trace) (f0 Z L τ) ↔ ¬ HasForm Z L ρ τ s)
end

def All (P : ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
    (C : AdConj E) (S : Finset (Pl E)), Setup n B C S → Arch n (E := E) B → Prop) : Prop :=
  ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
    (C : AdConj E) (S : Finset (Pl E)) (Z : Setup n B C S) (A : Arch n (E := E) B), n.Prime → n ≠ 2 →
    P n E B C S Z A
def UnitaryAdelicPropertiesHold : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A
def UnitaryCompactnessHolds : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A
def HermitianCongruenceNormsHold : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A → HermitianCongruenceUnitsAreNorms Z
def FundamentalLemmaHolds : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A → PointwiseFundamentalLemma Z
def LandherrTheoremHolds : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A → Land (C := C) A
def CMIndexAndReciprocityHold : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (C : AdConj E),
  (∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w) → Idx C ∧ Rec C
def ClassOrbitalIntegralStatement : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A → HermitianCongruenceUnitsAreNorms Z → PointwiseFundamentalLemma Z →
  Idx C → Rec C → ∀ b N, 0 < N → ∀ i₀ L hf d, TestFunctionIntegrability Z A b N i₀ L hf d
def GeometricSideComparisonStatement : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A → HermitianCongruenceUnitsAreNorms Z →
  Land (C := C) A → ∀ b N L hf d, ClassOrbitalIntegralIdentity Z A b N L hf d
def TAn : Prop := (∀ n, Nonempty (Bump n)) ∧
  All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A → ∀ b, TestFunctionsAreConvolutionSums Z A b
def TestFunctionPropertiesHold : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A → ∀ L hf, TestAt Z L hf
def UnitarySpectralSideHolds : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A →
  (∀ L hf, TestAt Z L hf) → ∀ b N i₀ L hf d, SpecAt Z A b N i₀ L hf d
def TFin : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A → (∀ L hf, TestAt Z L hf) →
  ∀ L hf, FinAt Z L hf
end UnitaryTraceComparison
end
end
section

open scoped Matrix ComplexConjugate ComplexOrder Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} (b : Bump n) (N : ℕ)
abbrev G (n : ℕ) := GL (Fin n) ℂ
theorem conjTransposeGL_val (x : G n) : (dgI x).val = x.valᴴ := rfl
theorem conjTransposeGL_mul (x y : G n) : dgI (x * y) = dgI y * dgI x := Units.ext (Matrix.conjTranspose_mul _ _)
theorem conjTransposeGL_conjTransposeGL (x : G n) : dgI (dgI x) = x := Units.ext (Matrix.conjTranspose_conjTranspose _)
theorem conjTransposeGL_neg (x : G n) : dgI (-x) = -dgI x := Units.ext (Matrix.conjTranspose_neg _)
theorem conjTransposeGL_inv (x : G n) : dgI x⁻¹ = (dgI x)⁻¹ := rfl

theorem phi_eq0 {h d γ : G n} (h1 : dgI h = h) (h2 : dgI d * h * γ = h * d) (h3 : d.val * (1 + γ.val) = γ.val) :
    b.φ N (h * d) = b.Ψ (fun p q => h.val p q) * h.val.det⁻¹ ^ N * (1 + γ.val).det ^ N := by
  have e : dgI (h * d) = h * d * γ⁻¹ := by rw [conjTransposeGL_mul, h1, ← h2]; group
  have e' : (h * d).valᴴ = h.val * d.val * (γ⁻¹).val := congrArg Units.val e
  have s : (h * d).val + (h * d).valᴴ = h.val := by
    rw [e', Units.val_mul]
    calc _ = h.val * (d.val * (1 + γ.val)) * (γ⁻¹).val := by
          simp only [mul_add, add_mul, mul_assoc, Units.mul_inv, mul_one, add_comm]
      _ = _ := by rw [h3, mul_assoc, Units.mul_inv, mul_one]
  have t : conj (h * d).val.det * (1 + γ.val).det = h.val.det := by
    have a := congrArg Matrix.det h3
    have c : γ.val.det * (γ⁻¹).val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    rw [← RCLike.star_def, ← Matrix.det_conjTranspose, e']
    simp only [Matrix.det_mul] at a ⊢
    linear_combination h.val.det * (γ⁻¹).val.det * a + h.val.det * c
  have hn : h.val.det ≠ 0 := h.det_ne_zero
  have h4 := left_ne_zero_of_mul (t ▸ hn)
  have h5 := right_ne_zero_of_mul (t ▸ hn)
  rw [Bump.φ, s, mul_assoc, ← mul_pow, ← t]
  congr 2; field_simp

theorem phi_eq {h d γ : G n} (h1 : dgI h = h) (h2 : dgI d * h * γ = h * d) (h3 : d.val * (1 + γ.val) = γ.val)
    (x : G n) : b.φ N (dgI x * (h * d) * x) = b.Ψ (fun p q => (dgI x * h * x).val p q) *
      (dgI x * h * x).val.det⁻¹ ^ N * (1 + (x⁻¹ * γ * x).val).det ^ N := by
  rw [← phi_eq0 b N (d := x⁻¹ * d * x)]
  · congr 1; group
  · simp only [conjTransposeGL_mul, conjTransposeGL_conjTransposeGL, h1, mul_assoc]
  · simp only [conjTransposeGL_mul, conjTransposeGL_inv]
    calc _ = dgI x * (dgI d * h * γ) * x := by group
      _ = _ := by rw [h2]; group
  · calc _ = (x⁻¹).val * (d.val * (1 + γ.val)) * x.val := by
          simp only [Units.val_mul, mul_add, add_mul, mul_assoc, mul_one, Units.mul_inv_cancel_left]
      _ = _ := by rw [h3]; rfl

theorem posDef_of {h : G n} (h1 : dgI h = h) (x : G n) (h2 : b.Ψ (fun p q => (dgI x * h * x).val p q) ≠ 0) :
    h.val.PosDef := by
  have e : dgI (dgI x * h * x) = dgI x * h * x := by simp only [conjTransposeGL_mul, conjTransposeGL_conjTransposeGL, h1, mul_assoc]
  have H : (dgI x * h * x).val.IsHermitian := congrArg Units.val e
  have : (dgI x * h * x).val.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos H fun v hv =>
    Complex.pos_iff.2 ⟨b.pos _ (subset_tsupport _ h2) v hv, (H.im_star_dotProduct_mulVec_self v).symm⟩
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff x.isUnit).1 this

theorem psi_zero (hn : 0 < n) : b.Ψ (fun _ _ => 0) = 0 := by
  by_contra h
  have := b.pos _ (subset_tsupport _ h) (fun _ => 1) fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
  simp [Matrix.mulVec, dotProduct] at this

theorem phi_skew (hn : 0 < n) {y : G n} (h : dgI y = -y) : b.φ N y = 0 := by
  have : y.val + y.valᴴ = 0 := by rw [← conjTransposeGL_val, h]; simp
  rw [Bump.φ, this]; simp [psi_zero b hn]

theorem abs_one {h γ : Matrix (Fin n) (Fin n) ℂ} (hp : h.PosDef ∨ (-h).PosDef) (h2 : γᴴ * h * γ = h) {z : ℂ}
    (hz : ¬ IsUnit (γ - algebraMap ℂ _ z)) : conj z * z = 1 := by
  wlog hp' : h.PosDef generalizing h
  · exact this (h := -h) (by simpa using hp.symm) (by simp [h2]) (hp.resolve_left hp')
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, v0, hv⟩ := hz
  have e : γ *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [hv, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have p := (hp'.dotProduct_mulVec_pos v0).ne'
  have : star v ⬝ᵥ (γᴴ * h * γ) *ᵥ v = conj z * z * (star v ⬝ᵥ h *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, e]
    simp [Matrix.mulVec_smul]; ring
  rw [h2] at this
  exact (mul_eq_right₀ p).1 this.symm

variable {I : Type} [Fintype I] [DecidableEq I]
def sg (i₀ : I) (η : ℂ) (i : I) : ℂ := if i = i₀ then η else 1
end UnitaryTraceComparison.G1
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
variable {G G' : Type} [Group G] [Group G'] {X Y : Type} [AddCommMonoid X] [Module ℂ X]
  [AddCommMonoid Y] [Module ℂ Y] {U : Subgroup G} {g : G}

theorem out_mk (U : Subgroup G) (x : G) : ∃ u ∈ U, (x : G ⧸ U).out = x * u := by
  obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul U x
  exact ⟨u, u.2, h⟩
theorem out_eq_mul_mul_of_mem_doubleCoset {c} (h : c ∈ dc U g) : ∃ u ∈ U, ∃ u' ∈ U, c.out = u * g * u' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', h', e⟩ := out_mk U (u * g)
  exact ⟨u, hu, u', h', e⟩
theorem doubleCoset_nonempty : (dc U g).Nonempty := ⟨_, 1, one_mem _, rfl⟩
theorem fin_q [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G)) {Q : Set G}
    (hc : IsCompact Q) : ((fun x : G => (x : G ⧸ U)) '' Q).Finite := by
  have := QuotientGroup.discreteTopology ho
  exact (hc.image QuotientGroup.continuous_mk).finite_of_discrete
theorem doubleCoset_finite_of_isOpen_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (g : G) : (dc U g).Finite := by
  refine (fin_q ho (hc.image (continuous_mul_const g))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
theorem doubleCosetAverage_congr {F F' : G → X} (h : ∀ u ∈ U, ∀ u' ∈ U, F (u * g * u') = F' (u * g * u')) :
    av U g F = av U g F' := by
  unfold av; congr 1
  refine finsum_mem_congr rfl fun c hc => ?_
  obtain ⟨u, a, u', b, e⟩ := out_eq_mul_mul_of_mem_doubleCoset hc
  rw [e, h u a u' b]
theorem doubleCosetAverage_eq_smul_sum (hf : (dc U g).Finite) (F : G → X) :
    av U g F = ((dc U g).ncard : ℂ)⁻¹ • ∑ c ∈ hf.toFinset, F c.out := by
  unfold av; rw [finsum_mem_eq_finite_toFinset_sum _ hf]
theorem map_doubleCosetAverage (hf : (dc U g).Finite) (l : X →ₗ[ℂ] Y) (F : G → X) :
    l (av U g F) = av U g fun x => l (F x) := by
  simp only [doubleCosetAverage_eq_smul_sum hf, map_smul, map_sum]
theorem doubleCosetAverage_mem (hf : (dc U g).Finite) {M : Submodule ℂ X} {F : G → X} (h : ∀ x, F x ∈ M) : av U g F ∈ M := by
  rw [doubleCosetAverage_eq_smul_sum hf]; exact M.smul_mem _ (M.sum_mem fun _ _ => h _)
theorem doubleCosetAverage_const (hf : (dc U g).Finite) (a : X) : av U g (fun _ => a) = a := by
  have : ((dc U g).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((Set.ncard_pos hf).2 doubleCoset_nonempty).ne'
  rw [doubleCosetAverage_eq_smul_sum hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ this, one_smul]
theorem exists_ne_zero_of_doubleCosetAverage_ne_zero {F : G → X} (h : av U g F ≠ 0) : ∃ c ∈ dc U g, F c.out ≠ 0 := by
  by_contra! e
  exact h (by unfold av; rw [finsum_mem_of_eqOn_zero e, smul_zero])
theorem doubleCosetAverage_mul_left {F : G → X} (hF : ∀ u ∈ U, ∀ x, F (x * u) = F x) {k} (hk : k ∈ U) :
    av U g (fun x => F (k * x)) = av U g F := by
  unfold av; congr 1
  refine finsum_mem_eq_of_bijOn (fun c => k • c) ⟨?_, fun _ _ _ _ e => smul_left_cancel k e, ?_⟩ fun c _ => ?_
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨k * u, mul_mem hk hu, by simp [mul_assoc]⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨k⁻¹ * u, mul_mem (inv_mem hk) hu, rfl⟩, by simp [mul_assoc]⟩
  · obtain ⟨u, hu, e⟩ := out_mk U (k * c.out)
    have : k • c = ((k * c.out : G) : G ⧸ U) := by
      conv_lhs => rw [← c.out_eq]
      rfl
    simp only [this, e, hF u hu]
theorem doubleCosetAverage_map_eq_comp {J : Subgroup G'} (l : G' →* G) (y : G') (hl : ∀ j ∈ J, l j ∈ U)
    (hs : ∀ u ∈ U, ∃ j ∈ J, (l (j * y))⁻¹ * (u * l y) ∈ U)
    (hi : ∀ j ∈ J, l (y⁻¹ * j * y) ∈ U → y⁻¹ * j * y ∈ J) {F : G → X} (hF : ∀ u ∈ U, ∀ x, F (x * u) = F x) :
    av U (l y) F = av J y fun x => F (l x) := by
  let m : G' ⧸ J → G ⧸ U := fun c => l c.out
  have hm : ∀ x : G', m x = l x := fun x => by
    obtain ⟨u, hu, e⟩ := out_mk J x
    simp only [m, e, map_mul]
    exact QuotientGroup.mk_mul_of_mem _ (hl u hu)
  have bij : Set.BijOn m (dc J y) (dc U (l y)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨l u, hl u hu, by rw [hm, map_mul]⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ e
      rw [hm, hm, QuotientGroup.eq, ← map_inv, ← map_mul] at e
      have t : (u * y)⁻¹ * (u' * y) = y⁻¹ * (u⁻¹ * u') * y := by group
      rw [QuotientGroup.eq, t]
      exact hi _ (mul_mem (inv_mem hu) hu') (t ▸ e)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, hj, e⟩ := hs u hu
      exact ⟨_, ⟨j, hj, rfl⟩, by rw [hm, QuotientGroup.eq]; exact e⟩
  unfold av
  rw [← bij.image_eq, Set.InjOn.ncard_image bij.injOn, bij.image_eq]
  congr 1
  refine (finsum_mem_eq_of_bijOn m bij fun c _ => ?_).symm
  obtain ⟨u, hu, e⟩ := out_mk U (l c.out)
  simp only [m, e, hF u hu]
end UnitaryTraceComparison.Spec
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
namespace Spec
theorem A_eq {G : Type} [Group G] (s : Seq G) (U : Subgroup G) (m : ℕ) (f : G → ℂ) :
    s.A U m f = f - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖s.ξ i‖) ^ 2)⁻¹ •
      (hk U (s.g i)⁻¹ (hk U (s.g i) f - s.ξ i • f) - conj (s.ξ i) • (hk U (s.g i) f - s.ξ i • f)) := by
  funext y
  simp only [Seq.A, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {Z : Setup n B C S} {A : Arch n (E := E) B} {L : Lev E} {hf : Half E}

theorem mem_finiteAdelicCongruenceUnits {x : FiniteAdelicUnits E B} : x ∈ FiniteAdelicCongruenceUnits Z L ↔ ∀ w, prF w x ∈ LocalCongruenceUnits Z L w := by simp [FiniteAdelicCongruenceUnits, Subgroup.mem_iInf]
theorem mem_unitaryLevel_iff₂ {x : FiniteAdelicUnitaryGroup₄ B C} : x ∈ UL Z L ↔ ∀ w, prG C w x ∈ LocalCongruenceUnits Z L w := by simp [UL, Subgroup.mem_iInf]
theorem mem_unitaryLevelSubgroup_iff₂ {x : FiniteAdelicUnitaryGroup₄ B C} : x ∈ UnitaryLevelSubgroup₂ Z L ↔ x ∈ Z.F.K ∧ ∀ w ∉ S, prG C w x ∈ LocalCongruenceUnits Z L w := by
  simp [UnitaryLevelSubgroup₂, Subgroup.mem_iInf]
theorem UL_le_US : UL Z L ≤ UnitaryLevelSubgroup₂ Z L := fun _ h =>
  mem_unitaryLevelSubgroup_iff₂.2 ⟨(Z.H.mem_K _).2 fun w => (mem_unitaryLevel_iff₂.1 h w).1, fun w _ => mem_unitaryLevel_iff₂.1 h w⟩
theorem W_ne {w} (h : w ∈ hf.W) : conjPlace E w ≠ w := (hf.spec w).2 (.inl h)
theorem W_cases (hf : Half E) (w) : w ∈ hf.W ∨ conjPlace E w ∈ hf.W ∨ conjPlace E w = w := by
  by_cases h : conjPlace E w = w
  · exact .inr (.inr h)
  · exact ((hf.spec w).1 h).imp_right .inl
theorem finiteAdelicAdjoint_unitary_eq_inv (g : FiniteAdelicUnitaryGroup₄ B C) : dgF C g.1 = g.1⁻¹ := Units.ext (Units.inv_eq_of_mul_eq_one_left g.2).symm
variable (sf : Soft Z A)
include sf
theorem proj_mem_localCongruenceUnits_of_conj {g : FiniteAdelicUnitaryGroup₄ B C} {w} (h : prG C (conjPlace E w) g ∈ LocalCongruenceUnits Z L (conjPlace E w)) : prG C w g ∈ LocalCongruenceUnits Z L w := by
  have := sf.involutionMemCongruenceUnits L _ g.1 h
  rw [cPl_cPl, finiteAdelicAdjoint_unitary_eq_inv, map_inv] at this
  exact inv_mem_iff.1 this
theorem mem_UL_of_local_mem_Jw {g : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ w, w ∈ hf.W ∨ conjPlace E w = w → prG C w g ∈ LocalCongruenceUnits Z L w) : g ∈ UL Z L :=
  mem_unitaryLevel_iff₂.2 fun w => by
    rcases W_cases hf w with a | a | a
    exacts [h w (.inl a), proj_mem_localCongruenceUnits_of_conj sf (h _ (.inl a)), h w (.inr a)]
variable (hf) in
def liftH : FiniteAdelicUnits E B →* FiniteAdelicUnitaryGroup₄ B C := MonoidHom.mk' (lift C hf) fun x y => sf.extW hf _ _ fun w hw => by
  rcases hw with a | a
  · simp [(sf.lift hf _).1 w a]
  · simp [(sf.lift hf _).2 w a]
theorem liftH_apply (x) : liftH hf sf x = lift C hf x := rfl
theorem lift_U {y : FiniteAdelicUnits E B} (h : ∀ w ∈ hf.W, prF w y ∈ LocalCongruenceUnits Z L w) : lift C hf y ∈ UL Z L :=
  mem_UL_of_local_mem_Jw (hf := hf) sf fun w hw => by
    rcases hw with a | a
    · rw [(sf.lift hf _).1 w a]; exact h w a
    · rw [(sf.lift hf _).2 w a]; exact one_mem _
theorem ex_down (hf : Half E) (g : FiniteAdelicUnitaryGroup₄ B C) :
    ∃ y : FiniteAdelicUnits E B, (∀ w ∈ hf.W, prF w y = prG C w g) ∧ ∀ w ∉ hf.W, prF w y = 1 := by
  obtain ⟨L, -⟩ := sf.U_basis _ univ_mem
  obtain ⟨y, hy⟩ := sf.glue L (fun w => if w ∈ hf.W then prG C w g else 1) ((sf.ae L g.1).subset fun w h => by
    by_cases a : w ∈ hf.W
    · simp only [Set.mem_setOf_eq, if_pos a] at h; exact h
    · simp [a] at h)
  exact ⟨y, fun w a => by simp [hy, a], fun w a => by simp [hy, a]⟩
theorem finiteTestFunction_biinvariant {f} (h : Test Z L f) {j} (hj : j ∈ FiniteAdelicCongruenceUnits Z L) (y) :
    finiteAdelicTestFunction Z L hf f (j * y) = finiteAdelicTestFunction Z L hf f y ∧ finiteAdelicTestFunction Z L hf f (y * j) = finiteAdelicTestFunction Z L hf f y := by
  have a := mem_finiteAdelicCongruenceUnits.1 hj
  have b : liftH hf sf j ∈ UL Z L := lift_U sf fun w _ => a w
  simp only [finiteAdelicTestFunction, map_mul, Subgroup.mul_mem_cancel_left _ (a _), Subgroup.mul_mem_cancel_right _ (a _),
    ← liftH_apply sf, h.l _ b, h.r _ b, and_self]
theorem finiteTestFunction_finite_support_cosets {f} (h : Test Z L f) :
    ∃ X : Finset (FiniteAdelicUnits E B), ∀ y, finiteAdelicTestFunction Z L hf f y ≠ 0 → ∃ x ∈ X, x⁻¹ * y ∈ FiniteAdelicCongruenceUnits Z L := by
  obtain ⟨X, hX⟩ := h.fin
  choose d h1 h2 using ex_down sf hf
  refine ⟨X.image d, fun y hy => ?_⟩
  unfold finiteAdelicTestFunction at hy
  split_ifs at hy with c
  · obtain ⟨x, hx, e⟩ := hX _ hy
    refine ⟨_, Finset.mem_image_of_mem d hx, mem_finiteAdelicCongruenceUnits.2 fun w => ?_⟩
    by_cases a : w ∈ hf.W
    · simpa [h1 _ w a, (sf.lift hf _).1 w a] using mem_unitaryLevel_iff₂.1 e w
    · simpa [h2 _ w a] using c w a
  · exact absurd rfl hy
omit sf in
variable (Z L) in
def testFunctionSpace₂ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ℂ) where
  carrier := {f | Test Z L f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨∅, fun _ h => absurd rfl h⟩, fun _ h => absurd rfl h⟩
  add_mem' {a b} h h' := by
    have k : ∀ g, (a + b) g ≠ 0 → a g ≠ 0 ∨ b g ≠ 0 := fun g e => by
      by_contra! t; exact e (by simp [t])
    obtain ⟨X, hX⟩ := h.fin
    obtain ⟨X', hX'⟩ := h'.fin
    refine ⟨fun u hu g => by simp [h.l u hu, h'.l u hu], fun u hu g => by simp [h.r u hu, h'.r u hu],
      ⟨X ∪ X', fun g e => ?_⟩, fun g e => (k g e).elim (h.inert g) (h'.inert g)⟩
    rcases k g e with t | t
    · obtain ⟨x, a, b⟩ := hX g t; exact ⟨x, by simp [a], b⟩
    · obtain ⟨x, a, b⟩ := hX' g t; exact ⟨x, by simp [a], b⟩
  smul_mem' c a h := by
    obtain ⟨X, hX⟩ := h.fin
    exact ⟨fun u hu g => by simp [h.l u hu], fun u hu g => by simp [h.r u hu],
      ⟨X, fun g e => hX g (right_ne_zero_of_mul (show c * a g ≠ 0 from e))⟩, fun g e => h.inert g (right_ne_zero_of_mul (show c * a g ≠ 0 from e))⟩
theorem test_hecke {f} (h : Test Z L f) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : ∀ w, conjPlace E w = w → prG C w g = 1) :
    Test Z L (hk (UL Z L) g f) := by
  have := Z.H.top
  have fi := doubleCoset_finite_of_isOpen_of_isCompact (sf.U_open L) (sf.U_cpt L) g
  obtain ⟨X, hX⟩ := h.fin
  refine ⟨fun u hu y => ?_, fun u hu y => ?_, ⟨Finset.image₂ (fun c x => c.out * x) fi.toFinset X, fun y e => ?_⟩,
    fun y e w hw => ?_⟩
  · unfold hk
    rw [← doubleCosetAverage_mul_left (fun u hu x => by rw [mul_inv_rev, mul_assoc, h.l _ (inv_mem hu)]) hu]
    simp [mul_assoc]
  · simp only [hk, ← mul_assoc, h.r u hu]
  · obtain ⟨c, a, b⟩ := exists_ne_zero_of_doubleCosetAverage_ne_zero e
    obtain ⟨x, hx, t⟩ := hX _ b
    exact ⟨_, Finset.mem_image₂_of_mem (fi.mem_toFinset.2 a) hx, by rwa [mul_inv_rev, mul_assoc]⟩
  · obtain ⟨c, a, b⟩ := exists_ne_zero_of_doubleCosetAverage_ne_zero e
    obtain ⟨u, hu, u', hu', t⟩ := out_eq_mul_mul_of_mem_doubleCoset a
    have := h.inert _ b w hw
    rw [t, map_mul, map_inv, map_mul, map_mul, hg w hw, mul_one] at this
    exact (Subgroup.mul_mem_cancel_left _ (inv_mem (mul_mem (mem_unitaryLevel_iff₂.1 hu w) (mem_unitaryLevel_iff₂.1 hu' w)))).1 this
omit sf in
theorem prG_eq_one_of_mem_Gv_of_conj_fixed {w} (hw : w ∈ hf.W) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (u) (hu : conjPlace E u = u) : prG C u g = 1 :=
  mem_Gv'.1 hg u (by rintro rfl; exact W_ne hw hu) (by rintro rfl; exact W_ne hw (hu.symm.trans (cPl_cPl w)))
theorem test_A {w s} (m) {f} (ok : IsAdmissibleHeckeSequence L hf (S := S) w s) (h : Test Z L f) : Test Z L (s.A (UL Z L) m f) := by
  have k : ∀ i, ∀ f ∈ testFunctionSpace₂ Z L, hk (UL Z L) (s.g i) f ∈ testFunctionSpace₂ Z L ∧ hk (UL Z L) (s.g i)⁻¹ f ∈ testFunctionSpace₂ Z L :=
    fun i f h => ⟨test_hecke sf h (prG_eq_one_of_mem_Gv_of_conj_fixed (ok i).1 (ok i).2.2.2),
      test_hecke sf h (prG_eq_one_of_mem_Gv_of_conj_fixed (ok i).1 (inv_mem (ok i).2.2.2))⟩
  have h' : f ∈ testFunctionSpace₂ Z L := h
  rw [A_eq]
  refine (sub_mem h' (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_) : _ ∈ testFunctionSpace₂ Z L)
  have t := sub_mem (k i f h').1 (Submodule.smul_mem _ (s.ξ i) h')
  exact sub_mem (k i _ t).2 (Submodule.smul_mem _ _ t)
theorem test_f0 {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ} (h : IsAdmissibleType Z L τ) :
    Test Z L (f0 Z L τ) := by
  have := Z.H.top
  have k : ∀ g, f0 Z L τ g ≠ 0 → g ∈ UnitaryLevelSubgroup₂ Z L := fun g e => by
    by_contra t; exact e (if_neg t)
  refine ⟨fun u hu g => ?_, fun u hu g => ?_, ?_, fun g e w hw => (mem_unitaryLevelSubgroup_iff₂.1 (k g e)).2 w (Z.nS hw)⟩
  · simp [f0, h.2 u hu, Subgroup.mul_mem_cancel_left _ (UL_le_US hu)]
  · simp [f0, h.2 u hu, Subgroup.mul_mem_cancel_right _ (UL_le_US hu)]
  · have fi := fin_q (sf.U_open L) Z.H.K_cpt
    refine ⟨fi.toFinset.image Quotient.out, fun g e => ⟨_, Finset.mem_image_of_mem _
      (fi.mem_toFinset.2 ⟨g, (mem_unitaryLevelSubgroup_iff₂.1 (k g e)).1, rfl⟩), QuotientGroup.eq.1 (Quotient.out_eq _)⟩⟩
end Spec
open Spec in
theorem tTest : TestFunctionPropertiesHold := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sf _ _ =>
  ⟨fun _ h => ⟨fun _ hj y => finiteTestFunction_biinvariant sf h hj y, finiteTestFunction_finite_support_cosets sf h⟩, fun _ _ m _ ok h => test_A sf m ok h,
    fun _ _ _ _ h => test_f0 sf h⟩
end UnitaryTraceComparison
end
end
