import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.SatakeSystemBackground (ten)
open scoped Classical ComplexConjugate

set_option linter.dupNamespace false
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] {m : ℕ}

def Allowed (𝒢 : FieldClass) (P : Isobaric E) : Prop := 𝒢 E ∨ P.rank = 1
def torus (ζ z : ℂ) : ℂ := exp (conj z * ζ - z * conj ζ)
def IsNumber (w : WeilReal) (u : ℂ) : Prop := w.1.val = (u : Quaternion ℝ)
def IsCharacter {Γ : Type} [Group Γ] [TopologicalSpace Γ] (d : ℕ) (f : Γ → ℂ) : Prop := ∃ ρ : UnitaryRep Γ d, ∀ g, (ρ g).val.trace = f g

section
variable (Γ : Type) [Group Γ] {ι : Type} (X : ι → Type) [∀ i, MulAction Γ (X i)] (n : ι → ℕ)
abbrev Hat : Type := ∀ i, X i → ComplexUnitaryGroup₂ (n i)
def shift : Γ →* MulAut (Hat X n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by simp, fun U => by simp⟩, fun _ _ => rfl⟩
  map_one' := MulEquiv.ext fun U => funext₂ fun i x => by simp
  map_mul' σ τ := MulEquiv.ext fun U => funext₂ fun i x => by simp [mul_smul]
abbrev Wreath : Type := Hat X n ⋊[shift Γ X n] Γ
variable {Γ X n}
def cycleTrace (G : Wreath Γ X n) (i : ι) (x : X i) (k : ℕ) : ℂ := ((G ^ k).left i x).val.trace
def IsContinuous (r : Wreath Γ X n →* ComplexUnitaryGroup₂ m) : Prop := Continuous fun U : Hat X n => r (SemidirectProduct.inl U)
end

def ActsAs (Q : Pl N) (a : ℕ) (σ : Gal(N/K)) : Prop := ∀ x : 𝓞 N, σ • x - x ^ a ∈ Q.asIdeal
def below (φ : E →+* N) (Q : Pl N) : Pl E := letI := φ.toAlgebra; Q.under (𝓞 E)

variable (K N) in
structure Datum : Type 1 where
  ι : Type
  [fin : Fintype ι]
  E : ι → Type
  [field : ∀ i, Field (E i)]
  [numberField : ∀ i, NumberField (E i)]
  X : ι → Type
  [finX : ∀ i, Fintype (X i)]
  [act : ∀ i, MulAction Gal(N/K) (X i)]
  em : ∀ i, X i → E i →+* N
  equivariant : ∀ i (σ : Gal(N/K)) x y, em i (σ • x) y = σ (em i x y)
  P : ∀ i, Isobaric (E i)
  n : ι → ℕ
  rank : ∀ i, (P i).rank = n i
attribute [instance] Datum.fin Datum.field Datum.numberField Datum.finX Datum.act

namespace Datum
variable (D : Datum K N)
abbrev L : Type := Wreath Gal(N/K) D.X D.n
def Unramified (Q : Pl N) (a : ∀ i, D.X i → Multiset ℂ) : Prop := ∀ i x, Satake (D.P i) (below (D.em i x) Q) (a i x)
def IsClass (Q : Pl N) (a : ∀ i, D.X i → Multiset ℂ) (j : ℕ) (G : D.L) : Prop := ActsAs Q ((Q.under (𝓞 K)).asIdeal.absNorm ^ j) G.right ∧
  ∀ i (x : D.X i) (k e : ℕ), G.right ^ k • x = x → (Q.under (𝓞 K)).asIdeal.absNorm ^ (j * k) = (below (D.em i x) Q).asIdeal.absNorm ^ e → cycleTrace G i x k = powerSum e (a i x)
structure Classes : Prop where
  ex (Q a j) (σ : Gal(N/K)) : D.Unramified Q a → ActsAs Q ((Q.under (𝓞 K)).asIdeal.absNorm ^ j) σ → ∃ G, D.IsClass Q a j G ∧ G.right = σ
  conjugate (Q a j G G') : D.Unramified Q a → D.IsClass Q a j G → D.IsClass Q a j G' → G.right = G'.right → IsConj G G'
  pow (Q a j G) (k : ℕ) : D.IsClass Q a j G → D.IsClass Q a (j * k) (G ^ k)
  ae : ∀ᶠ v : Pl K in cofinite, ∀ Q : Pl N, Q.under (𝓞 K) = v → D.Unramified Q (fun i x => (D.P i).roots (below (D.em i x) Q)) ∧ ∀ τ : Gal(N/K), ActsAs Q 1 τ → τ = 1
def IsLift (r : D.L →* ComplexUnitaryGroup₂ m) (Y : Isobaric K) : Prop := ∀ Q a G, D.Unramified Q a → D.IsClass Q a 1 G → ∀ b, Satake Y (Q.under (𝓞 K)) b ↔
  b = unitaryMatrixEigenvalues (r G) ∧ ∀ τ : Gal(N/K), ActsAs Q 1 τ → r (SemidirectProduct.inr τ) = 1
structure Lifted (r : D.L →* ComplexUnitaryGroup₂ m) (Y : Isobaric K) : Prop where
  rank : Y.rank = m
  factor (Q a) (j : ℕ) (A : Finset Gal(N/K)) (G : Gal(N/K) → D.L) : D.Unramified Q a → 0 < j → (∀ σ, σ ∈ A ↔ ActsAs Q ((Q.under (𝓞 K)).asIdeal.absNorm ^ j) σ) →
    (∀ σ ∈ A, D.IsClass Q a j (G σ) ∧ (G σ).right = σ) → A.card * powerSum j (Y.roots (Q.under (𝓞 K))) = ∑ σ ∈ A, (r (G σ)).val.trace
  infinite (τ : N →+* ℂ) (ζ : ℂ) : ∃ U : Hat D.X D.n, (∀ i x, unitaryMatrixEigenvalues (U i x) = ((D.P i).exponents (τ.comp (D.em i x))).map (torus ζ)) ∧
    unitaryMatrixEigenvalues (r (SemidirectProduct.inl U)) = (Y.exponents (τ.comp (algebraMap K N))).map (torus ζ)
structure Poles (Γ : Subgroup D.L) (z : ℝ → D.L) (g : Pl K → Γ) : Prop where
  line : (∀ y y', z (y + y') = z y * z y') ∧ ∀ y, ∀ h ∈ Γ, Commute (z y) h
  topology : IsCompact ((fun h : D.L => (h.left, h.right)) '' Γ) ∧ Continuous fun y => ((z y).left, (z y).right)
  law (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) : IsContinuous r → PrimeSum (fun v => (r (g v)).val.trace) fun x => (fixedDim fun h : Γ => (r h).val : ℕ) * x
  poles (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) (Y) : IsContinuous r → D.IsLift r Y → (∀ᶠ v in cofinite, unitaryMatrixEigenvalues (r (z (Real.log (q v)) * g v)) = Y.roots v) ∧
    ∀ u, Y.isobaricPoleOrder u = Set.finrank ℂ {x : Fin m → ℂ | (∀ h ∈ Γ, (r h).val *ᵥ x = x) ∧ ∀ y, (r (z y)).val *ᵥ x = expImaginaryMul₂ u y • x}
def IsValue (L : Langlands) (ε : N →+* Qbar) (z : L.Z) (G : D.L) : Prop := (∀ a, ε (G.right a) = L.gal z (ε a)) ∧
  ∀ i (x : D.X i) (k : ℕ), G.right ^ k • x = x → cycleTrace G i x k = L.χ (ε.comp (D.em i x)) (D.P i) (z ^ k)
end Datum

section
variable [Algebra K E]
def IsTensorInduction (P : Isobaric E) (Q : Isobaric K) : Prop := Q.rank = P.rank ^ Module.finrank K E ∧ (∀ v, UnramifiedOver P v → Q.conductor v = 0 ∧ ∀ j : ℕ,
    powerSum j (Q.roots v) = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v},
      powerSum (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (P.roots w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) ∧
  ∀ τ ζ, ((Q.exponents τ).map (torus ζ)).sum = ∏ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, ((P.exponents τ').map (torus ζ)).sum
def IsAsai (c : Gal(E/K)) (s : ℂ) (P : Isobaric E) (Q : Isobaric K) : Prop := Q.rank = P.rank ^ 2 ∧ (∀ w a, Satake P w a →
    (∀ (w' : Pl E) a', w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → Satake P w' a' → Satake Q (w.under (𝓞 K)) (ten a a')) ∧
    (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Satake Q (w.under (𝓞 K)) (a.map (s * ·) + (exterior 2 a).bind (Polynomial.nthRoots 2))) ∧
    (w.asIdeal.ramificationIdx (𝓞 K) = 2 → Q.roots (w.under (𝓞 K)) = exterior 2 a + if s = 1 then a.map (· ^ 2) else 0)) ∧
  ∀ τ : E →+* ℂ, Q.exponents (τ.comp (algebraMap K E)) = (P.exponents τ).bind fun z => (P.exponents (τ.comp (c : E →+* E))).map (z + ·)
end
def Representatives {X : Type} (φ : X → X) (A : Set X) (T : Finset X) : Prop := ↑T ⊆ A ∧ ∀ x ∈ A, ∃! y, y ∈ T ∧ ∃ k : ℕ, φ^[k] y = x
def move (L : Langlands) (z : L.Z) (ε : E →+* Qbar) : E →+* Qbar := (L.gal z : Qbar →+* Qbar).comp ε

section
variable {s : ℕ} (π : Fin s → CuspidalRep K)
variable (N) in
abbrev ComplexGroup : Type := (∀ i, GL (Fin (π i).n) ℂ) × Gal(N/K)
variable {π}
def IsClass (v : Pl K) (c : ComplexGroup N π) : Prop := (∀ i, ∃ α : Fin (π i).n → ℂ, Finset.univ.val.map α = (π i).roots v ∧ IsConj (diagonal α) (c.1 i).val) ∧
  ∃ w : Ideal (𝓞 N), w.IsPrime ∧ w.LiesOver v.asIdeal ∧ ∀ x : 𝓞 N, c.2 • x - x ^ v.asIdeal.absNorm ∈ w
def IsTransfer (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) (Q : Isobaric K) : Prop :=
  Q.rank = m ∧ ∀ᶠ v in cofinite, (∃ c : ComplexGroup N π, IsClass v c) ∧ ∀ c, IsClass v c → (r c).val.charpoly.roots = Q.roots v
def IsJointParameter (L : Langlands) (ε : N →+* Qbar) (φ : L.sub (ε.comp (algebraMap K N)) →ₜ* ComplexGroup N π) : Prop := ∀ z,
  (∀ i, ((φ z).1 i).val ∈ unitaryGroup (Fin (π i).n) ℂ ∧ ((φ z).1 i).val.trace = L.χ (ε.comp (algebraMap K N)) {π i} z) ∧ ∀ a, ε ((φ z).2 a) = L.gal z (ε a)
end
structure ObeysRiemann (S : Finset (Pl K)) (U : Pl K → GL (Fin m) ℂ) (L : ℂ → ℂ) : Prop where
  euler (s : ℂ) : 1 < s.re → HasProd (fun v : {v // v ∉ S} => (1 - (v.1.asIdeal.absNorm : ℂ) ^ (-s) • (U v).val).det⁻¹) (L s)
  meromorphic : Meromorphic L
  analytic (s : ℂ) : 0 < s.re → s.re ≠ 1 → AnalyticAt ℂ L s
  zeros (s : ℂ) : 0 < s.re → 0 < meromorphicOrderAt L s → s.re = 1 / 2
def Normalised (π : CuspidalRep K) : Prop := ∀ φ ∈ π.vectors, ∀ (z : (Ad K)ˣ) (t : ℝ), 0 < t →
  InfiniteAdeleRing.ringEquiv_mixedSpace K z.val.1 = algebraMap ℝ _ t → z.val.2 = 1 → ∀ g, φ (blockScalarDiagonal π.n z * g) = φ g
def IsFrobenius (L : Langlands) (ε : K →+* Qbar) (v : Pl K) (z : L.sub ε) : Prop := ∃ (p : ℕ) (_ : Fact p.Prime) (x : L.Z) (g : WeilDeligne p),
  L.IsPlace (move L x ε) p v ∧ HasDegree v g 1 ∧ x * z.val * x⁻¹ = L.fin p g
def tensorPower {n : ℕ} (j : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin j → Fin n) (Fin j → Fin n) ℂ := of fun a b => ∏ i, A (a i) (b i)
structure IsSatoTate (π : CuspidalRep K) (Γ : Subgroup (ComplexUnitaryGroup₂ π.n)) : Prop where
  compact : CompactSpace Γ
  law [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (Φ : Multiset ℂ → ℂ) :
    (Continuous fun α : Fin π.n → ℂ => Φ (Finset.univ.val.map α)) →
      Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, Φ (π.roots v)) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 (∫ g, Φ (unitaryMatrixEigenvalues g.val) ∂μ))
  moments (j l : ℕ) : PrimeSum (fun v => (π.roots v).sum ^ j * conj (π.roots v).sum ^ l) fun x =>
    (Set.finrank ℂ {T : Matrix (Fin l → Fin π.n) (Fin j → Fin π.n) ℂ | ∀ g ∈ Γ, T * tensorPower j g.val = tensorPower l g.val * T} : ℕ) * x
structure IsLine (L : Langlands) (pos : L.Z → ℝ) (real : ℝ → L.Z) : Prop where
  continuous : Continuous pos ∧ Continuous real
  hom : (∀ z z', pos (z * z') = pos z + pos z') ∧ ∀ t t', real (t + t') = real t * real t'
  central (t z) : Commute (real t) z
  onLine (t) : pos (real t) = t ∧ L.gal (real t) = 1
  fin (p : ℕ) [Fact p.Prime] (g) : pos (L.fin p g) = g.1.val.2.toAdd * Real.log p
  inf (w) : pos (L.inf w) = logNorm w

section
variable {p : ℕ} [Fact p.Prime]
def fixing (t : K →+* PadicAlgCl p) : Subgroup (WeilDeligne p) :=
  (⨅ a, MulAction.stabilizer (PadicGaloisGroup p) (t a)).comap ((MonoidHom.fst _ _).comp ((Weil p).subtype.comp (MonoidHom.fst _ _)))
def PlaceOf (t : K →+* PadicAlgCl p) (v : Pl K) : Prop := ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖t x‖ < 1
def HasFactor (t : K →+* PadicAlgCl p) (v : Pl K) (F : WeilDeligne p → ℂ) (β : Multiset ℂ) : Prop :=
  ∃ b : Multiset (ℂ × ℕ), (∀ y ∈ b, ‖y.1‖ = 1) ∧ (β = b.map fun y : ℂ × ℕ => y.1 * ((q v ^ (-(y.2 : ℝ) / 2) : ℝ) : ℂ)) ∧
    ∀ g ∈ fixing t, ∀ j, HasDegree v g j → 0 < j → mean (inertia p ⊓ (fixing t).comap (MonoidHom.inl _ _)) (fun τ => F (g * (τ, 1))) =
      (b.map fun y => y.1 ^ j * (((Polynomial.Chebyshev.U ℝ y.2).eval g.2.val.re : ℝ) : ℂ)).sum
end
abbrev Family : Type 1 := ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime], (F →+* PadicAlgCl p) → Isobaric F → WeilDeligne p → ℂ
variable (K) in
def GivesFactors (R : Family) : Prop := ∀ (p : ℕ) [Fact p.Prime] (t : K →+* PadicAlgCl p) (P : Isobaric K),
  (IsCharacter P.rank fun g : fixing t => R t P g) ∧ ∀ v, PlaceOf t v → HasFactor t v (R t P) (P.roots v)
variable (K) in
structure IsLocal (R : Family) : Prop where
  factors : GivesFactors K R
  mul (P Q : Isobaric K) (p : ℕ) [Fact p.Prime] (t : K →+* PadicAlgCl p) : ∀ g ∈ fixing t, R t (tensor P Q) g = R t P g * R t Q g
  zeta (F : Type) [Field F] [NumberField F] [Algebra K F] (p : ℕ) [Fact p.Prime] (t : K →+* PadicAlgCl p) : ∀ g ∈ fixing t,
    R t (induce K (one F)) g = (Finset.univ.filter fun t' : F →+* PadicAlgCl p => t'.comp (algebraMap K F) = t ∧ g ∈ fixing t').card
def IsLocalSystem (R : Family) : Prop := ∀ (k : Type) [Field k] [NumberField k], GivesFactors k R ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
  (p : ℕ) [Fact p.Prime] (t : F →+* PadicAlgCl p) (P : Isobaric k), ∀ g ∈ fixing t, R t (baseChange F P) g = R (t.comp (algebraMap k F)) P g
variable (K) in
def Restricts (L : Langlands) (R : Family) : Prop := ∀ (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (P : Isobaric K),
  ∀ g ∈ fixing ((L.padic p).comp ε), R ((L.padic p).comp ε) P g = L.χ ε P (L.fin p g)
structure IsArchimedean (A : (K →+* ℂ) → Isobaric K → WeilReal → ℂ) : Prop where
  real (τ P) : ComplexEmbedding.IsReal τ → IsCharacter P.rank (A τ P)
  off (τ P w) : ¬ ComplexEmbedding.IsReal τ → phase w = 0 → A τ P w = 0
  exponents (τ P w ζ) : IsNumber w (exp ζ) → A τ P w = ((P.exponents τ).map (torus ζ)).sum
  gamma (P) : ∃ μ T Λ, IsCompletion P μ T Λ ∧ HasShifts (∑ τ, A τ P) μ
  twist (τ P) (η : CuspidalRep K) : η.n = 1 → (∀ v, η.conductor v = 0) → A τ (tensor P {η}) = A τ P * A τ {η}

structure Characters (L : Langlands) (ε : E →+* Qbar) : Prop where
  parameter (P : Isobaric E) : P.rank = 1 → ∃ ρ : UnitaryRep (L.sub ε) 1, L.IsParameter ε P ρ
  automorphic (ρ : UnitaryRep (L.sub ε) 1) : ∃! P : Isobaric E, P.rank = 1 ∧ L.IsParameter ε P ρ
  off (P : Isobaric E) : P.rank = 1 → ∀ z ∉ L.sub ε, L.χ ε P z = 0
  moved (P : Isobaric E) (x z : L.Z) : P.rank = 1 → L.χ (move L x ε) P (x * z * x⁻¹) = L.χ ε P z
  unramified (P : Isobaric E) (p : ℕ) [Fact p.Prime] (v a g j) : P.rank = 1 → L.IsPlace ε p v → Satake P v a → L.fin p g ∈ L.sub ε → HasDegree v g j →
    L.χ ε P (L.fin p g) = powerSum j a
  factor (P : Isobaric E) (p : ℕ) [Fact p.Prime] (v) : P.rank = 1 → L.IsPlace ε p v → HasFactor ((L.padic p).comp ε) v (fun g => L.χ ε P (L.fin p g)) (P.roots v)
  exponents (P : Isobaric E) (w ζ) : P.rank = 1 → IsNumber w (exp ζ) → L.χ ε P (L.inf w) = ((P.exponents (L.complex.comp ε)).map (torus ζ)).sum

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  classes (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) : (∀ i, Allowed 𝒢 (D.P i)) → D.Classes
  lift (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) : (∀ i, Allowed 𝒢 (D.P i)) → IsContinuous r →
    (∃! Y, D.IsLift r Y) ∧ ∀ Y, D.IsLift r Y → D.Lifted r Y
  poles (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) : (∀ i, Allowed 𝒢 (D.P i)) → ∃ Γ z g, D.Poles Γ z g
  transfer (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (s m : ℕ) (π : Fin s → CuspidalRep K) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) : ∃! Q, IsTransfer r Q
  incomplete (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (s m : ℕ) (π : Fin s → CuspidalRep K) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) (S : Finset (Pl K))
    (c : Pl K → ComplexGroup N π) : (∀ v ∉ S, (∀ i, (π i).conductor v = 0) ∧ IsClass v (c v)) → ∃ L, ObeysRiemann S (fun v => r (c v)) L
  induction (F : Type) [Field F] [NumberField F] [Algebra K F] (P : Isobaric F) : P.rank = 1 → (induce K P).roots = inducedRoots K P

structure Shape (L : Langlands) : Prop where
  finite (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) :
    (Set.range ρ).Finite ↔ ∀ (x : L.Z) (w : WeilReal) (z : L.sub ε), phase w ≠ 0 → x * z.val * x⁻¹ = L.inf w → ρ z = 1
  frobenius (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (v : Pl F) : ∃ z, IsFrobenius L ε v z
  characters (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) : Characters L ε

structure Group (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  conjugate (ε : K →+* Qbar) (P : Isobaric K) (d : ℕ) (ρ ρ' : UnitaryRep (L.sub ε) d) : L.IsParameter ε P ρ → L.IsParameter ε P ρ' → ∃ U, ∀ z, ρ' z = U * ρ z * U⁻¹
  finite : (∃ R : Family, IsLocal K R) ∧ ∀ R : Family, IsLocal K R → Restricts K L R
  infinite : (∃ A, IsArchimedean (K := K) A) ∧ ∀ A, IsArchimedean A → ∀ (ε : K →+* Qbar) P w, A (L.complex.comp ε) P w = L.χ ε P (L.inf w)
  eigenvalues (ε : K →+* Qbar) (P : Isobaric K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) (x : L.Z) (w ζ) (z : L.sub ε) : L.IsParameter ε P ρ → IsNumber w (exp ζ) →
    x * z.val * x⁻¹ = L.inf w → unitaryMatrixEigenvalues (ρ z) = (P.exponents (L.complex.comp (move L x ε))).map (torus ζ)
  weights (P : Isobaric K) (a : ℕ) : (∀ ε : K →+* Qbar, ∃ h : Fin P.rank → ℕ, (∀ i, h i ≤ a) ∧ ∀ w u, IsNumber w u →
    (‖u‖ : ℂ) ^ a * L.χ ε P (L.inf w) = ∑ i, u ^ h i * conj u ^ (a - h i)) ↔ ∀ τ, ∀ z ∈ P.exponents τ, ∃ h : ℕ, h ≤ a ∧ z = (h : ℂ) - (a : ℂ) / 2
  line : ∃ pos real, IsLine L pos real ∧ ∀ (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar), 𝒢 F →
    (∀ (π : CuspidalRep F) (ρ : UnitaryRep (L.sub ε) π.n), L.IsParameter ε {π} ρ → (Normalised π ↔ ∀ (z : L.sub ε) t, z.val = real t → ρ z = 1)) ∧
    ∀ (P : Isobaric F) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) (u : ℝ), L.IsParameter ε P ρ → P.isobaricPoleOrder u = Set.finrank ℂ {x : Fin d → ℂ | ∀ z, (ρ z).val *ᵥ x = expImaginaryMul₂ u (pos z.val) • x}
  satoTate (ε : K →+* Qbar) (π : CuspidalRep K) (ρ : UnitaryRep (L.sub ε) π.n) : L.IsParameter ε {π} ρ → Normalised π → IsSatoTate π ρ.range
  joint (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (ε : N →+* Qbar) (s : ℕ) (π : Fin s → CuspidalRep K) :
    (∃ φ, IsJointParameter (π := π) L ε φ) ∧ ∀ φ, IsJointParameter (π := π) L ε φ →
      (∀ (m : ℕ) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) Q, IsTransfer r Q → (∀ z, L.χ (ε.comp (algebraMap K N)) Q z.val = (r (φ z)).val.trace) ∧
        (Q.card = 1 ↔ Simple fun z => (r (φ z)).val) ∧ Q.isobaricPoleOrder 0 = fixedDim fun z => (r (φ z)).val) ∧
      ((∀ i, Normalised (π i)) → CompactSpace φ.range ∧ ∀ g : Pl K → φ.range, (∀ᶠ v in cofinite, ∃ z, IsFrobenius L _ v z ∧ φ z = g v) → Equidistributed g)
  lift (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (ε : N →+* Qbar) : (∀ i, Allowed 𝒢 (D.P i)) →
    (∃ l : L.sub (ε.comp (algebraMap K N)) →* D.L, (Continuous fun z => (l z).left) ∧ (Continuous fun z => (l z).right) ∧ ∀ z, D.IsValue L ε z.val (l z)) ∧
    ∀ (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) Y z G, IsContinuous r → D.IsLift r Y → D.IsValue L ε z G → L.χ (ε.comp (algebraMap K N)) Y z = (r G).val.trace
  absolute [Algebra K Qbar] (s : ℕ) (F : Fin s → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, Algebra K (F i)] (P : ∀ i, Isobaric (F i)) : (∀ i, Allowed 𝒢 (P i)) →
    ∃ l : L.sub (algebraMap K Qbar) →* LGroup K Qbar F fun i => (P i).rank, (Continuous fun z => (l z).left) ∧ (Continuous fun z => (l z).right) ∧
      (∀ z a, (l z).right a = L.gal z.val a) ∧ (∀ z i (x : F i →ₐ[K] Qbar), z.val ∈ L.sub x.toRingHom → ((l z).left i x).val.trace = L.χ x.toRingHom (P i) z.val) ∧
      ∀ (m : ℕ) (r : LGroup K Qbar F (fun i => (P i).rank) →* ComplexUnitaryGroup₂ m), (Continuous fun a : (∀ i, (F i →ₐ[K] Qbar) → ComplexUnitaryGroup₂ (P i).rank) × Gal(Qbar/K) => r ⟨a.1, a.2⟩) →
        ∃! Q : Isobaric K, Q.rank = m ∧ ∀ z, L.χ (algebraMap K Qbar) Q z.val = (r (l z)).val.trace
  tensorInduction (F : Type) [Field F] [NumberField F] [Algebra K F] (P : Isobaric F) : Allowed 𝒢 P → ∃ Q : Isobaric K, IsTensorInduction P Q ∧
    ∀ (ε : K →+* Qbar), ∀ z ∈ L.sub ε, ∀ T : Finset (F →+* Qbar), Representatives (move L z) {ε' | ε'.comp (algebraMap K F) = ε} T →
      L.χ ε Q z = ∏ ε' ∈ T, L.χ ε' P (z ^ Function.minimalPeriod (move L z) ε')
  asai (F : Type) [Field F] [NumberField F] [Algebra K F] (c : Gal(F/K)) (P : Isobaric F) (s : ℂ) : Module.finrank K F = 2 → c ≠ 1 → Allowed 𝒢 P → s = 1 ∨ s = -1 →
    ∃ Q : Isobaric K, IsAsai c s P Q ∧ ∀ (ε : F →+* Qbar), ∀ z ∈ L.sub (ε.comp (algebraMap K F)), L.χ (ε.comp (algebraMap K F)) Q z =
      if z ∈ L.sub ε then L.χ ε P z * L.χ (ε.comp (c : F →+* F)) P z else s * L.χ ε P (z ^ 2)
  induction (F : Type) [Field F] [NumberField F] [Algebra K F] (ε : K →+* Qbar) (P : Isobaric F) : P.rank = 1 →
    L.χ ε (induce K P) = ∑ ε' : F →+* Qbar with ε'.comp (algebraMap K F) = ε, L.χ ε' P

structure GroupOnTransfers (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  finite : (∃ R : Family, IsLocalSystem R) ∧ ∀ R : Family, IsLocalSystem R → Restricts K L R
  others (L' : Langlands) (ε ε' : K →+* Qbar) (P : Isobaric K) : (∀ (F : Type) [Field F] [NumberField F], L'.Laws F) →
    (∀ (p : ℕ) [Fact p.Prime] g, (L'.padic p).comp ε' = (L.padic p).comp ε → L'.χ ε' P (L'.fin p g) = L.χ ε P (L.fin p g)) ∧
    ∀ w, L'.complex.comp ε' = L.complex.comp ε → L'.χ ε' P (L'.inf w) = L.χ ε P (L.inf w)

end GeneralLinearForms.MainStatements₂.Group
