module
public import Gln.AbcConjecture.NumberFields.Syzygy.LinearSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.Syzygy
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev ratRing (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def ringAway (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev relations (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def fibre (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (relations w).map (readIn k) ⊔ Ideal.span {readIn k u - C ω}

structure Model (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded g (base k)) ∧ Bounded g prim ∧
    (∀ l, BoundedPoly g (eqn l) ∧ BoundedPoly g (num l)) ∧ BoundedPoly g minimal ∧ Bounded g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  lead_pos : 0 < lead
  eqn_monic : ∀ l, (eqn l).Monic
  eqn_root : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ relations w
  minimal_monic : minimal.Monic
  minimal_dvd : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ relations w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ relations w
end

def Generated (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def ModelExists : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Fam g w →
  Nonempty (Model (G g) w)

def Relations : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Fam g w →
  Generated (G g) (relations w)

def Coordinates : Prop := ∀ (E : Based) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.Fam g w → E.Fam g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    Small (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def Member : Prop := ∀ (E : Based) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.Fam g w → E.Fam g v → E.Fam g x → card κ ≤ g →
  (∃ a : κ → ratRing w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, Bounded (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def Kernel : Prop := ∀ (E : Based) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.Fam g w → E.Fam g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, Bounded (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → ringAway N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → ringAway N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def SmoothAway : Prop := ∀ (E : Based) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.Fam g w → E.Fam g z → Algebra.FormallySmooth (ratRing w) (Algebra.adjoin (ratRing w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (ringAway N w) (Algebra.adjoin (ringAway N w) (Set.range z))

def IrreducibleAway : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → BoundedPoly g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def PrimeAway : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.Fam g w → Bounded g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ relations w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (fibre w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (fibre w u ω).IsPrime ∧
    ∀ h, Bounded g h → h ∉ relations w → readIn k h ∉ fibre w u ω ∧ ∀ h', Bounded g h' →
      (∀ x ∈ ratRing w, aeval w h' * x / aeval w h ∈ ratRing w → x / aeval w h ∈ ratRing w) →
        ∀ x, readIn k h' * x ∈ fibre w u ω ⊔ Ideal.span {readIn k h} → x ∈ fibre w u ω ⊔ Ideal.span {readIn k h}

def Closure : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Fam g w →
  ∃ z : Fin (G g) → E.K, E.Fam (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (ratRing w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (ratRing w) x → x ∈ Submodule.span (ratRing w) (Set.range z)

section Orders
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def IsDivisorialSubmodule (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def radicalIn (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def multipliers (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end Orders

def ForOrders (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def TraceRadical : Prop := ForOrders fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ radicalIn O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def MultipliersGrow : Prop := ForOrders fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = multipliers (radicalIn O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (IsDivisorialSubmodule O.toSubmodule → IsDivisorialSubmodule O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def ChainShort : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, IsDivisorialSubmodule (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def OrderStep : Prop := ∀ (E : Based) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.Fam g z → Bounded g D → D ≠ 0 → (O : Set E.K) = Submodule.span (ratRing E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (ratRing E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.Fam (G g) z' ∧ (Submodule.span (ratRing E.y) (Set.range z') : Set E.K) =
    multipliers {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def Rings : Prop := Relations G ∧ Member G ∧ Kernel G ∧ SmoothAway G ∧ PrimeAway G ∧ Closure G

def Sizes : Prop := Size.Laws G ∧ Size.Normalisation G

def NormalisationSmall : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.Fam g c → E.Fam g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.Fam (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def PrimitiveLinear : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.Fam g c → E.Fam g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def PolyOfSize : Prop := ∀ (E : Based) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  AlgOfSize g E.y (aeval E.y q) → Bounded (G g) q

def NormalisationSmallOf : Prop := ∀ G G', Jump 1 G G' → Size.AddMul G → Size.DependentOver G → NormalisationSmall G'
def PrimitiveLinearOf : Prop := ∀ G G', Lift G G' → Size.Rational G → Size.DependentOver G → PrimitiveLinear G'
def PolyOfSizeOf : Prop := ∀ G G', Lift G G' → PolyOfSize G'
def ModelExistsOf : Prop := ∀ G G', Lift G G' → Sizes G → NormalisationSmall G → PrimitiveLinear G → PolyOfSize G →
  ModelExists G'
def RelationsOf : Prop := ∀ G G', Lift G G' → Linear G → ModelExists G → Relations G'
def CoordinatesOf : Prop := ∀ G G', Lift G G' → Sizes G → Coordinates G'
def MemberOf : Prop := ∀ G G', Lift G G' → Linear G → Relations G → Coordinates G → Member G'
def KernelOf : Prop := ∀ G G', Lift G G' → Linear G → Relations G → Coordinates G → Kernel G'
def SmoothAwayOf : Prop := ∀ G G', Lift G G' → Linear G → Relations G → SmoothAway G'
def IrreducibleAwayOf : Prop := ∀ G G', Lift G G' → NoZero G → IrreducibleAway G'
def PrimeAwayOf : Prop := ∀ G G', Lift G G' → Sizes G → Linear G → ModelExists G → Relations G → Member G →
  IrreducibleAway G → PrimeAway G'
def OrderStepOf : Prop := TraceRadical → ∀ G G', Lift G G' → Sizes G → Kernel G → OrderStep G'
def ClosureOf : Prop := MultipliersGrow → ChainShort → ∀ G G', Jump 1 G G' → Sizes G → ModelExists G → OrderStep G →
  Closure G'

def iteratedJumpBound : ℕ → ℕ := jump^[6] fun b => (b + 2) ^ (b + 2)

def AlgebraicFunctionRingBounds : Prop := HermannDegreeBound ∧ Good iteratedJumpBound ∧ Computable iteratedJumpBound ∧ (∀ g, iteratedJumpBound g ≤ ack 11 (g + 5)) ∧
  From iteratedJumpBound fun G => Sizes G ∧ Linear G ∧ Rings G

end AbcNumberFields.Syzygy
