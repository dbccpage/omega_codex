import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.AdelicHecke
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial

namespace DefiniteUnitaryGroup

def IsPrd (m : ℕ) (R : Type) {A : Type} [CommRing R] [Ring A] [Algebra R A] [Module.Free R A]
    [Module.Finite R A] (x : A) (q : R[X]) : Prop :=
  q.Monic ∧ q ^ m = (LinearMap.mulLeft R x).charpoly

open Classical in
noncomputable def reducedNorm₂ (m : ℕ) (R : Type) {A : Type} [CommRing R] [Ring A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (x : A) : R :=
  if h : ∃ q, IsPrd m R x q then (-1) ^ m * (Classical.choose h).coeff 0 else 0

section
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

abbrev Ew (w : Pl E) : Type := w.adicCompletion E

structure Conj (A : Type) [CommRing A] [Algebra E A] where
  c : A ≃+* A
  invol : ∀ x, c (c x) = x
  ext : ∀ a : E, c (algebraMap E A a) = algebraMap E A (star a)

variable {E}
def adc (C : AdConj E) : Conj E (Ad E) := ⟨C.c, C.invol, C.ext⟩

noncomputable def ev (w : Pl E) : Ad E →ₐ[E] Ew E w where
  toFun x := x w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B]

noncomputable scoped instance baseChangeTopology (A : Type) [CommRing A] [Algebra E A] [TopologicalSpace A] :
    TopologicalSpace (A ⊗[E] B) := moduleTopology A _

variable {A : Type} [CommRing A] [Algebra E A]

noncomputable def dag (c : Conj E A) : A ⊗[E] B →ₛₗ[starRingEnd E] A ⊗[E] B :=
  TensorProduct.map
    { toFun := c.c, map_add' := map_add c.c
      map_smul' := fun a x => by simp [Algebra.smul_def, c.ext, starRingEnd_apply] }
    { toFun := star, map_add' := star_add, map_smul' := fun a x => star_smul a x }

theorem dagger_tmul₂ (c : Conj E A) (a : A) (b : B) : dag B c (a ⊗ₜ b) = c.c a ⊗ₜ star b := rfl

theorem adjointInvolution_mul (c : Conj E A) (x y : A ⊗[E] B) : dag B c (x * y) = dag B c y * dag B c x := by
  induction x with
  | add x x' h h' => simp [add_mul, mul_add, h, h']
  | tmul a b =>
    induction y with
    | add y y' h h' => simp [add_mul, mul_add, h, h']
    | tmul a' b' => simp [dagger_tmul₂, mul_comm]

theorem dagger_one (c : Conj E A) : dag B c 1 = 1 := by
  simp [Algebra.TensorProduct.one_def, dagger_tmul₂]

noncomputable def U (c : Conj E A) : Subgroup (A ⊗[E] B)ˣ where
  carrier := {g | dag B c g * g = 1}
  one_mem' := by simp [dagger_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, adjointInvolution_mul] at *
    rw [mul_assoc, ← mul_assoc (dag B c g), hg, one_mul, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have h : dag B c g = (g⁻¹ : (A ⊗[E] B)ˣ) := (Units.inv_eq_of_mul_eq_one_left hg).symm
    rw [← h, ← adjointInvolution_mul, h, Units.mul_inv, dagger_one]

abbrev FiniteAdelicUnitaryGroup₄ (C : AdConj E) : Type := U B (adc C)

abbrev LocalAlgebraAt (w : Pl E) : Type := Ew E w ⊗[E] B

noncomputable def pr (w : Pl E) : Ad E ⊗[E] B →ₐ[E] LocalAlgebraAt B w :=
  Algebra.TensorProduct.map (ev w) (AlgHom.id E B)

variable {B}
noncomputable def prG (C : AdConj E) (w : Pl E) : FiniteAdelicUnitaryGroup₄ B C →* (LocalAlgebraAt B w)ˣ :=
  (Units.map (pr B w).toRingHom.toMonoidHom).comp (U B (adc C)).subtype

variable (B)
noncomputable def LocalUnitarySubgroup₂ (C : AdConj E) (w : Pl E) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  ⨅ u ∈ {u : Pl E | u ≠ w ∧ u ≠ conjPlace E w}, (prG C u).ker

noncomputable def RationalPoints (C : AdConj E) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  ((Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom).range).subgroupOf _

noncomputable def ordOf {n : ℕ} {w : Pl E} (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) :
    Set (LocalAlgebraAt B w) := {x | ∀ i j, Valued.v (ψ x i j) ≤ 1}

def Hyp (n : ℕ) (C : AdConj E) (w : Pl E) (H : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
    (∀ x, pr B w x ∈ ordOf B ψ → pr B w (dag B (adc C) x) ∈ ordOf B ψ) ∧
    ∀ g, g ∈ H ↔ g ∈ LocalUnitarySubgroup₂ B C w ∧ (prG C w g : LocalAlgebraAt B w) ∈ ordOf B ψ

def IsQuasiSplitAt (n : ℕ) (C : AdConj E) (w : Pl E) : Prop :=
  ∃ I : Fin (n + 1) → Submodule (Ew E w) (LocalAlgebraAt B w), Monotone I ∧
    (∀ i, Module.finrank (Ew E w) (I i) = n * i) ∧ (∀ i, ∀ x ∈ I i, ∀ y, x * y ∈ I i) ∧
    ∀ i x y, pr B w x ∈ I i → pr B w y ∈ I i.rev → pr B w (dag B (adc C) x * y) = 0

structure Datum (n : ℕ) (C : AdConj E) (S : Finset (Pl E)) : Prop where
  central : Algebra.IsCentral E B
  dim : Module.finrank E B = n ^ 2
  ne : S.Nonempty
  spl : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S
  split : ∀ w ∉ S, Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
  div : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x
  definite : ∀ φ : E →+* ℂ, ∃ ψ : B →+* Matrix (Fin n) (Fin n) ℂ,
    (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) ∧ ∀ b, ψ (star b) = (ψ b)ᴴ
  qs : ∀ w, conjPlace E w = w → IsQuasiSplitAt B n C w

variable [FiniteDimensional E B]
noncomputable def LocalReducedNormUnitSet (n : ℕ) (C : AdConj E) (w : Pl E) : Set (FiniteAdelicUnitaryGroup₄ B C) :=
  {g | g ∈ LocalUnitarySubgroup₂ B C w ∧ Valued.v (reducedNorm₂ n (Ew E w) (prG C w g : LocalAlgebraAt B w)) = 1}

end

def IsUnramifiedOverRat {E : Type} [Field E] [NumberField E] (w : Pl E) : Prop :=
  ∃ p : ℕ, p.Prime ∧ w.valuation E (p : E) = WithZero.exp (-1 : ℤ)

def HasSplitImaginaryQuadratic (E : Type) [Field E] (l : ℕ) [Fact l.Prime] : Prop :=
  ∃ (d : ℕ) (δ : E) (δ' : ℚ_[l]), 0 < d ∧ δ ^ 2 = -(d : E) ∧ δ' ^ 2 = -(d : ℚ_[l])

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial

namespace DefiniteUnitaryGroup
section
variable (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]

structure ReducedNormProperties : Prop where
  ex : ∀ (A : Type) [CommRing A] [Algebra E A] (x : A ⊗[E] B), ∃ q, IsPrd n A x q
  uniq : ∀ (A : Type) [CommRing A] [Algebra E A] (x : A ⊗[E] B) q q', IsPrd n A x q → IsPrd n A x q' →
    q = q'
  root : ∀ (A : Type) [CommRing A] [Algebra E A] (x : A ⊗[E] B) q, IsPrd n A x q → aeval x q = 0
  one : ∀ (A : Type) [CommRing A] [Algebra E A], reducedNorm₂ n A (1 : A ⊗[E] B) = 1
  mul : ∀ (A : Type) [CommRing A] [Algebra E A] (x y : A ⊗[E] B), reducedNorm₂ n A (x * y) = reducedNorm₂ n A x * reducedNorm₂ n A y
  scal : ∀ (A : Type) [CommRing A] [Algebra E A] (a : A), reducedNorm₂ n A (algebraMap A (A ⊗[E] B) a) = a ^ n
  map : ∀ (A A' : Type) [CommRing A] [Algebra E A] [CommRing A'] [Algebra E A'] (φ : A →ₐ[E] A') x,
    reducedNorm₂ n A' (Algebra.TensorProduct.map φ (AlgHom.id E B) x) = φ (reducedNorm₂ n A x)
  rat : ∀ (A : Type) [CommRing A] [Algebra E A] (b : B),
    reducedNorm₂ n A ((1 : A) ⊗ₜ[E] b) = algebraMap E A (reducedNorm₂ n E b)
  cp : ∀ (A : Type) [CommRing A] [Algebra E A] (ψ : A ⊗[E] B ≃ₐ[A] Matrix (Fin n) (Fin n) A) x,
    IsPrd n A x (ψ x).charpoly ∧ reducedNorm₂ n A x = (ψ x).det
  dag : ∀ (A : Type) [CommRing A] [Algebra E A] (c : Conj E A) x, reducedNorm₂ n A (dag B c x) = c.c (reducedNorm₂ n A x)
  cont : ∀ (A : Type) [CommRing A] [Algebra E A] [TopologicalSpace A] [IsTopologicalRing A],
    Continuous fun x : A ⊗[E] B => reducedNorm₂ n A x
  cx : ∀ (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin n) (Fin n) ℂ),
    (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) → letI := φ.toAlgebra
    ∃ Ψ : ℂ ⊗[E] B ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ z b, Ψ (z ⊗ₜ b) = z • ψ b

variable {E}
structure LocDiv (w : Pl E) where
  O : Subring (LocalAlgebraAt B w)
  P : (LocalAlgebraAt B w)ˣ
  κ : Type
  [fld : Field κ]
  [fin : Fintype κ]
  red : O →+* κ
  s : ℕ
  mem : ∀ x, x ∈ O ↔ Valued.v (reducedNorm₂ n (Ew E w) x) ≤ 1
  opn : IsOpen (O : Set (LocalAlgebraAt B w))
  cpt : IsCompact (O : Set (LocalAlgebraAt B w))
  unif : Valued.v (reducedNorm₂ n (Ew E w) (P : LocalAlgebraAt B w)) = WithZero.exp (-1 : ℤ)
  card : Fintype.card κ = Ideal.absNorm w.asIdeal ^ n
  surj : Function.Surjective red
  ker : ∀ x : O, red x = 0 ↔ Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w)) < 1
  cop : s.Coprime n
  frob : ∀ x y : O, (y : LocalAlgebraAt B w) * P = P * x → red y = red x ^ Ideal.absNorm w.asIdeal ^ s
  scal : ∀ (x : O) (a : Ew E w), (x : LocalAlgebraAt B w) = algebraMap _ _ a →
    red x ^ Ideal.absNorm w.asIdeal = red x
  nsurj : ∀ u : Ew E w, Valued.v u = 1 → ∃ x : LocalAlgebraAt B w, reducedNorm₂ n (Ew E w) x = u

structure Frame (C : AdConj E) (S : Finset (Pl E)) where
  O : ∀ w : Pl E, Subring (LocalAlgebraAt B w)
  ψ : ∀ w : Pl E, w ∉ S → (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
  O_spl : ∀ w hw, (O w : Set (LocalAlgebraAt B w)) = ordOf B (ψ w hw)
  O_div : ∀ w ∈ S, ∀ x, x ∈ O w ↔ Valued.v (reducedNorm₂ n (Ew E w) x) ≤ 1
  opn : ∀ w, IsOpen (O w : Set (LocalAlgebraAt B w))
  stab : ∀ w x, pr B w x ∈ O w → pr B (conjPlace E w) (dag B (adc C) x) ∈ O (conjPlace E w)
  cmp : ∃ (e : Module.Basis (Fin (n ^ 2)) E B) (N : ℕ), 0 < N ∧ ∀ w x,
    ((∀ i, Valued.v ((e.baseChange (Ew E w)).repr x i) ≤ 1) → (N : LocalAlgebraAt B w) * x ∈ O w) ∧
    (x ∈ O w → ∀ i, Valued.v ((N : Ew E w) * (e.baseChange (Ew E w)).repr x i) ≤ 1)

variable {n B} {C : AdConj E} {S : Finset (Pl E)}
noncomputable def Frame.K (F : Frame n B C S) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  Subgroup.closure {g | ∀ w, (prG C w g : LocalAlgebraAt B w) ∈ F.O w}

structure FrameFacts (F : Frame n B C S) : Prop where
  top : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)
  t2 : T2Space (FiniteAdelicUnitaryGroup₄ B C)
  mem_K : ∀ g, g ∈ F.K ↔ ∀ w, (prG C w g : LocalAlgebraAt B w) ∈ F.O w
  K_open : IsOpen (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))
  K_cpt : IsCompact (F.K : Set (FiniteAdelicUnitaryGroup₄ B C))
  projectionContinuous₂ : ∀ w, Continuous (prG (B := B) C w)
  ext : ∀ x y : Ad E ⊗[E] B, (∀ w, pr B w x = pr B w y) → x = y
  ae : ∀ x : Ad E ⊗[E] B, {w | pr B w x ∉ F.O w}.Finite
  glue : ∀ y : ∀ w, LocalAlgebraAt B w, {w | y w ∉ F.O w}.Finite → ∃ x : Ad E ⊗[E] B, ∀ w, pr B w x = y w
  dagger_local : ∀ w x, pr B w x = 0 → pr B (conjPlace E w) (dag B (adc C) x) = 0
  iota : ∀ w, conjPlace E w ≠ w → ∃ ι : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C, Continuous ι ∧ ι.range = LocalUnitarySubgroup₂ B C w ∧
    (∀ x, prG C w (ι x) = x) ∧ ∀ x, ι x ∈ F.K ↔ (x : LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w
  dec : ∀ (T : Set (Pl E)), (∀ w ∈ T, conjPlace E w ∈ T) → ∀ g : FiniteAdelicUnitaryGroup₄ B C, ∃ a : FiniteAdelicUnitaryGroup₄ B C,
    (∀ w ∈ T, prG C w a = prG C w g) ∧ ∀ w ∉ T, prG C w a = 1
  nhd : ∀ V : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C)) → ∃ T : Finset (Pl E),
    ∀ g ∈ F.K, (∀ w ∈ T, prG C w g = 1) → g ∈ V

structure HypFacts (n : ℕ) (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B]
    [FiniteDimensional E B] (C : AdConj E) (w : Pl E) : Prop where
  ex : ∃ H, Hyp B n C w H
  conj : ∀ H H', Hyp B n C w H → Hyp B n C w H' → ∃ g ∈ LocalUnitarySubgroup₂ B C w, ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H
  reducedNorm₂ : ∀ H, Hyp B n C w H → ∀ y : Ad E, y * C.c y = 1 → ∃ k ∈ H,
    reducedNorm₂ n (Ew E w) (prG C w k : LocalAlgebraAt B w) = y w

end

def ReducedNormStatement : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  0 < n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ReducedNormProperties n E B

def LocalDivisionAlgebraProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (w : Pl E), n.Prime → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ReducedNormProperties n E B →
  (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → Nonempty (LocDiv n B w)

def HyperspecialSubgroupProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (w : Pl E), Odd n → ReducedNormProperties n E B → conjPlace E w = w → IsUnramifiedOverRat w →
  Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) → HypFacts n B C w

def TFrame : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)), 0 < n → Datum B n C S → ReducedNormProperties n E B →
  (∀ w ∈ S, Nonempty (LocDiv n B w)) → (∀ w, conjPlace E w = w → ∃ H, Hyp B n C w H) →
  Nonempty (Frame n B C S)

def TFacts : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (F : Frame n B C S), FrameFacts F

def ClassSetAndStabilisersFinite : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (F : Frame n B C S), 0 < n → Datum B n C S → ReducedNormProperties n E B →
  FrameFacts F →
  (∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ F.K, x = γ * a * k) ∧
  ∀ x : FiniteAdelicUnitaryGroup₄ B C, {k | k ∈ F.K ∧ x * k * x⁻¹ ∈ RationalPoints B C}.Finite

end DefiniteUnitaryGroup
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace DefiniteUnitaryGroup
section
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B]

theorem az (f : Module.End E B) : ∃ (a c : Fin (Module.finrank E B) → B),
    ∀ b, f b = ∑ j, a j * b * c j := by
  let c := Module.finBasis E B
  let T : (Fin (Module.finrank E B) → B) →ₗ[E] Module.End E B :=
    { toFun := fun a => ∑ j, (LinearMap.mulRight E (c j)) ∘ₗ (LinearMap.mulLeft E (a j))
      map_add' := fun a a' => by ext b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext b; simp [Finset.smul_sum] }
  have hT : ∀ a b, T a b = ∑ j, a j * b * c j := fun a b => by simp [T]
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    ext j
    exact AutomorphyLiftingStatement.indep c c.linearIndependent Finset.univ a (fun b => by rw [← hT, ha]; rfl) j (by simp)
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Module.finrank_pi_fintype, Module.finrank_linearMap])).1 hi
  obtain ⟨a, rfl⟩ := hs f
  exact ⟨a, c, hT a⟩

variable {A : Type} [CommRing A] [Algebra E A]

theorem exists_baseChange_eq_sum_mul_mul (f : Module.End E B) : ∃ (a c : Fin (Module.finrank E B) → B),
    (∀ b, f b = ∑ j, a j * b * c j) ∧
    ∀ x : A ⊗[E] B, f.baseChange A x = ∑ j, (1 ⊗ₜ a j) * x * (1 ⊗ₜ c j) := by
  obtain ⟨a, c, h⟩ := az f
  refine ⟨a, c, h, fun x => ?_⟩
  induction x with
  | add x y hx hy => simp [hx, hy, mul_add, add_mul, Finset.sum_add_distrib]
  | tmul l b => simp [h, TensorProduct.tmul_sum]

omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem exists_baseChange_smulRight_eq_algebraMap (φ : B →ₗ[E] E) (x : A ⊗[E] B) :
    ∃ l : A, (φ.smulRight (1 : B)).baseChange A x = algebraMap A _ l := by
  induction x with
  | add x y hx hy =>
    obtain ⟨l, hl⟩ := hx; obtain ⟨m, hm⟩ := hy
    exact ⟨l + m, by rw [map_add, hl, hm, map_add]⟩
  | tmul l b => exact ⟨φ b • l, by simp [TensorProduct.smul_tmul]⟩

theorem exists_eq_algebraMap_of_central_baseChange (x : A ⊗[E] B) (hx : ∀ y, x * y = y * x) : ∃ l : A, x = algebraMap A _ l := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero (α := B))
  obtain ⟨a, c, h1, h2⟩ := exists_baseChange_eq_sum_mul_mul (A := A) (φ.smulRight (1 : B))
  obtain ⟨l, hl⟩ := exists_baseChange_smulRight_eq_algebraMap φ x
  refine ⟨l, ?_⟩
  rw [← hl, h2]
  have := h1 1
  simp only [LinearMap.smulRight_apply, hφ, one_smul, mul_one] at this
  simp_rw [← hx, mul_assoc, ← Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← TensorProduct.tmul_sum, ← this]
  exact (mul_one x).symm

theorem isSimpleRing_baseChange (L : Type) [Field L] [Algebra E L] : IsSimpleRing (L ⊗[E] B) := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left]
  intro hI
  obtain ⟨x, hx, h0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hI)
  let e := Module.finBasis E B
  obtain ⟨i, hi⟩ : ∃ i, (e.baseChange L).repr x i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simpa using (e.baseChange L).repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨a, c, -, h2⟩ := exists_baseChange_eq_sum_mul_mul (A := L) ((e.coord i).smulRight (1 : B))
  have h3 : ∀ y : L ⊗[E] B, ((e.coord i).smulRight (1 : B)).baseChange L y =
      algebraMap L _ ((e.baseChange L).repr y i) := fun y => by
    induction y with
    | add x y hx hy => simp only [map_add, hx, hy, Finsupp.add_apply]
    | tmul l b => simp [TensorProduct.smul_tmul]
  have h4 : algebraMap L (L ⊗[E] B) ((e.baseChange L).repr x i) ∈ I := by
    rw [← h3, h2]
    exact sum_mem fun j _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)
  rw [← TwoSidedIdeal.one_mem_iff]
  have := I.mul_mem_left (algebraMap L _ ((e.baseChange L).repr x i)⁻¹) _ h4
  rwa [← map_mul, inv_mul_cancel₀ hi, map_one] at this

theorem nonempty_baseChange_algEquiv_matrix {n : ℕ} (hd : Module.finrank E B = n ^ 2) (L : Type) [Field L] [Algebra E L]
    [IsAlgClosed L] : Nonempty (L ⊗[E] B ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  have := isSimpleRing_baseChange (E := E) (B := B) L
  obtain ⟨m, _, ⟨ψ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L (L ⊗[E] B)
  have h := ψ.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, hd, Module.finrank_matrix] at h
  obtain rfl : n = m := by
    simp only [Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h
    exact Nat.pow_left_injective two_ne_zero h
  exact ⟨ψ⟩

end

section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem geom_coeff {p q : S[X]} {m : ℕ} (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m) :
    (∑ i ∈ Finset.range n, p ^ i * q ^ (n - 1 - i)).natDegree ≤ (n - 1) * m ∧
    (∑ i ∈ Finset.range n, p ^ i * q ^ (n - 1 - i)).coeff ((n - 1) * m) = n := by
  have h : ∀ i ∈ Finset.range n, (p ^ i * q ^ (n - 1 - i)).IsMonicOfDegree ((n - 1) * m) := by
    intro i hi
    have := (hp.pow i).mul (hq.pow (n - 1 - i))
    rw [← mul_add, mul_comm m] at this
    have h2 : i + (n - 1 - i) = n - 1 := by have := Finset.mem_range.1 hi; omega
    rwa [h2] at this
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).natDegree_eq.le, ?_⟩
  rw [finsetSum_coeff, Finset.sum_congr rfl fun i hi =>
    (h i hi).natDegree_eq ▸ (h i hi).monic.coeff_natDegree]
  simp

theorem pow_sub_coeff {p q : S[X]} {m k : ℕ} (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m)
    (hk : (p - q).natDegree ≤ k) :
    (p ^ n - q ^ n).coeff ((n - 1) * m + k) = n * (p - q).coeff k := by
  obtain ⟨h1, h2⟩ := geom_coeff (n := n) hp hq
  rw [← (Commute.all p q).geom_sum₂_mul, coeff_mul_add_eq_of_natDegree_le h1 hk, h2]

theorem root_uniq (hn : IsUnit (n : S)) {p q : S[X]} (hp : p.Monic) (hq : q.Monic)
    (h : p ^ n = q ^ n) : p = q := by
  nontriviality S
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  have hd : q.natDegree = p.natDegree := by
    have := congrArg natDegree h
    rw [hp.natDegree_pow, hq.natDegree_pow] at this
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this).symm
  have := pow_sub_coeff (n := n) (p := p) (q := q) ⟨rfl, hp⟩ ⟨hd, hq⟩ le_rfl
  rw [h, sub_self, coeff_zero, eq_comm, hn.mul_right_eq_zero] at this
  exact sub_eq_zero.1 (leadingCoeff_eq_zero.1 this)

theorem root_desc (f : R →+* S) (hf : Function.Injective f) (hn : IsUnit (n : R)) {p : S[X]}
    (hp : p.Monic) {χ : R[X]} (h : p ^ n = χ.map f) : ∃ q : R[X], q.Monic ∧ q ^ n = χ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · have := hf.subsingleton
    exact ⟨1, monic_one, Subsingleton.elim _ _⟩
  have := f.domain_nontrivial
  have key : ∀ j ≤ p.natDegree, ∃ q : R[X], q.IsMonicOfDegree p.natDegree ∧
      (p - q.map f).degree < (p.natDegree - j : ℕ) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨X ^ p.natDegree, isMonicOfDegree_X_pow _ _, ?_⟩
      rw [Nat.sub_zero, ← degree_eq_natDegree hp.ne_zero]
      apply degree_sub_lt_left _ hp.ne_zero
      · simp [hp.leadingCoeff]
      · simp [degree_eq_natDegree hp.ne_zero]
    | succ j ih =>
      intro hj
      obtain ⟨q, hq, hd⟩ := ih (by omega)
      set k := p.natDegree - (j + 1) with hk
      have hk' : p.natDegree - j = k + 1 := by omega
      rw [hk'] at hd
      have hd' : (p - q.map f).natDegree ≤ k := by
        rw [natDegree_le_iff_degree_le]
        exact Order.le_of_lt_succ (by exact_mod_cast hd)
      have := pow_sub_coeff (n := n) (p := p) (q := q.map f) ⟨rfl, hp⟩
        ⟨by rw [hq.monic.natDegree_map, hq.natDegree_eq], hq.monic.map f⟩ hd'
      rw [h, ← Polynomial.map_pow, ← Polynomial.map_sub, coeff_map] at this
      obtain ⟨u, hu⟩ := hn.exists_left_inv
      set r := u * (χ - q ^ n).coeff ((n - 1) * p.natDegree + k)
      have hr : f r = (p - q.map f).coeff k := by
        rw [map_mul, this, ← mul_assoc, ← map_natCast f, ← map_mul, hu, map_one, one_mul]
      refine ⟨q + monomial k r, hq.add_right ((natDegree_monomial_le _).trans_lt (by omega)), ?_⟩
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.map_add, ← sub_sub, coeff_sub, map_monomial, coeff_monomial]
      split_ifs with h1
      · rw [hr, h1, sub_self]
      · rw [sub_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨q, hq, hd⟩ := key _ le_rfl
  have hpq : p = q.map f := by
    rw [Nat.sub_self] at hd
    exact sub_eq_zero.1 (by simpa using hd)
  refine ⟨q, hq.monic, map_injective f hf ?_⟩
  rw [Polynomial.map_pow, ← hpq, h]

end
end DefiniteUnitaryGroup
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace DefiniteUnitaryGroup
section
variable {A A' : Type} [CommRing A] [CommRing A']

theorem charpoly_eq_map_of_semilinear_basis {M M' ι : Type} [AddCommGroup M] [AddCommGroup M'] [Module A M] [Module A' M']
    [Module.Free A M] [Module.Finite A M] [Module.Free A' M'] [Module.Finite A' M'] [Fintype ι]
    (b : Module.Basis ι A M) (b' : Module.Basis ι A' M') (σ : A →+* A') (g : M →+ M')
    (hg : ∀ a m, g (a • m) = σ a • g m) (hb : ∀ i, g (b i) = b' i) (f : Module.End A M)
    (f' : Module.End A' M') (hf : ∀ m, f' (g m) = g (f m)) : f'.charpoly = f.charpoly.map σ := by
  classical
  rw [← f.charpoly_toMatrix b, ← f'.charpoly_toMatrix b', ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← hb, hf]
  conv_lhs => rw [← b.sum_repr (f (b j)), map_sum]
  simp [hg, hb, Finsupp.single_apply]

variable {n : ℕ}

theorem charpoly_mulLeft_matrix (M : Matrix (Fin n) (Fin n) A) :
    (LinearMap.mulLeft A M).charpoly = M.charpoly ^ n := by
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis A (Fin n) (Fin n))]
  have h : LinearMap.toMatrix (Matrix.stdBasis A (Fin n) (Fin n)) (Matrix.stdBasis A (Fin n) (Fin n))
      (LinearMap.mulLeft A M) = Matrix.blockDiagonal fun _ => M := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, Matrix.blockDiagonal_apply]
    have : ∀ N : Matrix (Fin n) (Fin n) A, (Matrix.stdBasis A (Fin n) (Fin n)).repr N (i, j) = N i j :=
      fun N => by simp [Matrix.stdBasis]
    rw [this]
    by_cases h : j = l
    · subst h; simp
    · simp [h]
  have h2 : Matrix.charmatrix (Matrix.blockDiagonal fun _ : Fin n => M) =
      Matrix.blockDiagonal fun _ : Fin n => M.charmatrix := by
    ext ⟨i, j⟩ ⟨k, l⟩ : 2
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : j = l <;> simp [h]
  rw [h, Matrix.charpoly, h2, Matrix.det_blockDiagonal]
  simp [Matrix.charpoly]

theorem charpoly_mulRight_matrix (M : Matrix (Fin n) (Fin n) A) :
    (LinearMap.mulRight A M).charpoly = M.charpoly ^ n := by
  rw [← M.charpoly_transpose, ← charpoly_mulLeft_matrix,
    ← (Matrix.transposeLinearEquiv (Fin n) (Fin n) A A).charpoly_conj]
  congr 1
  ext1 N
  simp [LinearEquiv.conj_apply, Matrix.transpose_mul]

variable {D : Type} [Ring D] [Algebra A D] [Module.Free A D] [Module.Finite A D]

theorem charpoly_mulLeft_of_algEquiv_matrix (ψ : D ≃ₐ[A] Matrix (Fin n) (Fin n) A) (x : D) :
    (LinearMap.mulLeft A x).charpoly = (ψ x).charpoly ^ n := by
  rw [← charpoly_mulLeft_matrix, ← ψ.toLinearEquiv.charpoly_conj]
  congr 1
  ext1 N
  simp [LinearEquiv.conj_apply]

theorem charpoly_mulRight_of_algEquiv_matrix (ψ : D ≃ₐ[A] Matrix (Fin n) (Fin n) A) (x : D) :
    (LinearMap.mulRight A x).charpoly = (ψ x).charpoly ^ n := by
  rw [← charpoly_mulRight_matrix, ← ψ.toLinearEquiv.charpoly_conj]
  congr 1
  ext1 N
  simp [LinearEquiv.conj_apply]

theorem reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (hn : IsUnit (n : A)) {x : D} {q : A[X]} (h : IsPrd n A x q) :
    reducedNorm₂ n A x = (-1) ^ n * q.coeff 0 := by
  have h' : ∃ q, IsPrd n A x q := ⟨q, h⟩
  have h2 := Classical.choose_spec h'
  rw [reducedNorm₂, dif_pos h', root_uniq hn h2.1 h.1 (h2.2.trans h.2.symm)]

theorem isPrd_charpoly_and_reducedNorm_eq_det (hn : IsUnit (n : A)) (ψ : D ≃ₐ[A] Matrix (Fin n) (Fin n) A) (x : D) :
    IsPrd n A x (ψ x).charpoly ∧ reducedNorm₂ n A x = (ψ x).det := by
  have h : IsPrd n A x (ψ x).charpoly := ⟨Matrix.charpoly_monic _, (charpoly_mulLeft_of_algEquiv_matrix ψ x).symm⟩
  refine ⟨h, ?_⟩
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hn h, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

end

section
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ}
  {A A' : Type} [CommRing A] [Algebra E A] [CommRing A'] [Algebra E A']

omit [FiniteDimensional E B] in
theorem tensorProduct_map_id_smul (φ : A →ₐ[E] A') (a : A) (m : A ⊗[E] B) :
    Algebra.TensorProduct.map φ (AlgHom.id E B) (a • m) =
      φ a • Algebra.TensorProduct.map φ (AlgHom.id E B) m := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  simp

theorem charpoly_eq_map_of_tensorProduct_map_comm (φ : A →ₐ[E] A') (f : Module.End A (A ⊗[E] B)) (f' : Module.End A' (A' ⊗[E] B))
    (hf : ∀ m, f' (Algebra.TensorProduct.map φ (AlgHom.id E B) m) =
      Algebra.TensorProduct.map φ (AlgHom.id E B) (f m)) :
    f'.charpoly = f.charpoly.map (φ : A →+* A') :=
  charpoly_eq_map_of_semilinear_basis ((Module.finBasis E B).baseChange A) ((Module.finBasis E B).baseChange A') φ
    (Algebra.TensorProduct.map φ (AlgHom.id E B)).toRingHom.toAddMonoidHom (tensorProduct_map_id_smul φ)
    (fun i => by simp) f f' hf

theorem isReducedCharpoly_map (φ : A →ₐ[E] A') {x : A ⊗[E] B} {q} (h : IsPrd n A x q) :
    IsPrd n A' (Algebra.TensorProduct.map φ (AlgHom.id E B) x) (q.map (φ : A →+* A')) :=
  ⟨h.1.map _, by
    rw [← Polynomial.map_pow, h.2]
    exact (charpoly_eq_map_of_tensorProduct_map_comm φ _ _ fun m => by simp).symm⟩

omit [FiniteDimensional E B] in
theorem map_inj (φ : A →ₐ[E] A') (h : Function.Injective φ) :
    Function.Injective (Algebra.TensorProduct.map φ (AlgHom.id E B)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := B) φ.toLinearMap h

omit [FiniteDimensional E B] in
theorem split_map (φ : A →ₐ[E] A') (ψ : A ⊗[E] B ≃ₐ[A] Matrix (Fin n) (Fin n) A) :
    Nonempty (A' ⊗[E] B ≃ₐ[A'] Matrix (Fin n) (Fin n) A') := by
  let _ := φ.toAlgebra
  have : IsScalarTower E A A' := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  refine ⟨((AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E A A' A' B).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl ψ)).trans
    (AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) A A').symm.toRingEquiv) fun a => ?_)⟩
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]

variable (A) in
theorem cover [Algebra.IsCentral E B] (hd : Module.finrank E B = n ^ 2) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra E A') (φ : A →ₐ[E] A'), Function.Injective φ ∧
      Nonempty (A' ⊗[E] B ≃ₐ[A'] Matrix (Fin n) (Fin n) A') := by
  obtain ⟨ψ⟩ := nonempty_baseChange_algEquiv_matrix hd (AlgebraicClosure E)
  exact ⟨A ⊗[E] AlgebraicClosure E, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeLeft_injective (algebraMap E _).injective,
    split_map Algebra.TensorProduct.includeRight ψ⟩

variable (E A) in
theorem unit_n [CharZero E] (hn : 0 < n) : IsUnit (n : A) := by
  have := (IsUnit.mk0 (n : E) (by exact_mod_cast hn.ne')).map (algebraMap E A)
  rwa [map_natCast] at this

variable [Algebra.IsCentral E B] [CharZero E] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
include hn hd

theorem exists_isReducedCharpoly (x : A ⊗[E] B) : ∃ q, IsPrd n A x q := by
  obtain ⟨A', _, _, φ, hφ, ⟨ψ⟩⟩ := cover A hd
  refine root_desc (φ : A →+* A') hφ (unit_n E A hn)
    (ψ (Algebra.TensorProduct.map φ (AlgHom.id E B) x)).charpoly_monic ?_
  rw [← charpoly_mulLeft_of_algEquiv_matrix]
  exact charpoly_eq_map_of_tensorProduct_map_comm φ _ _ fun m => by simp

theorem reducedNorm_map (φ : A →ₐ[E] A') (x : A ⊗[E] B) :
    reducedNorm₂ n A' (Algebra.TensorProduct.map φ (AlgHom.id E B) x) = φ (reducedNorm₂ n A x) := by
  obtain ⟨q, h⟩ := exists_isReducedCharpoly hn hd x
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) h, reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) (isReducedCharpoly_map φ h)]
  simp

omit hn [CharZero E] in
theorem charpoly_mulRight_eq_charpoly_mulLeft (x : A ⊗[E] B) :
    (LinearMap.mulRight A x).charpoly = (LinearMap.mulLeft A x).charpoly := by
  obtain ⟨A', _, _, φ, hφ, ⟨ψ⟩⟩ := cover A hd
  apply map_injective (φ : A →+* A') hφ
  rw [← charpoly_eq_map_of_tensorProduct_map_comm φ _ (LinearMap.mulRight _ (Algebra.TensorProduct.map φ (AlgHom.id E B) x))
    fun m => by simp, ← charpoly_eq_map_of_tensorProduct_map_comm φ _ (LinearMap.mulLeft _ (Algebra.TensorProduct.map φ (AlgHom.id E B) x))
    fun m => by simp, charpoly_mulLeft_of_algEquiv_matrix ψ, charpoly_mulRight_of_algEquiv_matrix ψ]

theorem aeval_reducedCharpoly_eq_zero (x : A ⊗[E] B) (q) (h : IsPrd n A x q) : aeval x q = 0 := by
  obtain ⟨A', _, _, φ, hφ, ⟨ψ⟩⟩ := cover A hd
  have h1 := isReducedCharpoly_map φ h
  set y := Algebra.TensorProduct.map φ (AlgHom.id E B) x with hy
  have h2 := (isPrd_charpoly_and_reducedNorm_eq_det (unit_n E _ hn) ψ y).1
  have h3 := root_uniq (unit_n E _ hn) h1.1 h2.1 (h1.2.trans h2.2.symm)
  have h4 : aeval y (q.map (φ : A →+* A')) = 0 := by
    apply ψ.injective
    rw [h3, ← aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  apply map_inj φ hφ
  rw [map_zero, ← h4, aeval_def, aeval_def, eval₂_map, hy]
  refine (hom_eval₂ q _ (Algebra.TensorProduct.map φ (AlgHom.id E B)).toRingHom x).trans ?_
  congr 1

theorem reducedNorm_mul_baseChange (x y : A ⊗[E] B) : reducedNorm₂ n A (x * y) = reducedNorm₂ n A x * reducedNorm₂ n A y := by
  obtain ⟨A', _, _, φ, hφ, ⟨ψ⟩⟩ := cover A hd
  apply hφ
  simp only [map_mul, ← reducedNorm_map hn hd, (isPrd_charpoly_and_reducedNorm_eq_det (unit_n E _ hn) ψ _).2, Matrix.det_mul]

theorem reducedNorm_algebraMap₃ (a : A) : reducedNorm₂ n A (algebraMap A (A ⊗[E] B) a) = a ^ n := by
  obtain ⟨A', _, _, φ, hφ, ⟨ψ⟩⟩ := cover A hd
  apply hφ
  have : Algebra.TensorProduct.map φ (AlgHom.id E B) (algebraMap A _ a) = algebraMap A' _ (φ a) := by
    simp
  rw [← reducedNorm_map hn hd, this, (isPrd_charpoly_and_reducedNorm_eq_det (unit_n E _ hn) ψ _).2, AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one]
  simp

end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct RestrictedProduct WithZeroTopology Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E]

theorem v_alg (w : Pl E) (e : E) : Valued.v (algebraMap E (Ew E w) e) = w.valuation E e :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w e

theorem v_nat (w : Pl E) (N : ℕ) : Valued.v (N : Ew E w) ≤ 1 :=
  (natCast_mem (Valued.v : Valuation (Ew E w) _).integer N :)

theorem int_open (w : Pl E) : IsOpen {x : Ew E w | Valued.v x ≤ 1} := Valued.isOpen_integer (Ew E w)

theorem int_cpt (w : Pl E) : IsCompact {x : Ew E w | Valued.v x ≤ 1} := by
  have h1 : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have h2 : CompleteSpace (Valued.integer (Ew E w)) := (Valued.isClosed_integer _).completeSpace_coe
  have h3 : IsDiscreteValuationRing (w.adicCompletionIntegers E) := inferInstance
  exact isCompact_iff_compactSpace.2
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.2
      ⟨h2, h3, h1⟩)

theorem cont_of_v {w u : Pl E} (f : Ew E w →+ Ew E u) (h : ∀ x, Valued.v (f x) ≤ Valued.v x) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f fun s hs => ?_
  rw [map_zero] at hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  have hc : Continuous (Valued.v : Ew E w → _) :=
    Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)
  have := (hc.tendsto' 0 0 (map_zero _))
    (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  exact (h _).trans_lt hx

theorem ad_ae (x : Ad E) : {w | ¬ Valued.v (x w) ≤ 1}.Finite := x.2

def mkAd (x : ∀ w : Pl E, Ew E w) (h : {w | ¬ Valued.v (x w) ≤ 1}.Finite) : Ad E := ⟨x, h⟩
@[simp] theorem mkAd_apply (x : ∀ w : Pl E, Ew E w) (h w) : mkAd x h w = x w := rfl

theorem ad_add (x y : Ad E) (w) : (x + y) w = x w + y w := rfl
theorem ad_mul (x y : Ad E) (w) : (x * y) w = x w * y w := rfl
theorem ad_sub (x y : Ad E) (w) : (x - y) w = x w - y w := rfl

instance adT2 : T2Space (Ad E) := inferInstanceAs (T2Space
  (Πʳ v : Pl E, [v.adicCompletion E, v.adicCompletionIntegers E]))

theorem cont_eval (w : Pl E) : Continuous fun x : Ad E => x w :=
  RestrictedProduct.continuous_eval (R := fun v : Pl E => Ew E v)
    (A := fun v => v.adicCompletionIntegers E) w

theorem hat_open : IsOpen {x : Ad E | ∀ w, Valued.v (x w) ≤ 1} :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : Pl E => Ew E v)
    (A := fun v => v.adicCompletionIntegers E) fun w => int_open w

theorem hat_cpt : IsCompact {x : Ad E | ∀ w, Valued.v (x w) ≤ 1} := by
  have (v : Pl E) : CompactSpace (v.adicCompletionIntegers E : Set (Ew E v)) :=
    isCompact_iff_compactSpace.1 (int_cpt v)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Pl E => Ew E v) (A := fun v => v.adicCompletionIntegers E)
    (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

theorem cont_ad {X : Type*} [TopologicalSpace X] {f : X → Ad E} (T : Set (Pl E)) (hf : T.Finite)
    (hT : ∀ x, ∀ v ∉ T, Valued.v (f x v) ≤ 1) (h : ∀ v, Continuous fun x => f x v) :
    Continuous f := by
  let g : X → Πʳ v : Pl E, [Ew E v, v.adicCompletionIntegers E]_[𝓟 Tᶜ] :=
    fun x => ⟨(f x).1, fun v hv => hT x v hv⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal_iff_forall.2 h
  exact (RestrictedProduct.continuous_inclusion (le_principal_iff.2 hf.compl_mem_cofinite)).comp hg

open Classical in
noncomputable def singleTerm₂ (w : Pl E) : Ew E w →ₗ[E] Ad E where
  toFun a := mkAd (Pi.single w a) ((Set.finite_singleton w).subset fun u hu => by
    by_contra h
    exact hu (by rw [Pi.single_eq_of_ne h]; simp))
  map_add' a b := FiniteAdeleRing.ext _ fun u => by simp [ad_add, Pi.single_add]
  map_smul' e a := FiniteAdeleRing.ext _ fun u => by
    rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, ad_mul]
    by_cases h : u = w
    · subst h; simp only [mkAd_apply, Pi.single_eq_same]; rfl
    · simp [Pi.single_eq_of_ne h]

@[simp] theorem singleAdele_apply_self (w : Pl E) (a) : singleTerm₂ w a w = a := by simp [singleTerm₂]
theorem singleAdele_apply_of_ne {w u : Pl E} (h : u ≠ w) (a) : singleTerm₂ w a u = 0 := by
  classical
  simp [singleTerm₂, Pi.single_eq_of_ne h]

theorem continuous_singleAdele (w : Pl E) : Continuous (singleTerm₂ w) := by
  refine cont_ad {w} (Set.finite_singleton w) (fun x v hv => by rw [singleAdele_apply_of_ne hv]; simp) fun v => ?_
  by_cases h : v = w
  · subst h; simpa using continuous_id'
  · simpa [singleAdele_apply_of_ne h] using continuous_const

variable [IsCMField E]

theorem cPl_inj : Function.Injective (conjPlace E) := Function.LeftInverse.injective cPl_cPl
theorem cPl_symm {w u : Pl E} (h : conjPlace E w = u) : conjPlace E u = w := by rw [← h, cPl_cPl]

theorem ev_apply (w : Pl E) (x : Ad E) : ev w x = x w := rfl

variable (C : AdConj E) {w u : Pl E}

theorem c_loc (h : conjPlace E w = u) {x y : Ad E} (hx : x w = y w) : C.c x u = C.c y u := by
  subst h
  have := C.val (x - y) w
  rw [ad_sub, hx, sub_self, map_zero, map_sub, ad_sub, Valuation.zero_iff, sub_eq_zero] at this
  exact this

noncomputable def cw (h : conjPlace E w = u) : Ew E w →+* Ew E u where
  toFun a := C.c (singleTerm₂ w a) u
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' a b := by rw [map_add, map_add]; rfl
  map_one' := by rw [c_loc C h (y := 1) (singleAdele_apply_self w 1), map_one]; rfl
  map_mul' a b := by
    rw [c_loc C h (y := singleTerm₂ w a * singleTerm₂ w b) (by simp [ad_mul]), map_mul]; rfl

theorem c_apply (h : conjPlace E w = u) (x : Ad E) : C.c x u = cw C h (x w) := c_loc C h (by simp)

theorem valuation_localConj (h : conjPlace E w = u) (a) : Valued.v (cw C h a) = Valued.v a := by
  subst h
  exact (C.val _ w).trans (by rw [singleAdele_apply_self])

theorem localConj_localConj₂ (h : conjPlace E w = u) (h' : conjPlace E u = w) (a) : cw C h' (cw C h a) = a := by
  have := c_apply C h' (C.c (singleTerm₂ w a))
  rw [C.invol, singleAdele_apply_self] at this
  exact this.symm

theorem cw_algebraMap_eq_algebraMap_star (h : conjPlace E w = u) (e : E) :
    cw C h (algebraMap E _ e) = algebraMap E _ (star e) := by
  have := c_apply C h (algebraMap E _ e)
  rw [C.ext] at this
  exact this.symm

theorem continuous_localConj (h : conjPlace E w = u) : Continuous (cw C h) :=
  cont_of_v (cw C h).toAddMonoidHom fun x => (valuation_localConj C h x).le

theorem cont_c : Continuous C.c := by
  refine continuous_of_continuousAt_zero C.c (ContinuousOn.continuousAt ?_
    (hat_open.mem_nhds fun w => by change Valued.v (0 : Ew E w) ≤ 1; simp))
  rw [continuousOn_iff_continuous_domRestrict]
  refine cont_ad ∅ Set.finite_empty (fun x v _ => ?_) fun v => ?_
  · change Valued.v (C.c x v) ≤ 1
    rw [c_apply C (cPl_cPl v), valuation_localConj]; exact x.2 _
  · change Continuous fun x : {x : Ad E | ∀ w, Valued.v (x w) ≤ 1} => C.c x v
    simp only [c_apply C (cPl_cPl v)]
    exact (continuous_localConj C _).comp ((cont_eval _).comp continuous_subtype_val)

end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]

section
variable {A : Type} [CommRing A] [Algebra E A] {A' : Type} [CommRing A'] [Algebra E A']

theorem repr_map {ι : Type} (e : Module.Basis ι E B) (f : A →ₗ[E] A') (x : A ⊗[E] B) (i : ι) :
    (e.baseChange A').repr (TensorProduct.map f LinearMap.id x) i = f ((e.baseChange A).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp

theorem adjointInvolution_adjointInvolution (c : Conj E A) (x : A ⊗[E] B) : dag B c (dag B c x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [dagger_tmul₂, c.invol]

variable [TopologicalSpace A] [IsTopologicalRing A]

instance modTop : IsModuleTopology A (A ⊗[E] B) := ⟨rfl⟩
instance topRing : IsTopologicalRing (A ⊗[E] B) := IsModuleTopology.isTopologicalRing A _

noncomputable def linHomeo {M : Type} [AddCommGroup M] [Module A M] [TopologicalSpace M]
    [IsModuleTopology A M] (φ : A ⊗[E] B ≃ₗ[A] M) : A ⊗[E] B ≃ₜ M :=
  haveI := IsModuleTopology.toContinuousAdd A M
  { toEquiv := φ.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap }

theorem cont_repr {ι : Type} (e : Module.Basis ι E B) (i : ι) :
    Continuous fun x : A ⊗[E] B => (e.baseChange A).repr x i :=
  IsModuleTopology.continuous_of_linearMap ((e.baseChange A).coord i)

instance tensT2 [T2Space A] : T2Space (A ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange A).equivFun).symm.t2Space

theorem cont_tmul (b : B) : Continuous fun a : A => a ⊗ₜ[E] b := by
  have : (fun a : A => a ⊗ₜ[E] b) = fun a => a • ((1 : A) ⊗ₜ[E] b) := by
    ext a; simp [TensorProduct.smul_tmul']
  rw [this]; fun_prop

theorem cont_tensor {M F : Type} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    [FunLike F (A ⊗[E] B) M] [AddMonoidHomClass F (A ⊗[E] B) M] (Φ : F)
    (h : ∀ b : B, Continuous fun a : A => Φ (a ⊗ₜ b)) : Continuous Φ := by
  let e := Module.finBasis E B
  have : (Φ : _ → M) = fun x => ∑ i, Φ ((e.baseChange A).repr x i ⊗ₜ e i) := by
    ext x
    conv_lhs => rw [← (e.baseChange A).sum_repr x]
    simp [map_sum, TensorProduct.smul_tmul']
  rw [this]
  exact continuous_finsetSum _ fun i _ => (h _).comp (cont_repr e i)

theorem continuous_dagger (c : Conj E A) (hc : Continuous c.c) : Continuous (dag B c) :=
  cont_tensor _ fun b => (cont_tmul (star b)).comp hc

theorem box_cpt {ι : Type} [Finite ι] (φ : A ⊗[E] B ≃ₗ[A] (ι → A)) {s : Set A} (hs : IsCompact s) :
    IsCompact {x | ∀ i, φ x i ∈ s} := by
  have := (linHomeo φ).isCompact_preimage.2 (isCompact_univ_pi fun _ : ι => hs)
  convert this using 1
  ext x; simp [linHomeo]

theorem box_open {ι : Type} [Finite ι] (φ : A ⊗[E] B ≃ₗ[A] (ι → A)) {s : Set A} (hs : IsOpen s) :
    IsOpen {x | ∀ i, φ x i ∈ s} := by
  have := (isOpen_set_pi Set.finite_univ fun (_ : ι) _ => hs).preimage (linHomeo φ).continuous
  convert this using 1
  ext x; simp [linHomeo]
end

theorem localComponent_tmul (w : Pl E) (a : Ad E) (b : B) : pr B w (a ⊗ₜ b) = a w ⊗ₜ b := rfl

theorem repr_localComponent {ι : Type} (e : Module.Basis ι E B) (w : Pl E) (x : Ad E ⊗[E] B) (i : ι) :
    (e.baseChange (Ew E w)).repr (pr B w x) i = (e.baseChange (Ad E)).repr x i w :=
  repr_map e (ev w).toLinearMap x i

theorem continuous_auxiliary (w : Pl E) : Continuous (pr B w) :=
  cont_tensor _ fun b => (cont_tmul b).comp (cont_eval w)

theorem ext_localComponent₂ {x y : Ad E ⊗[E] B} (h : ∀ w, pr B w x = pr B w y) : x = y :=
  ((Module.finBasis E B).baseChange (Ad E)).ext_elem fun i => FiniteAdeleRing.ext _ fun w => by
    rw [← repr_localComponent, ← repr_localComponent, h]

theorem glue_repr {ι : Type} [Finite ι] (e : Module.Basis ι E B) (y : ∀ w, LocalAlgebraAt B w)
    (h : {w | ¬ ∀ i, Valued.v ((e.baseChange (Ew E w)).repr (y w) i) ≤ 1}.Finite) :
    ∃ x : Ad E ⊗[E] B, ∀ w, pr B w x = y w := by
  refine ⟨(e.baseChange (Ad E)).equivFun.symm fun i => mkAd
    (fun w => (e.baseChange (Ew E w)).repr (y w) i) (h.subset fun w hw h' => hw (h' i)), fun w => ?_⟩
  refine (e.baseChange (Ew E w)).ext_elem fun i => ?_
  rw [repr_localComponent, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, mkAd_apply]

theorem ae_repr {ι : Type} [Finite ι] (e : Module.Basis ι E B) (x : Ad E ⊗[E] B) :
    {w | ¬ ∀ i, Valued.v ((e.baseChange (Ew E w)).repr (pr B w x) i) ≤ 1}.Finite := by
  refine (Set.finite_iUnion fun i => ad_ae ((e.baseChange (Ad E)).repr x i)).subset fun w hw => ?_
  simpa [repr_localComponent] using hw

noncomputable def singleAdelicAlgebra (w : Pl E) : LocalAlgebraAt B w →ₗ[E] Ad E ⊗[E] B := TensorProduct.map (singleTerm₂ w) LinearMap.id

@[simp] theorem pr_singleAdelicAlgebra (w : Pl E) (x : LocalAlgebraAt B w) : pr B w (singleAdelicAlgebra w x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [singleAdelicAlgebra, localComponent_tmul]

theorem pr_singleAdelicAlgebra_ne {w u : Pl E} (hu : u ≠ w) (x : LocalAlgebraAt B w) : pr B u (singleAdelicAlgebra w x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [singleAdelicAlgebra, localComponent_tmul, singleAdele_apply_of_ne hu]

theorem cont_singleAdelicAlgebra (w : Pl E) : Continuous (singleAdelicAlgebra (B := B) w) :=
  cont_tensor _ fun b => (cont_tmul b).comp (continuous_singleAdele w)

variable (C : AdConj E) {w u : Pl E}

theorem cont_groupAlgebraAdjoint : Continuous (dag B (adc C)) := continuous_dagger _ (cont_c C)

noncomputable def localDagger (h : conjPlace E w = u) : LocalAlgebraAt B w →ₛₗ[starRingEnd E] LocalAlgebraAt B u :=
  TensorProduct.map
    { toFun := cw C h, map_add' := map_add _
      map_smul' := fun a x => by simp [Algebra.smul_def, cw_algebraMap_eq_algebraMap_star, starRingEnd_apply] }
    { toFun := star, map_add' := star_add, map_smul' := fun a x => star_smul a x }

theorem localDagger_tmul (h : conjPlace E w = u) (a) (b : B) : localDagger C h (a ⊗ₜ b) = cw C h a ⊗ₜ star b := rfl

theorem pr_dagger_eq_localDagger (h : conjPlace E w = u) (x : Ad E ⊗[E] B) :
    pr B u (dag B (adc C) x) = localDagger C h (pr B w x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => rw [dagger_tmul₂, localComponent_tmul, localComponent_tmul, localDagger_tmul, ← c_apply]; rfl

theorem localDagger_mul (h : conjPlace E w = u) (x y : LocalAlgebraAt B w) : localDagger C h (x * y) = localDagger C h y * localDagger C h x := by
  have := congrArg (pr B u) (adjointInvolution_mul B (adc C) (singleAdelicAlgebra w x) (singleAdelicAlgebra w y))
  simpa [pr_dagger_eq_localDagger C h] using this

theorem localDagger_one (h : conjPlace E w = u) : localDagger C h (1 : LocalAlgebraAt B w) = 1 := by
  simpa [dagger_one] using (pr_dagger_eq_localDagger (B := B) C h 1).symm

theorem localDagger_localDagger (h : conjPlace E w = u) (h' : conjPlace E u = w) (x : LocalAlgebraAt B w) :
    localDagger C h' (localDagger C h x) = x := by
  have := pr_dagger_eq_localDagger C h' (dag B (adc C) (singleAdelicAlgebra w x))
  rw [adjointInvolution_adjointInvolution, pr_dagger_eq_localDagger C h, pr_singleAdelicAlgebra] at this
  exact this.symm

theorem localDagger_smul (h : conjPlace E w = u) (a : Ew E w) (x : LocalAlgebraAt B w) :
    localDagger C h (a • x) = cw C h a • localDagger C h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul a b => simp [TensorProduct.smul_tmul', localDagger_tmul]

theorem cont_localDagger (h : conjPlace E w = u) : Continuous (localDagger (B := B) C h) :=
  cont_tensor _ fun b => (cont_tmul (star b)).comp (continuous_localConj C h)

theorem mem_U {g : (Ad E ⊗[E] B)ˣ} : g ∈ U B (adc C) ↔ dag B (adc C) g * g = 1 := Iff.rfl

theorem coe_unitaryComponent (g : FiniteAdelicUnitaryGroup₄ B C) (w) : (prG C w g : LocalAlgebraAt B w) = pr B w (g.1 : Ad E ⊗[E] B) := rfl

theorem dagger_eq_inv_of_unitary (g : FiniteAdelicUnitaryGroup₄ B C) : dag B (adc C) g.1.1 = (g⁻¹).1.1 :=
  (Units.inv_eq_of_mul_eq_one_left g.2).symm

noncomputable def mkG (x : Ad E ⊗[E] B) (h : dag B (adc C) x * x = 1) (h' : x * dag B (adc C) x = 1) :
    FiniteAdelicUnitaryGroup₄ B C := ⟨⟨x, dag B (adc C) x, h', h⟩, h⟩

theorem emb_G : Topology.IsClosedEmbedding fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad E ⊗[E] B) := by
  have hc : Continuous fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad E ⊗[E] B) :=
    Units.continuous_val.comp continuous_subtype_val
  refine ⟨⟨?_, fun g h e => Subtype.ext (Units.ext e)⟩, ?_⟩
  · refine Topology.IsInducing.of_comp (g := fun x => (x, MulOpposite.op (dag B (adc C) x))) hc
      (continuous_id.prodMk (MulOpposite.continuous_op.comp (cont_groupAlgebraAdjoint C))) ?_
    convert Units.isInducing_embedProduct.comp (Topology.IsInducing.subtypeVal 
      (t := (U B (adc C) : Set (Ad E ⊗[E] B)ˣ))) using 1
    ext g : 1
    exact Prod.ext rfl (congrArg MulOpposite.op (dagger_eq_inv_of_unitary C g))
  · convert (isClosed_eq ((cont_groupAlgebraAdjoint (B := B) C).mul continuous_id) (continuous_const (y := 1))).inter
      (isClosed_eq (continuous_id.mul (cont_groupAlgebraAdjoint (B := B) C)) (continuous_const (y := 1))) using 1
    ext x
    refine ⟨?_, fun h => ⟨mkG C x h.1 h.2, rfl⟩⟩
    rintro ⟨g, rfl⟩
    exact ⟨g.2, by change g.1.1 * dag B (adc C) g.1.1 = 1; rw [dagger_eq_inv_of_unitary]; exact g.1.mul_inv⟩

theorem continuous_unitaryComponent (w) : Continuous (prG (B := B) C w) :=
  (Continuous.units_map _ (continuous_auxiliary w)).comp continuous_subtype_val

theorem mem_localUnitarySubgroup_iff₂ {g : FiniteAdelicUnitaryGroup₄ B C} : g ∈ LocalUnitarySubgroup₂ B C w ↔ ∀ u, u ≠ w → u ≠ conjPlace E w → pr B u g.1.1 = 1 := by
  simp [LocalUnitarySubgroup₂, Subgroup.mem_iInf, Units.ext_iff, coe_unitaryComponent]

end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w u : Pl E}

theorem exists_G (x : Ad E ⊗[E] B) (h : ∀ u, localDagger C (cPl_cPl u) (pr B _ x) * pr B u x = 1 ∧
    pr B u x * localDagger C (cPl_cPl u) (pr B _ x) = 1) : ∃ g : FiniteAdelicUnitaryGroup₄ B C, g.1.1 = x :=
  ⟨mkG C x (ext_localComponent₂ fun u => by rw [map_mul, pr_dagger_eq_localDagger C (cPl_cPl u), (h u).1, map_one])
    (ext_localComponent₂ fun u => by rw [map_mul, pr_dagger_eq_localDagger C (cPl_cPl u), (h u).2, map_one]), rfl⟩

theorem G_ext {g g' : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ u, pr B u g.1.1 = pr B u g'.1.1) : g = g' :=
  Subtype.ext (Units.ext (ext_localComponent₂ h))

theorem G_loc (h : conjPlace E w = u) (g : FiniteAdelicUnitaryGroup₄ B C) : localDagger C h (pr B w g.1.1) * pr B u g.1.1 = 1 ∧
    pr B u g.1.1 * localDagger C h (pr B w g.1.1) = 1 := by
  rw [← pr_dagger_eq_localDagger, ← map_mul, ← map_mul, dagger_eq_inv_of_unitary]
  exact ⟨(congrArg _ g.1.inv_mul).trans (map_one _), (congrArg _ g.1.mul_inv).trans (map_one _)⟩

noncomputable def splitPlaceAdelicElement (w : Pl E) (x : (LocalAlgebraAt B w)ˣ) : Ad E ⊗[E] B :=
  1 + singleAdelicAlgebra w (x.1 - 1) + dag B (adc C) (singleAdelicAlgebra w ((x⁻¹).1 - 1))

theorem localComponent_splitPlaceAdelicElement_self (hw : conjPlace E w ≠ w) (x : (LocalAlgebraAt B w)ˣ) : pr B w (splitPlaceAdelicElement C w x) = x := by
  simp [splitPlaceAdelicElement, pr_dagger_eq_localDagger C (cPl_cPl w), pr_singleAdelicAlgebra_ne hw, -map_sub]

theorem localComponent_splitPlaceAdelicElement_conj (h : conjPlace E w = u) (hw : u ≠ w) (x : (LocalAlgebraAt B w)ˣ) :
    pr B u (splitPlaceAdelicElement C w x) = localDagger C h (x⁻¹ : (LocalAlgebraAt B w)ˣ) := by
  rw [splitPlaceAdelicElement, map_add, map_add, pr_dagger_eq_localDagger C h, pr_singleAdelicAlgebra_ne hw, pr_singleAdelicAlgebra, map_sub, localDagger_one]; simp

theorem localComponent_splitPlaceAdelicElement_of_ne (h : u ≠ w) (h' : u ≠ conjPlace E w) (x : (LocalAlgebraAt B w)ˣ) : pr B u (splitPlaceAdelicElement C w x) = 1 := by
  have : conjPlace E u ≠ w := fun e => h' (cPl_symm e).symm
  simp [splitPlaceAdelicElement, pr_dagger_eq_localDagger C (cPl_cPl u), pr_singleAdelicAlgebra_ne h, pr_singleAdelicAlgebra_ne this, -map_sub]

theorem exists_unitary_eq_splitPlaceAdelicElement (hw : conjPlace E w ≠ w) (x : (LocalAlgebraAt B w)ˣ) : ∃ g : FiniteAdelicUnitaryGroup₄ B C, g.1.1 = splitPlaceAdelicElement C w x := by
  refine exists_G C _ fun u => ?_
  by_cases h : u = w
  · subst h
    rw [localComponent_splitPlaceAdelicElement_conj C rfl hw, localDagger_localDagger, localComponent_splitPlaceAdelicElement_self C hw]; simp
  by_cases h' : u = conjPlace E w
  · have : ∀ u' (e : conjPlace E u' = u), u' = w → localDagger C e (pr B u' (splitPlaceAdelicElement C w x)) = localDagger C h'.symm x := by
      rintro _ _ rfl; rw [localComponent_splitPlaceAdelicElement_self C hw]
    rw [this _ _ (cPl_symm h'.symm), localComponent_splitPlaceAdelicElement_conj C h'.symm h, ← localDagger_mul, ← localDagger_mul]
    simp [localDagger_one]
  · rw [localComponent_splitPlaceAdelicElement_of_ne C h h', localComponent_splitPlaceAdelicElement_of_ne C (fun e => h' (cPl_symm e).symm) (fun e => h (cPl_inj e)), localDagger_one]
    simp

theorem localUnitarySubgroup_ext (hw : conjPlace E w ≠ w) {g g' : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (hg' : g' ∈ LocalUnitarySubgroup₂ B C w)
    (h : pr B w g.1.1 = pr B w g'.1.1) : g = g' := by
  refine G_ext C fun u => ?_
  by_cases h1 : u = w
  · rw [h1, h]
  by_cases h' : u = conjPlace E w
  · have a := (G_loc C h'.symm g).1
    rw [h] at a
    rw [← one_mul (pr B u g.1.1), ← (G_loc C h'.symm g').2, mul_assoc, a, mul_one]
  · rw [(mem_localUnitarySubgroup_iff₂ C).1 hg u h1 h', (mem_localUnitarySubgroup_iff₂ C).1 hg' u h1 h']

theorem exists_iota (hw : conjPlace E w ≠ w) : ∃ ι : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C, Continuous ι ∧
    ι.range = LocalUnitarySubgroup₂ B C w ∧ (∀ x, prG C w (ι x) = x) ∧ ∀ x, (ι x).1.1 = splitPlaceAdelicElement C w x := by
  choose f hf using exists_unitary_eq_splitPlaceAdelicElement (B := B) C hw
  have h1 : ∀ x, f x ∈ LocalUnitarySubgroup₂ B C w := fun x => (mem_localUnitarySubgroup_iff₂ C).2 fun u h h' => by rw [hf, localComponent_splitPlaceAdelicElement_of_ne C h h']
  have h2 : ∀ x, pr B w (f x).1.1 = x := fun x => by rw [hf, localComponent_splitPlaceAdelicElement_self C hw]
  refine ⟨MonoidHom.mk' f fun x y => localUnitarySubgroup_ext C hw (h1 _) (mul_mem (h1 _) (h1 _)) ?_, ?_, ?_,
    fun x => Units.ext (h2 x), hf⟩
  · change _ = pr B w ((f x).1.1 * (f y).1.1)
    rw [map_mul, h2, h2, h2, Units.val_mul]
  · rw [(emb_G (B := B) C).isInducing.continuous_iff]
    have : (fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad E ⊗[E] B)) ∘ f = splitPlaceAdelicElement C w := funext hf
    refine this ▸ ?_
    exact (continuous_const.add ((cont_singleAdelicAlgebra w).comp (Units.continuous_val.sub continuous_const))).add
      ((cont_groupAlgebraAdjoint C).comp ((cont_singleAdelicAlgebra w).comp (Units.continuous_coe_inv.sub continuous_const)))
  · ext g
    refine ⟨?_, fun hg => ⟨prG C w g, localUnitarySubgroup_ext C hw (h1 _) hg (h2 _)⟩⟩
    rintro ⟨x, rfl⟩; exact h1 x

theorem isCompact_integral_coordinates {ι : Type} [Finite ι] (e : Module.Basis ι E B) : IsCompact {x : Ad E ⊗[E] B |
    ∀ w i, Valued.v ((e.baseChange (Ew E w)).repr (pr B w x) i) ≤ 1} := by
  convert box_cpt (e.baseChange (Ad E)).equivFun hat_cpt using 1
  ext x; simp only [repr_localComponent]; exact forall_comm

theorem isOpen_integral_coordinates {ι : Type} [Finite ι] (e : Module.Basis ι E B) : IsOpen {x : Ad E ⊗[E] B |
    ∀ w i, Valued.v ((e.baseChange (Ew E w)).repr (pr B w x) i) ≤ 1} := by
  convert box_open (e.baseChange (Ad E)).equivFun hat_open using 1
  ext x; simp only [repr_localComponent]; exact forall_comm

theorem N_mul_inv {A : Type} [Ring A] [Algebra E A] {N : ℕ} (hN : 0 < N) :
    (N : A) * algebraMap E A (N : E)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap E A), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), map_one]

variable {n : ℕ} {C} {S : Finset (Pl E)} (F : Frame n B C S)

noncomputable def Frame.hat : Subring (Ad E ⊗[E] B) := ⨅ w, (F.O w).comap (pr B w).toRingHom

theorem Frame.mem_hat {x} : x ∈ F.hat ↔ ∀ w, pr B w x ∈ F.O w := by simp [Frame.hat]

theorem Frame.hat_open : IsOpen (F.hat : Set (Ad E ⊗[E] B)) := by
  obtain ⟨e, N, hN, h⟩ := F.cmp
  refine F.hat.toAddSubgroup.isOpen_of_mem_nhds (g := 0) (mem_of_superset
    (((isOpen_integral_coordinates e).preimage (continuous_const_mul (algebraMap E _ (N : E)⁻¹))).mem_nhds (by simp))
    fun x hx => F.mem_hat.2 fun w => ?_)
  have := (h w _).1 (hx w)
  rwa [← map_natCast (pr B w), ← map_mul, ← mul_assoc, N_mul_inv hN, one_mul] at this

theorem Frame.hat_cpt : IsCompact (F.hat : Set (Ad E ⊗[E] B)) := by
  obtain ⟨e, N, hN, h⟩ := F.cmp
  refine ((isCompact_integral_coordinates e).image (continuous_mul_const (algebraMap E _ (N : E)⁻¹))).of_isClosed_subset
    (F.hat.toAddSubgroup.isClosed_of_isOpen F.hat_open) fun x hx => ⟨N * x, fun w i => ?_, ?_⟩
  · have := (h w _).2 (F.mem_hat.1 hx w) i
    rw [map_mul, map_natCast, ← nsmul_eq_mul, map_nsmul]
    simpa using this
  · simp only
    rw [(Nat.cast_commute N x).eq, mul_assoc, N_mul_inv hN, mul_one]

theorem Frame.mem_K (g) : g ∈ F.K ↔ ∀ w, (prG C w g : LocalAlgebraAt B w) ∈ F.O w := by
  refine ⟨fun hg => ?_, fun hg => Subgroup.subset_closure hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro w; rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => intro w; rw [map_mul]; exact mul_mem (hx w) (hy w)
  | inv x _ hx =>
    intro w
    have := F.stab _ x.1.1 (hx (conjPlace E w))
    rw [dagger_eq_inv_of_unitary, cPl_cPl] at this
    exact this

theorem Frame.K_eq : (F.K : Set (FiniteAdelicUnitaryGroup₄ B C)) = (fun g => g.1.1) ⁻¹' F.hat :=
  Set.ext fun g => (F.mem_K g).trans F.mem_hat.symm

theorem Frame.ae (x : Ad E ⊗[E] B) : {w | pr B w x ∉ F.O w}.Finite := by
  obtain ⟨e, N, hN, h⟩ := F.cmp
  refine (ae_repr e (algebraMap E _ (N : E)⁻¹ * x)).subset fun w hw h' => hw ?_
  have := (h w _).1 h'
  rwa [← map_natCast (pr B w), ← map_mul, ← mul_assoc, N_mul_inv hN, one_mul] at this

theorem Frame.glue (y : ∀ w, LocalAlgebraAt B w) (hy : {w | y w ∉ F.O w}.Finite) :
    ∃ x : Ad E ⊗[E] B, ∀ w, pr B w x = y w := by
  obtain ⟨e, N, hN, h⟩ := F.cmp
  refine glue_repr e y ((hy.union (ad_ae (algebraMap E _ (N : E)⁻¹))).subset fun w hw => ?_)
  by_contra h'
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h'
  refine hw fun i => ?_
  have := mul_le_one' ((h w _).2 h'.1 i) h'.2
  rwa [← map_mul, mul_right_comm, show (algebraMap E (Ad E) (N : E)⁻¹) w =
    algebraMap E (Ew E w) (N : E)⁻¹ from rfl, N_mul_inv hN, one_mul] at this

theorem Frame.facts : FrameFacts F where
  top := inferInstance
  t2 := inferInstance
  mem_K := F.mem_K
  K_open := F.K_eq ▸ F.hat_open.preimage (emb_G C).continuous
  K_cpt := F.K_eq ▸ (emb_G C).isCompact_preimage F.hat_cpt
  projectionContinuous₂ := continuous_unitaryComponent C
  ext _ _ := ext_localComponent₂
  ae := F.ae
  glue := F.glue
  dagger_local w x h := by rw [pr_dagger_eq_localDagger C rfl, h, map_zero]
  iota w hw := by
    obtain ⟨ι, h1, h2, h3, h4⟩ := exists_iota (B := B) C hw
    refine ⟨ι, h1, h2, h3, fun x => ⟨fun hx => ⟨?_, ?_⟩, fun hx => (F.mem_K _).2 fun u => ?_⟩⟩
    · simpa [h3] using (F.mem_K _).1 hx w
    · simpa [← map_inv, h3] using (F.mem_K _).1 (inv_mem hx) w
    · rw [coe_unitaryComponent, h4]
      by_cases h : u = w
      · subst h; rw [localComponent_splitPlaceAdelicElement_self C hw]; exact hx.1
      by_cases h' : u = conjPlace E w
      · subst h'
        have := F.stab w (singleAdelicAlgebra w (x⁻¹).1) (by rw [pr_singleAdelicAlgebra]; exact hx.2)
        rw [pr_dagger_eq_localDagger C rfl, pr_singleAdelicAlgebra] at this
        rwa [localComponent_splitPlaceAdelicElement_conj C rfl h]
      · rw [localComponent_splitPlaceAdelicElement_of_ne C h h']; exact one_mem _
  dec T hT g := by
    classical
    obtain ⟨x, hx⟩ := F.glue (fun w => if w ∈ T then pr B w g.1.1 else 1)
      ((F.ae g.1.1).subset fun w hw h' => hw (by
        split_ifs; exacts [h', one_mem _]))
    obtain ⟨a, rfl⟩ := exists_G C x fun u => by
      rw [hx, hx]
      by_cases h : u ∈ T
      · rw [if_pos h, if_pos (hT u h)]; exact G_loc C _ g
      · rw [if_neg h, if_neg fun h' => h (cPl_cPl u ▸ hT _ h'), localDagger_one]; simp
    exact ⟨a, fun w h => Units.ext ((hx w).trans (if_pos h)),
      fun w h => Units.ext ((hx w).trans (if_neg h))⟩
  nhd V hV := by
    classical
    have hK : IsCompact (F.K : Set (FiniteAdelicUnitaryGroup₄ B C)) := F.K_eq ▸ (emb_G C).isCompact_preimage F.hat_cpt
    obtain ⟨T, hT⟩ := exists_subset_nhds_of_isCompact (U := (V : Set (FiniteAdelicUnitaryGroup₄ B C)))
      (V := fun T : Finset (Pl E) => (F.K : Set (FiniteAdelicUnitaryGroup₄ B C)) ∩ ⋂ w ∈ T, {g | pr B w g.1.1 = 1})
      (fun T T' => ⟨T ∪ T', fun g hg => ⟨hg.1, by
          have := hg.2; simp only [Set.mem_iInter, Finset.mem_union] at this ⊢
          exact fun w hw => this w (Or.inl hw)⟩, fun g hg => ⟨hg.1, by
          have := hg.2; simp only [Set.mem_iInter, Finset.mem_union] at this ⊢
          exact fun w hw => this w (Or.inr hw)⟩⟩)
      (fun T => hK.inter_right (isClosed_biInter fun w _ =>
        isClosed_eq ((continuous_auxiliary w).comp (emb_G C).continuous) continuous_const))
      (mem_nhdsSet_iff_forall.2 fun g hg => by
        have : g = 1 := G_ext C fun u => by
          have := (Set.mem_iInter.1 hg {u}).2
          simpa using this
        exact hV.mem_nhds (this ▸ one_mem V))
    exact ⟨T, fun g hg h => hT ⟨hg, Set.mem_iInter₂.2 fun w hw => congrArg Units.val (h w hw)⟩⟩

end

theorem tFacts : TFacts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ F => F.facts

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct WithZeroTopology Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement Polynomial

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
variable {E : Type} [Field E] [NumberField E] (w : Pl E)

abbrev PlaceCompletionIntegers : Type := w.adicCompletionIntegers E

theorem hens (g : (PlaceCompletionIntegers w)[X]) (a : PlaceCompletionIntegers w) (h0 : Valued.v ((g.eval a : PlaceCompletionIntegers w) : Ew E w) < 1)
    (h1 : Valued.v ((g.derivative.eval a : PlaceCompletionIntegers w) : Ew E w) = 1) : ∃ r : PlaceCompletionIntegers w, g.eval r = 0 := by
  have hcv : Continuous (Valued.v : Ew E w → _) :=
    Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)
  have : CompactSpace (PlaceCompletionIntegers w) := isCompact_iff_compactSpace.1 (int_cpt w)
  have hc : ∀ p : (PlaceCompletionIntegers w)[X], Continuous fun x : PlaceCompletionIntegers w => Valued.v ((p.eval x : PlaceCompletionIntegers w) : Ew E w) := fun p =>
    hcv.comp (continuous_subtype_val.comp p.continuous)
  obtain ⟨x, hx, hm⟩ := (isClosed_eq (hc g.derivative) (continuous_const (y := 1))).isCompact.exists_isMinOn
    ⟨a, h1⟩ (hc g).continuousOn
  have hx' : Valued.v ((g.derivative.eval x : PlaceCompletionIntegers w) : Ew E w) = 1 := hx
  have h2 : Valued.v ((g.eval x : PlaceCompletionIntegers w) : Ew E w) < 1 := lt_of_le_of_lt (hm h1) h0
  obtain ⟨u, hu⟩ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hx'
  refine ⟨x, by_contra fun hn => ?_⟩
  let h : PlaceCompletionIntegers w := -(↑u⁻¹ * g.eval x)
  have hh : Valued.v (h : Ew E w) ≤ Valued.v ((g.eval x : PlaceCompletionIntegers w) : Ew E w) := by
    simp only [h, NegMemClass.coe_neg, MulMemClass.coe_mul, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (↑u⁻¹ : PlaceCompletionIntegers w).2
  obtain ⟨c, e⟩ := exists_mul_sq_add_linear_part_eq_eval_add g x h
  have e2 : g.derivative.eval x * h + g.eval x = 0 := by rw [← hu]; simp [h]
  rw [add_assoc, e2, add_zero] at e
  obtain ⟨d, e3⟩ := sub_dvd_eval_sub (x + h) x g.derivative
  have h3 := hm (a := x + h) (by
    rw [Set.mem_ofPred_eq, eq_add_of_sub_eq e3, add_sub_cancel_left, AddMemClass.coe_add,
      Valuation.map_add_eq_of_lt_right, hx']
    rw [hx', MulMemClass.coe_mul, map_mul]
    exact mul_lt_one_of_lt_of_le (hh.trans_lt h2) d.2)
  simp only [Set.mem_ofPred_eq, ← e, sq, MulMemClass.coe_mul, map_mul] at h3
  have h4 : Valued.v ((g.eval x : PlaceCompletionIntegers w) : Ew E w) ≠ 0 := by simpa using hn
  have h5 := h3.trans (mul_le_mul' c.2 (mul_le_mul' hh hh))
  rw [one_mul, le_mul_iff_one_le_left (zero_lt_iff.2 h4)] at h5
  exact h2.not_ge h5

theorem root_n {n : ℕ} (hn : (n : 𝓞 E) ∉ w.asIdeal) (u : Ew E w) (hu : Valued.v (u - 1) < 1) :
    ∃ t, t ^ n = u := by
  have h1 : Valued.v u ≤ 1 := by
    rw [← sub_add_cancel u 1]; exact Valuation.map_add_le _ hu.le (by simp)
  obtain ⟨r, hr⟩ := hens w (X ^ n - C ⟨u, h1⟩) 1 (by rw [Valuation.map_sub_swap] at hu; simpa using hu) (by
    have := (w.valuation_eq_one_iff_notMem (K := E)).2 hn
    rw [← v_alg] at this
    simpa [derivative_X_pow] using this)
  exact ⟨r, by simpa [sub_eq_zero] using congrArg Subtype.val hr⟩

variable {L : Type} [Field L] [Algebra E L] [FiniteDimensional E L]

theorem norm_tmul (t : Ew E w) (x : L) : Algebra.norm (Ew E w) (t ⊗ₜ[E] x) =
    t ^ Module.finrank E L * algebraMap E _ (Algebra.norm E x) := by
  have : t ⊗ₜ[E] x = algebraMap (Ew E w) _ t * (1 ⊗ₜ[E] x) := by simp
  rw [this, map_mul, Algebra.norm_algebraMap, Module.finrank_baseChange, Algebra.norm_apply,
    Algebra.norm_apply, ← LinearMap.det_baseChange]
  congr 2
  ext y; simp

theorem norm_onto_emb [IsGalois E L] (j : L →ₐ[E] Ew E w) (a : Ew E w) :
    ∃ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y = a := by
  classical
  let π : (L ≃ₐ[E] L) → (Ew E w ⊗[E] L →ₐ[Ew E w] Ew E w) := fun τ =>
    Algebra.TensorProduct.lift (AlgHom.id _ _) (j.comp τ) fun _ _ => Commute.all _ _
  have hπ : Function.Injective π := fun τ τ' h => AlgEquiv.ext fun x => j.injective (by
    simpa [π] using DFunLike.congr_fun h (1 ⊗ₜ x))
  have hl := (linearIndependent_algHom_toLinearMap (Ew E w) (Ew E w ⊗[E] L) (Ew E w)).comp π hπ
  have hd : Fintype.card (L ≃ₐ[E] L) = Module.finrank (Ew E w) (Ew E w ⊗[E] L) := by
    rw [Module.finrank_baseChange, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hs := hl.span_eq_top_of_card_eq_finrank' (hd.trans Subspace.dual_finrank_eq.symm)
  let Φ := AlgHom.pi π
  have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun y hy => by
    rw [← Module.forall_dual_apply_eq_zero_iff (Ew E w)]
    intro φ
    have hφ : φ ∈ Submodule.span (Ew E w) (Set.range (AlgHom.toLinearMap ∘ π)) := hs ▸ Submodule.mem_top
    induction hφ using Submodule.span_induction with
    | mem x h => obtain ⟨τ, rfl⟩ := h; exact congrFun hy τ
    | zero => rfl
    | add x y _ _ h h' => simp [h, h']
    | smul c x _ h => simp [h]
  let e := AlgEquiv.ofBijective Φ ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Φ.toLinearMap) (by simp [hd])).1 hi⟩
  refine ⟨e.symm (Function.update 1 1 a), ?_⟩
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_eq_matrix_det (Pi.basisFun _ _)]
  have : Algebra.leftMulMatrix (Pi.basisFun (Ew E w) (L ≃ₐ[E] L)) (Function.update 1 1 a) =
      Matrix.diagonal (Function.update 1 1 a) := by
    ext i k
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    simp [Matrix.diagonal_apply, Pi.single_apply]
  rw [this, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

variable [NumberField L]

theorem v_int (a : 𝓞 E) : Valued.v (algebraMap (𝓞 E) (PlaceCompletionIntegers w) a : Ew E w) = w.valuation E a :=
  v_alg w a

theorem ex_emb [IsGalois E L] (hn : (Module.finrank E L).Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver w.asIdeal] (hQ : ∀ τ : L ≃ₐ[E] L, τ • Q = Q → τ = 1) : Nonempty (L →ₐ[E] Ew E w) := by
  classical
  have hM : ∀ τ : L ≃ₐ[E] L, (τ • Q).IsMaximal := fun τ =>
    Ideal.pointwise_smul_eq_comap (a := τ) Q ▸ Ideal.comap_isMaximal_of_equiv _
  obtain ⟨θ, hθ⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun τ : L ≃ₐ[E] L => τ⁻¹ • Q)
    (fun τ τ' h => by
      refine Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne (hM _) (hM _)
        fun e : τ⁻¹ • Q = τ'⁻¹ • Q => h ?_)
      have := hQ (τ * τ'⁻¹) (by rw [mul_smul, ← e, smul_inv_smul])
      exact mul_inv_eq_one.1 this) (fun τ => if τ = 1 then 0 else 1)
  have h0 : θ ∈ Q := by simpa using hθ 1
  have h1 : ∀ τ : L ≃ₐ[E] L, τ ≠ 1 → τ • θ ∉ Q := fun τ h h' => by
    have := hθ τ
    rw [if_neg h, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, smul_one] at this
    exact Ideal.IsPrime.one_notMem inferInstance (by simpa using Q.sub_mem h' this)
  obtain ⟨p, p1, p2, p3⟩ := lifts_and_natDegree_eq_and_monic
    (Algebra.IsInvariant.charpoly_mem_lifts (𝓞 E) (𝓞 L) (L ≃ₐ[E] L) θ)
    (MulSemiringAction.monic_charpoly _ θ)
  have hd : p.natDegree = Module.finrank E L := by
    rw [p2, MulSemiringAction.charpoly_eq, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [← IsGalois.card_aut_eq_finrank]
  have hp : ∀ q : (𝓞 E)[X], q.eval 0 ∈ w.asIdeal ↔ (q.map (algebraMap _ (𝓞 L))).eval 0 ∈ Q := fun q => by
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
    exact Ideal.mem_of_liesOver Q _ _
  have hv : ∀ q : (𝓞 E)[X], Valued.v (((q.map (algebraMap _ (PlaceCompletionIntegers w))).eval 0 : PlaceCompletionIntegers w) : Ew E w) =
      w.valuation E (q.eval 0 : 𝓞 E) := fun q => by
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, v_int]
  have e := MulSemiringAction.charpoly_eq (L ≃ₐ[E] L) θ
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), one_smul, ← p1] at e
  obtain ⟨r, hr⟩ := hens w (p.map (algebraMap _ _)) 0 (by
    rw [hv, w.valuation_lt_one_iff_mem, hp, e]
    simpa using Q.mul_mem_right _ h0) (by
    rw [derivative_map, hv, w.valuation_eq_one_iff_notMem, hp, ← derivative_map, e, derivative_mul]
    intro h
    simp only [eval_add, eval_mul, derivative_X_sub_C, eval_one, one_mul, eval_sub, eval_X, eval_C,
      zero_sub, eval_prod, neg_mul] at h
    obtain ⟨τ, a, b⟩ := Ideal.IsPrime.prod_mem_iff.1
      ((Q.add_mem_iff_left (Q.neg_mem (Q.mul_mem_right _ h0))).1 h)
    exact h1 τ (Finset.ne_of_mem_erase a) (neg_mem_iff.1 b))
  have hi : IsIntegral E (θ : L) := Algebra.IsIntegral.isIntegral _
  have hm : (minpoly E (θ : L)).natDegree = Module.finrank E L := by
    refine ((Nat.dvd_prime hn).1 (minpoly.degree_dvd hi)).resolve_left fun h => ?_
    obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 h
    have : Nontrivial (L ≃ₐ[E] L) := Finite.one_lt_card_iff_nontrivial.1
      (by rw [IsGalois.card_aut_eq_finrank]; exact hn.one_lt)
    obtain ⟨τ, hτ⟩ := exists_ne (1 : L ≃ₐ[E] L)
    refine h1 τ hτ ((RingOfIntegers.ext ?_ : θ = τ • θ) ▸ h0)
    change (θ : L) = τ θ
    rw [← hx, τ.commutes]
  have hq : p.map (algebraMap _ E) = minpoly E (θ : L) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (p3.map _) (minpoly.dvd _ _ ?_)
      (by rw [p3.natDegree_map, hd, hm])
    have := MulSemiringAction.eval_charpoly (L ≃ₐ[E] L) θ
    rw [← p1, eval_map_algebraMap] at this
    rw [aeval_map_algebraMap, RingOfIntegers.coe_eq_algebraMap, aeval_algebraMap_apply, this, map_zero]
  have ht := (Field.primitive_element_iff_minpoly_natDegree_eq E (θ : L)).2 hm
  refine ⟨((IntermediateField.adjoin.powerBasis hi).lift (r : Ew E w) ?_).comp
    ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv).symm⟩
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, ← hq, aeval_map_algebraMap]
  rw [eval_map_algebraMap] at hr
  have : IsScalarTower (𝓞 E) (PlaceCompletionIntegers w) (Ew E w) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (aeval_algebraMap_apply (Ew E w) r p).trans (by rw [hr, map_zero])

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
section

open scoped NumberField TensorProduct Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
attribute [local instance] Ideal.Quotient.field
variable {E : Type} [Field E] [NumberField E] (w : Pl E)
  {L : Type} [Field L] [Algebra E L] [FiniteDimensional E L] [NumberField L] [IsGalois E L]

theorem algebraMap_ringOfIntegers_norm_eq_prod (x : 𝓞 L) :
    algebraMap _ (𝓞 L) (RingOfIntegers.norm E x) = ∏ τ : L ≃ₐ[E] L, τ • x := by
  refine RingOfIntegers.ext ?_
  rw [RingOfIntegers.coe_algebraMap_norm, Algebra.norm_eq_prod_automorphisms,
    RingOfIntegers.coe_eq_algebraMap (∏ _, _), map_prod]
  rfl

theorem denom {ι : Type} [Finite ι] (e : ι → E) (h : ∀ i, w.valuation E (e i) ≤ 1) :
    ∃ s ∉ w.asIdeal, ∃ x : ι → 𝓞 E, ∀ i, (s : E) * e i = x i := by
  classical
  have := Fintype.ofFinite ι
  choose a b hab using fun i => w.exists_primeCompl_mul_eq_of_integer (e i) (h i)
  refine ⟨(∏ i, b i : w.asIdeal.primeCompl), (∏ i, b i).2,
    fun i => a i * ∏ j ∈ Finset.univ.erase i, (b j : 𝓞 E), fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_finsetProd, map_mul, ← hab]
  ring

theorem norm_of_cong (hn : ((Module.finrank E L : ℕ) : 𝓞 E) ∉ w.asIdeal) (c : 𝓞 E) (hc : c ∉ w.asIdeal)
    (x : 𝓞 L) (h : RingOfIntegers.norm E x - c ∈ w.asIdeal) :
    ∃ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y = algebraMap E _ c := by
  have h1 : RingOfIntegers.norm E x ∉ w.asIdeal := fun a => hc (by simpa using w.asIdeal.sub_mem a h)
  have h2 := (w.valuation_eq_one_iff_notMem (K := E)).2 h1
  have h0 : ((RingOfIntegers.norm E x : 𝓞 E) : E) ≠ 0 := fun e => by simp [e] at h2
  obtain ⟨t, ht⟩ := root_n w hn (algebraMap E _ (c / RingOfIntegers.norm E x)) (by
    rw [← map_one (algebraMap E (Ew E w)), ← map_sub, v_alg, div_sub_one h0, map_div₀, h2, div_one,
      Valuation.map_sub_swap]
    simpa using (w.valuation_lt_one_iff_mem (K := E) _).2 h)
  exact ⟨t ⊗ₜ x, by rw [norm_tmul, ht, ← map_mul, ← RingOfIntegers.coe_norm, div_mul_cancel₀ _ h0]⟩

variable (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver w.asIdeal] (hS : ∀ τ : L ≃ₐ[E] L, τ • Q = Q)
  (hf : Module.finrank (𝓞 E ⧸ w.asIdeal) (𝓞 L ⧸ Q) = Module.finrank E L)

include hS in
theorem ringOfIntegers_norm_notMem_of_notMem {x : 𝓞 L} (hx : x ∉ Q) : RingOfIntegers.norm E x ∉ w.asIdeal := fun h => by
  rw [Ideal.mem_of_liesOver Q, algebraMap_ringOfIntegers_norm_eq_prod, Ideal.IsPrime.prod_mem_iff] at h
  obtain ⟨τ, -, h⟩ := h
  rw [← hS τ, Ideal.smul_mem_pointwise_smul_iff] at h
  exact hx h

include hS hf in
theorem exists_ringOfIntegers_norm_sub_mem (c : 𝓞 E) : ∃ x : 𝓞 L, RingOfIntegers.norm E x - c ∈ w.asIdeal := by
  have := w.isMaximal
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField L))
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective (𝓞 E ⧸ w.asIdeal) (𝓞 L ⧸ Q) (Ideal.Quotient.mk _ c)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f := fun τ : L ≃ₐ[E] L => Ideal.Quotient.stabilizerHom Q w.asIdeal (L ≃ₐ[E] L) ⟨τ, hS τ⟩
  have hb : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨fun σ => by
    obtain ⟨τ, h⟩ := Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[E] L) w.asIdeal Q σ
    exact ⟨τ.1, h⟩, by rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hf]⟩
  refine ⟨x, ?_⟩
  rw [Ideal.mem_of_liesOver Q, map_sub, ← Ideal.Quotient.eq, algebraMap_ringOfIntegers_norm_eq_prod, map_prod]
  have := Algebra.norm_eq_prod_automorphisms (𝓞 E ⧸ w.asIdeal) (Ideal.Quotient.mk Q x)
  rw [hx, ← hb.prod_comp] at this
  exact this.symm

include hf in
theorem ex_basis : ∃ (b : Fin (Module.finrank E L) → 𝓞 L) (B : Module.Basis (Fin (Module.finrank E L)) E L),
    (∀ i, B i = b i) ∧ (∀ x : _ → 𝓞 E, ∑ i, x i • b i ∈ Q → ∀ i, x i ∈ w.asIdeal) ∧
    ∀ (z : 𝓞 L) i, w.valuation E (B.repr z i) ≤ 1 := by
  have := w.isMaximal
  have : Nonempty (Fin (Module.finrank E L)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let β := Module.finBasisOfFinrankEq _ _ hf
  choose b hb using fun i => Ideal.Quotient.mk_surjective (β i)
  have k1 : ∀ x : _ → 𝓞 E, ∑ i, x i • b i ∈ Q → ∀ i, x i ∈ w.asIdeal := fun x h i => by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
    refine Fintype.linearIndependent_iff.1 β.linearIndependent (fun i => Ideal.Quotient.mk _ (x i)) ?_ i
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hb, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  have k2 : ∀ (c : _ → E) (z : 𝓞 L), ∑ i, c i • (b i : L) = z → ∀ i, w.valuation E (c i) ≤ 1 := by
    intro c z h
    obtain ⟨k, hk⟩ := Finite.exists_max fun i => w.valuation E (c i)
    refine fun i => (hk i).trans (not_lt.1 fun h1 => ?_)
    have c0 : c k ≠ 0 := fun e => by simp [e] at h1
    have h2 : w.valuation E (c k)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    obtain ⟨s, hs, x, hx⟩ := denom w (fun o : Option _ => o.elim (c k)⁻¹ fun i => c i / c k) (by
      rintro (_ | i)
      · exact h2.le
      · exact (map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (hk i) zero_le))
    have h3 : x none ∈ w.asIdeal := by
      rw [← w.valuation_lt_one_iff_mem (K := E)]
      exact (congrArg _ (hx none)).symm.trans_lt
        ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (w.valuation_le_one s)).trans_lt h2))
    have h4 : ∑ i, x (some i) • b i = algebraMap _ _ (x none) * z := by
      refine RingOfIntegers.ext ?_
      have e : ∀ a : 𝓞 E, algebraMap (𝓞 L) L (algebraMap _ _ a) = algebraMap E L a := fun _ => rfl
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, Algebra.smul_def, map_mul, e] at h hx ⊢
      simp only [← hx, ← h, Finset.mul_sum, Option.elim, map_mul, div_eq_mul_inv]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h5 := k1 _ (h4 ▸ Q.mul_mem_right _ ((Ideal.mem_of_liesOver Q _ _).1 h3)) k
    have h6 : s = x (some k) := RingOfIntegers.ext (by simpa [c0] using hx (some k))
    exact hs (h6 ▸ h5)
  have hl : LinearIndependent E fun i => (b i : L) := Fintype.linearIndependent_iff.2 fun c h i => by
    by_contra c0
    obtain ⟨p, hp⟩ := w.valuation_exists_uniformizer E
    have := k2 (fun j => p⁻¹ * (c i)⁻¹ * c j) 0 (by
      simp only [mul_smul _ (c _), ← Finset.smul_sum, h]; simp) i
    rw [inv_mul_cancel_right₀ c0, map_inv₀, hp] at this
    exact (one_lt_inv₀ WithZero.exp_pos).2 exp_lt |>.not_ge this
  let B := basisOfLinearIndependentOfCardEqFinrank hl (Fintype.card_fin _)
  have hB : ∀ i, B i = b i := fun i => by simp [B]
  exact ⟨b, B, hB, k1, fun z => k2 _ z (by simp only [← hB, B.sum_repr])⟩

include hS hf in
theorem inert (y : Ew E w ⊗[E] L) (hy : y ≠ 0) : ∃ t : Ew E w, t ≠ 0 ∧
    Valued.v (Algebra.norm (Ew E w) y) = Valued.v t ^ Module.finrank E L := by
  obtain ⟨b, B, hB, k1, k2⟩ := ex_basis w Q hf
  have : Nonempty (Fin (Module.finrank E L)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let B' := Algebra.TensorProduct.basis (Ew E w) B
  let M : _ → Matrix _ _ (PlaceCompletionIntegers w) := fun i => Matrix.of fun j k =>
    ⟨algebraMap E _ (B.repr (b i * b k : 𝓞 L) j), (v_alg w _).trans_le (k2 _ j)⟩
  have hN : ∀ u : _ → PlaceCompletionIntegers w, Algebra.norm (Ew E w) (∑ i, (u i : Ew E w) • B' i) =
      ((∑ i, u i • M i).det : PlaceCompletionIntegers w) := fun u => by
    rw [Algebra.norm_eq_matrix_det B']
    refine Eq.trans ?_ ((w.adicCompletionIntegers E).subtype.map_det _).symm
    congr 1
    refine Matrix.ext fun j k => ?_
    simp [Algebra.leftMulMatrix_eq_repr_mul, Matrix.sum_apply, M, B', hB, Finset.sum_mul, mul_comm]
  have hU : ∀ u : _ → PlaceCompletionIntegers w, ∀ k, Valued.v (u k : Ew E w) = 1 →
      Valued.v ((∑ i, u i • M i).det : PlaceCompletionIntegers w).1 = 1 := fun u k hk => by
    choose x hx using fun i => approx_int w (u i) (u i).2
    have h1 : ∀ i, IsLocalRing.residue _ (algebraMap _ (PlaceCompletionIntegers w) (x i)) = IsLocalRing.residue _ (u i) :=
      fun i => by rw [← sub_eq_zero, ← map_sub, nonunit_iff]; exact hx i
    have h2 : ∑ i, x i • b i ∉ Q := fun h => by
      have := h1 k
      rw [(nonunit_iff w _).2 ((v_int w _).trans_lt ((w.valuation_lt_one_iff_mem _).2 (k1 x h k))),
        eq_comm, nonunit_iff] at this
      exact this.ne hk
    have h3 := hN fun i => algebraMap _ _ (x i)
    have h4 : ∑ i, (algebraMap _ (PlaceCompletionIntegers w) (x i) : Ew E w) • B' i = 1 ⊗ₜ ((∑ i, x i • b i : 𝓞 L) : L) := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def (x i), map_mul]
      change algebraMap E (Ew E w) (x i) • B' i = 1 ⊗ₜ (algebraMap E L (x i : E) * (b i : L))
      rw [← Algebra.smul_def, algebraMap_smul, TensorProduct.tmul_smul, ← hB]; simp [B']
    rw [h4, norm_tmul, one_pow, one_mul, ← RingOfIntegers.coe_norm] at h3
    have h5 := (w.valuation_eq_one_iff_notMem (K := E)).2 (ringOfIntegers_norm_notMem_of_notMem w Q hS h2)
    rw [← v_alg, h3] at h5
    refine le_antisymm (∑ i, u i • M i).det.2 (not_lt.1 fun h => h5.not_lt ?_)
    rw [← nonunit_iff] at h ⊢
    rw [← h, RingHom.map_det, RingHom.map_det]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, h1]
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => Valued.v (B'.repr y i)
  have c0 : B'.repr y k ≠ 0 := fun e => hy (B'.repr.injective (Finsupp.ext fun i => by
    simpa [e] using hk i))
  let u : _ → PlaceCompletionIntegers w := fun i => ⟨B'.repr y i / B'.repr y k,
    (map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (hk i) zero_le)⟩
  have e : y = algebraMap (Ew E w) _ (B'.repr y k) * ∑ i, (u i : Ew E w) • B' i := by
    rw [← Algebra.smul_def, Finset.smul_sum]
    simp only [u, smul_smul, mul_div_cancel₀ _ c0, B'.sum_repr]
  refine ⟨_, c0, ?_⟩
  conv_lhs => rw [e]
  rw [map_mul, Algebra.norm_algebraMap, Module.finrank_baseChange, hN, map_mul,
    hU u k (by simp [u, c0]), mul_one, map_pow]

include hS hf in
theorem inert_field : IsField (Ew E w ⊗[E] L) := by
  refine ⟨exists_pair_ne _, mul_comm, fun {y} hy => ?_⟩
  obtain ⟨t, t0, ht⟩ := inert w Q hS hf y hy
  have : Algebra.norm (Ew E w) y ≠ 0 := fun e => by
    rw [e, map_zero] at ht
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 t0) ht.symm
  exact (LinearMap.equivOfDetNeZero _ this).surjective 1

theorem prime_split_inert_dichotomy (hn : (Module.finrank E L).Prime) (he : Q.ramificationIdx (𝓞 E) = 1) :
    (Q.inertiaDeg (𝓞 E) = 1 → ∀ a, ∃ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y = a) ∧
    (Q.inertiaDeg (𝓞 E) ≠ 1 → (∀ τ : L ≃ₐ[E] L, τ • Q = Q) ∧
      Module.finrank (𝓞 E ⧸ w.asIdeal) (𝓞 L ⧸ Q) = Module.finrank E L) := by
  have := w.isMaximal
  have e1 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[E] L) w.asIdeal Q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal Q (L ≃ₐ[E] L), he] at e1
  have e2 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := L ≃ₐ[E] L) w.asIdeal Q
  rw [e1, one_mul] at e2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Subgroup.card_eq_one] at e2
    obtain ⟨j⟩ := ex_emb w hn Q fun τ hτ => Subgroup.mem_bot.1 (e2 ▸ hτ)
    exact norm_onto_emb w j
  · have h1 := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer (L ≃ₐ[E] L) Q)
    rw [IsGalois.card_aut_eq_finrank, Nat.dvd_prime hn, e2, or_iff_right h] at h1
    refine ⟨fun τ => ?_, by rw [← h1, Ideal.inertiaDeg_eq_of_isMaximal w.asIdeal]⟩
    rw [h1, ← IsGalois.card_aut_eq_finrank, Subgroup.card_eq_iff_eq_top] at e2
    exact (e2 ▸ Subgroup.mem_top τ : τ ∈ MulAction.stabilizer (L ≃ₐ[E] L) Q)

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
