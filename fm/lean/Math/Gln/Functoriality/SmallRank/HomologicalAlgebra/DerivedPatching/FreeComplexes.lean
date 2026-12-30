import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

namespace DerivedPatching
abbrev SquareMatrix₉ (n : ℕ) (A : Type) : Type := Matrix (Fin n) (Fin n) A
section
variable {A : Type} [CommRing A] {n : ℕ}
def RaisesDegreeBy (dg : Fin n → ℕ) (e : ℤ) (X : SquareMatrix₉ n A) : Prop := ∀ i j, (dg i : ℤ) ≠ dg j + e → X i j = 0
def Dif (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) : Prop := RaisesDegreeBy dg 1 d ∧ d * d = 0
def IsMatrixChainMap (dg : Fin n → ℕ) (d X : SquareMatrix₉ n A) : Prop := RaisesDegreeBy dg 0 X ∧ X * d = d * X
def IsMatrixNullHomotopic (dg : Fin n → ℕ) (d X : SquareMatrix₉ n A) : Prop := ∃ h, RaisesDegreeBy dg (-1) h ∧ X = d * h + h * d
def KillsCohomology₃ (dg : Fin n → ℕ) (d X : SquareMatrix₉ n A) (j : ℕ) : Prop :=
  ∀ v : Fin n → A, (∀ i, dg i ≠ j → v i = 0) → d *ᵥ v = 0 → ∃ u, X *ᵥ v = d *ᵥ u
structure Act {B P : Type} [CommRing B] [CommRing P] (σ : B →+* P) (s : B →+* A) (dg : Fin n → ℕ)
    (d : SquareMatrix₉ n A) (τ : P → SquareMatrix₉ n A) : Prop where
  dif : Dif dg d
  chn : ∀ f, IsMatrixChainMap dg d (τ f)
  add : ∀ f g, IsMatrixNullHomotopic dg d (τ (f + g) - (τ f + τ g))
  mul : ∀ f g, IsMatrixNullHomotopic dg d (τ (f * g) - τ f * τ g)
  sc : ∀ b, IsMatrixNullHomotopic dg d (τ (σ b) - Matrix.scalar _ (s b))
def Cong {P : Type} (𝔟 : Ideal A) (dg : Fin n → ℕ) (d d' : SquareMatrix₉ n A) (τ τ' : P → SquareMatrix₉ n A) : Prop :=
  d.map (Ideal.Quotient.mk 𝔟) = d'.map (Ideal.Quotient.mk 𝔟) ∧
    ∀ f, IsMatrixNullHomotopic dg (d.map (Ideal.Quotient.mk 𝔟)) ((τ f - τ' f).map (Ideal.Quotient.mk 𝔟))
def Ann {P A' : Type} [CommRing A'] (s : A →+* A') (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (τ : P → SquareMatrix₉ n A) (j : ℕ) :
    Set P := {f | KillsCohomology₃ dg (d.map s) ((τ f).map s) j}
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l}
noncomputable def cc (E : Cf l) (h : ℕ) : PS E h →+* OE E := MvPowerSeries.constantCoeff
def maximalIdealExtension₂ (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] : Ideal A :=
  Ideal.span {s | ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧ s = algebraMap _ A o}
structure IharaAvoidance (P : CompleteNoetherianLocalAlgebra E) (I : Bool → Ideal P.R) (e : ℕ) : Prop where
  dim : ∀ k, quotientKrullDim P (I k ⊔ lam P) ≤ e
  ex : ∃ x' : Ideal P.R, x'.IsPrime ∧ (l : P.R) ∉ x' ∧
    (∀ 𝔭 : Ideal P.R, 𝔭.IsPrime → I false ≤ 𝔭 → (e + 1 : ℕ) ≤ quotientKrullDim P 𝔭 → 𝔭 = x') ∧
    ∀ y ∈ V P (I true), IharaAvoidanceHypotheses P (I true) x' e y

structure Cx (T : Type) [CommRing T] : Type 1 where
  X : ℕ → Type
  [addCommGroup₂ : ∀ j, AddCommGroup (X j)]
  [mod : ∀ j, Module T (X j)]
  d : ∀ j, X j →ₗ[T] X (j + 1)
  sq : ∀ j v, d (j + 1) (d j v) = 0
attribute [instance] Cx.addCommGroup₂ Cx.mod
section
variable {T : Type} [CommRing T] (C : Cx T)
def Cx.B : ∀ j, Submodule T (C.X j)
  | 0 => ⊥
  | j + 1 => LinearMap.range (C.d j)
def Cx.Z (𝔟 : Ideal T) (j : ℕ) : Submodule T (C.X j) := (𝔟 • ⊤ : Submodule T _).comap (C.d j)
abbrev Cx.H (𝔟 : Ideal T) (j : ℕ) : Type :=
  C.Z 𝔟 j ⧸ (C.B j ⊔ 𝔟 • ⊤).submoduleOf (C.Z 𝔟 j)
abbrev Cx.LocalizedQuotientCohomology (𝔪 : Ideal T) [𝔪.IsPrime] (𝔟 : Ideal T) (j : ℕ) : Type :=
  LocalizedModule 𝔪.primeCompl (C.H 𝔟 j)
def Cx.Ann (𝔪 𝔟 : Ideal T) (j : ℕ) : Set T :=
  {f | ∀ v ∈ C.Z 𝔟 j, ∃ s ∉ 𝔪, (s * f) • v ∈ C.B j ⊔ 𝔟 • ⊤}
def Cx.Eqv (C' : Cx T) (𝔟 : Ideal T) : Prop :=
  ∃ u : ∀ j, (C.X j ⧸ (𝔟 • ⊤ : Submodule T _)) ≃ₗ[T] (C'.X j ⧸ (𝔟 • ⊤ : Submodule T _)),
    ∀ j v v', u j (Submodule.Quotient.mk v) = Submodule.Quotient.mk v' →
      u (j + 1) (Submodule.Quotient.mk (C.d j v)) = Submodule.Quotient.mk (C'.d j v')
def Cx.HasProductTerms {A : Type} [CommRing A] (s : A →+* T) : Prop :=
  ∀ j, ∃ (ι : Type) (u : C.X j ≃+ (ι → A)), ∀ a v, u (s a • v) = a • u v
end

namespace C
def Ghost : Prop := ∀ (A : Type) [CommRing A] (n m : ℕ) (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (X : Fin (m + 1) → SquareMatrix₉ n A),
  Dif dg d → (∀ i, dg i ≤ m) → (∀ i, IsMatrixChainMap dg d (X i) ∧ ∀ j, KillsCohomology₃ dg d (X i) j) →
  IsMatrixNullHomotopic dg d (List.ofFn X).prod
def CalegariGeraghtySupport : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (P : CompleteNoetherianLocalAlgebra E) (h n e d₀ a : ℕ) (σ : PS E h →ₐ[OE E] P.R)
  (dg : Fin n → ℕ) (d : SquareMatrix₉ n (PS E h)) (τ : P.R → SquareMatrix₉ n (PS E h)) (y : Pt P), FiniteDimensional ℚ_[l] E →
  Act (σ : PS E h →+* P.R) (RingHom.id _) dg d τ → e + d₀ ≤ h →
  (∀ (𝔭 : Ideal P.R) j, 𝔭.IsPrime → Ann (RingHom.id _) dg d τ j ⊆ 𝔭 → quotientKrullDim P 𝔭 ≤ (e + 1 : ℕ)) →
  (∀ i, y (σ (MvPowerSeries.X i)) = 0) → (∃ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y) →
  (∀ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y → a ≤ j ∧ j ≤ a + d₀) →
  ∃ (x : Ideal P.R) (j₀ : ℕ), x.IsPrime ∧ y ∈ V P x ∧ (e + 1 : ℕ) ≤ quotientKrullDim P x ∧
    ∀ j, Ann (RingHom.id _) dg d τ j ⊆ x ↔ j = j₀
def Cyc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (P : CompleteNoetherianLocalAlgebra E) (h n e δ : ℕ) (σ : PS E h →ₐ[OE E] P.R)
  (dg : Fin n → ℕ) (d : Bool → SquareMatrix₉ n (PS E h)) (τ : Bool → P.R → SquareMatrix₉ n (PS E h)) (I : Bool → Ideal P.R)
  (x : Ideal P.R) (j₀ : ℕ), FiniteDimensional ℚ_[l] E →
  (∀ k, Act (σ : PS E h →+* P.R) (RingHom.id _) dg (d k) (τ k)) →
  Cong (maximalIdealExtension₂ E _) dg (d true) (d false) (τ true) (τ false) →
  (∀ k, ∀ f ∈ I k, IsMatrixNullHomotopic dg (d k) (τ k f ^ δ)) → IharaAvoidance P I e → x.IsPrime → (e + 1 : ℕ) ≤ quotientKrullDim P x →
  (∀ j, Ann (RingHom.id _) dg (d true) (τ true) j ⊆ x ↔ j = j₀) →
  ∀ y ∈ V P (I true), ∃ j, Ann (RingHom.id _) dg (d true) (τ true) j ⊆ RingHom.ker y
def ComplexNakayama : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (P : CompleteNoetherianLocalAlgebra E) (h n : ℕ) (σ : PS E h →ₐ[OE E] P.R)
  (dg : Fin n → ℕ) (d : SquareMatrix₉ n (PS E h)) (τ : P.R → SquareMatrix₉ n (PS E h)) (y : Pt P) (j : ℕ),
  FiniteDimensional ℚ_[l] E → Act (σ : PS E h →+* P.R) (RingHom.id _) dg d τ →
  (∀ i, y (σ (MvPowerSeries.X i)) = 0) → Ann (RingHom.id _) dg d τ j ⊆ RingHom.ker y →
  Ann (cc E h) dg d τ j ⊆ RingHom.ker y
def Min : Prop := ∀ (A T : Type) [CommRing A] [CommRing T] (s : A →+* T) (𝔫 𝔩 𝔪A : Ideal A) (𝔪 : Ideal T)
  [𝔪.IsMaximal] (C : Bool → Cx T) (n : ℕ) (dg : Fin n → ℕ), IsNoetherianRing A → 𝔪A.IsMaximal → Finite (A ⧸ 𝔫) →
  𝔫 ≤ 𝔩 → 𝔩 ≤ 𝔪A → (∃ r, 𝔪A ^ r ≤ 𝔫) → 𝔪A.map s ≤ 𝔪 → (∀ k, (C k).HasProductTerms s) → (C true).Eqv (C false) (𝔩.map s) →
  (∀ j, Finite ((C true).LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j) ∧
    Nat.card ((C true).LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j) = Nat.card (A ⧸ 𝔪A) ^ (Finset.univ.filter fun i => dg i = j).card) →
  ∃ (d : Bool → SquareMatrix₉ n (A ⧸ 𝔫)) (τ : Bool → T → SquareMatrix₉ n (A ⧸ 𝔫)), (∀ k, Act s (Ideal.Quotient.mk 𝔫) dg (d k) (τ k)) ∧
    Cong (𝔩.map (Ideal.Quotient.mk 𝔫)) dg (d true) (d false) (τ true) (τ false) ∧
    (∀ k, ∀ f ∈ 𝔪, ∃ r, IsMatrixNullHomotopic dg (d k) (τ k f ^ r)) ∧
    ∀ k (𝔟 : Ideal A) (h𝔟 : 𝔫 ≤ 𝔟) j,
      Ann (Ideal.Quotient.factor h𝔟) dg (d k) (τ k) j = (C k).Ann 𝔪 (𝔟.map s) j
end C
end DerivedPatching
end
section

open scoped Matrix

namespace DerivedPatching.GradedMatrixComplexes
section
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ} {dg : Fin n → ℕ} {d X Y : SquareMatrix₉ n A}

theorem gr_mul {a b : ℤ} (hX : RaisesDegreeBy dg a X) (hY : RaisesDegreeBy dg b Y) : RaisesDegreeBy dg (a + b) (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : (dg i : ℤ) = dg k + a
  · rw [hY k j (fun h' => hij (by omega)), mul_zero]
  · rw [hX i k h, zero_mul]

theorem gr_add {a : ℤ} (hX : RaisesDegreeBy dg a X) (hY : RaisesDegreeBy dg a Y) : RaisesDegreeBy dg a (X + Y) := fun i j h => by
  simp [hX i j h, hY i j h]

theorem gr_sub {a : ℤ} (hX : RaisesDegreeBy dg a X) (hY : RaisesDegreeBy dg a Y) : RaisesDegreeBy dg a (X - Y) := fun i j h => by
  simp [hX i j h, hY i j h]

theorem gr_neg {a : ℤ} (hX : RaisesDegreeBy dg a X) : RaisesDegreeBy dg a (-X) := fun i j h => by simp [hX i j h]

theorem gr_scalar (a : A) : RaisesDegreeBy dg 0 (Matrix.scalar (Fin n) a) := fun i j h => by
  have : i ≠ j := fun e => h (by simp [e])
  simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ this]

theorem gr_one : RaisesDegreeBy dg 0 (1 : SquareMatrix₉ n A) := by simpa using gr_scalar (dg := dg) (1 : A)

theorem gr_map (φ : A →+* A') {a : ℤ} (hX : RaisesDegreeBy dg a X) : RaisesDegreeBy dg a (X.map φ) := fun i j h => by
  simp [hX i j h]

theorem isMatrixChainMap_one : IsMatrixChainMap dg d 1 := ⟨gr_one, by simp⟩

theorem isMatrixChainMap_mul (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) : IsMatrixChainMap dg d (X * Y) :=
  ⟨by simpa using gr_mul hX.1 hY.1, by rw [mul_assoc, hY.2, ← mul_assoc, hX.2, mul_assoc]⟩

theorem isMatrixChainMap_pow (hX : IsMatrixChainMap dg d X) (k : ℕ) : IsMatrixChainMap dg d (X ^ k) := by
  induction k with
  | zero => simpa using isMatrixChainMap_one
  | succ k ih => rw [pow_succ]; exact isMatrixChainMap_mul ih hX

theorem isMatrixChainMap_add (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) : IsMatrixChainMap dg d (X + Y) :=
  ⟨gr_add hX.1 hY.1, by rw [add_mul, mul_add, hX.2, hY.2]⟩

theorem isMatrixChainMap_sub (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) : IsMatrixChainMap dg d (X - Y) :=
  ⟨gr_sub hX.1 hY.1, by rw [sub_mul, mul_sub, hX.2, hY.2]⟩

theorem isMatrixChainMap_scalar (a : A) : IsMatrixChainMap dg d (Matrix.scalar (Fin n) a) :=
  ⟨gr_scalar a, by ext i j; simp [Matrix.scalar_apply, mul_comm]⟩

theorem isMatrixChainMap_map (φ : A →+* A') (hX : IsMatrixChainMap dg d X) : IsMatrixChainMap dg (d.map φ) (X.map φ) :=
  ⟨gr_map φ hX.1, by simp only [← RingHom.mapMatrix_apply, ← map_mul, hX.2]⟩

theorem dif_map (φ : A →+* A') (hd : Dif dg d) : Dif dg (d.map φ) :=
  ⟨gr_map φ hd.1, by simp only [← RingHom.mapMatrix_apply, ← map_mul, hd.2, map_zero]⟩

theorem isMatrixNullHomotopic_zero : IsMatrixNullHomotopic dg d 0 := ⟨0, fun _ _ _ => rfl, by simp⟩

theorem isMatrixNullHomotopic_add (hX : IsMatrixNullHomotopic dg d X) (hY : IsMatrixNullHomotopic dg d Y) : IsMatrixNullHomotopic dg d (X + Y) := by
  obtain ⟨a, ha, rfl⟩ := hX
  obtain ⟨b, hb, rfl⟩ := hY
  exact ⟨a + b, gr_add ha hb, by simp only [mul_add, add_mul]; abel⟩

theorem isMatrixNullHomotopic_neg (hX : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg d (-X) := by
  obtain ⟨a, ha, rfl⟩ := hX
  exact ⟨-a, gr_neg ha, by simp only [mul_neg, neg_mul]; abel⟩

theorem isMatrixNullHomotopic_sub (hX : IsMatrixNullHomotopic dg d X) (hY : IsMatrixNullHomotopic dg d Y) : IsMatrixNullHomotopic dg d (X - Y) := by
  rw [sub_eq_add_neg]; exact isMatrixNullHomotopic_add hX (isMatrixNullHomotopic_neg hY)

theorem isMatrixNullHomotopic_of_sub (hX : IsMatrixNullHomotopic dg d X) (hY : IsMatrixNullHomotopic dg d (Y - X)) : IsMatrixNullHomotopic dg d Y := by
  simpa using isMatrixNullHomotopic_add hY hX

theorem isMatrixNullHomotopic_mul_left (hY : IsMatrixChainMap dg d Y) (hX : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg d (Y * X) := by
  obtain ⟨a, ha, rfl⟩ := hX
  refine ⟨Y * a, by simpa using gr_mul hY.1 ha, ?_⟩
  rw [mul_add, ← mul_assoc, hY.2, mul_assoc, mul_assoc]

theorem isMatrixNullHomotopic_mul_right (hY : IsMatrixChainMap dg d Y) (hX : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg d (X * Y) := by
  obtain ⟨a, ha, rfl⟩ := hX
  refine ⟨a * Y, by simpa using gr_mul ha hY.1, ?_⟩
  simp only [add_mul, mul_assoc, hY.2]

theorem isMatrixNullHomotopic_map (φ : A →+* A') (hX : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg (d.map φ) (X.map φ) := by
  obtain ⟨a, ha, rfl⟩ := hX
  exact ⟨a.map φ, gr_map φ ha, by simp only [← RingHom.mapMatrix_apply, map_add, map_mul]⟩

theorem exists_coboundary_of_isMatrixNullHomotopic (hX : IsMatrixNullHomotopic dg d X) {v : Fin n → A} (hv : d *ᵥ v = 0) : ∃ u, X *ᵥ v = d *ᵥ u := by
  obtain ⟨a, _, rfl⟩ := hX
  exact ⟨a *ᵥ v, by simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv]⟩

theorem killsCohomology_of_isMatrixNullHomotopic (hX : IsMatrixNullHomotopic dg d X) (j : ℕ) : KillsCohomology₃ dg d X j := fun _ _ hv => exists_coboundary_of_isMatrixNullHomotopic hX hv

def MatrixCocycles₂ (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (j : ℕ) : Submodule A (Fin n → A) where
  carrier := {v | (∀ i, dg i ≠ j → v i = 0) ∧ d *ᵥ v = 0}
  add_mem' := fun {a b} ha hb => ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi],
    by rw [Matrix.mulVec_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := fun c v hv => ⟨fun i hi => by simp [hv.1 i hi],
    by rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩

def MatrixCoboundaries (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (j : ℕ) : Submodule A (MatrixCocycles₂ dg d j) where
  carrier := {z | ∃ u, (z : Fin n → A) = d *ᵥ u}
  add_mem' := fun {a b} ⟨u, hu⟩ ⟨w, hw⟩ => ⟨u + w, by simp [Matrix.mulVec_add, hu, hw]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c z ⟨u, hu⟩ => ⟨c • u, by simp [Matrix.mulVec_smul, hu]⟩

abbrev Q (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (j : ℕ) : Type := MatrixCocycles₂ dg d j ⧸ MatrixCoboundaries dg d j

def zm (hX : IsMatrixChainMap dg d X) (j : ℕ) : MatrixCocycles₂ dg d j →ₗ[A] MatrixCocycles₂ dg d j :=
  (Matrix.mulVecLin X).restrict fun v hv => ⟨fun i hi => by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : dg k = j
      · rw [hX.1 i k (by omega), zero_mul]
      · rw [hv.1 k hk, mul_zero],
    by
      change d *ᵥ (X *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, ← hX.2, ← Matrix.mulVec_mulVec, hv.2, Matrix.mulVec_zero]⟩

@[simp] theorem coe_zm_eq_mulVec (hX : IsMatrixChainMap dg d X) (j : ℕ) (z : MatrixCocycles₂ dg d j) :
    (zm hX j z : Fin n → A) = X *ᵥ (z : Fin n → A) := rfl

def qm (hX : IsMatrixChainMap dg d X) (j : ℕ) : Q dg d j →ₗ[A] Q dg d j :=
  Submodule.mapQ _ _ (zm hX j) fun z ⟨u, hu⟩ => ⟨X *ᵥ u, by
    simp only [coe_zm_eq_mulVec, hu, Matrix.mulVec_mulVec, hX.2]⟩

theorem cohomologyMap_mk₆ (hX : IsMatrixChainMap dg d X) (j : ℕ) (z : MatrixCocycles₂ dg d j) :
    qm hX j (Submodule.Quotient.mk z) = Submodule.Quotient.mk (zm hX j z) := rfl

theorem qm_eq_of_nul_sub (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (hn : IsMatrixNullHomotopic dg d (X - Y)) (j : ℕ) :
    qm hX j = qm hY j := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, cohomologyMap_mk₆]
  refine (Submodule.Quotient.eq _).2 ?_
  obtain ⟨u, hu⟩ := exists_coboundary_of_isMatrixNullHomotopic hn z.2.2
  exact ⟨u, by simp [← hu, Matrix.sub_mulVec]⟩

theorem cohomologyMap_mul₂ (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (j : ℕ) :
    qm (isMatrixChainMap_mul hX hY) j = qm hX j * qm hY j := by
  ext z
  have : zm (isMatrixChainMap_mul hX hY) j z = zm hX j (zm hY j z) :=
    Subtype.ext (by rw [coe_zm_eq_mulVec, coe_zm_eq_mulVec, coe_zm_eq_mulVec, Matrix.mulVec_mulVec])
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Module.End.mul_apply, cohomologyMap_mk₆, this]

theorem cohomologyMap_one₂ (j : ℕ) : qm (isMatrixChainMap_one (dg := dg) (d := d)) j = 1 := by
  ext z
  have : zm (isMatrixChainMap_one (dg := dg) (d := d)) j z = z := Subtype.ext (Matrix.one_mulVec _)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Module.End.one_apply, cohomologyMap_mk₆, this]

theorem qm_chainMap_add (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (j : ℕ) :
    qm (isMatrixChainMap_add hX hY) j = qm hX j + qm hY j := by
  ext z
  have : zm (isMatrixChainMap_add hX hY) j z = zm hX j z + zm hY j z := Subtype.ext (by rw [Submodule.coe_add, coe_zm_eq_mulVec, coe_zm_eq_mulVec, coe_zm_eq_mulVec, Matrix.add_mulVec])
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply, cohomologyMap_mk₆, this,
    Submodule.Quotient.mk_add]

theorem qm_chainMap_scalar (a : A) (j : ℕ) (x : Q dg d j) :
    qm (isMatrixChainMap_scalar (dg := dg) (d := d) a) j x = a • x := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  have : zm (isMatrixChainMap_scalar (dg := dg) (d := d) a) j z = a • z :=
    Subtype.ext (by ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal])
  simp only [Submodule.mkQ_apply, cohomologyMap_mk₆, this, Submodule.Quotient.mk_smul]

variable {B P : Type} [CommRing B] [CommRing P] {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A}

theorem act_one (h : Act σ s dg d τ) : IsMatrixNullHomotopic dg d (τ 1 - 1) := by
  simpa using h.sc 1

theorem act_zero (h : Act σ s dg d τ) : IsMatrixNullHomotopic dg d (τ 0) := by
  simpa using h.sc 0

theorem act_pow (h : Act σ s dg d τ) (f : P) (k : ℕ) : IsMatrixNullHomotopic dg d (τ (f ^ k) - τ f ^ k) := by
  induction k with
  | zero => simpa using act_one h
  | succ k ih =>
    have h1 := isMatrixNullHomotopic_add (h.mul (f ^ k) f) (isMatrixNullHomotopic_mul_right (h.chn f) ih)
    rw [pow_succ, pow_succ]
    convert h1 using 1
    noncomm_ring

def endo (h : Act σ s dg d τ) (j : ℕ) : P →+* Module.End A (Q dg d j) where
  toFun f := qm (h.chn f) j
  map_one' := by rw [qm_eq_of_nul_sub (h.chn 1) isMatrixChainMap_one (act_one h), cohomologyMap_one₂]
  map_mul' f g := by rw [qm_eq_of_nul_sub (h.chn _) (isMatrixChainMap_mul (h.chn f) (h.chn g)) (h.mul f g), cohomologyMap_mul₂]
  map_zero' := by
    ext z
    obtain ⟨u, hu⟩ := exists_coboundary_of_isMatrixNullHomotopic (act_zero h) z.2.2
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, hu⟩
  map_add' f g := by
    rw [qm_eq_of_nul_sub (h.chn _) (isMatrixChainMap_add (h.chn f) (h.chn g)) (h.add f g), qm_chainMap_add]

theorem endo_sc (h : Act σ s dg d τ) (j : ℕ) (b : B) (x : Q dg d j) :
    endo h j (σ b) x = s b • x := by
  rw [← qm_chainMap_scalar (dg := dg) (d := d) (s b) j x]
  exact congrArg (· x) (qm_eq_of_nul_sub (h.chn _) (isMatrixChainMap_scalar _) (h.sc b) j)

def H (_h : Act σ s dg d τ) (j : ℕ) : Type := Q dg d j

instance (h : Act σ s dg d τ) (j : ℕ) : AddCommGroup (H h j) :=
  inferInstanceAs (AddCommGroup (Q dg d j))

instance (h : Act σ s dg d τ) (j : ℕ) : Module P (H h j) :=
  Module.compHom (Q dg d j) (endo h j)

def cl (h : Act σ s dg d τ) {j : ℕ} (z : MatrixCocycles₂ dg d j) : H h j := Submodule.Quotient.mk z

theorem cl_surj (h : Act σ s dg d τ) {j : ℕ} (x : H h j) : ∃ z, cl h z = x :=
  Submodule.Quotient.mk_surjective _ x

theorem cl_add (h : Act σ s dg d τ) {j : ℕ} (z w : MatrixCocycles₂ dg d j) :
    cl h (z + w) = cl h z + cl h w := rfl

theorem cl_sub (h : Act σ s dg d τ) {j : ℕ} (z w : MatrixCocycles₂ dg d j) :
    cl h (z - w) = cl h z - cl h w := rfl

theorem cl_eq_zero (h : Act σ s dg d τ) {j : ℕ} (z : MatrixCocycles₂ dg d j) :
    cl h z = 0 ↔ ∃ u, (z : Fin n → A) = d *ᵥ u := Submodule.Quotient.mk_eq_zero _

theorem cl_eq (h : Act σ s dg d τ) {j : ℕ} (z w : MatrixCocycles₂ dg d j) :
    cl h z = cl h w ↔ ∃ u, (z : Fin n → A) - w = d *ᵥ u := by
  rw [← sub_eq_zero, ← cl_sub, cl_eq_zero]; rfl

theorem smul_cl (h : Act σ s dg d τ) {j : ℕ} (f : P) (z : MatrixCocycles₂ dg d j) :
    f • cl h z = cl h (zm (h.chn f) j z) := rfl

theorem sc_cl (h : Act σ s dg d τ) {j : ℕ} (b : B) (z : MatrixCocycles₂ dg d j) :
    σ b • cl h z = cl h (s b • z) := endo_sc h j b _

theorem ann_H (h : Act σ s dg d τ) (j : ℕ) :
    (Module.annihilator P (H h j) : Set P) = {f | KillsCohomology₃ dg d (τ f) j} := by
  ext f
  simp only [SetLike.mem_coe, Module.mem_annihilator, Set.mem_setOf_eq]
  refine ⟨fun hf v h1 h2 => ?_, fun hf x => ?_⟩
  · have := hf (cl h ⟨v, h1, h2⟩)
    rwa [smul_cl, cl_eq_zero] at this
  · obtain ⟨z, rfl⟩ := cl_surj h x
    rw [smul_cl, cl_eq_zero]
    exact hf z z.2.1 z.2.2

theorem ann_id (h : Act σ s dg d τ) (j : ℕ) :
    (Module.annihilator P (H h j) : Set P) = Ann (RingHom.id _) dg d τ j := by
  rw [ann_H]; ext f; simp [Ann]

theorem finite_H [IsNoetherianRing A] (h : Act σ s dg d τ) (hs : Function.Surjective s) (j : ℕ) :
    Module.Finite P (H h j) := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A (Q dg d j)).FG)
  refine ⟨⟨(S : Finset (H h j)), ?_⟩⟩
  rw [eq_top_iff]
  rintro (x : Q dg d j) -
  have hx : x ∈ Submodule.span A (S : Set (Q dg d j)) := hS ▸ trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ ix iy => exact add_mem ix iy
  | smul a x _ ih =>
    obtain ⟨b, rfl⟩ := hs a
    rw [← endo_sc h]
    exact Submodule.smul_mem _ (σ b) ih

theorem sub_H (h : Act σ s dg d τ) {j : ℕ} (hj : ∀ i, dg i < j) : Subsingleton (H h j) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := cl_surj h x
  obtain ⟨w, rfl⟩ := cl_surj h y
  have : z = w := Subtype.ext (funext fun i => by
    rw [z.2.1 i (hj i).ne, w.2.1 i (hj i).ne])
  rw [this]

theorem act_map_ringHom (h : Act σ s dg d τ) (φ : A →+* A') :
    Act σ (φ.comp s) dg (d.map φ) (fun f => (τ f).map φ) where
  dif := dif_map φ h.dif
  chn f := isMatrixChainMap_map φ (h.chn f)
  add f g := by
    have := isMatrixNullHomotopic_map φ (h.add f g)
    simpa only [← RingHom.mapMatrix_apply, map_sub, map_add] using this
  mul f g := by
    have := isMatrixNullHomotopic_map φ (h.mul f g)
    simpa only [← RingHom.mapMatrix_apply, map_sub, map_mul] using this
  sc b := by
    have := isMatrixNullHomotopic_map φ (h.sc b)
    have e : (Matrix.scalar (Fin n) (s b)).map φ = Matrix.scalar (Fin n) ((φ.comp s) b) := by
      ext i k; by_cases hik : i = k <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hik]
    rw [← e]
    simpa only [← RingHom.mapMatrix_apply, map_sub] using this

theorem ann_map (h : Act σ s dg d τ) (φ : A →+* A') (j : ℕ) :
    (Module.annihilator P (H (act_map_ringHom h φ) j) : Set P) = Ann φ dg d τ j := ann_H _ j

end
end DerivedPatching.GradedMatrixComplexes
end
section

open scoped Matrix

namespace DerivedPatching.GradedMatrixComplexes
section
variable {A A' B B' P : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [CommRing P] {n : ℕ}
  {dg : Fin n → ℕ} {d X : SquareMatrix₉ n A} {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A} {φ : A →+* A'} {t : A}
  {j : ℕ}

def pr (dg : Fin n → ℕ) (k : ℤ) (v : Fin n → A) : Fin n → A := fun i => if (dg i : ℤ) = k then v i else 0

theorem mulVec_degreeProj_of_raisesDegreeBy {e k : ℤ} (hX : RaisesDegreeBy dg e X) (v : Fin n → A) :
    X *ᵥ pr dg k v = pr dg (k + e) (X *ᵥ v) := by
  ext i
  simp only [pr, Matrix.mulVec, dotProduct]
  split_ifs with hi
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rfl
    · simp [hX i m (by omega)]
  · refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [hX i m (by omega), zero_mul]
    · rw [mul_zero]

theorem degreeProj_apply_of_ne {k : ℤ} {i : Fin n} (v : Fin n → A) (h : (dg i : ℤ) ≠ k) : pr dg k v i = 0 := if_neg h

theorem degreeProj_eq_self {v : Fin n → A} (hv : ∀ i, dg i ≠ j → v i = 0) : pr dg j v = v := by
  ext i
  by_cases hi : dg i = j
  · exact if_pos (by omega)
  · rw [hv i hi]; exact degreeProj_apply_of_ne v (by omega)

theorem ringHom_comp_degreeProj (φ : A →+* A') (k : ℤ) (v : Fin n → A) : φ ∘ pr dg k v = pr dg k (φ ∘ v) := by
  ext i
  by_cases hi : (dg i : ℤ) = k <;> simp [pr, hi]

theorem degreeProj_smul (a : A) (k : ℤ) (v : Fin n → A) : pr dg k (a • v) = a • pr dg k v := by
  ext i
  by_cases hi : (dg i : ℤ) = k <;> simp [pr, hi]

theorem degreeProj_sub (k : ℤ) (v w : Fin n → A) : pr dg k (v - w) = pr dg k v - pr dg k w := by
  ext i
  by_cases hi : (dg i : ℤ) = k <;> simp [pr, hi]

theorem degreeProj_zero (k : ℤ) : pr dg k (0 : Fin n → A) = 0 := by
  ext i
  by_cases hi : (dg i : ℤ) = k <;> simp [pr, hi]

theorem map_mv (φ : A →+* A') (X : SquareMatrix₉ n A) (v : Fin n → A) : φ ∘ (X *ᵥ v) = X.map φ *ᵥ (φ ∘ v) :=
  funext fun i => RingHom.map_mulVec φ X v i

structure IsQuotientByNonZeroDivisor (φ : A →+* A') (t : A) : Prop where
  surj : Function.Surjective φ
  ker : ∀ x, φ x = 0 ↔ ∃ y, x = t * y
  reg : ∀ x, t * x = 0 → x = 0

theorem les_of_surjective_of_ker_eq_span (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {t})
    (ht : t ∈ nonZeroDivisors A) : IsQuotientByNonZeroDivisor φ t :=
  ⟨hs, fun x => by
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton']
    exact ⟨fun ⟨a, e⟩ => ⟨a, by rw [← e, mul_comm]⟩, fun ⟨a, e⟩ => ⟨a, by rw [e, mul_comm]⟩⟩,
   fun x hx => (mul_right_mem_nonZeroDivisors_eq_zero_iff ht).1 (by rwa [mul_comm])⟩

theorem lift_v (L : IsQuotientByNonZeroDivisor φ t) (u' : Fin n → A') : ∃ u : Fin n → A, φ ∘ u = u' := L.surj.comp_left u'

theorem div_v (L : IsQuotientByNonZeroDivisor φ t) {y : Fin n → A} (hy : φ ∘ y = 0) : ∃ w, y = t • w := by
  have : ∀ i, ∃ a, y i = t * a := fun i => (L.ker _).1 (congrFun hy i)
  choose w hw using this
  exact ⟨w, funext hw⟩

theorem reg_v (L : IsQuotientByNonZeroDivisor φ t) {w : Fin n → A} (h : t • w = 0) : w = 0 :=
  funext fun i => L.reg _ (congrFun h i)

theorem mem_matrixCocycles_of_smul_mem (L : IsQuotientByNonZeroDivisor φ t) {w : Fin n → A} (h : t • w ∈ MatrixCocycles₂ dg d j) : w ∈ MatrixCocycles₂ dg d j :=
  ⟨fun i hi => L.reg _ (h.1 i hi), reg_v L (by rw [← Matrix.mulVec_smul]; exact h.2)⟩

def zf (φ : A →+* A') (z : MatrixCocycles₂ dg d j) : MatrixCocycles₂ dg (d.map φ) j :=
  ⟨φ ∘ z, fun i hi => by simp [z.2.1 i hi], by rw [← map_mv, z.2.2]; ext; simp⟩

def zq (φ : A →+* A') (j : ℕ) : MatrixCocycles₂ dg d j →ₛₗ[φ] Q dg (d.map φ) j where
  toFun z := Submodule.Quotient.mk (zf φ z)
  map_add' a b := by
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (by ext; simp [zf])
  map_smul' c z := by
    rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (by ext; simp [zf])

def qf (φ : A →+* A') (j : ℕ) : Q dg d j →ₛₗ[φ] Q dg (d.map φ) j :=
  Submodule.liftQ _ (zq φ j) fun z ⟨u, hu⟩ => (Submodule.Quotient.mk_eq_zero _).2
    ⟨φ ∘ u, by rw [← map_mv, ← hu]; rfl⟩

def mapH (h : Act σ s dg d τ) (φ : A →+* A') (j : ℕ) : H h j →ₗ[P] H (act_map_ringHom h φ) j where
  toFun := qf φ j
  map_add' := (qf φ j).map_add
  map_smul' f x := by
    obtain ⟨z, rfl⟩ := cl_surj h x
    change cl _ (zf φ (zm (h.chn f) j z)) = cl _ (zm ((act_map_ringHom h φ).chn f) j (zf φ z))
    congr 1
    exact Subtype.ext (map_mv φ _ _)

theorem cohomologyBaseChangeMap_class (h : Act σ s dg d τ) (φ : A →+* A') (z : MatrixCocycles₂ dg d j) :
    mapH h φ j (cl h z) = cl (act_map_ringHom h φ) (zf φ z) := rfl

def IsConnectingImage (φ : A →+* A') (t : A) (z' : MatrixCocycles₂ dg (d.map φ) j) (w : MatrixCocycles₂ dg d (j + 1)) : Prop :=
  ∃ v : Fin n → A, φ ∘ v = z' ∧ d *ᵥ v = t • (w : Fin n → A)

theorem exists_isConnectingImage (hd : Dif dg d) (L : IsQuotientByNonZeroDivisor φ t) (z' : MatrixCocycles₂ dg (d.map φ) j) : ∃ w, IsConnectingImage φ t z' w := by
  obtain ⟨u, hu⟩ := lift_v L (z' : Fin n → A')
  have hv : φ ∘ pr dg j u = z' := by rw [ringHom_comp_degreeProj, hu, degreeProj_eq_self z'.2.1]
  have h0 : φ ∘ (d *ᵥ pr dg j u) = 0 := by rw [map_mv, hv, z'.2.2]
  obtain ⟨w, hw⟩ := div_v L h0
  have hm : t • w ∈ MatrixCocycles₂ dg d (j + 1) := by
    rw [← hw]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [mulVec_degreeProj_of_raisesDegreeBy hd.1]; exact degreeProj_apply_of_ne _ (by omega)
    · rw [Matrix.mulVec_mulVec, hd.2, Matrix.zero_mulVec]
  exact ⟨⟨w, mem_matrixCocycles_of_smul_mem L hm⟩, _, hv, hw⟩

theorem isConnectingImage_sub_coboundary (hd : Dif dg d) (L : IsQuotientByNonZeroDivisor φ t) {z z' : MatrixCocycles₂ dg (d.map φ) j} {w w' : MatrixCocycles₂ dg d (j + 1)}
    (h1 : IsConnectingImage φ t z w) (h2 : IsConnectingImage φ t z' w') (hu : ∃ u', (z : Fin n → A') - z' = d.map φ *ᵥ u') :
    ∃ y, (w : Fin n → A) - w' = d *ᵥ y := by
  obtain ⟨v, hv, hw⟩ := h1
  obtain ⟨v', hv', hw'⟩ := h2
  obtain ⟨u', hu⟩ := hu
  obtain ⟨u, rfl⟩ := lift_v L u'
  have h0 : φ ∘ (v - v' - d *ᵥ u) = 0 := by
    have : φ ∘ (v - v' - d *ᵥ u) = φ ∘ v - φ ∘ v' - φ ∘ (d *ᵥ u) := by ext i; simp
    rw [this, map_mv, hv, hv', hu, sub_self]
  obtain ⟨y, hy⟩ := div_v L h0
  refine ⟨y, sub_eq_zero.1 (reg_v L ?_)⟩
  have := congrArg (d *ᵥ ·) hy
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hw', Matrix.mulVec_mulVec, hd.2,
    Matrix.zero_mulVec, sub_zero] at this
  rw [smul_sub, smul_sub, this, sub_self]

theorem isConnectingImage_add {z z' : MatrixCocycles₂ dg (d.map φ) j} {w w' : MatrixCocycles₂ dg d (j + 1)} (h1 : IsConnectingImage φ t z w)
    (h2 : IsConnectingImage φ t z' w') : IsConnectingImage φ t (z + z') (w + w') := by
  obtain ⟨v, hv, hw⟩ := h1
  obtain ⟨v', hv', hw'⟩ := h2
  refine ⟨v + v', ?_, by simp [Matrix.mulVec_add, hw, hw']⟩
  ext i
  simp [← congrFun hv i, ← congrFun hv' i]

theorem isConnectingImage_action (h : Act σ s dg d τ) (f : P) {z : MatrixCocycles₂ dg (d.map φ) j} {w : MatrixCocycles₂ dg d (j + 1)}
    (hc : IsConnectingImage φ t z w) : IsConnectingImage φ t (zm ((act_map_ringHom h φ).chn f) j z) (zm (h.chn f) (j + 1) w) := by
  obtain ⟨v, hv, hw⟩ := hc
  refine ⟨τ f *ᵥ v, by rw [map_mv, hv]; rfl, ?_⟩
  rw [Matrix.mulVec_mulVec, ← (h.chn f).2, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  rfl

noncomputable def matrixConnectingFun (h : Act σ s dg d τ) (L : IsQuotientByNonZeroDivisor φ t) (j : ℕ) (x : H (act_map_ringHom h φ) j) : H h (j + 1) :=
  cl h (exists_isConnectingImage h.dif L (cl_surj _ x).choose).choose

theorem conn_spec (h : Act σ s dg d τ) (L : IsQuotientByNonZeroDivisor φ t) {z : MatrixCocycles₂ dg (d.map φ) j} {w : MatrixCocycles₂ dg d (j + 1)}
    (hc : IsConnectingImage φ t z w) : matrixConnectingFun h L j (cl (act_map_ringHom h φ) z) = cl h w := by
  have h1 := (cl_surj (act_map_ringHom h φ) (cl _ z)).choose_spec
  have h2 := (exists_isConnectingImage h.dif L (cl_surj _ (cl (act_map_ringHom h φ) z)).choose).choose_spec
  exact (cl_eq h _ _).2 (isConnectingImage_sub_coboundary h.dif L h2 hc ((cl_eq _ _ _).1 h1))

noncomputable def conn (h : Act σ s dg d τ) (L : IsQuotientByNonZeroDivisor φ t) (j : ℕ) : H (act_map_ringHom h φ) j →ₗ[P] H h (j + 1) where
  toFun := matrixConnectingFun h L j
  map_add' x y := by
    obtain ⟨z, rfl⟩ := cl_surj _ x
    obtain ⟨z', rfl⟩ := cl_surj _ y
    obtain ⟨w, hw⟩ := exists_isConnectingImage h.dif L z
    obtain ⟨w', hw'⟩ := exists_isConnectingImage h.dif L z'
    rw [← cl_add, conn_spec h L (isConnectingImage_add hw hw'), conn_spec h L hw, conn_spec h L hw', cl_add]
  map_smul' f x := by
    obtain ⟨z, rfl⟩ := cl_surj _ x
    obtain ⟨w, hw⟩ := exists_isConnectingImage h.dif L z
    rw [RingHom.id_apply, smul_cl, conn_spec h L (isConnectingImage_action h f hw), conn_spec h L hw, smul_cl]

theorem conn_cl (h : Act σ s dg d τ) (L : IsQuotientByNonZeroDivisor φ t) {z : MatrixCocycles₂ dg (d.map φ) j} {w : MatrixCocycles₂ dg d (j + 1)}
    (hc : IsConnectingImage φ t z w) : conn h L j (cl (act_map_ringHom h φ) z) = cl h w := conn_spec h L hc

theorem exact_smul_mapH (h : Act σ s dg d τ) {b : B} (L : IsQuotientByNonZeroDivisor φ (s b)) (j : ℕ) :
    Function.Exact (fun x : H h j => σ b • x) (mapH h φ j) := by
  intro y
  obtain ⟨z, rfl⟩ := cl_surj h y
  constructor
  · intro hy
    obtain ⟨u', hu'⟩ := (cl_eq_zero _ _).1 hy
    obtain ⟨u, rfl⟩ := lift_v L u'
    have hu : (φ ∘ z : Fin n → A') = d.map φ *ᵥ (φ ∘ u) := hu'
    have h0 : φ ∘ ((z : Fin n → A) - pr dg j (d *ᵥ u)) = 0 := by
      have : φ ∘ ((z : Fin n → A) - pr dg j (d *ᵥ u)) = φ ∘ z - pr dg j (φ ∘ (d *ᵥ u)) := by
        rw [← ringHom_comp_degreeProj]; ext i; simp
      rw [this, map_mv, ← hu, ← ringHom_comp_degreeProj, degreeProj_eq_self z.2.1, sub_self]
    obtain ⟨w, hw⟩ := div_v L h0
    have hp : pr dg j (d *ᵥ u) = d *ᵥ pr dg ((j : ℤ) - 1) u := by
      rw [mulVec_degreeProj_of_raisesDegreeBy h.dif.1]; congr 1; omega
    have hm : s b • w ∈ MatrixCocycles₂ dg d j := by
      rw [← hw, hp]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Pi.sub_apply, z.2.1 i hi, ← hp, degreeProj_apply_of_ne _ (by omega), sub_zero]
      · rw [Matrix.mulVec_sub, z.2.2, Matrix.mulVec_mulVec, h.dif.2, Matrix.zero_mulVec, sub_zero]
    refine ⟨cl h ⟨w, mem_matrixCocycles_of_smul_mem L hm⟩, ?_⟩
    simp only []
    rw [sc_cl]
    refine (cl_eq h _ _).2 ⟨-pr dg ((j : ℤ) - 1) u, ?_⟩
    change s b • w - (z : Fin n → A) = _
    rw [← hw, hp, Matrix.mulVec_neg]
    abel
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := cl_surj h x
    rw [← hx]
    simp only []
    rw [sc_cl, cohomologyBaseChangeMap_class]
    refine (cl_eq_zero _ _).2 ⟨0, ?_⟩
    have : (φ (s b)) = 0 := (L.ker _).2 ⟨1, by simp⟩
    ext i
    simp [zf, this]

theorem exact_mapH_conn (h : Act σ s dg d τ) (L : IsQuotientByNonZeroDivisor φ t) (j : ℕ) :
    Function.Exact (mapH h φ j) (conn h L j) := by
  intro y
  constructor
  · obtain ⟨z, rfl⟩ := cl_surj _ y
    obtain ⟨w, hw⟩ := exists_isConnectingImage h.dif L z
    rw [conn_cl h L hw, cl_eq_zero]
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, hd⟩ := hw
    have h1 : d *ᵥ pr dg j (v - t • u) = 0 := by
      rw [mulVec_degreeProj_of_raisesDegreeBy h.dif.1, Matrix.mulVec_sub, Matrix.mulVec_smul, hd, hu, sub_self, degreeProj_zero]
    have h2 : φ ∘ pr dg j (v - t • u) = z := by
      have hφ : φ t = 0 := (L.ker _).2 ⟨1, by simp⟩
      have : φ ∘ (v - t • u) = φ ∘ v := by ext i; simp [hφ]
      rw [ringHom_comp_degreeProj, this, hv, degreeProj_eq_self z.2.1]
    refine ⟨cl h ⟨_, fun i hi => degreeProj_apply_of_ne _ (by omega), h1⟩, ?_⟩
    rw [cohomologyBaseChangeMap_class]
    congr 1
    exact Subtype.ext h2
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cl_surj h x
    have hc : IsConnectingImage φ t (zf φ z) 0 := ⟨z, rfl, by simp [z.2.2]⟩
    rw [cohomologyBaseChangeMap_class, conn_cl h L hc]
    exact (cl_eq_zero _ _).2 ⟨0, by simp⟩

theorem exact_conn_smul (h : Act σ s dg d τ) {b : B} (L : IsQuotientByNonZeroDivisor φ (s b)) (j : ℕ) :
    Function.Exact (conn h L j) (fun x : H h (j + 1) => σ b • x) := by
  intro y
  obtain ⟨w, rfl⟩ := cl_surj h y
  constructor
  · intro hy
    simp only [] at hy
    rw [sc_cl, cl_eq_zero] at hy
    obtain ⟨v, hv⟩ := hy
    have hv2 : s b • (w : Fin n → A) = d *ᵥ v := hv
    have hv' : d *ᵥ pr dg j v = s b • (w : Fin n → A) := by
      rw [mulVec_degreeProj_of_raisesDegreeBy h.dif.1, ← hv2, ← Nat.cast_succ, degreeProj_smul, degreeProj_eq_self w.2.1]
    have hφ : φ (s b) = 0 := (L.ker _).2 ⟨1, by simp⟩
    have h1 : d.map φ *ᵥ (φ ∘ pr dg j v) = 0 := by
      rw [← map_mv, hv']; ext i; simp [hφ]
    refine ⟨cl _ ⟨φ ∘ pr dg j v, fun i hi => ?_, h1⟩, conn_cl h L ⟨_, rfl, hv'⟩⟩
    simp [degreeProj_apply_of_ne v (show (dg i : ℤ) ≠ j by omega)]
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := cl_surj _ x
    obtain ⟨w', hw'⟩ := exists_isConnectingImage h.dif L z
    rw [conn_cl h L hw'] at hx
    rw [← hx]
    simp only []
    rw [sc_cl, cl_eq_zero]
    obtain ⟨v, _, hv⟩ := hw'
    exact ⟨v, hv.symm⟩

noncomputable def hIso {s' : B' →+* A} {σ' : B' →+* P} {d' : SquareMatrix₉ n A} {τ' : P → SquareMatrix₉ n A}
    (h : Act σ s dg d τ) (h' : Act σ' s' dg d' τ') (e : d = d') (hn : ∀ f, IsMatrixNullHomotopic dg d (τ f - τ' f))
    (j : ℕ) : H h j ≃ₗ[P] H h' j := by
  subst e
  exact { Equiv.refl (Q dg d j) with
    map_add' := fun _ _ => rfl
    map_smul' := fun f x => congrArg (· x) (qm_eq_of_nul_sub (h.chn f) (h'.chn f) (hn f) j) }

noncomputable def congIso {s' : B' →+* A} {σ' : B' →+* P} {d' : SquareMatrix₉ n A} {τ' : P → SquareMatrix₉ n A} {𝔟 : Ideal A}
    (h : Act σ s dg d τ) (h' : Act σ' s' dg d' τ') (c : Cong 𝔟 dg d d' τ τ') (j : ℕ) :
    H (act_map_ringHom h (Ideal.Quotient.mk 𝔟)) j ≃ₗ[P] H (act_map_ringHom h' (Ideal.Quotient.mk 𝔟)) j :=
  hIso _ _ c.1 (fun f => by
    have := c.2 f
    simpa only [← RingHom.mapMatrix_apply, map_sub] using this) j

end
end DerivedPatching.GradedMatrixComplexes
end
section

namespace DerivedPatching.RegularSequencesModulo
section
variable {S : Type} [CommRing S] {𝔮 J : Ideal S} {x z : S}

def IsRegularModulo (J : Ideal S) (z : S) : Prop := ∀ m, z * m ∈ J → m ∈ J
def HasRegularSequenceModulo (𝔮 : Ideal S) : ℕ → Ideal S → Prop
  | 0, _ => True
  | k + 1, J => ∃ x ∈ 𝔮, IsRegularModulo J x ∧ HasRegularSequenceModulo 𝔮 k (J ⊔ Ideal.span {x})

theorem mem_adj {m : S} : m ∈ J ⊔ Ideal.span {x} ↔ ∃ a, m - x * a ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact ⟨fun ⟨a, b, hb, e⟩ => ⟨a, by convert hb using 1; rw [← e]; ring⟩,
    fun ⟨a, h⟩ => ⟨a, _, h, by ring⟩⟩

theorem isRegularModulo_swap (hx : IsRegularModulo J x) (hz : IsRegularModulo (J ⊔ Ideal.span {x}) z) : IsRegularModulo (J ⊔ Ideal.span {z}) x := by
  intro m hm
  obtain ⟨a, ha⟩ := mem_adj.1 hm
  obtain ⟨b, hb⟩ := mem_adj.1 (hz a (mem_adj.2 ⟨m, by convert J.neg_mem ha using 1; ring⟩))
  exact mem_adj.2 ⟨b, hx _ (by convert J.add_mem ha (J.mul_mem_left z hb) using 1; ring)⟩

variable [IsNoetherianRing S]

theorem exists_annihilator_of_mem_associatedPrimes {M : Type} [AddCommGroup M] [Module S M] {p : Ideal S} (hp : p ∈ associatedPrimes S M) :
    ∃ m : M, ∀ r, r ∈ p ↔ r • m = 0 := by
  obtain ⟨-, m, rfl⟩ := isAssociatedPrime_iff.1 hp
  exact ⟨m, fun r => by simp [Submodule.mem_colon_singleton]⟩

theorem exists_not_mem_of_mem_associatedPrimes_quotient {p : Ideal S} (hp : p ∈ associatedPrimes S (S ⧸ J)) :
    ∃ m ∉ J, ∀ r ∈ p, r * m ∈ J := by
  obtain ⟨m, hm⟩ := exists_annihilator_of_mem_associatedPrimes hp
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨m, fun h => hp.1.ne_top ((Ideal.eq_top_iff_one _).2 ((hm 1).2 ?_)), fun r hr => ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem.2 h, smul_zero]
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((hm r).1 hr)

theorem isRegularModulo_of (h : ∀ p ∈ associatedPrimes S (S ⧸ J), z ∉ p) : IsRegularModulo J z := fun m hm => by
  by_contra h0
  have : z ∈ ⋃ p ∈ associatedPrimes S (S ⧸ J), (p : Set S) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨Ideal.Quotient.mk J m, mt Ideal.Quotient.eq_zero_iff_mem.1 h0,
      Ideal.Quotient.eq_zero_iff_mem.2 hm⟩
  simp only [Set.mem_iUnion] at this
  obtain ⟨p, hp, hz⟩ := this
  exact h p hp hz

theorem avoid (hx : x ∈ 𝔮) (hr : IsRegularModulo J x) {T : Set (Ideal S)} (hT : T.Finite)
    (h : ∀ p ∈ T, p.IsPrime ∧ ¬ 𝔮 ≤ p) : ∃ z ∈ 𝔮, IsRegularModulo J z ∧ ∀ p ∈ T, z ∉ p := by
  by_contra h0
  obtain ⟨p, hp, hq⟩ := (𝔮.subset_union_prime_finite (hT.union (associatedPrimes.finite S (S ⧸ J)))
    (f := id) 0 0 fun p hp _ _ => hp.elim (fun a => (h p a).1) (·.1)).1 fun z hz => by
      by_contra h1
      simp only [Set.mem_iUnion, not_exists] at h1
      exact h0 ⟨z, hz, isRegularModulo_of fun p hp => h1 p (.inr hp), fun p hp => h1 p (.inl hp)⟩
  rcases hp with hp | hp
  · exact (h p hp).2 hq
  · obtain ⟨m, hm, h2⟩ := exists_not_mem_of_mem_associatedPrimes_quotient hp
    exact hm (hr m (h2 x (hq hx)))

theorem hasRegularSequenceModulo_step {k : ℕ} (h : HasRegularSequenceModulo 𝔮 (k + 1) J) (hz : IsRegularModulo J z) : HasRegularSequenceModulo 𝔮 k (J ⊔ Ideal.span {z}) := by
  induction k generalizing J z with
  | zero => trivial
  | succ k ih =>
    obtain ⟨x, hx, rx, hd⟩ := h
    obtain ⟨u, hu, ru, -⟩ := id hd
    obtain ⟨w, hw, rw', h2⟩ := avoid hu ru (associatedPrimes.finite S (S ⧸ (J ⊔ Ideal.span {z})))
      fun p hp => ⟨hp.1, fun hq => by
        obtain ⟨m, hm, h2⟩ := exists_not_mem_of_mem_associatedPrimes_quotient hp
        obtain ⟨a, ha⟩ := mem_adj.1 (h2 x (hq hx))
        obtain ⟨b, hb⟩ := mem_adj.1 (h2 u (hq hu))
        obtain ⟨c, hc⟩ := mem_adj.1 (ru a (mem_adj.2 ⟨b, hz _ (by
          convert J.sub_mem (J.mul_mem_left x hb) (J.mul_mem_left u ha) using 1; ring)⟩))
        exact hm (mem_adj.2 ⟨c, rx _ (by
          convert J.add_mem ha (J.mul_mem_left z hc) using 1; ring)⟩)⟩
    have rz := isRegularModulo_of h2
    refine ⟨w, hw, rz, ?_⟩
    rw [sup_right_comm]
    exact ih ⟨x, hx, isRegularModulo_swap rx rw', by rw [sup_right_comm]; exact ih hd rw'⟩ (isRegularModulo_swap hz rz)
end

section
open MvPowerSeries
variable {O ι : Type} [CommRing O] [DecidableEq ι]

def VariablesIdeal₄ (O : Type) [CommRing O] (s : Finset ι) : Ideal (MvPowerSeries ι O) where
  carrier := {f | ∀ m : ι →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m f = 0}
  add_mem' ha hb m hm := by simp [ha m hm, hb m hm]
  zero_mem' m _ := by simp
  smul_mem' c f hf m hm := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hf p.2 fun i hi => ?_, mul_zero]
    have := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) i
    rw [Finsupp.add_apply, hm i hi] at this
    omega

theorem isRegularModulo_variablesIdeal_X {s : Finset ι} {a : ι} (ha : a ∉ s) : IsRegularModulo (VariablesIdeal₄ O s) (X a) := fun f hf m hm => by
  have := hf (Finsupp.single a 1 + m) fun i hi => by
    rw [Finsupp.add_apply, hm i hi, Finsupp.single_eq_of_ne (by rintro rfl; exact ha hi)]
  rwa [X, coeff_add_monomial_mul, one_mul] at this

theorem XJ_insert (s : Finset ι) (a : ι) : VariablesIdeal₄ O (insert a s) = VariablesIdeal₄ O s ⊔ Ideal.span {X a} := by
  refine le_antisymm (fun f hf => ?_) (sup_le (fun f hf m hm => hf m fun i hi => hm i (by simp [hi]))
    ((Ideal.span_singleton_le_iff_mem _).2 fun m hm => X_dvd_iff.1 dvd_rfl m (hm a (by simp))))
  let g : MvPowerSeries ι O := fun m => if m a = 0 then 0 else coeff m f
  obtain ⟨c, hc⟩ : X a ∣ g := X_dvd_iff.2 fun m hm => if_pos hm
  refine mem_adj.2 ⟨c, fun m hm => ?_⟩
  rw [← hc, map_sub, show coeff m g = if m a = 0 then 0 else coeff m f from rfl]
  split_ifs with h
  · rw [hf m (by simpa [h] using hm), sub_zero]
  · exact sub_self _

theorem variablesIdeal_empty : VariablesIdeal₄ O (∅ : Finset ι) = ⊥ :=
  eq_bot_iff.2 fun _ hf => MvPowerSeries.ext fun m => hf m (by simp)

theorem variablesIdeal_univ [Fintype ι] : VariablesIdeal₄ O (Finset.univ : Finset ι) = RingHom.ker constantCoeff := by
  ext f
  refine ⟨fun h => h 0 (by simp), fun h m hm => ?_⟩
  rw [show m = 0 from Finsupp.ext fun i => hm i (by simp)]
  exact h

theorem variables_regular_descending_induction [Fintype ι] {Q : ℕ → Ideal (MvPowerSeries ι O) → Prop} (h0 : Q 0 (RingHom.ker constantCoeff))
    (h1 : ∀ k J a, IsRegularModulo J (X a) → Q k (J ⊔ Ideal.span {X a}) → Q (k + 1) J) : Q (Fintype.card ι) ⊥ := by
  have : ∀ t : Finset ι, Q t.card (VariablesIdeal₄ O tᶜ) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa [variablesIdeal_univ] using h0
    | insert a t ha ih =>
      rw [Finset.card_insert_of_notMem ha]
      refine h1 _ _ a (isRegularModulo_variablesIdeal_X (by simp)) ?_
      rwa [← XJ_insert, Finset.compl_insert, Finset.insert_erase (by simpa)]
  simpa [variablesIdeal_empty] using this Finset.univ
end
end DerivedPatching.RegularSequencesModulo
end
section

open scoped Matrix

namespace DerivedPatching.RegularSequencesModulo
open GradedMatrixComplexes
variable {S P : Type} [CommRing S] [CommRing P] {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n S} {σ : S →+* P}
  {τ : P → SquareMatrix₉ n S} (h : Act σ (RingHom.id S) dg d τ) {J : Ideal S} {z : S} {j : ℕ} {f g : P} {y : Ideal P}

abbrev CohomologyModIdeal (J : Ideal S) (j : ℕ) : Type := H (act_map_ringHom h (Ideal.Quotient.mk J)) j
def AnJ (J : Ideal S) (j : ℕ) : Ideal P := Module.annihilator P (CohomologyModIdeal h J j)

theorem annihilator_cohomology_factor_eq {J' : Ideal S} (e : J ≤ J') : (Module.annihilator P
    (H (act_map_ringHom (act_map_ringHom h (Ideal.Quotient.mk J)) (Ideal.Quotient.factor e)) j)) = AnJ h J' j := by
  apply SetLike.coe_injective
  rw [AnJ, ann_H, ann_H]
  simp only [Matrix.map_map]
  rfl

theorem ker_fac (x : S ⧸ J) : Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Ideal.span {z}) x = 0 ↔
    ∃ y, x = Ideal.Quotient.mk J z * y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, mem_adj,
    Ideal.Quotient.mk_surjective.exists]
  simp only [← map_mul, Ideal.Quotient.eq]

theorem les_factor_of_isRegularModulo (hz : IsRegularModulo J z) : IsQuotientByNonZeroDivisor (Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Ideal.span {z}))
    (((Ideal.Quotient.mk J).comp (RingHom.id S)) z) :=
  ⟨Ideal.Quotient.factor_surjective _, ker_fac, fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hz x (Ideal.Quotient.eq_zero_iff_mem.1 hx))⟩

theorem map_mem_cohomologyAnnihilator (hz : z ∈ J) : σ z ∈ AnJ h J j := Module.mem_annihilator.2 fun v => by
  obtain ⟨w, rfl⟩ := cl_surj _ v
  rw [sc_cl, show ((Ideal.Quotient.mk J).comp (RingHom.id S)) z = 0 from
    Ideal.Quotient.eq_zero_iff_mem.2 hz, zero_smul]
  rfl

theorem exists_cohomologyAnnihilator_le_of_sup (hz : IsRegularModulo J z) (hy : y.IsPrime) (e : AnJ h (J ⊔ Ideal.span {z}) j ≤ y) :
    ∃ i, AnJ h J i ≤ y := by
  by_contra h0
  simp only [not_exists, SetLike.not_le_iff_exists] at h0
  obtain ⟨f, hf, hf'⟩ := h0 j
  obtain ⟨g, hg, hg'⟩ := h0 (j + 1)
  refine (hy.mem_or_mem (e ?_)).elim hf' hg'
  rw [← annihilator_cohomology_factor_eq h le_sup_left, Module.mem_annihilator]
  intro x
  obtain ⟨u, hu⟩ := (exact_mapH_conn _ (les_factor_of_isRegularModulo hz) j (g • x)).1
    (by rw [map_smul]; exact Module.mem_annihilator.1 hg _)
  rw [mul_smul, ← hu, ← map_smul, Module.mem_annihilator.1 hf, map_zero]

theorem tor_succ (hz : IsRegularModulo J z) (hg : g ∈ AnJ h (J ⊔ Ideal.span {z}) j) {v : CohomologyModIdeal h J (j + 1)}
    (hv : σ z • v = 0) : g • v = 0 := by
  obtain ⟨u, rfl⟩ := (exact_conn_smul _ (les_factor_of_isRegularModulo hz) j v).1 hv
  rw [← annihilator_cohomology_factor_eq h le_sup_left] at hg
  rw [← map_smul, Module.mem_annihilator.1 hg, map_zero]

theorem tor_zero (hz : IsRegularModulo J z) {v : CohomologyModIdeal h J 0} (hv : σ z • v = 0) : v = 0 := by
  obtain ⟨w, rfl⟩ := cl_surj _ v
  rw [sc_cl, cl_eq_zero] at hv
  obtain ⟨u, hu⟩ := hv
  refine (cl_eq_zero _ _).2 ⟨0, ?_⟩
  rw [Matrix.mulVec_zero]
  refine reg_v (les_factor_of_isRegularModulo hz) ?_
  have e := mulVec_degreeProj_of_raisesDegreeBy (k := -1) (act_map_ringHom h (Ideal.Quotient.mk J)).dif.1 u
  rw [← hu, show pr dg (-1) u = 0 from funext fun i => degreeProj_apply_of_ne _ (by omega), Matrix.mulVec_zero] at e
  exact (degreeProj_eq_self (((Ideal.Quotient.mk J).comp (RingHom.id S)) z • w).2.1).symm.trans e.symm

theorem mul_mem_cohomologyAnnihilator_of_colon_sup (hf : f ∈ AnJ h (J.colon {z}) j) (hg : g ∈ AnJ h (J ⊔ Ideal.span {z}) j) :
    f * g ∈ AnJ h J j := by
  have le : J ≤ J.colon {z} := fun a ha => Submodule.mem_colon_singleton.2 (J.mul_mem_right z ha)
  rw [← annihilator_cohomology_factor_eq h le, ← SetLike.mem_coe, ann_H] at hf
  rw [← annihilator_cohomology_factor_eq h le_sup_left, ← SetLike.mem_coe, ann_H] at hg
  have kc : ∀ x, Ideal.Quotient.factor le x = 0 ↔ Ideal.Quotient.mk J z * x = 0 := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  have h1 := act_map_ringHom h (Ideal.Quotient.mk J)
  refine Module.mem_annihilator.2 fun v => ?_
  obtain ⟨v, rfl⟩ := cl_surj _ v
  rw [mul_smul, smul_cl, smul_cl, cl_eq_zero, coe_zm_eq_mulVec, coe_zm_eq_mulVec]
  have hv := (zm (h1.chn g) j v).2
  obtain ⟨u', hu⟩ := hg _ (zf _ v).2.1 (zf _ v).2.2
  obtain ⟨u, rfl⟩ := (Ideal.Quotient.factor_surjective
    (le_sup_left : J ≤ J ⊔ Ideal.span {z})).comp_left u'
  rw [coe_zm_eq_mulVec] at hv
  simp only [zf, ← map_mv] at hu
  generalize (τ g).map (Ideal.Quotient.mk J) *ᵥ (v : Fin n → S ⧸ J) = x at hu hv ⊢
  clear v
  set D := d.map (Ideal.Quotient.mk J)
  choose w hw using fun i => (ker_fac (z := z) ((x - D *ᵥ u) i)).1
    (by rw [Pi.sub_apply, map_sub]; exact sub_eq_zero.2 (congrFun hu i))
  have e1 : x - D *ᵥ pr dg (j - 1) u = Ideal.Quotient.mk J z • pr dg j w := by
    rw [← degreeProj_smul, mulVec_degreeProj_of_raisesDegreeBy h1.dif.1, sub_add_cancel, ← degreeProj_eq_self hv.1, ← degreeProj_sub]
    exact congrArg _ (funext hw)
  have e2 : Ideal.Quotient.mk J z • (D *ᵥ pr dg j w) = 0 := by
    rw [← Matrix.mulVec_smul, ← e1, Matrix.mulVec_sub, hv.2, Matrix.mulVec_mulVec, h1.dif.2]
    simp
  obtain ⟨t', ht⟩ := hf (Ideal.Quotient.factor le ∘ pr dg j w)
    (fun i hi => by simp [degreeProj_apply_of_ne w (show (dg i : ℤ) ≠ j by omega)])
    (by rw [← map_mv]; exact funext fun i => (kc _).2 (congrFun e2 i))
  obtain ⟨t, rfl⟩ := (Ideal.Quotient.factor_surjective le).comp_left t'
  simp only [← map_mv] at ht
  have e3 : Ideal.Quotient.mk J z • ((τ f).map (Ideal.Quotient.mk J) *ᵥ pr dg j w - D *ᵥ t) = 0 :=
    funext fun i => (kc _).1 (by rw [Pi.sub_apply, map_sub]; exact sub_eq_zero.2 (congrFun ht i))
  refine ⟨(τ f).map (Ideal.Quotient.mk J) *ᵥ pr dg (j - 1) u + Ideal.Quotient.mk J z • t, ?_⟩
  rw [smul_sub, sub_eq_zero] at e3
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← e3, ← Matrix.mulVec_smul, ← e1, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (h1.chn f).2, add_sub_cancel]

variable [IsNoetherianRing S]
instance : Module.Finite P (CohomologyModIdeal h J j) := finite_H _ Ideal.Quotient.mk_surjective j

theorem nakayama_cohomologyAnnihilator_sup_le (hz : IsRegularModulo J z) (hy : y.IsPrime) (zy : σ z ∈ y) (e : AnJ h J j ≤ y) :
    AnJ h (J ⊔ Ideal.span {z}) j ≤ y := fun g hg => by
  have m : (⟨y, hy⟩ : PrimeSpectrum P) ∈ Module.support P (QuotSMulTop (σ z) (CohomologyModIdeal h J j)) := by
    rw [Module.support_quotSMulTop]
    exact ⟨Module.mem_support_iff_of_finite.2 e, by simpa using zy⟩
  refine Module.mem_support_iff_of_finite.1 m (Module.mem_annihilator.2 fun v => ?_)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← annihilator_cohomology_factor_eq h le_sup_left] at hg
  obtain ⟨w, hw⟩ := (exact_smul_mapH _ (les_factor_of_isRegularModulo hz) j (g • v)).1
    (by rw [map_smul]; exact Module.mem_annihilator.1 hg _)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hw]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

theorem comap_lt_of_cohomologyAnnihilator_le {p : Ideal P} (hp : p.IsPrime) (e : AnJ h J j ≤ p) (lt : p < y) :
    p.comap σ < y.comap σ := by
  obtain ⟨r, h1, h2⟩ := SetLike.exists_of_lt lt
  let h' := act_map_ringHom h (Ideal.Quotient.mk J)
  obtain ⟨q, hq, e1⟩ := LinearMap.exists_monic_and_aeval_eq_zero (S ⧸ J) (endo h' j r)
  obtain ⟨q, rfl, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := J)) q) hq
  refine Ideal.comap_lt_comap_of_root_mem_sdiff lt.le ⟨h1, h2⟩ (Polynomial.map_monic_ne_zero hm) (e ?_)
  have : endo h' j (q.eval₂ σ r) = 0 := by
    rw [Polynomial.hom_eval₂, ← e1, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext fun b => LinearMap.ext (endo_sc h' j b)
  exact Module.mem_annihilator.2 fun v => congrArg (· v) this

theorem cohomologyAnnihilator_comap_le (hy : y.IsPrime) (J : Ideal S) : AnJ h J j ≤ y → AnJ h (y.comap σ) j ≤ y := by
  induction J using (wellFounded_gt (α := Ideal S)).induction with | _ J ih => ?_
  intro e
  rcases (show J ≤ y.comap σ from fun a ha => e (map_mem_cohomologyAnnihilator h ha)).eq_or_lt with rfl | lt
  · exact e
  obtain ⟨t, h1, h2⟩ := SetLike.exists_of_lt lt
  have l1 : J < J ⊔ Ideal.span {t} := left_lt_sup.2 (mt (Ideal.span_singleton_le_iff_mem _).1 h2)
  by_cases r : IsRegularModulo J t
  · exact ih _ l1 (nakayama_cohomologyAnnihilator_sup_le h r hy h1 e)
  by_cases c : AnJ h (J ⊔ Ideal.span {t}) j ≤ y
  · exact ih _ l1 c
  obtain ⟨g, hg, hg'⟩ := SetLike.not_le_iff_exists.1 c
  simp only [IsRegularModulo, not_forall] at r
  obtain ⟨m, m1, m2⟩ := r
  exact ih (J.colon {t}) (SetLike.lt_iff_le_and_exists.2 ⟨fun a ha => Submodule.mem_colon_singleton.2
    (J.mul_mem_right t ha), m, Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul, mul_comm]), m2⟩)
    fun f hf => (hy.mem_or_mem (e (mul_mem_cohomologyAnnihilator_of_colon_sup h hf hg))).resolve_right hg'

theorem main [IsNoetherianRing P] (hy : y.IsPrime) (κ : Ideal P → WithBot ℕ∞) (a : ℕ)
    (hκ : ∀ p q : Ideal P, p.IsPrime → p < q → κ q + 1 ≤ κ p) (h1 : (1 : ℕ) ≤ κ y)
    (ha : ∀ j, AnJ h (y.comap σ) j ≤ y → a ≤ j) (k : ℕ) (J : Ideal S) (b : ℕ)
    (hd : HasRegularSequenceModulo (y.comap σ) k J) (hb : AnJ h J b ≤ y) :
    ∃ x : Ideal P, x.IsPrime ∧ x ≤ y ∧ (∃ j, AnJ h J j ≤ x) ∧ (k + a - b + 1 : ℕ) ≤ κ x := by
  induction k generalizing J b with
  | zero =>
    have := ha b (cohomologyAnnihilator_comap_le h hy J hb)
    exact ⟨y, hy, le_rfl, ⟨b, hb⟩, by rwa [show 0 + a - b + 1 = 1 by omega]⟩
  | succ k ih =>
    obtain ⟨u, hu, ru, -⟩ := id hd
    have fin : {p | (∃ j, p ∈ associatedPrimes P (CohomologyModIdeal h J j)) ∧ p < y}.Finite := by
      refine ((Set.finite_Iic (Finset.univ.sup dg)).biUnion fun j _ =>
        associatedPrimes.finite P (CohomologyModIdeal h J j)).subset fun p ⟨⟨j, hj⟩, _⟩ => Set.mem_biUnion ?_ hj
      by_contra c
      have := sub_H (act_map_ringHom h (Ideal.Quotient.mk J)) (j := j) fun i =>
        (Finset.le_sup (Finset.mem_univ i)).trans_lt (not_le.1 c)
      exact not_isAssociatedPrime_of_subsingleton hj
    obtain ⟨z, zy, rz, hz⟩ := avoid hu ru (fin.image (Ideal.comap σ)) (by
      rintro _ ⟨p, ⟨⟨j, hj⟩, lt⟩, rfl⟩
      exact ⟨hj.1.comap σ, (comap_lt_of_cohomologyAnnihilator_le h hj.1 (Submodule.annihilator_top.ge.trans hj.annihilator_le) lt).not_ge⟩)
    have hd' := hasRegularSequenceModulo_step hd rz
    by_cases c : ∃ b', b = b' + 1 ∧ AnJ h (J ⊔ Ideal.span {z}) b' ≤ y
    · obtain ⟨b', rfl, c⟩ := c
      obtain ⟨x, x1, x2, ⟨j, x3⟩, x4⟩ := ih _ b' hd' c
      exact ⟨x, x1, x2, exists_cohomologyAnnihilator_le_of_sup h rz x1 x3, by rwa [show k + 1 + a - (b' + 1) = k + a - b' by omega]⟩
    obtain ⟨x, x1, x2, ⟨j, x3⟩, x4⟩ := ih _ b hd' (nakayama_cohomologyAnnihilator_sup_le h rz hy zy hb)
    have zx : σ z ∈ x := x3 (map_mem_cohomologyAnnihilator h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)))
    obtain ⟨i, hi, hi'⟩ : ∃ i, AnJ h J i ≤ x ∧ (x = y → y ∉ associatedPrimes P (CohomologyModIdeal h J i)) := by
      by_cases e : x = y
      · refine ⟨b, e ▸ hb, fun _ hs => ?_⟩
        obtain ⟨v, hv⟩ := exists_annihilator_of_mem_associatedPrimes hs
        cases b with
        | zero => exact hy.ne_top ((Ideal.eq_top_iff_one _).2 ((hv 1).2
            (by rw [tor_zero h rz ((hv _).1 zy), smul_zero])))
        | succ b => exact c ⟨b, rfl, fun g hg => (hv g).2 (tor_succ h rz hg ((hv _).1 zy))⟩
      · exact (exists_cohomologyAnnihilator_le_of_sup h rz x1 x3).imp fun i hi => ⟨hi, fun e' => (e e').elim⟩
    obtain ⟨p, hp, px⟩ := Ideal.exists_minimalPrimes_le hi
    have pa := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes P _ hp
    have lt : p < x := lt_of_le_of_ne px fun e => by
      subst e
      exact hz _ ⟨p, ⟨⟨i, pa⟩, lt_of_le_of_ne x2 fun e => hi' e (e ▸ pa)⟩, rfl⟩ zx
    have e : ((k + 1 + a - b + 1 : ℕ) : WithBot ℕ∞) ≤ (k + a - b + 1 : ℕ) + 1 := by
      exact_mod_cast (by omega : k + 1 + a - b + 1 ≤ k + a - b + 1 + 1)
    exact ⟨p, pa.1, px.trans x2, ⟨i, hp.1.2⟩, e.trans (le_trans (by gcongr : ((k + a - b + 1 : ℕ) : WithBot ℕ∞) + 1 ≤ κ x + 1) (hκ p x pa.1 lt))⟩
end DerivedPatching.RegularSequencesModulo
end
section

open Function Pointwise

namespace DerivedPatching.ModuleLengths
variable {R : Type} [CommRing R] {p q x : PrimeSpectrum R} {a : R}
  {M N L : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

noncomputable def len (p : PrimeSpectrum R) (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization p.1.primeCompl) (LocalizedModule p.1.primeCompl M)

theorem len_add (f : M →ₗ[R] N) (g : N →ₗ[R] L) (hf : Injective f) (hg : Surjective g) (h : Exact f g) :
    len p N = len p M + len p L :=
  Module.length_eq_add_of_exact (LocalizedModule.map _ f) (LocalizedModule.map _ g)
    (LocalizedModule.map_injective _ f hf) (LocalizedModule.map_surjective _ g hg)
    (LocalizedModule.map_exact _ f g h)

theorem len_zero : len p M = 0 ↔ p ∉ Module.support R M :=
  Module.length_eq_zero_iff.trans Module.notMem_support_iff.symm

theorem len_eqv (e : M ≃ₗ[R] N) : len p M = len p N :=
  le_antisymm (Module.length_le_of_injective _ (LocalizedModule.map_injective _ e.toLinearMap e.injective))
    (Module.length_le_of_surjective _ (LocalizedModule.map_surjective _ e.toLinearMap e.surjective))

theorem len_ex {f : M →ₗ[R] N} {g : N →ₗ[R] L} (h : Exact f g) :
    len p N = len p (LinearMap.range f) + len p (LinearMap.range g) :=
  len_add (LinearMap.range f).subtype g.rangeRestrict Subtype.val_injective g.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff] at h ⊢; simpa using h)

theorem len_inj {f : M →ₗ[R] N} (h : Injective f) : len p (LinearMap.range f) = len p M :=
  (len_eqv (LinearEquiv.ofInjective f h)).symm

theorem len_range_of_surjective {f : M →ₗ[R] N} (h : Surjective f) : len p (LinearMap.range f) = len p N := by
  rw [LinearMap.range_eq_top.2 h]; exact len_eqv Submodule.topEquiv

theorem len_quot (e : M ≃ₗ[R] R ⧸ p.1) : len p M ≠ ⊤ := by
  rw [len_eqv e]
  let A := Localization.AtPrime p.1
  let v : LocalizedModule p.1.primeCompl (R ⧸ p.1) := LocalizedModule.mk 1 1
  have h1 : IsLocalRing.maximalIdeal A ≤ LinearMap.ker (LinearMap.toSpanSingleton A _ v) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro r hr
    have : r • (1 : R ⧸ p.1) = 0 := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact Ideal.Quotient.eq_zero_iff_mem.2 hr
    rw [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, algebraMap_smul,
      LocalizedModule.smul'_mk, this, LocalizedModule.zero_mk]
  have h2 : Surjective (Submodule.liftQ _ _ h1) := fun w => by
    induction w using LocalizedModule.induction_on with | _ m s =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine ⟨Submodule.Quotient.mk (Localization.mk r s), ?_⟩
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, mul_one,
      ← Algebra.algebraMap_eq_smul_one]; rfl
  have := (isSimpleModule_iff_isCoatom (m := IsLocalRing.maximalIdeal A)).2
    (IsLocalRing.maximalIdeal.isMaximal A).out
  exact ne_top_of_le_ne_top ENat.one_ne_top
    ((Module.length_le_of_surjective _ h2).trans (Module.length_eq_one _ _).le)

theorem supp_quot {r : PrimeSpectrum R} (e : M ≃ₗ[R] R ⧸ r.1) : p ∈ Module.support R M ↔ r ≤ p := by
  rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]; rfl

theorem len_fin [IsNoetherianRing R] (hM : Module.Finite R M) :
    (∀ r ∈ Module.support R M, r ≤ p → r = p) → len p M ≠ ⊤ := by
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => intro _; rw [len_zero.2 (by simp [Module.support_eq_empty])]; simp
  | quotient N r e =>
    intro h
    by_cases hr : r ≤ p
    · exact len_quot (h r ((supp_quot e).2 le_rfl) hr ▸ e)
    · rw [len_zero.2 (mt (supp_quot e).1 hr)]; simp
  | exact N₁ N₂ N₃ f g hf hg h h1 h3 =>
    intro H
    rw [Module.support_of_exact h hf hg] at H
    rw [len_add f g hf hg h]
    exact WithTop.add_ne_top.2 ⟨h1 fun r hr => H r (.inl hr), h3 fun r hr => H r (.inr hr)⟩

abbrev Ker (a : R) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M :=
  LinearMap.ker (LinearMap.lsmul R M a)

theorem ex_mk : Exact (LinearMap.lsmul R M a) (Submodule.mkQ (a • ⊤ : Submodule R M)) := fun y => by
  simp [Submodule.mem_smul_pointwise_iff_exists]

def torsionRestrictMap (a : R) (f : M →ₗ[R] N) : Ker a M →ₗ[R] Ker a N :=
  f.restrict fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hv ⊢; rw [← map_smul, hv, map_zero]

theorem snake (f : M →ₗ[R] N) (g : N →ₗ[R] L) (hf : Injective f) (hg : Surjective g) (h : Exact f g) :
    ∃ b c d : ℕ∞, len p (Ker a N) = len p (Ker a M) + b ∧ len p (Ker a L) = b + c ∧
      len p (QuotSMulTop a M) = c + d ∧ len p (QuotSMulTop a N) = d + len p (QuotSMulTop a L) := by
  have h1 : f.comp (LinearMap.lsmul R M a) = (LinearMap.lsmul R N a).comp f := by ext; simp
  have h2 : g.comp (LinearMap.lsmul R N a) = (LinearMap.lsmul R L a).comp g := by ext; simp
  have e1 : Exact (torsionRestrictMap a f) (torsionRestrictMap a g) := fun ⟨y, hy⟩ => by
    refine ⟨fun hh => ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := (h y).1 (congrArg Subtype.val hh)
      exact ⟨⟨w, hf (by simpa using hy)⟩, rfl⟩
    · rintro ⟨w, hw⟩
      exact Subtype.ext ((h y).2 ⟨w, congrArg Subtype.val hw⟩)
  have e2 := SnakeLemma.exact_δ'_right _ _ _ f g h f g h h1 h2 _ (LinearMap.exact_subtype_ker_map _)
    _ (LinearMap.exact_subtype_ker_map _) _ ex_mk hg hf (torsionRestrictMap a g) (by ext; rfl) Subtype.val_injective
  have e3 := SnakeLemma.exact_δ'_left _ _ _ f g h f g h h1 h2 _ (LinearMap.exact_subtype_ker_map _)
    _ ex_mk _ ex_mk hg hf (QuotSMulTop.map a f) (QuotSMulTop.map_comp_mkQ a f) (Submodule.mkQ_surjective _)
  refine ⟨_, _, _, ?_, len_ex e2, len_ex e3, ?_⟩
  · rw [len_ex e1, len_inj fun u v huv => Subtype.ext (hf (congrArg Subtype.val huv))]
  · rw [len_ex (QuotSMulTop.map_exact a h hg), len_range_of_surjective (QuotSMulTop.map_surjective a hg)]

theorem len_tor [IsNoetherianRing R] [Module.Finite R N] (ha : a ∉ x.1)
    (h : ∀ r ∈ Module.support R M, r ≤ q → r = x ∨ r = q) (h1 : Module.support R N ⊆ Module.support R M)
    (h2 : a ∈ Module.annihilator R N) : len q N ≠ ⊤ :=
  len_fin ‹_› fun r hr hq => (h r (h1 hr) hq).resolve_left fun e =>
    ha (e ▸ Module.annihilator_le_of_mem_support hr h2)

theorem herbrand_quotient_proportional_length [IsNoetherianRing R] (hx : x < q) (ha : a ∉ x.1) (hM : Module.Finite R M) :
    (∀ r ∈ Module.support R M, r ≤ q → r = x ∨ r = q) →
    len q (QuotSMulTop a M) * len x (R ⧸ x.1) =
      len q (Ker a M) * len x (R ⧸ x.1) + len x M * len q (QuotSMulTop a (R ⧸ x.1)) := by
  have key : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], x ∉ Module.support R N →
      (∀ r ∈ Module.support R N, r ≤ q → r = x ∨ r = q) → len q (QuotSMulTop a N) * len x (R ⧸ x.1) =
      len q (Ker a N) * len x (R ⧸ x.1) + len x N * len q (QuotSMulTop a (R ⧸ x.1)) := fun N _ _ _ h H => by
    have h0 : len q N ≠ ⊤ := len_fin ‹_› fun r hr hq => (H r hr hq).resolve_left fun e => h (e ▸ hr)
    have h1 := len_ex (p := q) (ex_mk (a := a) (M := N))
    have h2 := len_ex (p := q) (LinearMap.exact_subtype_ker_map (LinearMap.lsmul R N a))
    rw [len_range_of_surjective (Submodule.mkQ_surjective _)] at h1
    rw [len_inj Subtype.val_injective, add_comm] at h2
    rw [len_zero.2 h, zero_mul, add_zero,
      WithTop.add_left_cancel (WithTop.add_ne_top.1 (h2 ▸ h0)).1 (h2.symm.trans h1)]
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => exact key N (by simp [Module.support_eq_empty])
  | quotient N r e =>
    intro h
    by_cases hr : x ∈ Module.support R N
    · have h1 := (supp_quot e).1 hr
      obtain rfl := (h r ((supp_quot e).2 le_rfl) (h1.trans hx.le)).resolve_right (h1.trans_lt hx).ne
      have : Subsingleton (Ker a N) := ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => Subtype.ext (e.injective (by
        have : ∀ u ∈ Ker a N, e u = 0 := fun u hu => by
          have := congrArg e (show a • u = 0 from hu)
          rw [map_smul, map_zero, Algebra.smul_def, mul_eq_zero] at this
          exact this.resolve_left fun h => ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
        exact (this u hu).trans (this w hw).symm))⟩
      rw [len_zero (M := Ker a N).2 (by simp [Module.support_eq_empty]), len_eqv e,
        len_eqv (QuotSMulTop.congr a e), zero_mul, zero_add, mul_comm]
    · exact key N hr h
  | exact N₁ N₂ N₃ f g hf hg h h1 h3 =>
    intro H
    rw [Module.support_of_exact h hf hg] at H
    obtain ⟨b, c, d, e1, e2, e3, e4⟩ := snake (p := q) (a := a) f g hf hg h
    have h1 := h1 fun r hr => H r (.inl hr)
    rw [e3] at h1
    rw [e4, add_mul, h3 fun r hr => H r (.inr hr), e1, e2, len_add f g hf hg h]
    refine Eq.trans (b := (c + d) * len x (R ⧸ x.1) + (b * len x (R ⧸ x.1) +
      len x N₃ * len q (QuotSMulTop a (R ⧸ x.1)))) (by ring) (by rw [h1]; ring)

noncomputable def chi (p : PrimeSpectrum R) (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)]
    (N : ℕ) : ℤ := ∑ j ∈ Finset.range N, (-1) ^ j * ((len p (H j)).toNat : ℤ)

theorem chi_iff [IsNoetherianRing R] (hx : x ≤ q) (ha : a ∉ x.1) (hq : a ∈ q.1) {H G : ℕ → Type}
    [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)] [∀ j, AddCommGroup (G j)] [∀ j, Module R (G j)]
    [hH : ∀ j, Module.Finite R (H j)] (α : ∀ j, H j →ₗ[R] G j) (β : ∀ j, G j →ₗ[R] H (j + 1))
    (e1 : ∀ j, Exact (LinearMap.lsmul R _ a) (α j)) (e2 : ∀ j, Exact (α j) (β j))
    (e3 : ∀ j, Exact (β j) (LinearMap.lsmul R _ a)) (e0 : Injective (LinearMap.lsmul R (H 0) a))
    (N : ℕ) [Subsingleton (H N)] (hs : ∀ j, ∀ r ∈ Module.support R (H j), r ≤ q → r = x ∨ r = q) :
    chi q G N = 0 ↔ chi x H N = 0 := by
  have hl : x < q := lt_of_le_of_ne hx fun e => ha (e ▸ hq)
  have hk j : len q (Ker a (H j)) ≠ ⊤ := len_tor ha (hs j)
    (Module.support_subset_of_injective (Submodule.subtype _) Subtype.val_injective)
    (Module.mem_annihilator.2 fun v => Subtype.ext v.2)
  have hc j : len q (QuotSMulTop a (H j)) ≠ ⊤ := len_tor ha (hs j)
    (Module.support_subset_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _))
    (QuotSMulTop.mem_annihilator _ a)
  have hr j : len x (H j) ≠ ⊤ := len_fin (hH j) fun r hr h =>
    (hs j r hr (h.trans hx)).resolve_right (h.trans_lt hl).ne
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (len_quot (p := x) (.refl R _))
  have hu0 : u ≠ 0 := fun e => len_zero.1 (hu.symm.trans (by simp [e])) ((supp_quot (.refl _ _)).2 le_rfl)
  have hm0 : len q (QuotSMulTop a (R ⧸ x.1)) ≠ 0 := fun e => len_zero.1 e (by
    rw [Module.support_quotSMulTop]
    exact ⟨(supp_quot (.refl _ _)).2 hx, by simpa using hq⟩)
  have hb j : len q (G j) = len q (QuotSMulTop a (H j)) + len q (Ker a (H (j + 1))) := by
    rw [len_ex (e2 j), ← len_eqv (α j).quotKerEquivRange, (e1 j).linearMap_ker_eq,
      ← (e3 j).linearMap_ker_eq, ← (ex_mk (a := a) (M := H j)).linearMap_ker_eq, Submodule.ker_mkQ]
  have z {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M] : len q M = 0 :=
    len_zero.2 (by simp [Module.support_eq_empty])
  have hk0 : len q (Ker a (H 0)) = 0 := by rw [Ker, LinearMap.ker_eq_bot.2 e0]; exact z
  generalize hm : len q (QuotSMulTop a (R ⧸ x.1)) = m at hm0
  have key n : chi q G n * u = chi x H n * m.toNat - (-1) ^ n * (len q (Ker a (H n))).toNat * u := by
    induction n with
    | zero => simp [chi, hk0]
    | succ n ih =>
      have h := herbrand_quotient_proportional_length hl ha (hH n) (hs n)
      obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 (hk n)
      obtain ⟨c, e'⟩ := ENat.ne_top_iff_exists.1 (hc n)
      obtain ⟨r, e''⟩ := ENat.ne_top_iff_exists.1 (hr n)
      rw [← hu, hm, ← e, ← e', ← e''] at h
      have h1 : r * m ≠ ⊤ := fun t => ENat.natCast_ne_top (c * u) (by simpa [t] using h)
      replace h := congrArg (fun t : ℕ∞ => (t.toNat : ℤ)) h
      simp only [ENat.toNat_add (ENat.natCast_ne_top (k * u)) h1, ← Nat.cast_mul, ENat.toNat_natCast] at h
      simp only [ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul, Nat.cast_add] at h
      rw [chi] at ih ⊢
      rw [chi, Finset.sum_range_succ, Finset.sum_range_succ, hb, ENat.toNat_add (hc n) (hk _), ← e', ← e'']
      rw [chi, ← e] at ih
      simp only [ENat.toNat_natCast] at ih ⊢
      push_cast
      linear_combination ih + (-1) ^ n * h
  have h := key N
  rw [z (M := Ker a (H N))] at h
  have hu1 : (u : ℤ) ≠ 0 := by exact_mod_cast hu0
  simp only [ENat.toNat_zero, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at h
  rw [← mul_eq_zero_iff_right hu1, h, mul_eq_zero, or_iff_left_iff_imp]
  refine fun t => Finset.sum_eq_zero fun j _ => ?_
  have h := herbrand_quotient_proportional_length hl ha (hH j) (hs j)
  rw [hm, (ENat.toNat_eq_zero.1 (by exact_mod_cast t)).resolve_left hm0, ← hu] at h
  by_cases h0 : len x (H j) = 0
  · simp [h0]
  · rw [ENat.mul_top h0, add_top] at h
    exact absurd h (WithTop.mul_ne_top (hc j) (ENat.natCast_ne_top u))

end DerivedPatching.ModuleLengths
end
section

namespace DerivedPatching
def Cx.Fr {T : Type} [CommRing T] (C : Cx T) {A : Type} [CommRing A] (s : A →+* T) : Prop :=
  ∀ j, ∃ (ι : Type) (u : C.X j ≃+ (ι →₀ A)), ∀ a v, u (s a • v) = a • u v
def Cx.QuotientCohomologyAnnihilator {T : Type} [CommRing T] (C : Cx T) (𝔟 : Ideal T) (j : ℕ) : Set T :=
  {f | ∀ v ∈ C.Z 𝔟 j, f • v ∈ C.B j ⊔ 𝔟 • ⊤}
namespace C
def MinimalComplexGaussianElimination : Prop := ∀ (A T : Type) [CommRing A] [CommRing T] (s : A →+* T) (𝔩 𝔪A : Ideal A)
  (C : Bool → Cx T) (n : ℕ) (dg : Fin n → ℕ), 𝔪A.IsMaximal → Finite A → 𝔩 ≤ 𝔪A → (∃ r, 𝔪A ^ r = ⊥) →
  (∀ k, (C k).Fr s) → (C true).Eqv (C false) (𝔩.map s) →
  (∀ j, Finite ((C true).H (𝔪A.map s) j) ∧
    Nat.card ((C true).H (𝔪A.map s) j) = Nat.card (A ⧸ 𝔪A) ^ (Finset.univ.filter fun i => dg i = j).card) →
  ∃ (d : Bool → SquareMatrix₉ n A) (τ : Bool → T → SquareMatrix₉ n A), (∀ k, Act s (RingHom.id A) dg (d k) (τ k)) ∧
    Cong 𝔩 dg (d true) (d false) (τ true) (τ false) ∧ (∀ k i j, d k i j ∈ 𝔪A) ∧
    ∀ k (𝔟 : Ideal A) j, Ann (Ideal.Quotient.mk 𝔟) dg (d k) (τ k) j = (C k).QuotientCohomologyAnnihilator (𝔟.map s) j
end C
end DerivedPatching
end
section

open scoped Matrix

namespace DerivedPatching.MinimalModelAnnihilator
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} {dg : Fin n → ℕ}

theorem killsCohomology_map_ringEquiv (E : A ≃+* B) {d X : SquareMatrix₉ n A} {j : ℕ} (h : KillsCohomology₃ dg d X j) :
    KillsCohomology₃ dg (d.map E) (X.map E) j := by
  intro v hv hd
  have key : ∀ (M : SquareMatrix₉ n A) (w : Fin n → A) (i : Fin n), (M.map E *ᵥ (E ∘ w)) i = E ((M *ᵥ w) i) := by
    intro M w i
    simp [Matrix.mulVec, dotProduct, map_sum]
  have hv' : E ∘ (E.symm ∘ v) = v := by
    ext
    simp
  have hd' : d *ᵥ (E.symm ∘ v) = 0 := by
    ext i
    apply E.injective
    rw [← key, hv', hd]
    simp
  obtain ⟨u, hu⟩ := h (E.symm ∘ v) (fun i hi => by simp [hv i hi]) hd'
  refine ⟨E ∘ u, ?_⟩
  ext i
  rw [key, ← hu, ← key, hv']

theorem killsCohomology_map_ringEquiv_iff (E : A ≃+* B) {d X : SquareMatrix₉ n A} {j : ℕ} :
    KillsCohomology₃ dg (d.map E) (X.map E) j ↔ KillsCohomology₃ dg d X j := by
  refine ⟨fun h => ?_, killsCohomology_map_ringEquiv E⟩
  have := killsCohomology_map_ringEquiv E.symm h
  simpa [Matrix.map_map, Function.comp_def] using this

theorem entries_pow {K : Ideal A} {Q : SquareMatrix₉ n A} (h : ∀ a b, Q a b ∈ K) (m : ℕ) :
    ∀ a b, (Q ^ (m + 1)) a b ∈ K ^ (m + 1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro a b
    rw [pow_succ Q, Matrix.mul_apply]
    exact sum_mem fun c _ => by rw [pow_succ K (m + 1)]; exact Ideal.mul_mem_mul (ih a c) (h c b)

theorem zero_of_entries {K : Ideal A} {Q : SquareMatrix₉ n A} {m : ℕ} (hK : K ^ (m + 1) = ⊥) (h : ∀ a b, Q a b ∈ K) :
    Q ^ (m + 1) = 0 := by
  ext a b
  have := entries_pow h m a b
  rw [hK] at this
  simpa using this

theorem entry_mem_of_isMatrixNullHomotopic {K : Ideal A} {d X : SquareMatrix₉ n A} (hd : ∀ a b, d a b ∈ K) (h : IsMatrixNullHomotopic dg d X) (a b : Fin n) :
    X a b ∈ K := by
  obtain ⟨g, -, rfl⟩ := h
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun c _ => Ideal.mul_mem_right _ _ (hd a c))
    (sum_mem fun c _ => Ideal.mul_mem_left _ _ (hd c b))

theorem entry_mem_ideal_of_zero_on_cohomology {K : Ideal A} {d X : SquareMatrix₉ n A} (hd : ∀ a b, d a b ∈ K)
    (h : ∀ i, KillsCohomology₃ dg (d.map (Ideal.Quotient.mk K)) (X.map (Ideal.Quotient.mk K)) (dg i)) (a b : Fin n) :
    X a b ∈ K := by
  classical
  have h0 : d.map (Ideal.Quotient.mk K) = 0 := by
    ext p q
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hd p q)
  rw [h0] at h
  obtain ⟨u, hu⟩ := h b (Pi.single b 1) (fun i hi => Pi.single_eq_of_ne (fun e => hi (by rw [e])) _)
    (Matrix.zero_mulVec _)
  have := congrFun hu a
  simp only [Matrix.mulVec_single_one, Matrix.zero_mulVec, Pi.zero_apply] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)

theorem cong_entries {P : Type} {K L : Ideal A} (hLK : L ≤ K) {d d' : SquareMatrix₉ n A} {τ τ' : P → SquareMatrix₉ n A}
    (hd : ∀ a b, d a b ∈ K) (h : Cong L dg d d' τ τ') (f : P) (a b : Fin n) :
    (τ f - τ' f) a b ∈ K := by
  have h1 := GradedMatrixComplexes.isMatrixNullHomotopic_map (Ideal.Quotient.factor hLK) (h.2 f)
  have h3 := entry_mem_of_isMatrixNullHomotopic (K := ⊥) (fun a b => (Submodule.mem_bot _).2 (by
    simp only [Matrix.map_apply, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hd a b))) h1 a b
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub]
  simpa using h3
end DerivedPatching.MinimalModelAnnihilator
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

theorem DerivedPatching.noDivM (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (fd : FiniteDimensional ℚ_[l] E) :
    ∀ u : (LocalLiftingRing.OE E)ˣ, (∀ m > 0, ∃ v : (LocalLiftingRing.OE E)ˣ, u = v ^ m) → u = 1 := by
  intro u hu
  obtain ⟨hfin, -, hnoe, -, hloc, -, hm⟩ := LocalLiftingRing.oEx l E fd
  have hl : ((l : ℕ) : LocalLiftingRing.OE E) ∈ maximalIdeal (LocalLiftingRing.OE E) := by
    simpa using (hm _).2 (LocalLiftingRing.norm_natCast_coefficientRing_lt_one (E := E))
  have hfu : Finite (LocalLiftingRing.rs E).rangeˣ := by
    have := hfin
    infer_instance
  have hk : 0 < Nat.card (LocalLiftingRing.rs E).rangeˣ := Nat.card_pos
  have key : ∀ v : (LocalLiftingRing.OE E)ˣ, ((v ^ Nat.card (LocalLiftingRing.rs E).rangeˣ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1 ∈
      maximalIdeal (LocalLiftingRing.OE E) := by
    intro v
    have h1 := pow_card_eq_one' (x := Units.map (LocalLiftingRing.rs E).rangeRestrict.toMonoidHom v)
    have h2 : LocalLiftingRing.rs E (((v ^ Nat.card (LocalLiftingRing.rs E).rangeˣ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1) = 0 := by
      have h3 := congrArg (fun w : (LocalLiftingRing.rs E).rangeˣ => (w : (LocalLiftingRing.rs E).range).1) h1
      simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, Units.coe_map, Units.val_one,
        OneMemClass.coe_one] at h3
      simpa [sub_eq_zero] using h3
    by_contra hn
    have h4 : IsUnit (((v ^ Nat.card (LocalLiftingRing.rs E).rangeˣ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1) := by
      simpa [mem_maximalIdeal, mem_nonunits_iff] using hn
    have h5 := h4.map (LocalLiftingRing.rs E)
    rw [h2] at h5
    exact not_isUnit_zero h5
  have hbot : ((u : LocalLiftingRing.OE E) - 1) ∈ (⨅ i : ℕ, maximalIdeal (LocalLiftingRing.OE E) ^ i) := by
    refine Ideal.mem_iInf.2 fun N => Ideal.pow_le_pow_right (Nat.le_succ N) ?_
    obtain ⟨v, hv⟩ := hu (Nat.card (LocalLiftingRing.rs E).rangeˣ * l ^ N)
      (Nat.mul_pos hk (pow_pos (Fact.out : l.Prime).pos _))
    have h6 := PolarisedDeformation.th1.pow_prime_pow_sub_one_mem_ideal_pow hl (key v) N
    rw [hv, pow_mul]
    simpa using h6
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance)] at hbot
  exact Units.ext (sub_eq_zero.1 (by simpa using hbot))

end
