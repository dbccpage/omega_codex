import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped MatrixGroups Matrix
open MvPolynomial Filter

namespace LarsenPinkRootElements
section
variable {σ τ K : Type} [Field K]
def DimLt (S : Set (σ → K)) (d : ℕ) : Prop :=
  ∀ f : Fin d → MvPolynomial σ K, ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
    ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0
def Irr (S : Set (σ → K)) : Prop :=
  S.Nonempty ∧ ∀ P Q : MvPolynomial σ K, (∀ s ∈ S, eval s P * eval s Q = 0) →
    (∀ s ∈ S, eval s P = 0) ∨ ∀ s ∈ S, eval s Q = 0
noncomputable def pmap (φ : τ → MvPolynomial σ K) (s : σ → K) : τ → K := fun j => eval s (φ j)
def productSet (X : Set (σ → K)) (Y : Set (τ → K)) : Set (σ ⊕ τ → K) :=
  {w | w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr ∈ Y}
def inverseGraph (S : Set (σ → K)) (h : MvPolynomial σ K) : Set (Option σ → K) :=
  {w | w ∘ some ∈ S ∧ w none * eval (w ∘ some) h = 1}
end

structure Geo (K : Type) [Field K] : Prop where
  mono : ∀ {σ : Type} {S T : Set (σ → K)} {d e : ℕ}, S ⊆ T → d ≤ e → DimLt T d → DimLt S e
  union : ∀ {σ : Type} {S T : Set (σ → K)} {d : ℕ}, DimLt S d → DimLt T d → DimLt (S ∪ T) d
  zero : ∀ {σ : Type} {S : Set (σ → K)}, DimLt S 0 ↔ S = ∅
  one : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)}, DimLt S 1 ↔ S.Finite
  univ : ∀ (σ : Type) [Fintype σ], DimLt (Set.univ : Set (σ → K)) (Fintype.card σ + 1) ∧
    Irr (Set.univ : Set (σ → K))
  opn : ∀ {σ : Type} [Fintype σ] (h : MvPolynomial σ K), h ≠ 0 →
    ¬ DimLt {s : σ → K | eval s h ≠ 0} (Fintype.card σ)
  irrOpen : ∀ {σ : Type} {S : Set (σ → K)} (h : MvPolynomial σ K), Irr S → (∃ s ∈ S, eval s h ≠ 0) →
    Irr {s ∈ S | eval s h ≠ 0}
  image : ∀ {σ τ : Type} {S : Set (σ → K)} (φ : τ → MvPolynomial σ K),
    (∀ d, DimLt S d → DimLt (pmap φ '' S) d) ∧ (Irr S → Irr (pmap φ '' S))
  comp : ∀ {σ : Type} [Fintype σ] (S : Set (σ → K)), ∃ (n : ℕ) (T : Fin n → Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ i, ∀ P ∈ T i, eval s P = 0) ∧ ∀ i, Irr {s ∈ S | ∀ P ∈ T i, eval s P = 0}
  cut : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)} {d : ℕ} (P : MvPolynomial σ K), Irr S →
    DimLt S (d + 1) → (∃ s ∈ S, eval s P ≠ 0) →
    DimLt {y | (∀ R : MvPolynomial σ K, (∀ s ∈ S, eval s R = 0) → eval y R = 0) ∧ eval y P = 0} d
  fib : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] {W : Set (σ → K)} (φ : τ → MvPolynomial σ K)
    {e b : ℕ}, Irr W → DimLt W (e + b + 1) → ¬ DimLt (pmap φ '' W) b →
    ∃ c : MvPolynomial τ K, (∃ w ∈ W, eval (pmap φ w) c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → DimLt {w ∈ W | pmap φ w = y} (e + 1)
  prod : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] {X : Set (σ → K)} {Y : Set (τ → K)},
    (∀ a b, DimLt X (a + 1) → DimLt Y (b + 1) → DimLt (productSet X Y) (a + b + 1)) ∧
    (Irr X → Irr Y → Irr (productSet X Y))
  inv : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)} (h : MvPolynomial σ K),
    (∀ d, DimLt S d → DimLt (inverseGraph S h) d) ∧ (Irr S → (∀ s ∈ S, eval s h ≠ 0) → Irr (inverseGraph S h))

def GeometryOverInfiniteFields : Prop := ∀ (K : Type) [Field K] [Infinite K], Geo K

abbrev Mat (m : ℕ) (k : Type) := Matrix (Fin m) (Fin m) k
def co {m : ℕ} {k : Type} (g : Mat m k) : Fin m × Fin m → k := fun ij => g ij.1 ij.2
def DenseSL {m : ℕ} {K : Type} [Field K] (A : Set (Mat m K)) : Prop :=
  (∀ y ∈ A, y.det = 1) ∧ ∀ P : MvPolynomial (Fin m × Fin m) K, (∀ y ∈ A, LarsenPink.ev y P = 0) →
    ∀ y : Mat m K, y.det = 1 → LarsenPink.ev y P = 0

def Esc : Prop :=
  ∀ (m b : ℕ) (K : Type) [Field K] [IsAlgClosed K] (A X : Set (Mat m K)), 3 ≤ m → DenseSL A →
    (∀ x ∈ X, x.det = 1) → Irr (co '' X) → ¬ DimLt (co '' X) b → DimLt (co '' X) (b + 1) → 0 < b →
    b < m ^ 2 - 1 → ∃ γ ∈ A, ¬ DimLt (co '' {z | ∃ x ∈ X, ∃ y ∈ X, z = x * γ * y}) (b + 1)

section
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K]
def IsUltraproduct (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) : Prop :=
  Function.Surjective π ∧ ∀ a, π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0
def lim {m : ℕ} (π : (∀ n, k n) →+* K) (a : ∀ n, Mat m (k n)) : Mat m K :=
  Matrix.of fun i j => π fun n => a n i j
def star {m : ℕ} (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (S : ∀ n, Set (Mat m (k n))) :
    Set (Mat m K) := {y | ∃ a, (∀ᶠ n in (U : Filter ℕ), a n ∈ S n) ∧ y = lim π a}
end

def mats {m : ℕ} {k : Type} [Field k] (Γ : Subgroup (GL (Fin m) k)) : Set (Mat m k) :=
  {y | ∃ g ∈ Γ, g.val = y}

def LarsenPinkInequality : Prop :=
  ∀ (m : ℕ) (k : ℕ → Type) [∀ n, Field (k n)] (K : Type) [Field K] [IsAlgClosed K]
    (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (Γ : ∀ n, Subgroup (GL (Fin m) (k n))),
    3 ≤ m → IsUltraproduct U π → (∀ n, Finite (Γ n)) → DenseSL (star U π fun n => mats (Γ n)) →
    Tendsto (fun n => Nat.card (Γ n)) U atTop →
    ∀ (S : ∀ n, Set (Mat m (k n))) (d : ℕ), (∀ n, S n ⊆ mats (Γ n)) →
      DimLt (co '' star U π S) (d + 1) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ),
        ((S n).ncard : ℝ) ≤ (Nat.card (Γ n) : ℝ) ^ ((d : ℝ) / ((m : ℝ) ^ 2 - 1) + ε)

def sweep {m : ℕ} {k : Type} [Field k] (C : Subalgebra k (Mat m k)) (s : Mat m k)
    (W : Submodule k (Mat m k)) : Set (Mat m k) :=
  {y | ∃ l : GL (Fin m) k, l.val ∈ C ∧ ∃ w ∈ W, y = l.val * (s + w) * l⁻¹.val}
def Nrm {m : ℕ} {k : Type} [Field k] (B : Subalgebra k (Mat m k)) (s : Mat m k)
    (W : Submodule k (Mat m k)) : Prop :=
  ∀ b : GL (Fin m) k, b.val ∈ B → ∀ w ∈ W, b.val * (s + w) * b⁻¹.val - s ∈ W

open Module in
def Dims : Prop :=
  ∀ (m : ℕ) (K : Type) [Field K] [IsAlgClosed K], 0 < m →
    (∀ C : Submodule K (Mat m K), DimLt (co '' {y ∈ C | y.det = 1}) (finrank K C)) ∧
    (∀ (C : Submodule K (Mat m K)) (R : MvPolynomial (Fin m × Fin m) K) (n : ℕ), R.IsHomogeneous n →
      (∃ c ∈ C, LarsenPink.ev c R ≠ 0) →
      DimLt (co '' {y ∈ C | y.det = 1 ∧ LarsenPink.ev y R = 0}) (finrank K C - 1)) ∧
    ∀ (B C : Subalgebra K (Mat m K)) (s : Mat m K) (W : Submodule K (Mat m K)), B ≤ C → Nrm B s W →
      DimLt (co '' sweep C s W) (finrank K C + finrank K W - finrank K B + 1)

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
open Module LarsenPink

namespace LarsenPinkRootElements
section
variable {m : ℕ} {k : Type} [Field k]
noncomputable def cnt (Γ : Subgroup (GL (Fin m) k)) (S : Set (Mat m k)) : ℝ :=
  (({g : GL (Fin m) k | g ∈ Γ ∧ g.val ∈ S}.ncard : ℕ) : ℝ)

structure Big (Γ : Subgroup (GL (Fin m) k)) (q E : ℝ) : Prop where
  fin : Finite Γ
  det1 : ∀ g ∈ Γ, g.val.det = 1
  q1 : 1 ≤ q
  card : q ^ (m ^ 2 - 1) = Nat.card Γ
  E2 : 2 ≤ E
  sub : ∀ C : Submodule k (Mat m k), cnt Γ C * q ≤ E * q ^ finrank k C
  hyp : ∀ (C : Submodule k (Mat m k)) (R : MvPolynomial (Fin m × Fin m) k) (n : ℕ), n ≤ 4 * m ^ 2 →
    R.IsHomogeneous n → (∃ c ∈ C, ev c R ≠ 0) →
    cnt Γ {c | c ∈ C ∧ ev c R = 0} * q ^ 2 ≤ E * q ^ finrank k C
  swp : ∀ (B C : Subalgebra k (Mat m k)) (s : Mat m k) (W : Submodule k (Mat m k)), B ≤ C →
    Nrm B s W → cnt Γ (sweep C s W) * q ^ finrank k B ≤ E * q ^ (finrank k C + finrank k W)

def IsGenericSubgroup (Γ : Subgroup (GL (Fin m) k)) : Prop :=
  ∀ (R : MvPolynomial (Fin m × Fin m) k) (n : ℕ), n ≤ 4 * m ^ 2 → R.IsHomogeneous n →
    (∀ g ∈ Γ, ev g.val R = 0) → R = 0
def IsRegularUnipotent (u : GL (Fin m) k) : Prop := (u.val - 1) ^ m = 0 ∧ (u.val - 1) ^ (m - 1) ≠ 0
def IsRankOneSquareZero (ω : Mat m k) : Prop := ω ≠ 0 ∧ ∃ v φ : Fin m → k, φ ⬝ᵥ v = 0 ∧ ω = Matrix.vecMulVec v φ
def RootSubgroupEqSubfield (Γ : Subgroup (GL (Fin m) k)) (ω : Mat m k) (F : Subfield k) : Prop :=
  IsRankOneSquareZero ω ∧ Finite F ∧ ∀ a : k, (1 + a • ω ∈ mats Γ) ↔ a ∈ F
def IsTransvection (g : GL (Fin m) k) : Prop := IsRankOneSquareZero (g.val - 1)
def SpecialFixedSubgroup (F' : GL (Fin m) k →* GL (Fin m) k) : Subgroup (GL (Fin m) k) :=
  fix F' ⊓ Matrix.GeneralLinearGroup.det.ker
def tilde (Γ : Subgroup (GL (Fin m) k)) : Subgroup (GL (Fin m) k) :=
  (Γ ⊔ Subgroup.center _) ⊓ Matrix.GeneralLinearGroup.det.ker
end

def BigEx : Prop :=
  ∀ m c : ℕ, m.Prime → m ≠ 2 → ∃ J : ℕ, ∀ (t q : ℕ) (k : Type) [Field k] [IsAlgClosed k]
    (Γ : Subgroup (GL (Fin m) k)) (x φ : GL (Fin m) k) (ζ : k), Finite Γ → t.Prime →
    J < t → orderOf (q : ZMod t) = m → IsPrimitiveRoot ζ t →
    x.val = Matrix.diagonal (fun j => ζ ^ q ^ j.val) → x ∈ Γ → φ ∈ Γ → φ * x * φ⁻¹ = x ^ q →
    (∃ g ∈ Γ, ¬ ∃ τ, Mono g τ) → ∃ Q E : ℝ, Big (tilde Γ) Q E ∧ E ^ c ≤ Q

def Uni : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ c : ℕ, ∀ (l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (Γ : Subgroup (GL (Fin m) k)) (q E : ℝ), l.Prime → Big Γ q E → E ^ c ≤ q → ∃ u ∈ Γ, IsRegularUnipotent u

def LongRootSubgroupExists : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ c : ℕ, ∀ (l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (Γ : Subgroup (GL (Fin m) k)) (q E : ℝ), l.Prime → Big Γ q E → E ^ c ≤ q → (∃ u ∈ Γ, IsRegularUnipotent u) →
    ∃ ω F, RootSubgroupEqSubfield Γ ω F ∧ q ≤ E ^ c * Nat.card F

def R1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (Γ : Subgroup (GL (Fin m) k)) (q E : ℝ) (ω : Mat m k) (F : Subfield k), Big Γ q E → E ^ c ≤ q →
    RootSubgroupEqSubfield Γ ω F → q ≤ E * Nat.card F → ∀ g ∈ Γ, (ω * (g.val * ω * g⁻¹.val)).trace ∈ F

def Form : Prop :=
  ∀ (m l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l] (Γ : Subgroup (GL (Fin m) k))
    (ω : Mat m k) (F : Subfield k), 3 ≤ m → l.Prime → (∀ c : kˣ, IsOfFinOrder c) → IsGenericSubgroup Γ →
    RootSubgroupEqSubfield Γ ω F → 23 ≤ Nat.card F → (∀ g ∈ Γ, (ω * (g.val * ω * g⁻¹.val)).trace ∈ F) →
    ∃ (f : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k) (X : GL (Fin m) k), l ^ f = Nat.card F ∧
      Kind (l ^ f) F' ∧ Γ.map (MulAut.conj X).toMonoidHom ≤ fix F' ⊔ Subgroup.center _ ∧
      ∀ g ∈ Γ, (∃ a : k, g.val = 1 + a • ω) → X * g * X⁻¹ ∈ fix F'

def ContainsAllTransvections : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ c : ℕ, ∀ (l f : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (Γ : Subgroup (GL (Fin m) k)) (q E : ℝ) (ω : Mat m k) (F : Subfield k)
    (F' : GL (Fin m) k →* GL (Fin m) k), l.Prime → Big Γ q E → E ^ c ≤ q → RootSubgroupEqSubfield Γ ω F →
    q ≤ E * Nat.card F → l ^ f = Nat.card F → Kind (l ^ f) F' → Γ ≤ fix F' ⊔ Subgroup.center _ →
    (∀ g ∈ Γ, (∃ a : k, g.val = 1 + a • ω) → g ∈ fix F') → ∀ g ∈ fix F', IsTransvection g → g ∈ Γ

def GeneratedByTransvections : Prop :=
  ∀ (m l f : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (F' : GL (Fin m) k →* GL (Fin m) k), 3 ≤ m → l.Prime → 23 ≤ l ^ f → Kind (l ^ f) F' →
    SpecialFixedSubgroup F' ≤ Subgroup.closure {g | g ∈ fix F' ∧ IsTransvection g}

def Simp : Prop :=
  ∀ (m l f : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (F' : GL (Fin m) k →* GL (Fin m) k), 3 ≤ m → l.Prime → 23 ≤ l ^ f → Kind (l ^ f) F' →
    IsGenericSubgroup (fix F') → (∃ g ∈ fix F', IsTransvection g) → Finite (SpecialFixedSubgroup F') ∧ ⁅SpecialFixedSubgroup F', SpecialFixedSubgroup F'⁆ = SpecialFixedSubgroup F' ∧
      IsSimpleGroup (SpecialFixedSubgroup F' ⧸ Subgroup.center (SpecialFixedSubgroup F')) ∧
      ∀ g : SpecialFixedSubgroup F', g ∈ Subgroup.center (SpecialFixedSubgroup F') → (g : GL (Fin m) k) ∈ Subgroup.center _

end LarsenPinkRootElements
end
section

open scoped MatrixGroups Matrix
namespace LarsenPinkRootElements

def NormalSL : Prop :=
  ∀ (m : ℕ) (K : Type) [Field K] [IsAlgClosed K] (N : Subgroup (GL (Fin m) K)), 3 ≤ m →
    (∀ g ∈ N, g.val.det = 1) → (∀ g ∈ N, ∀ y : GL (Fin m) K, y.val.det = 1 → y * g * y⁻¹ ∈ N) →
    (∃ g ∈ N, g ∉ Subgroup.center _) → ∀ y : GL (Fin m) K, y.val.det = 1 → y ∈ N

end LarsenPinkRootElements
end
section

open MvPolynomial

namespace LarsenPinkRootElements.Geo'
variable {σ τ K : Type} [Field K]

theorem ev_aeval (s : σ → K) (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    eval s (aeval f Q) = eval (fun i => eval s (f i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem ev_pmap (s : σ → K) (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    eval (pmap f s) Q = eval s (aeval f Q) := (ev_aeval s f Q).symm

theorem ex_ne [Infinite K] {Q : MvPolynomial σ K} (h : Q ≠ 0) : ∃ x, eval x Q ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (MvPolynomial.funext fun x => by simpa using hc x)

theorem ne_of_ev {Q : MvPolynomial σ K} {x : σ → K} (h : eval x Q ≠ 0) : Q ≠ 0 := by
  rintro rfl; simp at h

theorem rel_sub {ι κ : Type} (S : Set (σ → K)) (f : κ → MvPolynomial σ K) (e : ι → κ)
    (he : Function.Injective e)
    (h : ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f (e i))) Q = 0) :
    ∃ Q : MvPolynomial κ K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0 := by
  obtain ⟨Q, hQ, h⟩ := h
  refine ⟨rename e Q, fun h0 => hQ (rename_injective e he (by simpa using h0)), fun s hs => ?_⟩
  rw [eval_rename]; exact h s hs

theorem DimLt_card {ι : Type} [Fintype ι] {S : Set (σ → K)} {d : ℕ} (h : DimLt S d)
    (hd : d ≤ Fintype.card ι) (f : ι → MvPolynomial σ K) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0 := by
  obtain ⟨e⟩ : Nonempty (Fin d ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  exact rel_sub S f e e.injective (h _)

theorem mono {S T : Set (σ → K)} {d e : ℕ} (hST : S ⊆ T) (hde : d ≤ e) (h : DimLt T d) :
    DimLt S e := fun f => by
  obtain ⟨Q, hQ, h⟩ := DimLt_card h (ι := Fin e) (by simpa using hde) f
  exact ⟨Q, hQ, fun s hs => h s (hST hs)⟩

theorem union {S T : Set (σ → K)} {d : ℕ} (h1 : DimLt S d) (h2 : DimLt T d) :
    DimLt (S ∪ T) d := fun f => by
  obtain ⟨Q, hQ, h⟩ := h1 f
  obtain ⟨Q', hQ', h'⟩ := h2 f
  refine ⟨Q * Q', mul_ne_zero hQ hQ', ?_⟩
  rintro s (hs | hs)
  · simp [h s hs]
  · simp [h' s hs]

theorem empty (d : ℕ) : DimLt (∅ : Set (σ → K)) d := fun _ => ⟨1, one_ne_zero, by simp⟩

theorem zero {S : Set (σ → K)} : DimLt S 0 ↔ S = ∅ := by
  refine ⟨fun h => ?_, by rintro rfl; exact empty 0⟩
  obtain ⟨Q, hQ, h⟩ := h Fin.elim0
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  have := h s hs
  rw [eq_C_of_isEmpty Q] at this hQ
  simp at this hQ
  exact hQ this

theorem one [Fintype σ] {S : Set (σ → K)} : DimLt S 1 ↔ S.Finite := by
  classical
  constructor
  · intro h
    have : ∀ i : σ, ∃ t : Set K, t.Finite ∧ ∀ s ∈ S, s i ∈ t := by
      intro i
      obtain ⟨Q, hQ, h⟩ := h fun _ => X i
      refine ⟨{a | eval (fun _ => a) Q = 0}, ?_, fun s hs => by simpa using h s hs⟩
      by_contra hinf
      refine hQ (funext_set (fun _ => {a | eval (fun _ => a) Q = 0}) (fun _ => hinf) fun x hx => ?_)
      have h1 := hx 0 trivial
      have : x = fun _ => x 0 := by ext j; rw [Subsingleton.elim j 0]
      rw [this]; simpa using h1
    choose t ht h using this
    exact (Set.Finite.pi' ht).subset fun s hs i => h i s hs
  · intro h f
    refine ⟨∏ s ∈ h.toFinset, (X 0 - C (eval s (f 0))), ?_, fun s hs => ?_⟩
    · refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
      refine ne_of_ev (x := fun _ => eval s (f 0) + 1) (by simp)
    · rw [map_prod]
      exact Finset.prod_eq_zero (i := s) (by simpa using hs) (by simp)

theorem irr_univ [Infinite K] : Irr (Set.univ : Set (σ → K)) := by
  refine ⟨Set.univ_nonempty, fun P Q h => ?_⟩
  have : P * Q = 0 := MvPolynomial.funext fun x => by simpa using h x trivial
  rcases mul_eq_zero.1 this with rfl | rfl <;> simp

theorem dim_univ [Fintype σ] : DimLt (Set.univ : Set (σ → K)) (Fintype.card σ + 1) := fun f => by
  have : ¬ AlgebraicIndependent K f := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at this
    simp at this
  rw [algebraicIndependent_iff] at this
  push Not at this
  obtain ⟨Q, h, hQ⟩ := this
  exact ⟨Q, hQ, fun s _ => by rw [← ev_aeval, h, map_zero]⟩

theorem opn [Infinite K] [Fintype σ] (h : MvPolynomial σ K) (h0 : h ≠ 0) :
    ¬ DimLt {s : σ → K | eval s h ≠ 0} (Fintype.card σ) := fun H => by
  obtain ⟨Q, hQ, H⟩ := DimLt_card H le_rfl X
  obtain ⟨x, hx⟩ := ex_ne (mul_ne_zero hQ h0)
  rw [map_mul] at hx
  exact left_ne_zero_of_mul hx (by simpa using H x (right_ne_zero_of_mul hx))

theorem irr_ex {S : Set (σ → K)} (hS : Irr S) {P Q : MvPolynomial σ K}
    (hP : ∃ s ∈ S, eval s P ≠ 0) (hQ : ∃ s ∈ S, eval s Q ≠ 0) :
    ∃ s ∈ S, eval s P ≠ 0 ∧ eval s Q ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  rcases hS.2 P Q (fun s hs => by
    by_cases h : eval s P = 0
    · simp [h]
    · simp [hc s hs h]) with h | h
  · exact hP (h p hp)
  · exact hQ (h q hq)

theorem irr_of {S : Set (σ → K)} (h0 : S.Nonempty) (h : ∀ P Q : MvPolynomial σ K,
    (∃ s ∈ S, eval s P ≠ 0) → (∃ s ∈ S, eval s Q ≠ 0) → ∃ s ∈ S, eval s P ≠ 0 ∧ eval s Q ≠ 0) :
    Irr S := by
  refine ⟨h0, fun P Q H => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨s, hs, h1, h2⟩ := h P Q hc.1 hc.2
  exact mul_ne_zero h1 h2 (H s hs)

theorem irrOpen {S : Set (σ → K)} (h : MvPolynomial σ K) (hS : Irr S)
    (h0 : ∃ s ∈ S, eval s h ≠ 0) : Irr {s ∈ S | eval s h ≠ 0} := by
  refine irr_of h0 fun P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩ => ?_
  obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (P := P * h) (Q := Q)
    ⟨p, hp.1, by simpa using ⟨hP, hp.2⟩⟩ ⟨q, hq.1, hQ⟩
  rw [map_mul] at h1
  exact ⟨s, ⟨hs, right_ne_zero_of_mul h1⟩, left_ne_zero_of_mul h1, h2⟩

theorem image_dim {S : Set (σ → K)} (φ : τ → MvPolynomial σ K) {d : ℕ} (h : DimLt S d) :
    DimLt (pmap φ '' S) d := fun f => by
  obtain ⟨Q, hQ, h⟩ := h fun i => aeval φ (f i)
  refine ⟨Q, hQ, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  simpa only [ev_pmap] using h s hs

theorem image_irr {S : Set (σ → K)} (φ : τ → MvPolynomial σ K) (h : Irr S) :
    Irr (pmap φ '' S) := by
  refine ⟨h.1.image _, fun P Q H => ?_⟩
  simp only [Set.forall_mem_image, ev_pmap] at H ⊢
  exact h.2 _ _ H

theorem irr_prod_list {ι : Type} (t : Finset ι) {S : Set (σ → K)} (hS : Irr S)
    (P : ι → MvPolynomial σ K) (h : ∀ i ∈ t, ∃ s ∈ S, eval s (P i) ≠ 0) :
    ∃ s ∈ S, eval s (∏ i ∈ t, P i) ≠ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => obtain ⟨s, hs⟩ := hS.1; exact ⟨s, hs, by simp⟩
  | insert a t ha ih =>
    obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact ⟨s, hs, by rw [Finset.prod_insert ha, map_mul]; exact mul_ne_zero h1 h2⟩

end LarsenPinkRootElements.Geo'
end
section

open MvPolynomial

namespace LarsenPinkRootElements.Geo'
variable {σ τ K : Type} [Field K]

def VanishingIdealOfSet (S : Set (σ → K)) : Ideal (MvPolynomial σ K) where
  carrier := {p | ∀ s ∈ S, eval s p = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb s hs := by rw [map_add, ha s hs, hb s hs, add_zero]
  smul_mem' c x hx s hs := by rw [smul_eq_mul, map_mul, hx s hs, mul_zero]

theorem mem_vanishingIdealOfSet {S : Set (σ → K)} {p : MvPolynomial σ K} : p ∈ VanishingIdealOfSet S ↔ ∀ s ∈ S, eval s p = 0 :=
  Iff.rfl

theorem comp' [Fintype σ] (S : Set (σ → K)) : ∃ 𝒯 : Finset (Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ T ∈ 𝒯, ∀ P ∈ T, eval s P = 0) ∧
      ∀ T ∈ 𝒯, Irr {s ∈ S | ∀ P ∈ T, eval s P = 0} := by
  classical
  induction hI : VanishingIdealOfSet S using WellFoundedGT.induction generalizing S with
  | ind I ih =>
  subst hI
  by_cases hS : Irr S
  · exact ⟨{∅}, by simp, by simpa using hS⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp⟩
  have key : ∀ P : MvPolynomial σ K, (∃ s ∈ S, eval s P ≠ 0) →
      ∃ 𝒯 : Finset (Finset (MvPolynomial σ K)),
      (∀ s ∈ S, eval s P = 0 → ∃ T ∈ 𝒯, ∀ P ∈ T, eval s P = 0) ∧
      ∀ T ∈ 𝒯, Irr {s ∈ S | ∀ P ∈ T, eval s P = 0} := by
    rintro P ⟨p, hp, hP⟩
    obtain ⟨𝒯, h1, h2⟩ := ih (VanishingIdealOfSet {s ∈ S | eval s P = 0}) (by
      refine lt_of_le_of_ne (fun q hq s hs => hq s hs.1) fun h => hP ?_
      have : P ∈ VanishingIdealOfSet {s ∈ S | eval s P = 0} := fun s hs => hs.2
      rw [← h] at this
      exact this p hp) _ rfl
    refine ⟨𝒯.image (insert P), fun s hs h0 => ?_, ?_⟩
    · obtain ⟨T, hT, h⟩ := h1 s ⟨hs, h0⟩
      exact ⟨insert P T, Finset.mem_image_of_mem _ hT, by simpa using ⟨h0, h⟩⟩
    · intro T' hT'
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hT'
      have := h2 T hT
      simpa [and_assoc] using this
  unfold Irr at hS
  push Not at hS
  obtain ⟨P, Q, h, hP, hQ⟩ := hS hne
  obtain ⟨A, a1, a2⟩ := key P hP
  obtain ⟨B, b1, b2⟩ := key Q hQ
  refine ⟨A ∪ B, fun s hs => ?_, fun T hT => ?_⟩
  · rcases mul_eq_zero.1 (h s hs) with h | h
    · obtain ⟨T, hT, h⟩ := a1 s hs h
      exact ⟨T, by simp [hT], h⟩
    · obtain ⟨T, hT, h⟩ := b1 s hs h
      exact ⟨T, by simp [hT], h⟩
  · rcases Finset.mem_union.1 hT with h | h
    exacts [a2 T h, b2 T h]

theorem comp [Fintype σ] (S : Set (σ → K)) : ∃ (n : ℕ) (T : Fin n → Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ i, ∀ P ∈ T i, eval s P = 0) ∧ ∀ i, Irr {s ∈ S | ∀ P ∈ T i, eval s P = 0} := by
  obtain ⟨𝒯, h1, h2⟩ := comp' S
  refine ⟨𝒯.card, fun i => (𝒯.equivFin.symm i).1, fun s hs => ?_, fun i => h2 _ (Subtype.prop _)⟩
  obtain ⟨T, hT, h⟩ := h1 s hs
  exact ⟨𝒯.equivFin ⟨T, hT⟩, by simpa using h⟩

theorem dim_of_irr [Fintype σ] {S : Set (σ → K)} {d : ℕ}
    (h : ∀ T ⊆ S, Irr T → DimLt T d) : DimLt S d := fun f => by
  obtain ⟨n, T, h1, h2⟩ := comp S
  choose Q hQ H using fun i => h _ (Set.sep_subset _ _) (h2 i) f
  refine ⟨∏ i, Q i, Finset.prod_ne_zero_iff.2 fun i _ => hQ i, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := h1 s hs
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (H i s ⟨hs, hi⟩)

theorem cut {S : Set (σ → K)} {d : ℕ} (P : MvPolynomial σ K) (hS : Irr S)
    (hd : DimLt S (d + 1)) (hP : ∃ s ∈ S, eval s P ≠ 0) :
    DimLt {y | (∀ R : MvPolynomial σ K, (∀ s ∈ S, eval s R = 0) → eval y R = 0) ∧ eval y P = 0}
      d := fun f => by
  obtain ⟨Q, hQ, h⟩ := hd (Fin.cons P f)
  have e : ∀ s : σ → K, (fun i => eval s ((Fin.cons P f : Fin (d + 1) → _) i)) =
      Fin.cons (eval s P) fun i => eval s (f i) := fun s => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hq : finSuccEquiv K d Q ≠ 0 := by simpa using hQ
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hq 0
  generalize Polynomial.rootMultiplicity 0 (finSuccEquiv K d Q) = k at hq
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq hnd
  refine ⟨q.coeff 0, hnd, fun y hy => ?_⟩
  set R := aeval (Fin.cons P f : Fin (d + 1) → _) ((finSuccEquiv K d).symm q) with hR
  have eR : ∀ s, eval s R = Polynomial.eval (eval s P)
      (q.map (eval fun i => eval s (f i))) := fun s => by
    rw [hR, ev_aeval, e, eval_eq_eval_mv_eval']; simp
  have h2 : ∀ s ∈ S, eval s R = 0 := by
    rcases hS.2 (P ^ k) R (fun s hs => by
      have := h s hs
      rw [e, eval_eq_eval_mv_eval', hq] at this
      rw [eR]; simpa using this) with h | h
    · obtain ⟨s, hs, h0⟩ := hP
      exact absurd (h s hs) (by simp [h0])
    · exact h
  have := hy.1 R h2
  rw [eR, hy.2, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at this
  exact this

theorem abs_dep {A ι : Type} [CommRing A] [IsDomain A] [Algebra K A] (g : ι → A)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range g)) A) {d : ℕ} (f : Fin d → A)
    (hf : AlgebraicIndependent K f) :
    ∃ e : Fin d → ι, Function.Injective e ∧ AlgebraicIndependent K (g ∘ e) := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range g)
  have h := hf.cardinalMk_le_trdeg
  rw [← hb.cardinalMk_eq_trdeg] at h
  obtain ⟨u⟩ := (Cardinal.le_def _ _).1 h
  choose e he using fun i => ht (u i).2
  have e1 : g ∘ e = ((↑) : t → A) ∘ u := funext he
  have hi : AlgebraicIndependent K (g ∘ e) := e1 ▸ hb.1.comp u u.injective
  exact ⟨e, hi.injective.of_comp, hi⟩

theorem isPrime_VI_of_irr {S : Set (σ → K)} (hS : Irr S) : (VanishingIdealOfSet S).IsPrime := by
  refine ⟨fun h => ?_, fun {P Q} h => hS.2 P Q fun s hs => by simpa using h s hs⟩
  obtain ⟨s, hs⟩ := hS.1
  have : (1 : MvPolynomial σ K) ∈ VanishingIdealOfSet S := by simp [h]
  simpa using this s hs

theorem indep_iff {ι : Type} (S : Set (σ → K)) (f : ι → MvPolynomial σ K) :
    (∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0) ↔
      ¬ AlgebraicIndependent K (fun i => Ideal.Quotient.mkₐ K (VanishingIdealOfSet S) (f i)) := by
  rw [algebraicIndependent_iff]
  push Not
  refine exists_congr fun Q => ?_
  rw [and_comm, ← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdealOfSet]
  simp only [ev_aeval]

theorem coord' [Fintype σ] {ι : Type} (J : ι → σ) {S : Set (σ → K)} {d : ℕ}
    (hJ : ∀ i, i ∈ Set.range J ∨ ∃ h : MvPolynomial ι K, ∀ s ∈ S, eval (s ∘ J) h * s i = 1)
    (h : ∀ e : Fin d → ι, Function.Injective e → ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
      ∀ s ∈ S, eval (fun i => s (J (e i))) Q = 0) : DimLt S d := by
  refine dim_of_irr fun T hT hI f => ?_
  rw [indep_iff]
  intro hf
  have := isPrime_VI_of_irr hI
  set π := Ideal.Quotient.mkₐ K (VanishingIdealOfSet T)
  set g : ι → _ := fun i => π (X (J i))
  set B := Algebra.adjoin K (Set.range g)
  have hB : ∀ x ∈ B, IsAlgebraic B x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : B)
  have halg : Algebra.IsAlgebraic B (MvPolynomial σ K ⧸ VanishingIdealOfSet T) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (VanishingIdealOfSet T) a
    induction p using MvPolynomial.induction_on with
    | C a => exact hB _ (by rw [← algebraMap_eq, AlgHom.commutes]; exact B.algebraMap_mem a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases hJ i with ⟨j, rfl⟩ | ⟨h, hh⟩
      · exact hB _ (Algebra.subset_adjoin ⟨j, rfl⟩)
      · have e : π (rename J h) * π (X i) = 1 := by
          rw [← map_mul, ← map_one π, ← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          intro s hs
          simp [eval_rename, hh s (hT hs)]
        refine IsAlgebraic.of_mul (y := π (rename J h))
          (mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul_eq_one e)) (hB _ ?_) ?_
        · have : π (rename J h) = aeval g h := by
            rw [rename_eq_aeval, comp_aeval_apply]; rfl
          rw [this]
          exact (Algebra.adjoin_range_eq_range_aeval K g).ge ⟨h, rfl⟩
        · rw [e]; exact isAlgebraic_one⟩
  obtain ⟨e, he, hi⟩ := abs_dep g halg _ hf
  refine (indep_iff T fun i => X (J (e i))).1 ?_ hi
  obtain ⟨Q, hQ, H⟩ := h e he
  exact ⟨Q, hQ, fun s hs => by simpa using H s (hT hs)⟩

theorem coord [Fintype σ] {S : Set (σ → K)} {d : ℕ}
    (h : ∀ e : Fin d → σ, Function.Injective e → ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
      ∀ s ∈ S, eval (fun i => s (e i)) Q = 0) : DimLt S d :=
  coord' id (fun i => Or.inl ⟨i, rfl⟩) h

end LarsenPinkRootElements.Geo'
end
section

open MvPolynomial

namespace LarsenPinkRootElements.Geo'
variable {σ τ K : Type} [Field K]

theorem prod_dim [Fintype σ] [Fintype τ] {X' : Set (σ → K)} {Y : Set (τ → K)} (a b : ℕ)
    (hX : DimLt X' (a + 1)) (hY : DimLt Y (b + 1)) : DimLt (productSet X' Y) (a + b + 1) := by
  classical
  refine coord fun e _ => ?_
  have hc := Fintype.card_subtype_compl (fun i => (e i).isLeft = true)
  have hc' := Fintype.card_subtype_le (fun i => (e i).isLeft = true)
  simp only [Fintype.card_fin] at hc hc'
  by_cases h : a + 1 ≤ Fintype.card {i // (e i).isLeft = true}
  · obtain ⟨Q, hQ, H⟩ := DimLt_card hX h fun i => X ((e i.1).getLeft i.2)
    have := rel_sub (productSet X' Y) (fun i => X (e i)) (Subtype.val : {i // (e i).isLeft = true} → _)
      Subtype.val_injective ⟨Q, hQ, fun s hs => by simpa using H _ hs.1⟩
    simpa using this
  · have hr : ∀ i : {i // ¬ (e i).isLeft = true}, (e i).isRight = true := fun i => by
      simpa using i.2
    obtain ⟨Q, hQ, H⟩ := DimLt_card (ι := {i // ¬ (e i).isLeft = true}) hY (by omega)
      fun i => X ((e i.1).getRight (hr i))
    have := rel_sub (productSet X' Y) (fun i => X (e i)) (Subtype.val : {i // ¬ (e i).isLeft = true} → _)
      Subtype.val_injective ⟨Q, hQ, fun s hs => by simpa using H _ hs.2⟩
    simpa using this

theorem ev_left (P : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    eval x (aeval (Sum.elim X fun j => C (y j)) P) = eval (Sum.elim x y) P := by
  rw [ev_aeval]; congr 2; ext (i | i) <;> simp

theorem ev_right (P : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    eval y (aeval (Sum.elim (fun j => C (x j)) X) P) = eval (Sum.elim x y) P := by
  rw [ev_aeval]; congr 2; ext (i | i) <;> simp

theorem prod_irr {X' : Set (σ → K)} {Y : Set (τ → K)} (hX : Irr X') (hY : Irr Y) :
    Irr (productSet X' Y) := by
  obtain ⟨x, hx⟩ := hX.1
  obtain ⟨y, hy⟩ := hY.1
  refine irr_of ⟨Sum.elim x y, by simpa [productSet] using ⟨hx, hy⟩⟩ ?_
  rintro P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩
  obtain ⟨x, hx, h1, h2⟩ := irr_ex hX
    (P := aeval (Sum.elim X fun j => C ((p ∘ Sum.inr) j)) P)
    (Q := aeval (Sum.elim X fun j => C ((q ∘ Sum.inr) j)) Q)
    ⟨_, hp.1, by rwa [ev_left, Sum.elim_comp_inl_inr]⟩
    ⟨_, hq.1, by rwa [ev_left, Sum.elim_comp_inl_inr]⟩
  rw [ev_left, ← ev_right] at h1 h2
  obtain ⟨y, hy, h1, h2⟩ := irr_ex hY ⟨_, hp.2, h1⟩ ⟨_, hq.2, h2⟩
  rw [ev_right] at h1 h2
  exact ⟨_, by simpa [productSet] using ⟨hx, hy⟩, h1, h2⟩

theorem inv_dim [Fintype σ] {S : Set (σ → K)} (h : MvPolynomial σ K) {d : ℕ} (hS : DimLt S d) :
    DimLt (inverseGraph S h) d := by
  refine coord' some ?_ fun e _ => ?_
  · rintro (_ | i)
    · exact Or.inr ⟨h, fun s hs => by rw [mul_comm]; exact hs.2⟩
    · exact Or.inl ⟨i, rfl⟩
  · obtain ⟨Q, hQ, H⟩ := hS fun i => X (e i)
    exact ⟨Q, hQ, fun s hs => by simpa using H _ hs.1⟩

theorem clear_den (h : MvPolynomial σ K) (P : MvPolynomial (Option σ) K) :
    ∃ (N : ℕ) (P' : MvPolynomial σ K), ∀ w : Option σ → K, w none * eval (w ∘ some) h = 1 →
      eval w P * eval (w ∘ some) h ^ N = eval (w ∘ some) P' := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N, p', hp⟩ := hp
    obtain ⟨M, q', hq⟩ := hq
    refine ⟨N + M, p' * h ^ M + q' * h ^ N, fun w hw => ?_⟩
    simp only [map_add, map_mul, map_pow, ← hp w hw, ← hq w hw]
    ring
  | mul_X p i hp =>
    obtain ⟨N, p', hp⟩ := hp
    rcases i with _ | i
    · refine ⟨N + 1, p', fun w hw => ?_⟩
      simp only [map_mul, eval_X, ← hp w hw]
      linear_combination (eval w p * eval (w ∘ some) h ^ N) * hw
    · refine ⟨N, p' * X i, fun w hw => ?_⟩
      simp only [map_mul, eval_X, ← hp w hw, Function.comp]
      ring

theorem inv_irr {S : Set (σ → K)} (h : MvPolynomial σ K) (hS : Irr S)
    (h0 : ∀ s ∈ S, eval s h ≠ 0) : Irr (inverseGraph S h) := by
  have lift : ∀ s ∈ S, ∃ w ∈ inverseGraph S h, w ∘ some = s := fun s hs =>
    ⟨fun o => o.elim (eval s h)⁻¹ s, ⟨hs, inv_mul_cancel₀ (h0 s hs)⟩, rfl⟩
  obtain ⟨s, hs⟩ := hS.1
  obtain ⟨w, hw, -⟩ := lift s hs
  refine irr_of ⟨w, hw⟩ ?_
  rintro P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩
  obtain ⟨N, P', eP⟩ := clear_den h P
  obtain ⟨M, Q', eQ⟩ := clear_den h Q
  obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (P := P') (Q := Q')
    ⟨_, hp.1, by rw [← eP p hp.2]; exact mul_ne_zero hP (pow_ne_zero _ (h0 _ hp.1))⟩
    ⟨_, hq.1, by rw [← eQ q hq.2]; exact mul_ne_zero hQ (pow_ne_zero _ (h0 _ hq.1))⟩
  obtain ⟨w, hw, rfl⟩ := lift s hs
  rw [← eP w hw.2] at h1
  rw [← eQ w hw.2] at h2
  exact ⟨w, hw, left_ne_zero_of_mul h1, left_ne_zero_of_mul h2⟩

theorem fib [Infinite K] [Fintype σ] {W : Set (σ → K)} (φ : τ → MvPolynomial σ K)
    {e b : ℕ} (hW : Irr W) (hd : DimLt W (e + b + 1)) (hb : ¬ DimLt (pmap φ '' W) b) :
    ∃ c : MvPolynomial τ K, (∃ w ∈ W, eval (pmap φ w) c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → DimLt {w ∈ W | pmap φ w = y} (e + 1) := by
  classical
  unfold DimLt at hb
  push Not at hb
  obtain ⟨β, hβ⟩ := hb
  have key : ∀ I : Fin (e + 1) → σ, ∃ c : MvPolynomial τ K, (∃ y ∈ pmap φ '' W, eval y c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → ∃ Q : MvPolynomial (Fin (e + 1)) K, Q ≠ 0 ∧
        ∀ s ∈ {w ∈ W | pmap φ w = y}, eval (fun i => s (I i)) Q = 0 := fun I => by
    obtain ⟨Q, hQ, H⟩ := DimLt_card (ι := Fin (e + 1) ⊕ Fin b) hd (by simp)
      (Sum.elim (fun i => X (I i)) fun j => aeval φ (β j))
    obtain ⟨x, hx⟩ := ex_ne hQ
    rw [← Sum.elim_comp_inl_inr x, ← ev_right] at hx
    refine ⟨aeval β (aeval (Sum.elim (fun j => C ((x ∘ Sum.inl) j)) X) Q), ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := hβ _ (ne_of_ev hx)
      exact ⟨y, hy, by rwa [ev_aeval]⟩
    · rw [ev_aeval, ev_right, ← ev_left] at hy
      refine ⟨_, ne_of_ev hy, ?_⟩
      rintro s ⟨hs, rfl⟩
      rw [ev_left, ← H s hs]
      congr 2
      ext (i | i) <;> simp [ev_pmap]
  choose c h1 h2 using key
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := irr_prod_list Finset.univ (image_irr φ hW) c fun I _ => h1 I
  refine ⟨_, ⟨w, hw, h⟩, fun y hy => coord fun I _ => h2 I y ?_⟩
  rw [map_prod] at hy
  exact Finset.prod_ne_zero_iff.1 hy I (Finset.mem_univ _)

end LarsenPinkRootElements.Geo'

namespace LarsenPinkRootElements
open Geo'

theorem geoT : GeometryOverInfiniteFields := fun _ _ _ =>
  { mono := mono
    union := union
    zero := zero
    one := one
    univ := fun _ _ => ⟨dim_univ, irr_univ⟩
    opn := opn
    irrOpen := irrOpen
    image := fun φ => ⟨fun _ => image_dim φ, image_irr φ⟩
    comp := comp
    cut := fun P => cut P
    fib := fun φ => fib φ
    prod := ⟨prod_dim, prod_irr⟩
    inv := fun h => ⟨fun _ => inv_dim h, inv_irr h⟩ }

end LarsenPinkRootElements
end
section

open MvPolynomial Module

namespace LarsenPinkRootElements.Geo'
variable {σ τ K : Type} [Field K] {m : ℕ}

theorem lin_pmap [Fintype σ] (L : (σ → K) →ₗ[K] (τ → K)) :
    ∃ φ : τ → MvPolynomial σ K, pmap φ = L := by
  classical
  refine ⟨fun j => ∑ i, X i * C (L (fun k => if i = k then 1 else 0) j), ?_⟩
  ext s j
  rw [L.pi_apply_eq_sum_univ s]
  simp [pmap]

theorem ev_eq (y : Mat m K) (P : MvPolynomial (Fin m × Fin m) K) : LarsenPink.ev y P = eval (co y) P := rfl

theorem hom_smul {R : MvPolynomial σ K} {n : ℕ} (h : R.IsHomogeneous n) (c : K) (x : σ → K) :
    eval (c • x) R = c ^ n * eval x R := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [h.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def coL : Mat m K →ₗ[K] (Fin m × Fin m → K) where
  toFun := co
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] in
theorem co_inj : Function.Injective (co : Mat m K → _) := fun a b h => by
  ext i j; exact congrFun h (i, j)

noncomputable def gm (e : Fin m × Fin m → σ) : Matrix (Fin m) (Fin m) (MvPolynomial σ K) :=
  Matrix.of fun i j => X (e (i, j))

theorem map_gm {e : Fin m × Fin m → σ} {w : σ → K} {y : Mat m K} (h : w ∘ e = co y) :
    (eval w).mapMatrix (gm e) = y := by
  ext i j; simpa [gm, co] using congrFun h (i, j)

noncomputable def genericDetPoly : MvPolynomial (Fin m × Fin m) K := (gm id).det

theorem eval_genericDetPoly (y : Mat m K) : eval (co y) genericDetPoly = y.det := by
  rw [genericDetPoly, RingHom.map_det, map_gm (y := y) rfl]

theorem sub_param (C : Submodule K (Mat m K)) :
    ∃ L : (Fin (finrank K C) → K) →ₗ[K] (Fin m × Fin m → K), Function.Injective L ∧
      L '' Set.univ = co '' (C : Set (Mat m K)) := by
  refine ⟨coL ∘ₗ C.subtype ∘ₗ (finBasis K C).equivFun.symm.toLinearMap,
    co_inj.comp (Subtype.val_injective.comp (finBasis K C).equivFun.symm.injective), ?_⟩
  ext z
  constructor
  · rintro ⟨a, -, rfl⟩
    exact ⟨_, ((finBasis K C).equivFun.symm a).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(finBasis K C).equivFun ⟨y, hy⟩, trivial, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl

theorem sub_irr [Infinite K] (C : Submodule K (Mat m K)) : Irr (co '' (C : Set (Mat m K))) := by
  obtain ⟨L, -, h⟩ := sub_param C
  obtain ⟨φ, hφ⟩ := lin_pmap L
  rw [← h, ← hφ]
  exact image_irr φ irr_univ

theorem sub_dim (C : Submodule K (Mat m K)) :
    DimLt (co '' (C : Set (Mat m K))) (finrank K C + 1) := by
  obtain ⟨L, -, h⟩ := sub_param C
  obtain ⟨φ, hφ⟩ := lin_pmap L
  rw [← h, ← hφ]
  exact image_dim φ (by simpa using dim_univ (σ := Fin (finrank K C)) (K := K))

theorem sub_open [Infinite K] (C : Submodule K (Mat m K)) (h1 : 1 ∈ C) :
    ¬ DimLt (co '' {y ∈ C | y.det ≠ 0}) (finrank K C) := fun H => by
  obtain ⟨L, hL, h⟩ := sub_param C
  obtain ⟨φ, hφ⟩ := lin_pmap L
  obtain ⟨r, hr⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  obtain ⟨ψ, hψ⟩ := lin_pmap r
  refine opn (σ := Fin (finrank K C)) (aeval φ (genericDetPoly (K := K))) ?_ 
    (mono ?_ (Fintype.card_fin _).ge (image_dim ψ H))
  · obtain ⟨a, -, ha⟩ : co (1 : Mat m K) ∈ L '' Set.univ := h ▸ ⟨1, h1, rfl⟩
    refine ne_of_ev (x := a) ?_
    rw [← ev_pmap, hφ, ha, eval_genericDetPoly]; simp
  · intro a ha
    obtain ⟨y, hy, e⟩ : L a ∈ co '' (C : Set (Mat m K)) := h ▸ ⟨a, trivial, rfl⟩
    refine ⟨L a, ⟨y, ⟨hy, ?_⟩, e⟩, ?_⟩
    · rwa [Set.mem_ofPred_eq, ← ev_pmap, hφ, ← e, eval_genericDetPoly] at ha
    · rw [hψ]; exact LinearMap.congr_fun hr a

theorem cut' {S : Set (σ → K)} {d : ℕ} (P : MvPolynomial σ K) (hS : Irr S)
    (hd : DimLt S (d + 1)) (hP : ∃ s ∈ S, eval s P ≠ 0) : DimLt {s ∈ S | eval s P = 0} d :=
  mono (fun s hs => And.intro (fun _ h => h s hs.1) hs.2) le_rfl (cut P hS hd hP)

theorem cone [IsAlgClosed K] (hm : 0 < m) {T : Set (Mat m K)} {d : ℕ}
    (hT : ∀ y ∈ T, ∀ c : K, c • y ∈ T) (h : DimLt (co '' T) (d + 1)) :
    DimLt (co '' {y ∈ T | y.det = 1}) d := by
  refine coord fun e _ => ?_
  obtain ⟨Q, hQ, H⟩ := DimLt_card (ι := Option (Fin d)) h (by simp)
    fun o => o.elim genericDetPoly fun i => X (e i)
  obtain ⟨x, hx⟩ := ex_ne (mul_ne_zero hQ (X_ne_zero none))
  rw [map_mul, eval_X] at hx
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (x none) hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact right_ne_zero_of_mul hx (by rw [← hc, zero_pow hm.ne'])
  refine ⟨aeval (fun o : Option (Fin d) => o.elim (C (x none)) fun i => C c * X i) Q,
    ne_of_ev (x := fun i => c⁻¹ * x (some i)) ?_, ?_⟩
  · rw [ev_aeval]
    convert left_ne_zero_of_mul hx using 3
    ext (_ | i) <;> simp [hc0]
  · rintro _ ⟨y, ⟨hy, h1⟩, rfl⟩
    rw [ev_aeval, ← H _ ⟨c • y, hT y hy c, rfl⟩]
    congr 2
    ext (_ | i)
    · simp [eval_genericDetPoly, h1, hc]
    · simp [co]

theorem dimLt_det_one [Infinite K] (hm : 0 < m) (C : Submodule K (Mat m K)) :
    DimLt (co '' {y ∈ C | y.det = 1}) (finrank K C) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine mono ?_ le_rfl (cut' (genericDetPoly - 1) (sub_irr C) (sub_dim C)
    ⟨_, ⟨0, C.zero_mem, rfl⟩, by simp [eval_genericDetPoly]⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨y, hy.1, rfl⟩, by simp [eval_genericDetPoly, hy.2]⟩

theorem dimLt_det_one_hypersurface [IsAlgClosed K] (hm : 0 < m) (C : Submodule K (Mat m K))
    (R : MvPolynomial (Fin m × Fin m) K) (n : ℕ) (hR : R.IsHomogeneous n)
    (h : ∃ c ∈ C, LarsenPink.ev c R ≠ 0) :
    DimLt (co '' {y ∈ C | y.det = 1 ∧ LarsenPink.ev y R = 0}) (finrank K C - 1) := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := cut' R (sub_irr C) (sub_dim C) ⟨_, ⟨c, hc, rfl⟩, h⟩
  have h2 := cone (T := {y ∈ C | LarsenPink.ev y R = 0}) (d := finrank K C - 1) hm
    (fun y hy a => ⟨C.smul_mem a hy.1, by
      have := hom_smul hR a (co y)
      rw [← ev_eq y, hy.2, mul_zero] at this
      exact this⟩)
    (mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩) (by omega) h1)
  refine mono (Set.image_mono ?_) le_rfl h2
  exact fun y hy => ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩

end LarsenPinkRootElements.Geo'
end
section

open MvPolynomial Module

namespace LarsenPinkRootElements.Geo'
variable {K : Type} [Field K] {m : ℕ}

theorem inv_mem (B : Subalgebra K (Mat m K)) {β : Mat m K} (hβ : β ∈ B) (hd : β.det ≠ 0) :
    β⁻¹ ∈ B := by
  have hu : IsUnit β.det := hd.isUnit
  have hi : Function.Injective (LinearMap.mulLeft K (⟨β, hβ⟩ : B)) := fun x y h => by
    have h' : β * x.1 = β * y.1 := congrArg Subtype.val h
    apply Subtype.ext
    have := congrArg (β⁻¹ * ·) h'
    simpa [← mul_assoc, Matrix.nonsing_inv_mul _ hu] using this
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hi 1
  have h' : β * x.1 = 1 := congrArg Subtype.val hx
  rw [Matrix.inv_eq_right_inv h']
  exact x.2

abbrev UnitMatrixPairIndex (m : ℕ) := Option (Fin m × Fin m) ⊕ (Fin m × Fin m)

def WW (C W : Submodule K (Mat m K)) : Set (UnitMatrixPairIndex m → K) :=
  productSet (inverseGraph (co '' {y ∈ C | y.det ≠ 0}) genericDetPoly) (co '' (W : Set (Mat m K)))

noncomputable def pt (l w : Mat m K) : UnitMatrixPairIndex m → K :=
  Sum.elim (fun o => o.elim l.det⁻¹ (co l)) (co w)

theorem mem_unitSubspaceProduct {C W : Submodule K (Mat m K)} {v : UnitMatrixPairIndex m → K} :
    v ∈ WW C W ↔ ∃ l ∈ C, l.det ≠ 0 ∧ ∃ w ∈ W, v = pt l w := by
  constructor
  · rintro ⟨⟨⟨l, hl, e1⟩, h⟩, w, hw, e2⟩
    refine ⟨l, hl.1, hl.2, w, hw, ?_⟩
    rw [← e1, eval_genericDetPoly] at h
    ext ((_ | i) | i)
    · exact eq_inv_of_mul_eq_one_left h
    · exact (congrFun e1 i).symm
    · exact (congrFun e2 i).symm
  · rintro ⟨l, hl, hd, w, hw, rfl⟩
    refine ⟨⟨⟨l, ⟨hl, hd⟩, rfl⟩, ?_⟩, w, hw, rfl⟩
    show l.det⁻¹ * eval (co l) genericDetPoly = 1
    rw [eval_genericDetPoly, inv_mul_cancel₀ hd]

theorem open_eq (C : Submodule K (Mat m K)) : co '' {y ∈ C | y.det ≠ 0} =
    {s ∈ co '' (C : Set (Mat m K)) | eval s genericDetPoly ≠ 0} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, by rw [eval_genericDetPoly]; exact hy.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, by rwa [eval_genericDetPoly] at h⟩, rfl⟩

theorem irreducible_unitSubspaceProduct [Infinite K] (C W : Submodule K (Mat m K)) (h1 : 1 ∈ C) : Irr (WW C W) := by
  refine prod_irr (inv_irr _ ?_ ?_) (sub_irr W)
  · rw [open_eq]
    exact irrOpen _ (sub_irr C) ⟨_, ⟨1, h1, rfl⟩, by simp [eval_genericDetPoly]⟩
  · rw [open_eq]; exact fun s hs => hs.2

theorem dimLt_WW_finrank_add_finrank_add_one (C W : Submodule K (Mat m K)) : DimLt (WW C W) (finrank K C + finrank K W + 1) :=
  prod_dim _ _ (inv_dim _ (mono (Set.image_mono fun _ h => h.1) le_rfl (sub_dim C))) (sub_dim W)

theorem map_C (v : UnitMatrixPairIndex m → K) (s : Mat m K) :
    (eval v).mapMatrix (s.map (C : K → MvPolynomial (UnitMatrixPairIndex m) K)) = s := by
  ext i j; simp

theorem ex_phi (s : Mat m K) : ∃ φ : Fin m × Fin m → MvPolynomial (UnitMatrixPairIndex m) K,
    ∀ l w : Mat m K, pmap φ (pt l w) = co (l * (s + w) * l⁻¹) := by
  refine ⟨fun ij => X (Sum.inl none) * (gm (Sum.inl ∘ some) * (s.map C + gm Sum.inr) *
    (gm (Sum.inl ∘ some)).adjugate : Mat m (MvPolynomial (UnitMatrixPairIndex m) K)) ij.1 ij.2, fun l w => ?_⟩
  ext ⟨i, j⟩
  have : (eval (pt l w)).mapMatrix (gm (Sum.inl ∘ some) * (s.map C + gm Sum.inr) *
      (gm (Sum.inl ∘ some)).adjugate) = l * (s + w) * l.adjugate := by
    rw [map_mul, map_mul, map_add, RingHom.map_adjugate, map_C, map_gm (y := l) rfl,
      map_gm (y := w) rfl]
  have := congrFun (congrFun this i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  simp only [pmap, map_mul, this, eval_X, co, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv']
  rfl

theorem ex_psi (a : Mat m K) : ∃ φ : Fin m × Fin m → MvPolynomial (UnitMatrixPairIndex m) K,
    ∀ l w : Mat m K, pmap φ (pt l w) = co (a * l) := by
  refine ⟨fun ij => (a.map C * gm (Sum.inl ∘ some) : Mat m (MvPolynomial (UnitMatrixPairIndex m) K)) ij.1 ij.2,
    fun l w => ?_⟩
  ext ⟨i, j⟩
  have : (eval (pt l w)).mapMatrix (a.map C * gm (Sum.inl ∘ some)) = a * l := by
    rw [map_mul, map_C, map_gm (y := l) rfl]
  exact congrFun (congrFun this i) j

theorem dimLt_sweep [Infinite K] (hm : 0 < m) (B C : Subalgebra K (Mat m K)) (s : Mat m K)
    (W : Submodule K (Mat m K)) (hBC : B ≤ C) (hN : Nrm B s W) :
    DimLt (co '' sweep C s W) (finrank K C + finrank K W - finrank K B + 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨φ, hφ⟩ := ex_phi s
  have hb : 0 < finrank K B := Module.finrank_pos
  have hbc : finrank K B ≤ finrank K C :=
    Submodule.finrank_mono (show B.toSubmodule ≤ C.toSubmodule from hBC)
  have hsub : co '' sweep C s W ⊆ pmap φ '' WW C.toSubmodule W := by
    rintro _ ⟨_, ⟨l, hl, w, hw, rfl⟩, rfl⟩
    refine ⟨pt l.val w, mem_unitSubspaceProduct.2 ⟨_, hl, l.det_ne_zero, w, hw, rfl⟩, ?_⟩
    rw [hφ, Matrix.coe_units_inv]
  refine mono hsub le_rfl ?_
  by_contra hc
  obtain ⟨c, ⟨v, hv, h0⟩, H⟩ := fib φ (e := finrank K B - 1) (irreducible_unitSubspaceProduct C.toSubmodule W C.one_mem)
    (mono le_rfl (by
      show finrank K C + finrank K W + 1 ≤ _
      omega) (dimLt_WW_finrank_add_finrank_add_one C.toSubmodule W)) hc
  obtain ⟨l, hl, hd, w, hw, rfl⟩ := mem_unitSubspaceProduct.1 hv
  obtain ⟨ψ, hψ⟩ := ex_psi l⁻¹
  refine sub_open B.toSubmodule B.one_mem (mono ?_ (by
    show _ ≤ finrank K B
    omega) (image_dim ψ (H _ h0)))
  rintro _ ⟨β, ⟨hβ, hβd⟩, rfl⟩
  have hu : IsUnit β.det := hβd.isUnit
  have h1 := hN (β.nonsingInvUnit hu)⁻¹ (inv_mem B hβ hβd) w hw
  rw [inv_inv] at h1
  change β⁻¹ * (s + w) * β - s ∈ W at h1
  refine ⟨pt (l * β) (β⁻¹ * (s + w) * β - s), ⟨mem_unitSubspaceProduct.2 ⟨_, C.mul_mem hl (hBC hβ),
    by rw [Matrix.det_mul]; exact mul_ne_zero hd hβd, _, h1, rfl⟩, ?_⟩, ?_⟩
  · rw [hφ, hφ, add_sub_cancel, Matrix.mul_inv_rev]
    simp only [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  · rw [hψ, Matrix.nonsing_inv_mul_cancel_left _ _ hd.isUnit]

end LarsenPinkRootElements.Geo'

namespace LarsenPinkRootElements
open Geo'

theorem dims : Dims := fun _ _ _ _ hm => ⟨dimLt_det_one hm, dimLt_det_one_hypersurface hm, dimLt_sweep hm⟩

end LarsenPinkRootElements
end
section

open MvPolynomial Filter

namespace LarsenPinkRootElements.LarsenPinkInequality₂
section
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type}

def lv (π : (∀ n, k n) →+* K) (a : ∀ n, σ → k n) : σ → K := fun i => π fun n => a n i

def st (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (S : ∀ n, Set (σ → k n)) : Set (σ → K) :=
  {y | ∃ a, (∀ᶠ n in (U : Filter ℕ), a n ∈ S n) ∧ y = lv π a}

variable {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem pi_eq (h : IsUltraproduct U π) (a b : ∀ n, k n) :
    π a = π b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp [sub_eq_zero]

theorem ultralimitVec_surjective (h : IsUltraproduct U π) (y : σ → K) : ∃ a : ∀ n, σ → k n, y = lv π a := by
  choose c hc using h.1
  exact ⟨fun n i => c (y i) n, funext fun i => (hc (y i)).symm⟩

theorem ultralimitVec_eq_iff [Finite σ] (h : IsUltraproduct U π) (a b : ∀ n, σ → k n) :
    lv π a = lv π b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n := by
  simp only [funext_iff, lv, pi_eq h, eventually_all]

theorem mem_st [Finite σ] (h : IsUltraproduct U π) (S : ∀ n, Set (σ → k n)) (a : ∀ n, σ → k n) :
    lv π a ∈ st U π S ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ S n := by
  refine ⟨fun ⟨b, hb, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
  filter_upwards [hb, (ultralimitVec_eq_iff h a b).1 e] with n h1 h2
  rwa [h2]

theorem st_mono {S T : ∀ n, Set (σ → k n)} (hs : ∀ n, S n ⊆ T n) : st U π S ⊆ st U π T :=
  fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono fun n x => hs n x, e⟩

theorem ev_subset [Finite σ] (h : IsUltraproduct U π) {S T : ∀ n, Set (σ → k n)}
    (hs : st U π S ⊆ st U π T) : ∀ᶠ n in (U : Filter ℕ), S n ⊆ T n := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have : ∀ n, ∃ a : σ → k n, ¬ S n ⊆ T n → a ∈ S n ∧ a ∉ T n := by
    intro n
    by_cases h1 : S n ⊆ T n
    · exact ⟨0, fun x => (x h1).elim⟩
    · obtain ⟨a, ha⟩ := Set.not_subset.1 h1
      exact ⟨a, fun _ => ha⟩
  choose a ha using this
  have h1 := (mem_st h T a).1 (hs ((mem_st h S a).2 (hc.mono fun n x => (ha n x).1)))
  obtain ⟨n, h2, h3⟩ := (hc.and h1).exists
  exact (ha n h2).2 h3

theorem lift (h : IsUltraproduct U π) (P : MvPolynomial σ K) :
    ∃ p : ∀ n, (σ → k n) → k n, ∀ a, eval (lv π a) P = π fun n => p n (a n) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨b, rfl⟩ := h.1 c
    exact ⟨fun n _ => b n, fun a => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    refine ⟨fun n x => p n x + q n x, fun a => ?_⟩
    rw [map_add, hp, hq, ← map_add]; rfl
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    refine ⟨fun n x => p n x * x i, fun a => ?_⟩
    rw [map_mul, hp, eval_X, lv, ← map_mul]; rfl

theorem zero_int (h : IsUltraproduct U π) (P : MvPolynomial σ K) :
    ∃ z : ∀ n, Set (σ → k n), ∀ a, eval (lv π a) P = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ z n := by
  obtain ⟨p, hp⟩ := lift h P
  exact ⟨fun n => {x | p n x = 0}, fun a => by rw [hp, h.2]; rfl⟩

theorem zeros_int (h : IsUltraproduct U π) (T : Finset (MvPolynomial σ K)) :
    ∃ z : ∀ n, Set (σ → k n), ∀ a, (∀ P ∈ T, eval (lv π a) P = 0) ↔
      ∀ᶠ n in (U : Filter ℕ), a n ∈ z n := by
  choose z hz using fun P : MvPolynomial σ K => zero_int h P
  refine ⟨fun n => {x | ∀ P ∈ T, x ∈ z P n}, fun a => ?_⟩
  simp only [hz, Set.mem_setOf_eq, eventually_all_finset]
end

def UltrafilterExponentLe (U : Ultrafilter ℕ) (N : ℕ → ℝ) (a : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), (a n : ℝ) ≤ N n ^ (α + ε)

variable {U : Ultrafilter ℕ} {N : ℕ → ℝ} {a b c : ℕ → ℕ} {α β : ℝ}

theorem UltrafilterExponentLe.of_le (h : UltrafilterExponentLe U N b α) (hab : ∀ᶠ n in (U : Filter ℕ), a n ≤ b n) : UltrafilterExponentLe U N a α := by
  intro ε hε
  filter_upwards [h ε hε, hab] with n h1 h2
  exact le_trans (by exact_mod_cast h2) h1

theorem UltrafilterExponentLe.mono (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (hab : α ≤ β) : UltrafilterExponentLe U N a β := by
  intro ε hε
  filter_upwards [h ε hε, hN.eventually_ge_atTop 1] with n h1 h2
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le h2 (by linarith))

theorem UltrafilterExponentLe.closed (h : ∀ β, α < β → UltrafilterExponentLe U N a β) : UltrafilterExponentLe U N a α := by
  intro ε hε
  have := h (α + ε / 2) (by linarith) (ε / 2) (by linarith)
  rwa [show α + ε / 2 + ε / 2 = α + ε by ring] at this

theorem UltrafilterExponentLe.mul (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (h' : UltrafilterExponentLe U N b β) :
    UltrafilterExponentLe U N (fun n => a n * b n) (α + β) := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith), h' (ε / 2) (by linarith), hN.eventually_gt_atTop 0]
    with n h1 h2 h3
  rw [show α + β + ε = (α + ε / 2) + (β + ε / 2) by ring, Real.rpow_add h3]
  push_cast
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem UltrafilterExponentLe.const (hN : Tendsto N U atTop) (r : ℕ) : UltrafilterExponentLe U N (fun _ => r) 0 := by
  intro ε hε
  rw [zero_add]
  exact ((tendsto_rpow_atTop hε).comp hN).eventually_ge_atTop _

theorem UltrafilterExponentLe.zero (hN : Tendsto N U atTop) : UltrafilterExponentLe U N (fun _ => 0) α := by
  intro ε hε
  filter_upwards [hN.eventually_gt_atTop 0] with n h3
  simp only [Nat.cast_zero]
  positivity

theorem UltrafilterExponentLe.add (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (h' : UltrafilterExponentLe U N b α) :
    UltrafilterExponentLe U N (fun n => a n + b n) α := by
  have h1 : UltrafilterExponentLe U N (fun n => max (a n) (b n)) α := by
    intro ε hε
    filter_upwards [h ε hε, h' ε hε] with n h1 h2
    push_cast
    exact max_le h1 h2
  have h2 := (UltrafilterExponentLe.const hN 2).mul hN h1
  rw [zero_add] at h2
  exact h2.of_le (Eventually.of_forall fun n => by omega)

theorem UltrafilterExponentLe.sum (hN : Tendsto N U atTop) {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i ∈ s, UltrafilterExponentLe U N (f i) α) : UltrafilterExponentLe U N (fun n => ∑ i ∈ s, f i n) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UltrafilterExponentLe.zero hN
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hN (ih fun j hj => h j (by simp [hj]))

theorem UltrafilterExponentLe.sq (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N (fun n => a n * a n) (2 * α)) :
    UltrafilterExponentLe U N a α := by
  intro ε hε
  filter_upwards [h (2 * ε) (by linarith), hN.eventually_gt_atTop 0] with n h1 h3
  rw [show 2 * α + 2 * ε = (α + ε) + (α + ε) by ring, Real.rpow_add h3] at h1
  push_cast at h1
  exact (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 h1

theorem UltrafilterExponentLe.one (hN : Tendsto N U atTop) (h : ∀ n, (a n : ℝ) ≤ N n) : UltrafilterExponentLe U N a 1 := by
  intro ε hε
  filter_upwards [hN.eventually_ge_atTop 1] with n h2
  refine (h n).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le h2 (show (1 : ℝ) ≤ 1 + ε by linarith)

end LarsenPinkRootElements.LarsenPinkInequality₂
end
section

open MvPolynomial Filter

namespace LarsenPinkRootElements.LarsenPinkInequality₂
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ}

theorem le_of_irr (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) {α : ℝ}
    (S : ∀ n, Set (σ → k n)) (hf : ∀ n, (S n).Finite)
    (H : ∀ X : ∀ n, Set (σ → k n), (∀ n, X n ⊆ S n) → Irr (st U π X) →
      UltrafilterExponentLe U N (fun n => (X n).ncard) α) : UltrafilterExponentLe U N (fun n => (S n).ncard) α := by
  obtain ⟨r, T, h1, h2⟩ := hG.comp (st U π S)
  choose z hz using fun i => zeros_int h (T i)
  have e : ∀ i, st U π (fun n => S n ∩ z i n) = {s ∈ st U π S | ∀ P ∈ T i, eval s P = 0} := by
    intro i
    ext y
    obtain ⟨a, rfl⟩ := ultralimitVec_surjective h y
    simp only [mem_st h, Set.mem_inter_iff, eventually_and, Set.mem_ofPred_eq, hz]
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ ⋃ i, S n ∩ z i n := by
    apply ev_subset h
    intro y hy
    obtain ⟨i, hi⟩ := h1 y hy
    have : y ∈ st U π (fun n => S n ∩ z i n) := by rw [e]; exact ⟨hy, hi⟩
    exact st_mono (fun n => Set.subset_iUnion (fun i => S n ∩ z i n) i) this
  refine (UltrafilterExponentLe.sum hN Finset.univ (fun i n => (S n ∩ z i n).ncard) fun i _ =>
    H _ (fun n => Set.inter_subset_left) (by rw [e]; exact h2 i)).of_le ?_
  filter_upwards [hs] with n hn
  refine (Set.ncard_le_ncard hn ?_).trans (Set.ncard_iUnion_le_of_fintype _)
  exact (hf n).subset (Set.iUnion_subset fun i => Set.inter_subset_left)

theorem le_of_finite (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (S : ∀ n, Set (σ → k n))
    (hf : (st U π S).Finite) : UltrafilterExponentLe U N (fun n => (S n).ncard) 0 := by
  choose a ha using fun y : σ → K => ultralimitVec_surjective h y
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ (fun y => a y n) '' st U π S := by
    apply ev_subset h
    intro y hy
    exact ⟨a y, Eventually.of_forall fun n => ⟨y, hy, rfl⟩, ha y⟩
  refine (UltrafilterExponentLe.const hN (st U π S).ncard).of_le ?_
  filter_upwards [hs] with n hn
  exact (Set.ncard_le_ncard hn (hf.image _)).trans (Set.ncard_image_le hf)

theorem le_of_empty (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (S : ∀ n, Set (σ → k n)) {α : ℝ}
    (hf : st U π S = ∅) : UltrafilterExponentLe U N (fun n => (S n).ncard) α := by
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ ∅ := ev_subset h (by rw [hf]; exact Set.empty_subset _)
  refine (UltrafilterExponentLe.zero hN).of_le ?_
  filter_upwards [hs] with n hn
  simp [Set.subset_empty_iff.1 hn]

theorem big_fibre {A B : Type} [Nonempty B] (W : Set A) (hW : W.Finite) (f : A → B) :
    ∃ y, W.ncard ≤ (f '' W).ncard * {w ∈ W | f w = y}.ncard := by
  classical
  lift W to Finset A using hW
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary B, by simp⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image (W.image f)
    (fun y => (W.filter fun w => f w = y).card) (hne.image f)
  refine ⟨y, ?_⟩
  have := Finset.card_le_mul_card_image W _ hy
  rw [← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset, mul_comm]
  convert this using 2
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

def Bd (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (N : ℕ → ℝ) (G : ∀ n, Set (σ → k n))
    (d : ℕ) (α : ℝ) : Prop :=
  ∀ S : ∀ n, Set (σ → k n), (∀ n, S n ⊆ G n) → DimLt (st U π S) d →
    UltrafilterExponentLe U N (fun n => (S n).ncard) α

structure Adm (π : (∀ n, k n) →+* K) (G : ∀ n, Set (σ → k n))
    (φ : σ → MvPolynomial (σ ⊕ σ) K) (f : ∀ n, (σ ⊕ σ → k n) → σ → k n) : Prop where
  lim : ∀ a, pmap φ (lv π a) = lv π fun n => f n (a n)
  maps : ∀ n, ∀ w ∈ productSet (G n) (G n), f n w ∈ G n
  inj : ∀ n, ∀ w ∈ productSet (G n) (G n), ∀ v ∈ productSet (G n) (G n), f n w = f n v →
    w ∘ Sum.inl = v ∘ Sum.inl → w = v

theorem productSet_finite {F : Type} {X Y : Set (σ → F)} (hX : X.Finite) (hY : Y.Finite) :
    (productSet X Y).Finite := by
  refine ((hX.prod hY).image fun p => Sum.elim p.1 p.2).subset fun w hw => ?_
  exact ⟨(w ∘ Sum.inl, w ∘ Sum.inr), hw, Sum.elim_comp_inl_inr w⟩

theorem ncard_productSet {F : Type} (X : Set (σ → F)) :
    (productSet X X).ncard = X.ncard * X.ncard := by
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun w _ => (w ∘ Sum.inl, w ∘ Sum.inr)) (fun w hw => hw) ?_ ?_
  · intro a b _ _ e
    rw [← Sum.elim_comp_inl_inr a, ← Sum.elim_comp_inl_inr b, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · intro p hp
    exact ⟨Sum.elim p.1 p.2, hp, rfl⟩

theorem internalSet_productSet (h : IsUltraproduct U π) (X : ∀ n, Set (σ → k n)) :
    st U π (fun n => productSet (X n) (X n)) = productSet (st U π X) (st U π X) := by
  ext y
  obtain ⟨a, rfl⟩ := ultralimitVec_surjective h y
  rw [mem_st h]
  change _ ↔ lv π (fun n => a n ∘ Sum.inl) ∈ _ ∧ lv π (fun n => a n ∘ Sum.inr) ∈ _
  rw [mem_st h, mem_st h, ← eventually_and]
  rfl

variable {G : ∀ n, Set (σ → k n)} {φ : σ → MvPolynomial (σ ⊕ σ) K}
  {f : ∀ n, (σ ⊕ σ → k n) → σ → k n}

theorem fibre (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (ad : Adm π G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (G n) (G n))
    {i j : ℕ} {α β : ℝ} (h1 : DimLt (pmap φ '' st U π W) j) (h2 : Bd U π N G j α)
    (h3 : ∀ y, DimLt {w ∈ st U π W | pmap φ w = y} i) (h4 : Bd U π N G i β) :
    UltrafilterExponentLe U N (fun n => (W n).ncard) (α + β) := by
  choose y hy using fun n => big_fibre (W n) ((productSet_finite (hf n) (hf n)).subset (hW n)) (f n)
  have a1 : UltrafilterExponentLe U N (fun n => (f n '' W n).ncard) α := by
    refine h2 _ (fun n => ?_) (hG.mono ?_ le_rfl h1)
    · rintro _ ⟨w, hw, rfl⟩
      exact ad.maps n w (hW n hw)
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ f n '' W n → w ∈ W n ∧ f n w = b n := by
        intro n
        by_cases hc : b n ∈ f n '' W n
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, (mem_st h _ _).2 (hb.mono fun n x => (hw n x).1), ?_⟩
      rw [ad.lim, ultralimitVec_eq_iff h]
      exact hb.mono fun n x => (hw n x).2
  have a2 : UltrafilterExponentLe U N (fun n => ((· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}).ncard) β := by
    refine h4 _ (fun n => ?_)
      (hG.mono ?_ le_rfl ((hG.image fun s => X (Sum.inl s)).1 _ (h3 (lv π y))))
    · rintro _ ⟨w, hw, rfl⟩
      exact (hW n hw.1).1
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n} →
          (w ∈ W n ∧ f n w = y n) ∧ w ∘ Sum.inl = b n := by
        intro n
        by_cases hc : b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, ⟨(mem_st h _ _).2 (hb.mono fun n x => (hw n x).1.1), ?_⟩, ?_⟩
      · rw [ad.lim, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).1.2
      · have : pmap (fun s => X (Sum.inl s)) (lv π w) = lv π fun n => w n ∘ Sum.inl := by
          funext s; simp [pmap, lv]
        rw [this, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).2
  refine (a1.mul hN a2).of_le (Eventually.of_forall fun n => (hy n).trans (le_of_eq ?_))
  congr 1
  refine (Set.InjOn.ncard_image fun w hw v hv e => ?_).symm
  exact ad.inj n w (hW n hw.1) v (hW n hv.1) (hw.2.trans hv.2.symm) e

end LarsenPinkRootElements.LarsenPinkInequality₂
end
section

open MvPolynomial Filter

namespace LarsenPinkRootElements.LarsenPinkInequality₂
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ}
  {G : ∀ n, Set (σ → k n)} {φ : σ → MvPolynomial (σ ⊕ σ) K}
  {f : ∀ n, (σ ⊕ σ → k n) → σ → k n}

theorem eval_comp {τ ρ : Type} (ψ : τ → MvPolynomial ρ K) (c : MvPolynomial τ K) (w : ρ → K) :
    eval w (bind₁ ψ c) = eval (pmap ψ w) c := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, pmap]

theorem step (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (ad : Adm π G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (G n) (G n))
    {i j : ℕ} {α β γ δ : ℝ} (hi : Irr (st U π W)) (hd : DimLt (st U π W) (i + j + 1))
    (h0 : ¬ DimLt (pmap φ '' st U π W) j) (h1 : DimLt (pmap φ '' st U π W) (j + 1))
    (h2 : Bd U π N G (j + 1) α) (h4 : Bd U π N G (i + 1) β)
    (h5 : Bd U π N (fun n => productSet (G n) (G n)) (i + j) γ) (l1 : α + β ≤ δ) (l2 : γ ≤ δ) :
    UltrafilterExponentLe U N (fun n => (W n).ncard) δ := by
  obtain ⟨c, ⟨w0, hw0, hc0⟩, hc⟩ := hG.fib φ hi hd h0
  obtain ⟨z, hz⟩ := zero_int h (bind₁ φ c)
  have a1 : UltrafilterExponentLe U N (fun n => (W n ∩ z n).ncard) γ := by
    refine h5 _ (fun n => Set.inter_subset_left.trans (hW n))
      (hG.mono ?_ le_rfl (hG.cut (bind₁ φ c) hi hd ⟨w0, hw0, by rwa [eval_comp]⟩))
    intro y hy
    refine ⟨fun R hR => hR y (st_mono (fun n => Set.inter_subset_left) hy), ?_⟩
    obtain ⟨a, ha, rfl⟩ := hy
    exact (hz a).2 (ha.mono fun n x => x.2)
  have s2 : st U π (fun n => W n \ z n) ⊆ st U π W := st_mono fun n => Set.sdiff_subset
  have a2 : UltrafilterExponentLe U N (fun n => (W n \ z n).ncard) (α + β) := by
    refine fibre hG h hN hf ad _ (fun n => Set.sdiff_subset.trans (hW n))
      (hG.mono (Set.image_mono s2) le_rfl h1) h2 (fun y => ?_) h4
    by_cases hy : eval y c = 0
    · refine hG.mono (T := ∅) ?_ (Nat.zero_le _) (hG.zero.2 rfl)
      rintro _ ⟨⟨a, ha, rfl⟩, rfl⟩
      rw [← eval_comp, hz] at hy
      obtain ⟨n, e1, e2⟩ := (ha.and hy).exists
      exact e1.2 e2
    · refine hG.mono ?_ le_rfl (hc y hy)
      exact fun w hw => ⟨s2 hw.1, hw.2⟩
  refine ((a1.mono hN l2).add hN (a2.mono hN l1)).of_le (Eventually.of_forall fun n => ?_)
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
    ((productSet_finite (hf n) (hf n)).subset (hW n))).ge

theorem exact_dim (hG : Geo K) {τ : Type} {S : Set (τ → K)} (hS : S.Nonempty) {e : ℕ}
    (he : DimLt S (e + 1)) : ∃ j ≤ e, ¬ DimLt S j ∧ DimLt S (j + 1) := by
  induction e with
  | zero => exact ⟨0, le_rfl, fun x => hS.ne_empty (hG.zero.1 x), he⟩
  | succ e ih =>
    by_cases hc : DimLt S (e + 1)
    · obtain ⟨j, h1, h2⟩ := ih hc
      exact ⟨j, h1.trans (Nat.le_succ e), h2⟩
    · exact ⟨e + 1, le_rfl, hc, he⟩

theorem adm_snd : Adm π G (fun s => X (Sum.inr s)) fun _ w => w ∘ Sum.inr where
  lim a := by funext s; simp [pmap, lv]
  maps _ _ hw := hw.2
  inj _ w _ v _ e1 e2 := by
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v, e1, e2]

theorem pair (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    {M t : ℝ} (ht : 0 ≤ t) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) (e : ℕ) :
    Bd U π N (fun n => productSet (G n) (G n)) e (2 * M + (e - 1) * t) := by
  induction e with
  | zero => exact fun S _ hS => le_of_empty h hN S (hG.zero.1 hS)
  | succ e ih =>
    intro S hS hd
    refine le_of_irr hG h hN S (fun n => (productSet_finite (hf n) (hf n)).subset (hS n))
      fun W hW hi => ?_
    have hd' := hG.mono (st_mono hW) le_rfl hd
    obtain ⟨j, hj, h0, h1⟩ := exact_dim hG (hi.1.image _)
      ((hG.image (fun s : σ => X (Sum.inr s))).1 _ hd')
    obtain ⟨i, rfl⟩ : ∃ i, e = i + j := ⟨e - j, by omega⟩
    refine step hG h hN hf adm_snd W (fun n => (hW n).trans (hS n)) hi hd' h0 h1 (H j) (H i) ih
      ?_ ?_
    · push_cast; linarith
    · push_cast; linarith

def AbstractEscape (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (G : ∀ n, Set (σ → k n)) (D : ℕ) : Prop :=
  ∀ (b : ℕ) (S : ∀ n, Set (σ → k n)), (∀ n, S n ⊆ G n) → Irr (st U π S) → ¬ DimLt (st U π S) b →
    DimLt (st U π S) (b + 1) → 0 < b → b < D → ∃ φ f, Adm π G φ f ∧
      ¬ DimLt (pmap φ '' productSet (st U π S) (st U π S)) (b + 1)

theorem Bd.mono (hN : Tendsto N U atTop) {d : ℕ} {α β : ℝ} (h : Bd U π N G d α) (l : α ≤ β) :
    Bd U π N G d β := fun S a b => (h S a b).mono hN l

theorem down (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    {D : ℕ} (hE : AbstractEscape U π G D) {M t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (l1 : 2 * η ≤ t)
    (l2 : η ≤ M) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) {b : ℕ} (hb : b < D)
    (H' : ∀ d : ℕ, b < d → Bd U π N G (d + 1) (M - 2 * η + d * t)) :
    Bd U π N G (b + 1) (M - η + b * t) := by
  intro S hS hd
  rcases b with _ | b
  · exact (le_of_finite h hN S (hG.one.1 hd)).mono hN (by simpa using l2)
  refine le_of_irr hG h hN S (fun n => (hf n).subset (hS n)) fun Y hY hi => ?_
  have hd' := hG.mono (st_mono hY) le_rfl hd
  have hYG := fun n => (hY n).trans (hS n)
  by_cases hc : DimLt (st U π Y) (b + 1)
  · exact (H b Y hYG hc).mono hN (by push_cast; linarith)
  obtain ⟨φ, f, ad, hφ⟩ := hE (b + 1) Y hYG hi hc hd' (by omega) hb
  have p1 := hG.prod.1 _ _ hd' hd'
  have p2 := hG.prod.2 hi hi
  rw [← internalSet_productSet h] at p1 p2 hφ
  obtain ⟨j, hj, h0, h1⟩ := exact_dim hG (p2.1.image _) ((hG.image φ).1 _ p1)
  have hbj : b + 1 < j := by
    by_contra hlt
    exact hφ (hG.mono le_rfl (by omega) h1)
  obtain ⟨i, hij⟩ : ∃ i, b + 1 + (b + 1) = i + j := ⟨b + 1 + (b + 1) - j, by omega⟩
  have hr : (b : ℝ) + 1 + (b + 1) = i + j := by exact_mod_cast hij
  rw [hij] at p1
  apply UltrafilterExponentLe.sq hN
  simp only [← ncard_productSet]
  refine step hG h hN hf ad _ (fun n w hw => ⟨hYG n hw.1, hYG n hw.2⟩) p2 p1 h0 h1 (H' j hbj)
    (H i) (pair hG h hN hf ht H (i + j)) ?_ ?_
  · push_cast
    have : (i + j) * t = ((b : ℝ) + 1 + (b + 1)) * t := by rw [hr]
    linarith
  · push_cast
    rw [← hr]; linarith

theorem improve (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (hc : ∀ n, ((G n).ncard : ℝ) ≤ N n) {D : ℕ} (hE : AbstractEscape U π G D) {M t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (hM : 0 < M) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) :
    ∃ η, 0 < η ∧ η ≤ M ∧ ∀ d : ℕ, Bd U π N G (d + 1) (M - η + d * t) := by
  have key : ∀ r b, b + r = D → ∃ η, 0 < η ∧ η ≤ M ∧ η ≤ t ∧
      ∀ d : ℕ, b ≤ d → Bd U π N G (d + 1) (M - η + d * t) := by
    intro r
    induction r with
    | zero =>
      intro b hb
      refine ⟨min M t, lt_min hM ht, min_le_left _ _, min_le_right _ _, fun d hd S hS _ => ?_⟩
      refine (UltrafilterExponentLe.one hN fun n => le_trans ?_ (hc n)).mono hN ?_
      · exact_mod_cast Set.ncard_le_ncard (hS n) (hf n)
      · have : (D : ℝ) ≤ d := by exact_mod_cast (by omega : D ≤ d)
        have := mul_le_mul_of_nonneg_right this ht.le
        linarith [min_le_left M t]
    | succ r ih =>
      intro b hb
      obtain ⟨η, e1, e2, e3, e4⟩ := ih (b + 1) (by omega)
      refine ⟨η / 2, by linarith, by linarith, by linarith, fun d hd => ?_⟩
      rcases hd.eq_or_lt with rfl | hd
      · exact down hG h hN hf hE ht.le (by linarith) (by linarith) (by linarith) H (by omega)
          fun d hd => (e4 d hd).mono hN (by linarith)
      · exact (e4 d hd).mono hN (by linarith)
  obtain ⟨η, e1, e2, -, e4⟩ := key D 0 (by omega)
  exact ⟨η, e1, e2, fun d => e4 d (Nat.zero_le d)⟩

theorem core (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (hc : ∀ n, ((G n).ncard : ℝ) ≤ N n) {D : ℕ} (hE : AbstractEscape U π G D) {t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (d : ℕ) : Bd U π N G (d + 1) (d * t) := by
  let A : Set ℝ := {M | 0 ≤ M ∧ ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)}
  have hb : BddBelow A := ⟨0, fun _ x => x.1⟩
  have h1 : A.Nonempty := by
    refine ⟨1, zero_le_one, fun d S hS _ => ?_⟩
    refine (UltrafilterExponentLe.one hN fun n => le_trans ?_ (hc n)).mono hN ?_
    · exact_mod_cast Set.ncard_le_ncard (hS n) (hf n)
    · have : 0 ≤ (d : ℝ) * t := by positivity
      linarith
  have h2 : ∀ d : ℕ, Bd U π N G (d + 1) (sInf A + d * t) := by
    intro d S hS hd
    refine UltrafilterExponentLe.closed fun β hβ => ?_
    obtain ⟨M, hM, l⟩ := exists_lt_of_csInf_lt h1 (show sInf A < β - d * t by linarith)
    exact (hM.2 d S hS hd).mono hN (by linarith)
  by_cases h0 : 0 < sInf A
  · obtain ⟨η, e1, e2, e3⟩ := improve hG h hN hf hc hE ht hD h0 h2
    have : sInf A ≤ sInf A - η := csInf_le hb ⟨by linarith, e3⟩
    linarith
  · exact (h2 d).mono hN (by linarith)

end LarsenPinkRootElements.LarsenPinkInequality₂
end
section

open MvPolynomial Filter

namespace LarsenPinkRootElements
namespace LarsenPinkInequality₂
variable {m : ℕ} {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

def un {F : Type} (w : Fin m × Fin m → F) : Mat m F := Matrix.of fun i j => w (i, j)

theorem coords_ofCoords₂ {F : Type} (w : Fin m × Fin m → F) : co (un w) = w := rfl
theorem ofCoords_coords₂ {F : Type} (g : Mat m F) : un (co g) = g := rfl
theorem co_inj {F : Type} : Function.Injective (co : Mat m F → _) :=
  Function.LeftInverse.injective ofCoords_coords₂

theorem co_star (S : ∀ n, Set (Mat m (k n))) :
    co '' star U π S = st U π fun n => co '' S n := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨fun n => co (a n), ha.mono fun n x => ⟨_, x, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨_, ⟨fun n => un (a n), ha.mono ?_, rfl⟩, rfl⟩
    rintro n ⟨g, hg, e⟩
    change un (a n) ∈ S n
    rwa [← e, ofCoords_coords₂]

theorem lim_mul (a b : ∀ n, Mat m (k n)) :
    lim π (fun n => a n * b n) = lim π a * lim π b := by
  ext i j
  simp only [lim, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  funext n
  simp

noncomputable def phi (γ : Mat m K) :
    Fin m × Fin m → MvPolynomial ((Fin m × Fin m) ⊕ (Fin m × Fin m)) K :=
  co (un (fun s => X (Sum.inl s)) * γ.map C * un fun s => X (Sum.inr s))

theorem pmap_phi (γ : Mat m K) (w : (Fin m × Fin m) ⊕ (Fin m × Fin m) → K) :
    pmap (phi γ) w = co (un (w ∘ Sum.inl) * γ * un (w ∘ Sum.inr)) := by
  funext s
  simp [pmap, phi, co, un, Matrix.mul_apply]

theorem adm_phi (Γ : ∀ n, Subgroup (GL (Fin m) (k n))) (a : ∀ n, Mat m (k n))
    (ha : ∀ n, a n ∈ mats (Γ n)) :
    Adm π (fun n => co '' mats (Γ n)) (phi (lim π a))
      fun n w => co (un (w ∘ Sum.inl) * a n * un (w ∘ Sum.inr)) where
  lim b := by
    rw [pmap_phi]
    change co (lim π (fun n => un (b n ∘ Sum.inl)) * lim π a * lim π fun n => un (b n ∘ Sum.inr)) = _
    rw [← lim_mul, ← lim_mul]
    rfl
  maps n w := by
    rintro ⟨⟨_, ⟨x, hx, rfl⟩, e1⟩, _, ⟨y, hy, rfl⟩, e2⟩
    obtain ⟨g, hg, e3⟩ := ha n
    refine ⟨_, ⟨x * g * y, mul_mem (mul_mem hx hg) hy, ?_⟩, rfl⟩
    rw [← e1, ← e2, ← e3, ofCoords_coords₂, ofCoords_coords₂]
    simp
  inj n w := by
    rintro ⟨⟨_, ⟨x, hx, rfl⟩, e1⟩, -⟩ v - e e'
    obtain ⟨g, hg, e3⟩ := ha n
    have e4 := co_inj e
    rw [← e', ← e1, ← e3, ofCoords_coords₂, ← Units.val_mul, Units.mul_right_inj] at e4
    have e5 : w ∘ Sum.inr = v ∘ Sum.inr := congrArg co e4
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v, e', e5]

theorem abstractEscape_of_denseSL [IsAlgClosed K] (hE : Esc) (h : IsUltraproduct U π) (Γ : ∀ n, Subgroup (GL (Fin m) (k n)))
    (hm : 3 ≤ m) (hd : DenseSL (star U π fun n => mats (Γ n))) :
    AbstractEscape U π (fun n => co '' mats (Γ n)) (m ^ 2 - 1) := by
  classical
  intro b S hS hi h0 h1 hb hb'
  have e : st U π S = co '' star U π fun n => co ⁻¹' S n := by
    rw [co_star]
    congr 1
    funext n
    exact (Set.image_preimage_eq _ fun w => ⟨un w, rfl⟩).symm
  rw [e] at hi h0 h1 ⊢
  have hdet : ∀ x ∈ star U π fun n => co ⁻¹' S n, x.det = 1 := by
    rintro x ⟨a, ha, ex⟩
    exact hd.1 x ⟨a, ha.mono fun n y => co_inj.mem_set_image.1 (hS n y), ex⟩
  obtain ⟨γ, ⟨a, ha, rfl⟩, hγ⟩ := hE m b K _ _ hm hd hdet hi h0 h1 hb hb'
  let a' : ∀ n, Mat m (k n) := fun n => if a n ∈ mats (Γ n) then a n else 1
  have e1 : lim π a = lim π a' := by
    ext i j
    simp only [lim, Matrix.of_apply, pi_eq h]
    exact ha.mono fun n x => by simp [a', x]
  refine ⟨_, _, adm_phi Γ a' (fun n => ?_), ?_⟩
  · by_cases x : a n ∈ mats (Γ n)
    · simp [a', x]
    · simp only [a', x, if_false]
      exact ⟨1, one_mem _, rfl⟩
  · rw [← e1]
    convert hγ using 2
    ext z
    constructor
    · rintro ⟨w, ⟨⟨x, hx, e2⟩, y, hy, e3⟩, rfl⟩
      rw [pmap_phi, ← e2, ← e3]
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      refine ⟨Sum.elim (co x) (co y), ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩, ?_⟩
      rw [pmap_phi]
      rfl

theorem mats_eq {F : Type} [Field F] (Γ : Subgroup (GL (Fin m) F)) :
    mats Γ = Units.val '' (Γ : Set (GL (Fin m) F)) := rfl

end LarsenPinkInequality₂
open LarsenPinkInequality₂

theorem lpIneq (hG : GeometryOverInfiniteFields) (hE : Esc) : LarsenPinkInequality := by
  intro m k _ K _ _ U π Γ hm h hf hd hN S d hS hdim ε hε
  have hN' : Tendsto (fun n => (Nat.card (Γ n) : ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hD : ((m ^ 2 - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
  have hfin : ∀ n, (co '' mats (Γ n)).Finite := fun n =>
    ((Set.toFinite (Γ n : Set (GL (Fin m) (k n)))).image _).image _
  have := core (hG K) h hN' hfin (fun n => ?_) (abstractEscape_of_denseSL hE h Γ hm hd)
    (t := ((m : ℝ) ^ 2 - 1)⁻¹) (inv_pos.2 hp) (by rw [hD, mul_inv_cancel₀ hp.ne']) d
    (fun n => co '' S n) (fun n => Set.image_mono (hS n)) (by rwa [← co_star]) ε hε
  · simpa only [Set.ncard_image_of_injective _ co_inj, div_eq_mul_inv] using this
  · rw [Set.ncard_image_of_injective _ co_inj, mats_eq,
      Set.ncard_image_of_injective _ Units.val_injective]
    exact le_of_eq rfl

end LarsenPinkRootElements
end
section

open Finset Subgroup

namespace LarsenPinkRootElements.Uni
open Classical

theorem dvd_sum_orb {A X : Type} [Group A] [Finite A] [MulAction A X] (s : Finset X) (f : X → ℕ)
    (hs : ∀ a : A, ∀ x ∈ s, a • x ∈ s) (hf : ∀ a : A, ∀ x ∈ s, f (a • x) = f x)
    (hd : ∀ x ∈ s, Nat.card (MulAction.stabilizer A x) ∣ f x) : Nat.card A ∣ ∑ x ∈ s, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel A X))
    (t := s.image (Quotient.mk (MulAction.orbitRel A X))) (fun x hx => mem_image_of_mem _ hx)]
  refine Finset.dvd_sum fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  have e : ((s.filter fun i => Quotient.mk (MulAction.orbitRel A X) i =
      Quotient.mk (MulAction.orbitRel A X) x : Finset X) : Set X) = MulAction.orbit A x := by
    ext z
    simp only [coe_filter, Set.mem_setOf_eq, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨a, rfl⟩ := h; exact hs a x hx, h⟩⟩
  rw [Finset.sum_congr rfl (g := fun _ => f x), sum_const, smul_eq_mul, ← Set.ncard_coe_finset, e,
    ← MulAction.index_stabilizer, ← (MulAction.stabilizer A x).index_mul_card]
  · exact Nat.mul_dvd_mul_left _ (hd x hx)
  · intro z hz
    have : z ∈ MulAction.orbit A x := by rw [← e]; exact hz
    obtain ⟨a, rfl⟩ := this
    exact hf a x hx

variable {G : Type} [Group G] [Fintype G]

noncomputable def fs (H : Subgroup G) (P : G → Prop) : Finset G := univ.filter fun g => g ∈ H ∧ P g

theorem mem_fs {H : Subgroup G} {P : G → Prop} {g : G} : g ∈ fs H P ↔ g ∈ H ∧ P g := by
  simp [fs]

theorem card_fs (H : Subgroup G) : (fs H fun _ => True).card = Nat.card H := by
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight (by simp [mem_fs]))

theorem card_split (H : Subgroup G) (P : G → Prop) :
    (fs H P).card + (fs H fun g => ¬ P g).card = Nat.card H := by
  rw [← card_fs, ← Finset.card_filter_add_card_filter_not (s := fs H fun _ => True) P]
  congr 2 <;> ext <;> simp [mem_fs]

theorem orb_stab (K : Subgroup G) (x : G) :
    Nat.card K = ((fs K fun _ => True).image fun k => k * x * k⁻¹).card *
      Nat.card ↥(K ⊓ centralizer {x}) := by
  rw [← card_fs K, Finset.card_eq_sum_card_image (fun k => k * x * k⁻¹), ← smul_eq_mul, ← sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  have ha := (mem_fs.1 ha).1
  rw [← card_fs]
  refine Finset.card_bij' (fun k _ => a⁻¹ * k) (fun k _ => a * k) ?_ ?_ (by simp) (by simp)
  · intro k hk
    simp only [mem_filter, mem_fs, and_true, Subgroup.mem_inf, mem_centralizer_singleton_iff] at hk ⊢
    refine ⟨K.mul_mem (K.inv_mem ha) hk.1, ?_⟩
    calc a⁻¹ * k * x = a⁻¹ * (k * x * k⁻¹) * k := by group
      _ = _ := by rw [hk.2]; group
  · intro k hk
    simp only [mem_filter, mem_fs, and_true, Subgroup.mem_inf, mem_centralizer_singleton_iff] at hk ⊢
    refine ⟨K.mul_mem ha hk.1, ?_⟩
    calc a * k * x * (a * k)⁻¹ = a * (k * x) * (a * k)⁻¹ := by group
      _ = _ := by rw [hk.2]; group

noncomputable def tori (rs : G → Prop) (H : Subgroup G) : Finset (Subgroup G) :=
  (fs H rs).image fun x => centralizer {x}

theorem mem_tori {rs : G → Prop} {H T : Subgroup G} :
    T ∈ tori rs H ↔ ∃ x ∈ H, rs x ∧ centralizer {x} = T := by
  simp [tori, mem_fs, and_assoc]

theorem centralizer_eq_of_mem_centralizer {rs : G → Prop}
    (h1 : ∀ x, rs x → ∀ y ∈ centralizer {x}, ∀ z ∈ centralizer {x}, y * z = z * y)
    {x y : G} (hx : rs x) (hy : rs y) (h : y ∈ centralizer {x}) :
    centralizer {y} = centralizer ({x} : Set G) := by
  have h' : x ∈ centralizer {y} := by rw [mem_centralizer_singleton_iff] at h ⊢; exact h.symm
  ext z
  exact ⟨fun hz => mem_centralizer_singleton_iff.2 (h1 y hy z hz x h'),
    fun hz => mem_centralizer_singleton_iff.2 (h1 x hx z hz y h)⟩

theorem card_regularSemisimple_eq_sum_tori {rs : G → Prop}
    (h1 : ∀ x, rs x → ∀ y ∈ centralizer {x}, ∀ z ∈ centralizer {x}, y * z = z * y)
    {H : Subgroup G} (hH : ∀ T ∈ tori rs H, T ≤ H) :
    (fs H rs).card = ∑ T ∈ tori rs H, (fs T rs).card := by
  rw [tori, Finset.card_eq_sum_card_image (fun x => centralizer ({x} : Set G))]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hle := hH T hT
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hT
  congr 1
  ext y
  simp only [mem_filter, mem_fs] at hx ⊢
  refine ⟨fun h => ⟨h.2 ▸ mem_centralizer_singleton_iff.2 rfl, h.1.2⟩,
    fun h => ⟨⟨hle h.1, h.2⟩, centralizer_eq_of_mem_centralizer h1 hx.2 h.2 h.1⟩⟩

theorem map_conj_centralizer_singleton (a x : G) :
    (centralizer {x}).map (MulAut.conj a).toMonoidHom = centralizer ({a * x * a⁻¹} : Set G) := by
  ext y
  simp only [Subgroup.mem_map, mem_centralizer_singleton_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    calc _ = a * (z * x) * a⁻¹ := by group
      _ = _ := by rw [hz]; group
  · intro h
    refine ⟨a⁻¹ * y * a, ?_, by group⟩
    calc _ = a⁻¹ * (y * (a * x * a⁻¹)) * a := by group
      _ = _ := by rw [h]; group

@[reducible] def act (H : Subgroup G) : MulAction H (Subgroup G) where
  smul a T := T.map (MulAut.conj (a : G)).toMonoidHom
  one_smul T := by
    change T.map _ = T
    ext; simp
  mul_smul a b T := by
    change T.map _ = (T.map _).map _
    rw [Subgroup.map_map]; congr 1; ext; simp [mul_assoc]

theorem dvd_tori {rs : G → Prop} {b : ℕ} (h0 : ∀ a x, rs x → rs (a * x * a⁻¹))
    (h2 : ∀ x, rs x → (fs (centralizer {x}) (IsConj x)).card ≤ b)
    {H : Subgroup G} (hH : ∀ T ∈ tori rs H, T ≤ H) :
    Nat.card H ∣ ∑ T ∈ tori rs H, b.factorial * Nat.card T := by
  letI := act H
  have hs : ∀ (a : H) (T : Subgroup G), a • T = T.map (MulAut.conj (a : G)).toMonoidHom :=
    fun _ _ => rfl
  refine dvd_sum_orb _ _ ?_ ?_ ?_
  · intro a T hT
    obtain ⟨x, hx, hr, rfl⟩ := mem_tori.1 hT
    exact mem_tori.2 ⟨_, H.mul_mem (H.mul_mem a.2 hx) (H.inv_mem a.2), h0 a x hr,
      (map_conj_centralizer_singleton _ _).symm⟩
  · intro a T _
    rw [hs, Subgroup.card_map_of_injective (MulAut.conj (a : G)).injective]
  · intro T hT
    have hle := hH T hT
    obtain ⟨x, hx, hr, rfl⟩ := mem_tori.1 hT
    set N := (MulAction.stabilizer H (centralizer ({x} : Set G))).map H.subtype with hN
    rw [← Subgroup.card_map_of_injective (f := H.subtype) H.subtype_injective, ← hN, orb_stab N x]
    have hm : ∀ a ∈ N, centralizer {a * x * a⁻¹} = centralizer ({x} : Set G) := by
      rintro _ ⟨a, ha, rfl⟩
      rw [← map_conj_centralizer_singleton]; exact ha
    have e : N ⊓ centralizer {x} = centralizer {x} := by
      refine inf_eq_right.2 fun y hy => ⟨⟨y, hle hy⟩, ?_, rfl⟩
      change Subgroup.map _ _ = _
      rw [map_conj_centralizer_singleton, mem_centralizer_singleton_iff.1 hy]; simp
    rw [e]
    refine Nat.mul_dvd_mul_right (Nat.dvd_factorial ?_ (le_trans (card_le_card ?_) (h2 x hr))) _
    · exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_fs.2 ⟨N.one_mem, trivial⟩)⟩
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      refine mem_fs.2 ⟨?_, isConj_iff.2 ⟨a, rfl⟩⟩
      rw [← hm a (mem_fs.1 ha).1]; exact mem_centralizer_singleton_iff.2 rfl

end LarsenPinkRootElements.Uni
end
