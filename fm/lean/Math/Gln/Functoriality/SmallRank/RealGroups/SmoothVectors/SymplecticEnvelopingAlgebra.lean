import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HarishChandraXi.HaarMeasures
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.Main
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.OneVariableEstimates
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open AutomorphicRepresentationsGL.Sp
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
abbrev I (n : ℕ) := Fin n ⊕ Fin n
abbrev M (n : ℕ) := Matrix (I n) (I n) ℝ
def io : 𝔤 n →ₗ[ℝ] U𝔤 n := (UniversalEnvelopingAlgebra.ι ℝ : 𝔤 n →ₗ⁅ℝ⁆ U𝔤 n).toLinearMap
theorem envelopingLift_incl {A : Type*} [Ring A] [Algebra ℝ A] (f : 𝔤 n →ₗ⁅ℝ⁆ A) (Y) :
    UniversalEnvelopingAlgebra.lift ℝ f (io Y) = f Y := UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
theorem mem_g {X : M n} : X ∈ 𝔤 n ↔ Xᵀ * J (Fin n) ℝ = -(J (Fin n) ℝ * X) := by
  unfold 𝔤 LieAlgebra.Symplectic.sp
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
theorem symplecticJ_mul_symplecticJ_mul (X : M n) : J (Fin n) ℝ * (J (Fin n) ℝ * X) = -X := by rw [← Matrix.mul_assoc, J_squared]; simp
theorem g_eq (X : 𝔤 n) : J (Fin n) ℝ * (X.valᵀ * J (Fin n) ℝ) = X.val := by rw [mem_g.1 X.2, Matrix.mul_neg, symplecticJ_mul_symplecticJ_mul, neg_neg]
theorem g_eq' (X : 𝔤 n) : J (Fin n) ℝ * X.valᵀ = -(X.val * J (Fin n) ℝ) := by
  conv_rhs => rw [← g_eq X]
  simp [Matrix.mul_assoc, J_squared]
def pi : M n →ₗ[ℝ] 𝔤 n where
  toFun A := ⟨A + J (Fin n) ℝ * (Aᵀ * J (Fin n) ℝ), mem_g.2 (by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, symplecticJ_mul_symplecticJ_mul, J_squared, J_transpose, add_comm])⟩
  map_add' A B := Subtype.ext (by simp [Matrix.add_mul, Matrix.mul_add]; abel)
  map_smul' c A := Subtype.ext (by simp)
theorem pi_val (A : M n) : (pi A).val = A + J (Fin n) ℝ * (Aᵀ * J (Fin n) ℝ) := rfl
theorem pi_g (X : 𝔤 n) : pi X.val = (2 : ℝ) • X := Subtype.ext (by rw [pi_val, g_eq, two_smul]; rfl)
theorem pi_one : pi (1 : M n) = 0 := Subtype.ext (by simp [pi_val, J_squared])
theorem pi_tr (A : M n) : (pi Aᵀ).val = (pi A).valᵀ := by simp [pi_val, J_transpose, Matrix.mul_assoc]
theorem symplecticProjection_commutator (Y : 𝔤 n) (A : M n) : pi (Y.val * A - A * Y.val) = ⁅Y, pi A⁆ := Subtype.ext (by
  show _ = Y.val * (pi A).val - (pi A).val * Y.val
  have a := mem_g.1 Y.2
  have b : ∀ B : M n, J (Fin n) ℝ * (Y.valᵀ * B) = -(Y.val * (J (Fin n) ℝ * B)) := fun B => by
    rw [← Matrix.mul_assoc, g_eq']; simp [Matrix.mul_assoc]
  simp only [pi_val, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a, b,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg]
  abel)
def j : M n →ₗ[ℝ] U𝔤 n := io ∘ₗ pi
theorem j_eq (A : M n) : j A = io (pi A) := rfl
theorem incl_commutator_eq_incl_lie (X Y : 𝔤 n) : io X * io Y - io Y * io X = io ⁅X, Y⁆ := ((UniversalEnvelopingAlgebra.ι ℝ : 𝔤 n →ₗ⁅ℝ⁆ U𝔤 n).map_lie X Y).symm
theorem incl_commutator_projected_matrix (Y : 𝔤 n) (A : M n) : io Y * j A - j A * io Y = j (Y.val * A - A * Y.val) := by
  rw [j_eq, j_eq, incl_commutator_eq_incl_lie, symplecticProjection_commutator]
theorem j_g (X : 𝔤 n) : j X.val = (2 : ℝ) • io X := by rw [j_eq, pi_g]; exact map_smul _ _ _
theorem j_one : j (1 : M n) = 0 := by rw [j_eq, pi_one]; exact map_zero _
def up : M n →ₐ[ℝ] Matrix (I n) (I n) (U𝔤 n) := (Algebra.ofId ℝ (U𝔤 n)).mapMatrix
@[simp] theorem up_apply (A : M n) (a b) : up A a b = algebraMap ℝ _ (A a b) := rfl
abbrev sc (z : U𝔤 n) : Matrix (I n) (I n) (U𝔤 n) := diagonal fun _ => z
theorem up_mul (A : M n) (N : Matrix (I n) (I n) (U𝔤 n)) (a b) : (up A * N) a b = ∑ c, A a c • N c b := by
  simp [mul_apply, Algebra.smul_def]
theorem mul_up (A : M n) (N : Matrix (I n) (I n) (U𝔤 n)) (a b) : (N * up A) a b = ∑ c, A c b • N a c := by
  simp [mul_apply, Algebra.smul_def, Algebra.commutes]
theorem up_sc (A : M n) (z) : up A * sc z = sc z * up A := by
  ext a b; simp [Algebra.commutes]
theorem sc_add (x y : U𝔤 n) : sc (x + y) = sc x + sc y := (diagonal_add _ _).symm
theorem sc_mul (x y : U𝔤 n) : sc (x * y) = sc x * sc y := (diagonal_mul_diagonal _ _).symm
theorem sc_smul (c : ℝ) (x : U𝔤 n) : sc (c • x) = c • sc x := by rw [sc, sc, ← diagonal_smul]; rfl
def dl (Y : 𝔤 n) : Matrix (I n) (I n) (U𝔤 n) := up Y.val + sc (io Y)
def δ : U𝔤 n →ₐ[ℝ] Matrix (I n) (I n) (U𝔤 n) := UniversalEnvelopingAlgebra.lift ℝ
  { toFun := dl
    map_add' := fun X Y => by
      show up (X.val + Y.val) + _ = _
      simp only [dl, map_add, sc_add]; abel
    map_smul' := fun c X => by
      show up (c • X.val) + _ = _
      simp only [dl, map_smul, sc_smul, smul_add, RingHom.id_apply]
    map_lie' := fun {X Y} => by
      show up (X.val * Y.val - Y.val * X.val) + sc (io ⁅X, Y⁆) = dl X * dl Y - dl Y * dl X
      simp only [dl, ← incl_commutator_eq_incl_lie, map_sub, map_mul, mul_add, add_mul, up_sc, diagonal_mul_diagonal, ← diagonal_sub]
      abel }
theorem coproduct_incl (Y : 𝔤 n) : δ (io Y) = dl Y := envelopingLift_incl _ _
inductive Fil : ℕ → U𝔤 n → Prop
  | zero d : Fil d 0
  | one : Fil 1 1
  | add {d x y} : Fil d x → Fil d y → Fil d (x + y)
  | smul {d x} (c : ℝ) : Fil d x → Fil d (c • x)
  | succ {d x} : Fil d x → Fil (d + 1) x
  | mul {d x} (X : 𝔤 n) : Fil d x → Fil (d + 1) (io X * x)
def EnvelopingFiltrationSubmodule (d : ℕ) : Submodule ℝ (U𝔤 n) := ⟨⟨⟨{x | Fil d x}, .add⟩, .zero d⟩, fun c _ => .smul c⟩
theorem Fil.mono {d e} {x : U𝔤 n} (h : Fil d x) (k : d ≤ e) : Fil e x := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem U_ind {P : U𝔤 n → Prop} (h1 : ∀ c, P (algebraMap ℝ _ c)) (h2 : ∀ X, P (io X))
    (h3 : ∀ x y, P x → P y → P (x * y)) (h4 : ∀ x y, P x → P y → P (x + y)) (z) : P z := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℝ (𝔤 n) t = z := Quotient.exists_rep z
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact h1 r
  | ι x => exact h2 x
  | mul a b ha hb => rw [map_mul]; exact h3 _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h4 _ _ ha hb
theorem fil_ex (z : U𝔤 n) : ∃ d, Fil d z := by
  have : ∀ w, (∃ d, Fil d w) → ∃ d, Fil d (z * w) := by
    induction z using U_ind with
    | h1 c => exact fun w ⟨d, h⟩ => ⟨d, by rw [← Algebra.smul_def]; exact h.smul c⟩
    | h2 X => exact fun w ⟨d, h⟩ => ⟨_, h.mul X⟩
    | h3 x y hx hy => exact fun w h => by rw [mul_assoc]; exact hx _ (hy _ h)
    | h4 x y hx hy =>
      intro w h
      obtain ⟨d, a⟩ := hx w h
      obtain ⟨e, b⟩ := hy w h
      exact ⟨max d e, by rw [add_mul]; exact (a.mono (le_max_left _ _)).add (b.mono (le_max_right _ _))⟩
  simpa using this 1 ⟨1, .one⟩
theorem fil_low {d} {x : U𝔤 n} (h : Fil d x) : (d = 0 → x = 0) ∧ (d = 1 → ∃ c, x = algebraMap ℝ _ c) := by
  induction h with
  | zero d => exact ⟨fun _ => rfl, fun _ => ⟨0, by simp⟩⟩
  | one => exact ⟨by simp, fun _ => ⟨1, by simp⟩⟩
  | add _ _ a b =>
    refine ⟨fun e => by simp [a.1 e, b.1 e], fun e => ?_⟩
    obtain ⟨c, rfl⟩ := a.2 e; obtain ⟨c', rfl⟩ := b.2 e; exact ⟨c + c', by simp⟩
  | smul c _ a =>
    refine ⟨fun e => by simp [a.1 e], fun e => ?_⟩
    obtain ⟨c', rfl⟩ := a.2 e; exact ⟨c * c', by simp [Algebra.smul_def]⟩
  | succ _ a => exact ⟨by simp, fun e => ⟨0, by simp [a.1 (by omega)]⟩⟩
  | mul X _ a => exact ⟨by simp, fun e => ⟨0, by simp [a.1 (by omega)]⟩⟩
def Φ : Matrix (I n) (I n) (U𝔤 n) →ₗ[ℝ] U𝔤 n where
  toFun N := ∑ a, ∑ b, j (single a b 1) * N a b
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]
theorem Φ_up (A : M n) (z) : Φ (up A * sc z) = j A * z := by
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Finset.sum_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk, mul_diagonal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (A a b) = A a b • single a b (1 : ℝ) by simp, map_smul]
  simp [← Algebra.smul_def]
theorem Φ_sc (z : U𝔤 n) : Φ (sc z) = 0 := by simpa [j_one] using Φ_up 1 z
theorem Φ_fil {d} {N : Matrix (I n) (I n) (U𝔤 n)} (h : ∀ a b, Fil d (N a b)) : Fil (d + 1) (Φ N) :=
  show ∑ a, ∑ b, io (pi (single a b 1)) * N a b ∈ EnvelopingFiltrationSubmodule _ from
  (EnvelopingFiltrationSubmodule _).sum_mem fun a _ => (EnvelopingFiltrationSubmodule _).sum_mem fun b _ => (h a b).mul (pi (single a b 1))
theorem euler {d} {z : U𝔤 n} (h : Fil d z) : (∀ a b, Fil (d - 1) ((δ z - sc z) a b)) ∧
    Fil (d - 1) (Φ (δ z - sc z) - (2 * (d - 1) : ℝ) • z) := by
  induction h with
  | zero d => simp [Fil.zero]
  | one => simp [Fil.zero]
  | @add d x y _ _ a b =>
    have e : δ (x + y) - sc (x + y) = (δ x - sc x) + (δ y - sc y) := by
      rw [map_add, sc_add]; abel
    rw [e]
    exact ⟨fun p q => (a.1 p q).add (b.1 p q), by convert a.2.add b.2 using 1; rw [map_add, smul_add]; abel⟩
  | @smul d x c _ a =>
    have e : δ (c • x) - sc (c • x) = c • (δ x - sc x) := by
      rw [map_smul, smul_sub, sc_smul]
    rw [e]
    exact ⟨fun p q => (a.1 p q).smul c, by convert a.2.smul c using 1; rw [map_smul, smul_sub, smul_comm c]⟩
  | @succ d x h a =>
    refine ⟨fun p q => (a.1 p q).mono (by omega), ?_⟩
    convert (a.2.mono (Nat.sub_le d 1)).add (h.smul (-2)) using 1
    · simp
    push_cast; module
  | @mul d x X h a =>
    obtain rfl | ⟨d, rfl⟩ : d = 0 ∨ ∃ e, d = e + 1 := by cases d <;> simp
    · simp [(fil_low h).1 rfl, Fil.zero]
    simp only [Nat.add_sub_cancel] at a ⊢
    set N := δ x - sc x with hN
    have e : δ (io X * x) - sc (io X * x) = up X.val * sc x + up X.val * N + sc (io X) * N := by
      rw [map_mul, coproduct_incl, dl, hN, sc_mul]; noncomm_ring
    have f1 : ∀ p q, Fil d ((up X.val * N) p q) := fun p q => by
      rw [up_mul]; exact (EnvelopingFiltrationSubmodule _).sum_mem fun c _ => (a.1 _ _).smul _
    rw [e]
    refine ⟨fun p q => ((?_ : Fil _ _).add (f1 p q).succ).add ?_, ?_⟩
    · simpa [← Algebra.smul_def] using h.smul _
    · simpa using (a.1 p q).mul X
    have g : Φ (sc (io X) * N) = io X * Φ N - ∑ p, ∑ q, j (X.val * single p q 1 - single p q 1 * X.val) * N p q := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, diagonal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← incl_commutator_projected_matrix]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by noncomm_ring
    have f2 : Fil (d + 1) (∑ p, ∑ q, j (X.val * single p q 1 - single p q 1 * X.val) * N p q) :=
      (EnvelopingFiltrationSubmodule _).sum_mem fun p _ => (EnvelopingFiltrationSubmodule _).sum_mem fun q _ => (a.1 p q).mul (pi _)
    rw [map_add, map_add, Φ_up, g, j_g]
    convert ((Φ_fil f1).add (a.2.mul X)).add (f2.smul (-1)) using 1
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc]; push_cast; module
def Good (wt : I n → ℤ) {κ : Type} [Fintype κ] [DecidableEq κ] (φ : U𝔤 n →ₐ[ℝ] Matrix κ κ ℝ) (w : κ → ℤ) : Prop :=
  (∀ Y Y' : 𝔤 n, Y'.val = Y.valᵀ → φ (io Y') = (φ (io Y))ᵀ) ∧
  ∀ Y : 𝔤 n, (∀ a b, Y.val a b ≠ 0 → wt b < wt a) → ∀ x y, φ (io Y) x y ≠ 0 → w y < w x
def IsKilledByGradedReps (wt : I n → ℤ) (z : U𝔤 n) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : U𝔤 n →ₐ[ℝ] Matrix κ κ ℝ) w, Good wt φ w → φ z = 0
theorem IsKilledByGradedReps.δ {wt} {z : U𝔤 n} (h : IsKilledByGradedReps wt z) (a b) : IsKilledByGradedReps wt ((δ z - sc z) a b) := fun κ _ _ φ w g => by
  let ψ : U𝔤 n →ₐ[ℝ] Matrix (I n × κ) (I n × κ) ℝ :=
    (compAlgEquiv (I n) κ ℝ ℝ).toAlgHom.comp (φ.mapMatrix.comp Hs.δ)
  have e : ∀ u x y, ψ u x y = φ (Hs.δ u x.1 y.1) x.2 y.2 := fun _ _ _ => rfl
  have e' : ∀ Y x y, ψ (io Y) x y = Y.val x.1 y.1 * (1 : Matrix κ κ ℝ) x.2 y.2 +
      if x.1 = y.1 then φ (io Y) x.2 y.2 else 0 := fun Y x y => by
    rw [e, coproduct_incl]; simp [dl, diagonal_apply, algebraMap_matrix_apply, one_apply]; split_ifs <;> simp
  have := h _ ψ (fun x => wt x.1 + w x.2) ⟨fun Y Y' t => ?_, fun Y t x y s => ?_⟩
  · have h2 : φ (Hs.δ z a b) = 0 := by ext x y; exact (e z (a, x) (b, y)).symm.trans (by rw [this]; rfl)
    simp [h2, diagonal_apply]; split_ifs <;> simp [h κ φ w g]
  · ext x y; rw [transpose_apply, e', e', t, g.1 Y Y' t]; simp [one_apply, eq_comm]
  · rw [e'] at s
    by_cases k : x.1 = y.1
    · have : Y.val x.1 y.1 = 0 := by_contra fun z => by have := t _ _ z; rw [k] at this; omega
      have := g.2 Y t x.2 y.2 (by rw [this] at s; simpa [k] using s)
      simp only [k]; omega
    · simp only [k, if_false, add_zero, ne_eq, mul_eq_zero, not_or, one_apply, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at s
      have := t _ _ s.1
      simp only [s.2]; omega
theorem IsKilledByGradedReps.zero {wt} {z : U𝔤 n} (h : IsKilledByGradedReps wt z) : z = 0 := by
  obtain ⟨d, f⟩ := fil_ex z
  induction d generalizing z with
  | zero => exact (fil_low f).1 rfl
  | succ d ih =>
    rcases d with _ | d
    · obtain ⟨c, rfl⟩ := (fil_low f).2 rfl
      have := h Unit (UniversalEnvelopingAlgebra.lift ℝ 0) 0 ⟨fun _ _ _ => by simp [envelopingLift_incl], fun _ _ _ _ => by simp [envelopingLift_incl]⟩
      rw [AlgHom.commutes] at this
      have := congrFun₂ this () ()
      simp [algebraMap_matrix_apply] at this; simp [this]
    have e := euler f
    have : Hs.δ z - sc z = 0 := by ext a b; exact ih (h.δ a b) (e.1 a b)
    have e2 := e.2
    rw [this] at e2
    refine ih h ?_
    convert e2.smul (-(2 * (d + 1) : ℝ)⁻¹) using 1
    · simp
    rw [map_zero, zero_sub, smul_neg, neg_smul, neg_neg, smul_smul]; push_cast
    rw [add_sub_cancel_right, inv_mul_cancel₀ (by positivity), one_smul]
def SupportedRightIdeal (p : I n → I n → Prop) : Submodule ℝ (U𝔤 n) :=
  Submodule.span ℝ {x | ∃ (Y : 𝔤 n) (u : _), (∀ a b, Y.val a b ≠ 0 → p a b) ∧ x = io Y * u}
def tr (Y : 𝔤 n) : 𝔤 n := ⟨Y.valᵀ, mem_g.2 (by rw [g_eq']; simp)⟩
theorem hc_inj (wt : I n → ℤ) {p} (hp : ∀ a b, p a b → wt a < wt b) {z : U𝔤 n} (h : z ∈ SupportedRightIdeal p)
    (c : ∀ Y : 𝔤 n, (∀ a b, Y.val a b ≠ 0 → p b a) → io Y * z = z * io Y) : z = 0 := by
  refine IsKilledByGradedReps.zero (wt := wt) fun κ _ _ φ w g => by_contra fun ne => ?_
  obtain ⟨x, hx, mx⟩ := Finset.exists_max_image (Finset.univ.filter fun x => ∃ y, φ z y x ≠ 0) w (by
    by_contra q; refine ne ?_; ext y x; by_contra s; exact q ⟨x, by simpa using ⟨y, s⟩⟩)
  have key : ∀ u ∈ SupportedRightIdeal p, ∀ y, ((φ u)ᵀ * φ z) y x = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨Y, v, s, rfl⟩ := hu
      intro y
      rw [map_mul, transpose_mul, ← g.1 Y (tr Y) rfl, Matrix.mul_assoc, ← map_mul, c (tr Y) (fun a b => s b a),
        map_mul, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases k : φ (io (tr Y)) t x = 0
      · rw [k, mul_zero]
      have := g.2 (tr Y) (fun a b e => hp _ _ (s b a e)) t x k
      rw [mul_apply, Finset.sum_eq_zero fun r _ => ?_, zero_mul]
      by_contra q
      have := mx t (by simpa using ⟨r, right_ne_zero_of_mul q⟩)
      omega
    | zero => simp
    | add a b _ _ ha hb => intro y; simp [Matrix.add_mul, ha y, hb y]
    | smul a b _ hb => intro y; simp [hb y]
  obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hx).2
  have := key z h x
  simp only [mul_apply, transpose_apply] at this
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _] at this
  exact hy (mul_self_eq_zero.1 (this y (Finset.mem_univ _)))
end LocalHarmonicAnalysis.Hs
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open AutomorphicRepresentationsGL.Sp
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-simp] Fintype.sum_sum_type
variable {n : ℕ}
abbrev EnvelopingMatrix (n : ℕ) := Matrix (I n) (I n) (U𝔤 n)
abbrev e (a b : I n) : M n := single a b 1
def IsSwapAntisymmetric (ν : I n → ℤ) : Prop := ∀ a, ν a.swap = -ν a
def sg : I n → ℝ := Sum.elim (fun _ => 1) fun _ => -1
theorem pi_e (c a d f : I n) : (pi (e c a)).val d f = (if c = d ∧ a = f then 1 else 0) -
    if a.swap = d ∧ c.swap = f then sg a * sg c else 0 := by
  rw [pi_val, transpose_single, Matrix.add_apply, e, single_apply, sub_eq_add_neg]; congr 1
  rcases c with c | c <;> rcases a with a | a <;> rcases d with d | d <;> rcases f with f | f <;>
    simp [mul_apply, single_apply, J, sg, one_apply, ite_and, Fintype.sum_sum_type, eq_comm] <;>
    split_ifs <;> simp
theorem pi_e_ne {c a d f : I n} (h : (pi (e c a)).val d f ≠ 0) : (c = d ∧ a = f) ∨ (a.swap = d ∧ c.swap = f) := by
  rw [pi_e] at h; by_contra q; push Not at q; rw [if_neg (by tauto), if_neg (by tauto)] at h; simp at h
theorem pi_e_wt {ν : I n → ℤ} (s : IsSwapAntisymmetric ν) {c a d f : I n} (h : (pi (e c a)).val d f ≠ 0) : ν d - ν f = ν c - ν a := by
  rcases pi_e_ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [s, s]; ring
def PartialCasimirSum {W : Type} [AddCommGroup W] [Module ℝ W] (q : I n → I n → Prop) (B : M n →ₗ[ℝ] M n →ₗ[ℝ] W) : W :=
  ∑ a, ∑ c, if q a c then B (e a c) (e c a) else 0
theorem mul_e (Z : M n) (a c) : Z * e a c = ∑ d, Z d a • e d c := by
  ext x y; simp [mul_apply, single_apply, Matrix.sum_apply, ite_and, eq_comm]
theorem e_mul (Z : M n) (a c) : e a c * Z = ∑ d, Z c d • e a d := by
  ext x y; simp [mul_apply, single_apply, Matrix.sum_apply, ite_and, eq_comm]
theorem partialCasimir_sum_commutator_eq_zero {W : Type} [AddCommGroup W] [Module ℝ W] {q : I n → I n → Prop} (B : M n →ₗ[ℝ] M n →ₗ[ℝ] W) (Z : M n)
    (h : ∀ a d, Z a d ≠ 0 → ∀ c, (q a c ↔ q d c) ∧ (q c a ↔ q c d)) :
    ∑ a, ∑ c, (if q a c then B (Z * e a c - e a c * Z) (e c a) + B (e a c) (Z * e c a - e c a * Z) else 0) = 0 := by
  have k : ∀ a c, (if q a c then B (Z * e a c - e a c * Z) (e c a) + B (e a c) (Z * e c a - e c a * Z) else 0) =
      (∑ d, if q a c then Z d a • B (e d c) (e c a) else 0) - (∑ d, if q a c then Z c d • B (e a d) (e c a) else 0) +
      ((∑ d, if q a c then Z d c • B (e a c) (e d a) else 0) - ∑ d, if q a c then Z a d • B (e a c) (e c d) else 0) :=
    fun a c => by split_ifs <;> simp [mul_e, e_mul, map_sum, LinearMap.sum_apply, -smul_single]
  simp only [k, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have k1 : (∑ a, ∑ c, ∑ d, if q a c then Z d a • B (e d c) (e c a) else 0) =
      ∑ a, ∑ c, ∑ d, if q a c then Z a d • B (e a c) (e c d) else 0 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases z : Z a d = 0
    · simp [z]
    · simp [(h a d z c).1]
  have k2 : (∑ a, ∑ c, ∑ d, if q a c then Z c d • B (e a d) (e c a) else 0) =
      ∑ a, ∑ c, ∑ d, if q a c then Z d c • B (e a c) (e d a) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases z : Z d c = 0
    · simp [z]
    · simp [(h d c z a).2]
  rw [k1, k2]; abel
def EnvelopingProductForm : M n →ₗ[ℝ] M n →ₗ[ℝ] EnvelopingMatrix n := LinearMap.mk₂ ℝ (fun x y => up x * sc (j y)) (by simp [add_mul])
  (by simp) (fun _ _ _ => by rw [map_add, sc_add, mul_add])
  (fun _ _ _ => by rw [map_smul, sc_smul, mul_smul_comm])
def EnvelopingCommutatorForm (N : EnvelopingMatrix n) : M n →ₗ[ℝ] M n →ₗ[ℝ] EnvelopingMatrix n :=
  LinearMap.mk₂ ℝ (fun x y => up x * (N * up (pi y).val - up (pi y).val * N)) (by simp [add_mul])
  (by simp) (fun x y z => by
    rw [map_add, show (pi y + pi z).val = (pi y).val + (pi z).val from rfl, map_add]; noncomm_ring)
  (fun c x y => by
    rw [map_smul, show (c • pi y).val = c • (pi y).val from rfl, map_smul]; simp [mul_sub, smul_sub])
def E (q : I n → I n → Prop) : EnvelopingMatrix n := PartialCasimirSum q EnvelopingProductForm
def Lam (q : I n → I n → Prop) (N : EnvelopingMatrix n) : EnvelopingMatrix n := PartialCasimirSum q (EnvelopingCommutatorForm N)
theorem up_e (a' c a b : I n) (X : EnvelopingMatrix n) : (up (e a' c) * X) a b = if a' = a then X c b else 0 := by
  rw [up_mul]; simp [single_apply, ite_and]
theorem partialCasimirSum_apply (q : I n → I n → Prop) (B : M n →ₗ[ℝ] M n →ₗ[ℝ] EnvelopingMatrix n) (X : I n → I n → EnvelopingMatrix n)
    (h : ∀ a c, B (e a c) (e c a) = up (e a c) * X a c) (a b) : PartialCasimirSum q B a b = ∑ c, if q a c then X a c c b else 0 := by
  rw [PartialCasimirSum, Matrix.sum_apply, Finset.sum_eq_single a, Matrix.sum_apply]
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [h, up_e]
  · intro a' _ ne
    rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> simp [h, up_e, ne]
  · simp
theorem E_apply (q : I n → I n → Prop) (a b) : E q a b = if q a b then j (e b a) else 0 := by
  rw [E, partialCasimirSum_apply q EnvelopingProductForm (fun a c => sc (j (e c a))) fun _ _ => rfl, Finset.sum_eq_single b] <;>
    simp +contextual
theorem Lam_apply (q : I n → I n → Prop) (N a b) : Lam q N a b =
    ∑ c, if q a c then (N * up (pi (e c a)).val - up (pi (e c a)).val * N) c b else 0 :=
  partialCasimirSum_apply q (EnvelopingCommutatorForm N) _ (fun _ _ => rfl) a b
def CommutesWithCoproduct (Z : 𝔤 n) (N : EnvelopingMatrix n) : Prop := dl Z * N = N * dl Z
theorem ad_up (Z : 𝔤 n) (x : M n) : dl Z * up x = up x * dl Z + up (Z.val * x - x * Z.val) := by
  simp only [dl, map_sub, map_mul, mul_add, add_mul, up_sc]; abel
theorem ad_sc (Z : 𝔤 n) (y : M n) : dl Z * sc (j y) = sc (j y) * dl Z + sc (j (Z.val * y - y * Z.val)) := by
  rw [← incl_commutator_projected_matrix, sub_eq_add_neg, ← neg_one_smul ℝ (j y * io Z), sc_add, sc_smul]
  simp only [dl, mul_add, add_mul, up_sc, sc_mul, neg_smul, one_smul]; abel
theorem cm_casimir_of_invariant {q : I n → I n → Prop} (B : M n →ₗ[ℝ] M n →ₗ[ℝ] EnvelopingMatrix n) (Z : 𝔤 n)
    (h : ∀ a d, Z.val a d ≠ 0 → ∀ c, (q a c ↔ q d c) ∧ (q c a ↔ q c d))
    (b : ∀ x y, dl Z * B x y - B x y * dl Z = B (Z.val * x - x * Z.val) y + B x (Z.val * y - y * Z.val)) :
    CommutesWithCoproduct Z (PartialCasimirSum q B) := by
  rw [CommutesWithCoproduct, ← sub_eq_zero, ← partialCasimir_sum_commutator_eq_zero B Z.val h]
  simp only [PartialCasimirSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← b]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
theorem cm_E {q : I n → I n → Prop} (Z : 𝔤 n)
    (h : ∀ a d, Z.val a d ≠ 0 → ∀ c, (q a c ↔ q d c) ∧ (q c a ↔ q c d)) : CommutesWithCoproduct Z (E q) :=
  cm_casimir_of_invariant _ Z h fun x y => by
    simp only [EnvelopingProductForm, LinearMap.mk₂_apply]
    rw [← mul_assoc, ad_up, add_mul, mul_assoc, ad_sc]; noncomm_ring
theorem cm_Lam {q : I n → I n → Prop} (Z : 𝔤 n)
    (h : ∀ a d, Z.val a d ≠ 0 → ∀ c, (q a c ↔ q d c) ∧ (q c a ↔ q c d)) {N} (c : CommutesWithCoproduct Z N) : CommutesWithCoproduct Z (Lam q N) :=
  cm_casimir_of_invariant _ Z h fun x y => by
    simp only [EnvelopingCommutatorForm, LinearMap.mk₂_apply]
    rw [symplecticProjection_commutator, show ⁅Z, pi y⁆.val = Z.val * (pi y).val - (pi y).val * Z.val from rfl,
      ← sub_eq_iff_eq_add'.2 (ad_up Z x), ← sub_eq_iff_eq_add'.2 (ad_up Z (pi y).val)]
    unfold CommutesWithCoproduct at c
    generalize up x = X, up (pi y).val = Y, dl Z = D at c ⊢
    have : X * (N * (D * Y)) = X * (D * (N * Y)) := by rw [← mul_assoc N, ← c, mul_assoc]
    have h2 : X * (Y * (N * D)) = X * (Y * (D * N)) := by rw [c]
    simp only [mul_sub, sub_mul, mul_assoc, this, h2]; abel
def EnvelopingMatrixSequence (qE qL : I n → I n → Prop) : ℕ → EnvelopingMatrix n
  | 0 => 1
  | k + 1 => -(E qE * EnvelopingMatrixSequence qE qL k + Lam qL (EnvelopingMatrixSequence qE qL k) + (n : ℝ) • EnvelopingMatrixSequence qE qL k)
theorem cm_Sq {qE qL : I n → I n → Prop} (Z : 𝔤 n)
    (h : ∀ a d, Z.val a d ≠ 0 → ∀ c, (qE a c ↔ qE d c) ∧ (qE c a ↔ qE c d))
    (h' : ∀ a d, Z.val a d ≠ 0 → ∀ c, (qL a c ↔ qL d c) ∧ (qL c a ↔ qL c d)) (k) : CommutesWithCoproduct Z (EnvelopingMatrixSequence qE qL k) := by
  induction k with
  | zero => simp [CommutesWithCoproduct, EnvelopingMatrixSequence]
  | succ k ih =>
    have a := cm_E Z h
    have b := cm_Lam Z h' ih
    unfold CommutesWithCoproduct at *
    simp only [EnvelopingMatrixSequence, mul_neg, neg_mul, mul_add, add_mul, b, mul_smul_comm, smul_mul_assoc, ih]
    rw [← mul_assoc, a, mul_assoc, ih, mul_assoc]
theorem CommutesWithCoproduct.trace {Z : 𝔤 n} {N} (h : CommutesWithCoproduct Z N) : io Z * trace N = trace N * io Z := by
  have := congrArg Matrix.trace h
  simp only [dl, mul_add, add_mul, trace_add] at this
  have k : Matrix.trace (up Z.val * N) = Matrix.trace (N * up Z.val) := by
    simp only [Matrix.trace, diag, up_mul, mul_up]; exact Finset.sum_comm
  rw [k] at this
  simpa [Matrix.trace, Finset.mul_sum, Finset.sum_mul] using add_left_cancel this
def HasGradedEntriesIn (ν : I n → ℤ) (R : ℤ → Prop) (N : Submodule ℝ (U𝔤 n)) (D : EnvelopingMatrix n) : Prop := ∀ a b, R (ν a - ν b) → D a b ∈ N
theorem HasGradedEntriesIn.term {ν R N} {D : EnvelopingMatrix n} (s : IsSwapAntisymmetric ν) (h : HasGradedEntriesIn ν R N D) {a b} (r : R (ν a - ν b)) (c) :
    (D * up (pi (e c a)).val - up (pi (e c a)).val * D) c b ∈ N := by
  rw [Matrix.sub_apply, mul_up, up_mul]
  refine sub_mem (N.sum_mem fun d _ => ?_) (N.sum_mem fun d _ => ?_)
  · by_cases z : (pi (e c a)).val d b = 0
    · simp [z]
    exact N.smul_mem _ (h _ _ (by have := pi_e_wt s z; convert r using 1; omega))
  · by_cases z : (pi (e c a)).val c d = 0
    · simp [z]
    exact N.smul_mem _ (h _ _ (by have := pi_e_wt s z; convert r using 1; omega))
theorem HasGradedEntriesIn.lam {ν R N} {D : EnvelopingMatrix n} (s : IsSwapAntisymmetric ν) (h : HasGradedEntriesIn ν R N D) (q) : HasGradedEntriesIn ν R N (Lam q D) := fun a b r => by
  rw [Lam_apply]; refine N.sum_mem fun c _ => ?_
  split_ifs; exacts [h.term s r c, zero_mem _]
theorem supportedRightIdeal_mul_mem {p} {x : U𝔤 n} (h : x ∈ SupportedRightIdeal p) (y) : x * y ∈ SupportedRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu => obtain ⟨Y, v, s, rfl⟩ := hu; exact Submodule.subset_span ⟨Y, v * y, s, mul_assoc ..⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb
theorem incl_mul_mem_supportedRightIdeal {p : I n → I n → Prop} (Z : 𝔤 n) (z : ∀ a d, Z.val a d ≠ 0 → ∀ c, (p d c → p a c) ∧ (p c a → p c d))
    {x : U𝔤 n} (h : x ∈ SupportedRightIdeal p) : io Z * x ∈ SupportedRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨Y, v, s, rfl⟩ := hu
    rw [show io Z * (io Y * v) = io Y * (io Z * v) + io ⁅Z, Y⁆ * v by rw [← incl_commutator_eq_incl_lie]; noncomm_ring]
    refine add_mem (Submodule.subset_span ⟨Y, _, s, rfl⟩) (Submodule.subset_span ⟨_, v, fun a b h => ?_, rfl⟩)
    by_contra q
    refine h (show (Z.val * Y.val - Y.val * Z.val) a b = 0 from ?_)
    rw [Matrix.sub_apply, mul_apply, mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · exact fun d _ => by_contra fun t => q ((z _ _ (right_ne_zero_of_mul t) a).2 (s _ _ (left_ne_zero_of_mul t)))
    · exact fun d _ => by_contra fun t => q ((z _ _ (left_ne_zero_of_mul t) b).1 (s _ _ (right_ne_zero_of_mul t)))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
theorem bd_Sq {ν : I n → ℤ} (s : IsSwapAntisymmetric ν) {qE : I n → I n → Prop} (h : ∀ a c, qE a c → ν a = ν c) (qL k) :
    HasGradedEntriesIn ν (· ≠ 0) ⊥ (EnvelopingMatrixSequence qE qL k) := by
  induction k with
  | zero => intro a b r; simp [EnvelopingMatrixSequence, one_apply]; rintro rfl; simp at r
  | succ k ih =>
    intro a b r
    refine neg_mem (add_mem (add_mem ?_ (ih.lam s qL a b r)) (Submodule.smul_mem _ _ (ih a b r)))
    rw [mul_apply]; refine Submodule.sum_mem _ fun c _ => ?_
    rw [E_apply]; split_ifs with q
    · rw [(Submodule.mem_bot ℝ).1 (ih c b (by rwa [← h _ _ q]))]; simp
    · simp
theorem red {τ ν : I n → ℤ} (st : IsSwapAntisymmetric τ) (s : IsSwapAntisymmetric ν) {qE qL qE' qL' : I n → I n → Prop} (r : ℤ → ℤ → Prop)
    (h1 : ∀ a c, qE a c ↔ τ a = τ c) (h2 : ∀ a c, qL a c ↔ r (τ a) (τ c)) (h3 : ∀ x, ¬r x x)
    (h4 : ∀ a c, qE' a c ↔ τ a = τ c ∧ ν a = ν c) (h5 : ∀ a c, qL' a c ↔ (τ a = τ c ∧ ν a < ν c) ∨ qL a c) (k) :
    HasGradedEntriesIn ν (0 ≤ ·) (SupportedRightIdeal fun a b => τ a = τ b ∧ ν a < ν b) (EnvelopingMatrixSequence qE qL k - EnvelopingMatrixSequence qE' qL' k) := by
  induction k with
  | zero => intro a b _; simp [EnvelopingMatrixSequence]
  | succ k ih =>
    intro a b hr
    have bd := bd_Sq s (fun a c q => ((h4 a c).1 q).2) qL' k
    have cm := fun (Z : 𝔤 n) (z : ∀ a d, Z.val a d ≠ 0 → τ a = τ d) => cm_Sq (qE := qE) (qL := qL) Z
      (fun a d t c => by simp [h1, z a d t]) (fun a d t c => by simp [h2, z a d t]) k
    simp only [EnvelopingMatrixSequence]
    generalize EnvelopingMatrixSequence qE qL k = S, EnvelopingMatrixSequence qE' qL' k = S' at ih bd cm ⊢
    rw [show ∀ A B C A' B' : EnvelopingMatrix n, -(A + B + (n : ℝ) • S) - -(A' + B' + (n : ℝ) • S') =
      -((A + B - A' - B') + (n : ℝ) • (S - S')) from fun _ _ _ _ _ => by rw [smul_sub]; abel]
    swap; · exact 0
    refine neg_mem (add_mem ?_ (Submodule.smul_mem _ _ (ih a b hr)))
    simp only [Matrix.sub_apply, Matrix.add_apply, Lam_apply, mul_apply (M := E _), E_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun c _ => ?_
    have t := ih.term s hr c
    simp only [sub_mul, mul_sub, Matrix.sub_apply] at t
    have w := fun d f => pi_e_wt st (c := c) (a := a) (d := d) (f := f)
    have w' := fun d f => pi_e_wt s (c := c) (a := a) (d := d) (f := f)
    by_cases q : τ a = τ c
    swap
    · simp only [h1, h4, h5, q, false_and, false_or, if_false, zero_mul, zero_add, sub_zero]
      split_ifs
      · convert t using 1; abel
      · simp
    have q' : ¬qL a c := by rw [h2, q]; exact h3 _
    simp only [h1, h4, h5, q, q', true_and, or_false, if_true, if_false, add_zero]
    rcases lt_trichotomy (ν a) (ν c) with l | l | l
    · have c1 := congrFun₂ (cm (pi (e c a)) fun d f z => by have := w d f z; omega) c b
      simp only [dl, mul_add, add_mul, Matrix.add_apply, diagonal_mul, mul_diagonal] at c1
      have c2 := ih c b (by omega)
      rw [Matrix.sub_apply, (Submodule.mem_bot ℝ).1 (bd c b (by omega)), sub_zero] at c2
      simp only [l, l.ne, if_true, if_false, zero_mul, sub_zero]
      convert add_mem t (supportedRightIdeal_mul_mem c2 (io (pi (e c a)))) using 1
      rw [j_eq, eq_sub_of_add_eq' c1]; abel
    · simp only [l, lt_irrefl, if_true, if_false, sub_zero, ← mul_sub]
      exact incl_mul_mem_supportedRightIdeal _ (fun d f z x => by have := w d f z; have := w' d f z; omega) (ih c b (by omega))
    · simp only [l.ne', l.not_gt, if_false, zero_mul, sub_zero]
      exact Submodule.subset_span ⟨_, _, fun d f z => by have := w d f z; have := w' d f z; omega, rfl⟩
end LocalHarmonicAnalysis.Hs
end
end
section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open SymplecticTransfer
variable {n : ℕ}
abbrev R (n : ℕ) := MvPolynomial (Fin n) ℝ
def xx : I n → R n := Sum.elim MvPolynomial.X fun i => -MvPolynomial.X i
def cf (a c : I n) : ℝ := if wtB n a < wtB n c then 1 + if c = a.swap then 1 else 0 else 0
def sp : ℕ → I n → R n
  | 0 => fun _ => 1
  | k + 1 => fun a => -(xx a * sp k a + ∑ c, cf a c • sp k c)
def Lo (n m : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < m
theorem Lo_succ (j : Fin n) : Lo n (j + 1) = insert j (Lo n j) := by ext i; simp [Lo, Fin.ext_iff]; omega
theorem Lo_not (j : Fin n) : j ∉ Lo n j := by simp [Lo]
theorem Lo_succ' (j : Fin n) : (Lo n j)ᶜ = insert j (Lo n (j + 1))ᶜ := by ext i; simp [Lo, Fin.ext_iff]; omega
theorem Lo_not' (j : Fin n) : j ∉ (Lo n (j + 1))ᶜ := by simp [Lo]
theorem Lo_top : Lo n n = univ := by ext i; simp [Lo]
theorem Lo_zero : Lo n 0 = ∅ := by ext i; simp [Lo]
theorem sum_recursionCoeff_inl_smul {W : Type} [AddCommGroup W] [Module ℝ W] (f : I n → W) (j : Fin n) :
    ∑ c, cf (.inl j) c • f c = ∑ i ∈ Lo n j, f (.inl i) := by
  rw [Fintype.sum_sum_type, Lo, sum_filter, sum_eq_zero (f := fun i => cf (.inl j) (.inr i) • f (.inr i)), add_zero]
  · exact sum_congr rfl fun i _ => by simp [cf, wtB]
  · intro i _
    have := i.2; have := j.2
    rw [cf, if_neg (by simp only [wtB, Sum.elim_inl, Sum.elim_inr]; omega), zero_smul]
theorem sum_recursionCoeff_inr_smul {W : Type} [AddCommGroup W] [Module ℝ W] (f : I n → W) (j : Fin n) :
    ∑ c, cf (.inr j) c • f c = ∑ i, f (.inl i) + f (.inl j) + ∑ i ∈ (Lo n (j + 1))ᶜ, f (.inr i) := by
  rw [Fintype.sum_sum_type]; congr 1
  · rw [sum_congr rfl (g := fun i => f (.inl i) + if i = j then f (.inl i) else 0), sum_add_distrib]
    · simp
    intro i _
    have := i.2; have := j.2
    rw [cf, if_pos (by simp only [wtB, Sum.elim_inl, Sum.elim_inr]; omega)]
    simp [add_smul]
  · rw [Lo, compl_filter, sum_filter]
    exact sum_congr rfl fun i _ => by simp [cf, wtB]
theorem perelomov_popov_product_identity {A : Type} [CommRing A] (t : A) (x α β : Fin n → A)
    (ha : ∀ j, (1 + t * x j) * α j = 1 - t * ∑ i ∈ Lo n j, α i)
    (hb : ∀ j, (1 - t * x j) * β j = 1 - t * (∑ i, α i + α j + ∑ i ∈ (Lo n (j + 1))ᶜ, β i)) :
    ((2 - 2 * t) - (2 - t) * t * ∑ i, (α i + β i)) * ∏ i, (1 - t ^ 2 * x i ^ 2) =
      (2 - 2 * t) * ∏ i, ((1 - t) ^ 2 - t ^ 2 * x i ^ 2) := by
  let P := fun m => 1 - t * ∑ i ∈ Lo n m, α i
  let W := fun m => (2 - 2 * t) * P m - (2 - t) * t * ∑ i ∈ (Lo n m)ᶜ, (α i + β i)
  have key : ∀ m ≤ n, W 0 * ∏ i ∈ Lo n m, (1 - t * x i) = (∏ i ∈ Lo n m, (1 - t - t * x i)) * W m ∧
      P m * ∏ i ∈ Lo n m, (1 + t * x i) = ∏ i ∈ Lo n m, (1 - t + t * x i) := fun m hm => by
    induction m with
    | zero => simp [Lo_zero, P]
    | succ m ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j, rfl⟩ : ∃ j : Fin n, m = j := ⟨⟨m, hm⟩, rfl⟩
      have a := ha j
      have b := hb j
      rw [← sum_add_sum_compl (Lo n j), Lo_succ', sum_insert (Lo_not' j)] at b
      simp only [W, P, sum_add_distrib, Lo_succ' j, sum_insert (Lo_not' j)] at i1 i2 ⊢
      simp only [Lo_succ, sum_insert (Lo_not j), prod_insert (Lo_not j)]
      rw [← Lo_succ]
      generalize ∏ i ∈ Lo n j, (1 - t - t * x i) = Q at i1 ⊢
      refine ⟨?_, ?_⟩
      · linear_combination (1 - t * x j) * i1 - Q * (2 - t) * t * b + Q * t * t * a
      · linear_combination (1 - t + t * x j) * i2 - t * (∏ i ∈ Lo n j, (1 + t * x i)) * a
  obtain ⟨k1, k2⟩ := key n le_rfl
  simp only [W, P, Lo_top, Lo_zero, compl_univ, compl_empty, sum_empty] at k1 k2
  rw [prod_congr rfl (g := fun i => (1 - t * x i) * (1 + t * x i)) fun i _ => by ring,
    prod_congr rfl (f := fun i => (1 - t) ^ 2 - t ^ 2 * x i ^ 2) (g := fun i => (1 - t - t * x i) * (1 - t + t * x i))
      fun i _ => by ring, prod_mul_distrib, prod_mul_distrib]
  linear_combination (∏ i, (1 + t * x i)) * k1 + (2 - 2 * t) * (∏ i, (1 - t - t * x i)) * k2
section
open PowerSeries
def rs (a : I n) : (R n)⟦X⟧ := mk fun k => sp k a
theorem generatingSeries_recursion (a : I n) : (1 + X * C (xx a)) * rs a = 1 - X * ∑ c, cf a c • rs c := by
  ext1 k
  rw [add_mul, mul_assoc]
  cases k with
  | zero => simp [rs, sp]
  | succ k => simp [rs, sp, coeff_succ_X_mul, coeff_one]
def ε (n k : ℕ) : R n := (-1) ^ k * MvPolynomial.expand 2 (MvPolynomial.esymm (Fin n) ℝ k)
theorem prod_eq (a : (R n)⟦X⟧) : ∏ i : Fin n, (a - X ^ 2 * C (MvPolynomial.X i) ^ 2) =
    ∑ k ∈ range (n + 1), C (ε n k) * (X ^ (2 * k) * a ^ (n - k)) := by
  rw [prod_congr rfl (g := fun i => (-1 * X ^ 2) * C (MvPolynomial.X i ^ 2) + a) fun i _ => by rw [map_pow]; ring,
    prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  simp only [ε, MvPolynomial.esymm, map_sum, map_mul, map_prod, MvPolynomial.expand_X, mul_sum, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_univ_sdiff, Fintype.card_fin, (mem_powersetCard.1 hs).2]
  simp only [map_pow, map_neg, map_one, mul_pow, ← pow_mul]; ring
theorem ε_mem (S : Subalgebra ℝ (R n)) (h : ∀ k, ∑ a, sp k a ∈ S) : ∀ m ≤ n, ε n m ∈ S := by
  let PP := (PowerSeries.map S.val.toRingHom).range
  have mem : ∀ f, f ∈ PP ↔ ∀ k, coeff k f ∈ S := fun f =>
    ⟨by rintro ⟨g, rfl⟩ k; simp, fun h => ⟨mk fun k => ⟨_, h k⟩, by ext1 k; simp⟩⟩
  have hX : X ∈ PP := ⟨X, map_X _⟩
  have pp := perelomov_popov_product_identity (n := n) X (fun i => C (MvPolynomial.X i)) (fun i => rs (.inl i)) (fun i => rs (.inr i))
    (fun j => by rw [← sum_recursionCoeff_inl_smul]; exact generatingSeries_recursion (.inl j))
    (fun j => by rw [← sum_recursionCoeff_inr_smul, ← generatingSeries_recursion (.inr j)]; simp only [xx, Sum.elim_inr, map_neg, mul_neg, sub_eq_add_neg])
  have hΓ : ∑ i : Fin n, (rs (.inl i) + rs (.inr i)) ∈ PP := (mem _).2 fun k => by
    simpa [rs, sum_add_distrib] using h k
  generalize ∑ i : Fin n, (rs (.inl i) + rs (.inr i)) = Γ at pp hΓ
  let u : (R n)⟦X⟧ := C (MvPolynomial.C (2⁻¹ : ℝ)) * PowerSeries.mk 1
  have hu : u * (2 - 2 * X) = 1 := by
    have : (C (MvPolynomial.C (2⁻¹ : ℝ)) : (R n)⟦X⟧) * 2 = 1 := by
      rw [← map_ofNat (C (R := R n)), ← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ℝ)), ← map_mul, ← map_mul]; simp
    linear_combination (PowerSeries.mk 1 * (1 - X)) * this + mk_one_mul_one_sub_eq_one (R n)
  have hu' : u ∈ PP := mul_mem ((mem _).2 fun k => by
    rw [coeff_C]; split_ifs; exacts [S.algebraMap_mem _, zero_mem _]) ((mem _).2 fun k => by simp)
  have two : (2 : (R n)⟦X⟧) ∈ PP := ofNat_mem _ 2
  set G := 1 - X * (u * (2 - X) * Γ) with hG
  have gP : G ∈ PP := sub_mem (one_mem _) (mul_mem hX (mul_mem (mul_mem hu' (sub_mem two hX)) hΓ))
  have e : ∑ k ∈ range (n + 1), C (ε n k) * (X ^ (2 * k) * (G - (1 - X) ^ (2 * (n - k)))) = 0 := by
    have a := prod_eq (n := n) 1
    have b := prod_eq (n := n) ((1 - X) ^ 2)
    simp only [one_pow, mul_one, ← pow_mul] at a b
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul] at b ⊢
    rw [← a, ← b, hG]
    linear_combination u * pp + (∏ i : Fin n, ((1 - X) ^ 2 - X ^ 2 * C (MvPolynomial.X i) ^ 2) -
      ∏ i : Fin n, (1 - X ^ 2 * C (MvPolynomial.X i) ^ 2) : (R n)⟦X⟧) * hu
  clear_value G
  have c1 : ∀ k : ℕ, coeff 1 (G - (1 - X) ^ k) = coeff 1 G + k := fun k => by
    simp [coeff_one_pow, coeff_one, coeff_X]
  have key : ∀ m ≤ n, ε n m * (coeff 1 G + (2 * (n - m) : ℕ)) +
      ∑ k ∈ range m, ε n k * coeff (2 * m + 1 - 2 * k) (G - (1 - X) ^ (2 * (n - k))) = 0 := fun m hm => by
    have := congrArg (coeff (2 * m + 1)) e
    rw [map_sum, map_zero, ← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega), sum_range_succ,
      sum_eq_zero (s := Ico _ _) fun k hk => by
        rw [coeff_C_mul, coeff_X_pow_mul', if_neg (by have := (mem_Ico.1 hk).1; omega), mul_zero],
      add_zero, add_comm, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show 2 * m + 1 - 2 * m = 1 by omega, c1] at this
    rw [← this]; congr 1
    exact sum_congr rfl fun k hk => by rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by have := mem_range.1 hk; omega)]
  have k0 := key 0 (by omega)
  have e0 : ε n 0 = 1 := by simp [ε]
  simp only [e0, one_mul, range_zero, sum_empty, add_zero] at k0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | m
    · rw [e0]; exact one_mem _
    have k := key _ hm
    have : ∑ k ∈ range (m + 1), ε n k * coeff (2 * (m + 1) + 1 - 2 * k) (G - (1 - X) ^ (2 * (n - k))) ∈ S :=
      sum_mem fun k hk => mul_mem (ih k (mem_range.1 hk) (by have := mem_range.1 hk; omega))
        ((mem _).1 (sub_mem gP (pow_mem (sub_mem (one_mem _) hX) _)) _)
    generalize ∑ k ∈ range (m + 1), ε n k * coeff (2 * (m + 1) + 1 - 2 * k) (G - (1 - X) ^ (2 * (n - k))) = s at k this
    have e3 : s = (2 * (m + 1) : ℝ) • ε n (m + 1) := by
      rw [Algebra.smul_def]
      push_cast [Nat.cast_sub hm, Nat.sub_zero] at k k0
      simp only [map_mul, map_add, map_one, map_natCast, map_ofNat]
      linear_combination k - ε n (m + 1) * k0
    have := S.smul_mem this (2 * (m + 1) : ℝ)⁻¹
    rwa [e3, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
end
abbrev WW (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → ℤˣ)
open MvPolynomial in
def act (w : WW n) : R n →ₐ[ℝ] R n := aeval fun i => MvPolynomial.C ((w.2 i : ℤ) : ℝ) * MvPolynomial.X (w.1 i)
open MvPolynomial in
theorem coeff_sc (c : Fin n → ℝ) (P : R n) (m : Fin n →₀ ℕ) : AddMonoidAlgebra.coeff
    (aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i : Fin n → R n) P) m = (∏ i, c i ^ m i) * AddMonoidAlgebra.coeff P m := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have : aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i : Fin n → R n) (MvPolynomial.monomial u a) =
        MvPolynomial.monomial u ((∏ i, c i ^ u i) * a) := by
      rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      simp [mul_pow, prod_mul_distrib]; ring
    rw [this, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h <;> simp [h]
  | add p q a b => rw [map_add, MvPolynomial.coeff_add, a, b, MvPolynomial.coeff_add, mul_add]
open MvPolynomial in
theorem inv_mem (S : Subalgebra ℝ (R n)) (h : ∀ k, ∑ a, sp k a ∈ S) (P : R n) (hP : ∀ w, act w P = P) : P ∈ S := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = MvPolynomial.expand 2 Q := by
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial (m.mapRange (· / 2) (by simp)) (P.coeff m), ?_⟩
    conv_lhs => rw [P.as_sum]
    rw [map_sum]; refine sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.expand_monomial]; congr 2; ext i
    have := coeff_sc (fun j => ((Function.update (1 : Fin n → ℤˣ) i (-1) j : ℤ) : ℝ)) P m
    erw [hP (1, Function.update 1 i (-1))] at this
    rw [prod_eq_single i (fun j _ ne => by simp [ne]) (by simp)] at this
    have e : ((-1 : ℝ)) ^ m i = 1 := by
      simpa [MvPolynomial.mem_support_iff.1 hm] using this
    have := (neg_one_pow_eq_one_iff_even (by norm_num)).1 e
    simp [Nat.mul_div_cancel' this.two_dvd]
  have : Q.IsSymmetric := fun p => MvPolynomial.expand_injective (n := 2) (by norm_num) (by
    rw [← MvPolynomial.rename_expand, show rename p = act (p, 1) from algHom_ext fun i => by simp [act], hP])
  obtain ⟨q, e⟩ := esymmAlgHom_surjective ℝ (σ := Fin n) (n := n) (by simp) ⟨Q, this⟩
  replace e := congrArg Subtype.val e
  rw [esymmAlgHom_apply] at e
  rw [show Q = _ from e.symm]
  clear e this hP
  induction q using MvPolynomial.induction_on with
  | C a => simpa using S.algebraMap_mem a
  | add p q a b => simpa using add_mem a b
  | mul_X p i a =>
    simp only [map_mul, aeval_X]
    refine mul_mem a ?_
    convert mul_mem (pow_mem (neg_mem (one_mem S)) (i + 1)) (ε_mem S h (i + 1) i.2) using 1
    rw [ε, ← mul_assoc, ← mul_pow]; simp
end LocalHarmonicAnalysis.Hs
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open AutomorphicRepresentationsGL.Sp SymplecticTransfer
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-simp] Fintype.sum_sum_type
variable {n : ℕ}
def dv (a d : I n) : ℝ := (if a = d then 1 else 0) - if a.swap = d then 1 else 0
theorem symplecticProjection_diagonal_matrixUnit (a : I n) : (pi (e a a)).val = diagonal (dv a) := by
  ext d f; rw [pi_e, diagonal_apply, dv]
  have : sg a * sg a = 1 := by cases a <;> simp [sg]
  by_cases h : d = f
  · simp [h, this]
  · rw [if_neg h, if_neg (by rintro ⟨rfl, rfl⟩; exact h rfl), if_neg (by rintro ⟨rfl, rfl⟩; exact h rfl), sub_zero]
def CartanGenerator (a : I n) : U𝔤 n := j (e a a)
theorem cartanGenerator_comm (a b : I n) : CartanGenerator a * CartanGenerator b = CartanGenerator b * CartanGenerator a := by
  rw [← sub_eq_zero, CartanGenerator, CartanGenerator, j_eq, j_eq, incl_commutator_eq_incl_lie, show ⁅pi (e a a), pi (e b b)⁆ = 0 from Subtype.ext (by
    show (pi _).val * (pi _).val - (pi _).val * (pi _).val = 0
    simp [symplecticProjection_diagonal_matrixUnit, mul_comm]), map_zero]
theorem Ha_inr_eq_neg_Ha_inl (i : Fin n) : CartanGenerator (.inr i) = -CartanGenerator (.inl i) := by
  rw [CartanGenerator, CartanGenerator, j_eq, j_eq, ← map_neg]; congr 1
  refine Subtype.ext (show (pi _).val = -(pi _).val from ?_)
  rw [symplecticProjection_diagonal_matrixUnit, symplecticProjection_diagonal_matrixUnit, diagonal_neg]; congr 1; funext d; simp only [dv, Sum.swap_inl, Sum.swap_inr, neg_sub]; congr
def CartanEnvelopingSubalgebra (n : ℕ) : Subalgebra ℝ (U𝔤 n) := Algebra.adjoin ℝ (Set.range CartanGenerator)
instance : IsMulCommutative (CartanEnvelopingSubalgebra n) := Algebra.isMulCommutative_adjoin ℝ (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact cartanGenerator_comm a b)
open scoped IsMulCommutative in
def ev : R n →ₐ[ℝ] U𝔤 n := (CartanEnvelopingSubalgebra n).val.comp (MvPolynomial.aeval fun i : Fin n =>
  (⟨CartanGenerator (.inl i), Algebra.subset_adjoin ⟨_, rfl⟩⟩ : CartanEnvelopingSubalgebra n) + algebraMap ℝ _ ((n : ℝ) - (i : ℕ)))
theorem ev_X (i : Fin n) : ev (MvPolynomial.X i) = CartanGenerator (.inl i) + algebraMap ℝ _ ((n : ℝ) - (i : ℕ)) := by
  simp [ev]
theorem eval_variable_eq_cartanGenerator_add (a : I n) : ev (xx a) = CartanGenerator a + algebraMap ℝ _ (wtB n a : ℝ) := by
  cases a <;> simp [xx, ev_X, wtB, Ha_inr_eq_neg_Ha_inl]; abel
theorem card_Lo (m : ℕ) (h : m ≤ n) : (Lo n m).card = m := by
  induction m with
  | zero => simp [Lo_zero]
  | succ m ih =>
    have := Lo_succ (⟨m, h⟩ : Fin n)
    rw [this, Finset.card_insert_of_notMem (Lo_not _), ih (by omega)]
theorem sum_recursionCoeff (a : I n) : ∑ c, cf a c = n - wtB n a := by
  rcases a with a | a
  · simpa [card_Lo _ a.2.le, wtB] using sum_recursionCoeff_inl_smul (fun _ => (1 : ℝ)) a
  · have := sum_recursionCoeff_inr_smul (fun _ => (1 : ℝ)) a
    simp [Finset.card_compl, card_Lo _ a.2, Nat.cast_sub a.2, wtB] at this ⊢
    rw [this]; ring
theorem asB : IsSwapAntisymmetric (wtB n) := fun a => by cases a <;> simp [wtB]
theorem borelWeight_injective₂ : Function.Injective (wtB n) := by
  rintro (a | a) (b | b) h <;> have := a.2 <;> have := b.2 <;> simp [wtB, Fin.ext_iff] at h ⊢ <;> omega
theorem Sq_diag (k) : EnvelopingMatrixSequence (fun a c : I n => a = c) (fun a c => wtB n a < wtB n c) k = diagonal fun a => ev (sp k a) := by
  induction k with
  | zero => simp [EnvelopingMatrixSequence, sp]
  | succ k ih =>
    rw [EnvelopingMatrixSequence, ih]; ext a b
    have L : Lam (fun a c => wtB n a < wtB n c) (diagonal fun a => ev (sp k a)) a b =
        if a = b then ∑ c, cf a c • (ev (sp k c) - ev (sp k a)) else 0 := by
      simp only [Lam_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, up_apply]
      split_ifs with h
      · subst h
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [cf]; split_ifs with q r
        · subst r; rw [pi_e]; cases a <;> simp [sg, Algebra.smul_def, mul_sub, mul_add, add_mul]
        · rw [pi_e]; simp [Ne.symm r]
        · simp
      · refine Finset.sum_eq_zero fun c _ => ?_
        have : (pi (e c a)).val c b = 0 := by_contra fun z => by
          rcases pi_e_ne z with ⟨-, q⟩ | ⟨rfl, q⟩
          · exact h q
          · exact h (by simpa using q)
        simp [this]
    simp only [Matrix.neg_apply, Matrix.add_apply, L, mul_diagonal, E_apply, Matrix.smul_apply, diagonal_apply]
    split_ifs with h
    · subst h
      simp only [sp, map_neg, map_add, map_mul, map_sum, map_smul, eval_variable_eq_cartanGenerator_add, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sum_recursionCoeff, add_mul, ← Algebra.smul_def, CartanGenerator]
      module
    · simp
def τa : U𝔤 n →ₐ[ℝ] (U𝔤 n)ᵐᵒᵖ := UniversalEnvelopingAlgebra.lift ℝ
  { toFun := fun Y => MulOpposite.op (io (tr Y))
    map_add' := fun X Y => by rw [← MulOpposite.op_add, ← map_add]; rfl
    map_smul' := fun c X => by rw [← MulOpposite.op_smul, ← map_smul]; rfl
    map_lie' := fun {X Y} => by
      rw [show tr ⁅X, Y⁆ = ⁅tr Y, tr X⁆ from Subtype.ext (by
        show (X.val * Y.val - Y.val * X.val)ᵀ = Y.valᵀ * X.valᵀ - X.valᵀ * Y.valᵀ
        simp), ← incl_commutator_eq_incl_lie]; rfl }
def τ : U𝔤 n →ₗ[ℝ] U𝔤 n := (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap ∘ₗ τa.toLinearMap
theorem τ_mul (x y : U𝔤 n) : τ (x * y) = τ y * τ x := by simp [τ]
theorem τ_alg (c : ℝ) : τ (algebraMap ℝ (U𝔤 n) c) = algebraMap ℝ _ c := by simp [τ]
theorem envelopingTranspose_incl (Y : 𝔤 n) : τ (io Y) = io (tr Y) := congrArg MulOpposite.unop (envelopingLift_incl _ Y)
theorem τ_e (a b : I n) : τ (j (e a b)) = j (e b a) := by
  rw [j_eq, envelopingTranspose_incl, j_eq]; congr 1; exact Subtype.ext (by rw [e, e, ← transpose_single a b, pi_tr]; rfl)
theorem τ_ev (P : R n) : τ (ev P) = ev P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, τ_alg]
  | add p q a b => simp [a, b]
  | mul_X p i a => rw [map_mul, τ_mul, a, ← map_mul, mul_comm, map_mul, ev_X, map_add, τ_alg, CartanGenerator, τ_e]
theorem Sq_zero (k) : EnvelopingMatrixSequence (fun _ _ : I n => True) (fun _ _ => False) k = (-(E (fun _ _ => True) + (n : ℝ) • 1)) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', ← ih, EnvelopingMatrixSequence]; simp [Lam, PartialCasimirSum, add_mul]
theorem τ_Sq (k) (a b : I n) : τ (EnvelopingMatrixSequence (fun _ _ => True) (fun _ _ => False) k a b) =
    EnvelopingMatrixSequence (fun _ _ => True) (fun _ _ => False) k b a := by
  simp only [Sq_zero]
  generalize hA : (-(E (fun _ _ => True) + (n : ℝ) • 1) : EnvelopingMatrix n) = A
  have h : ∀ a b, τ (A a b) = A b a := fun a b => by
    have := τ_alg (n := n) 1
    subst hA; simp only [Matrix.neg_apply, Matrix.add_apply, E_apply, if_true, Matrix.smul_apply, one_apply, map_neg,
      map_add, τ_e, map_smul, eq_comm (a := a)]
    split_ifs <;> simp_all
  induction k generalizing a b with
  | zero => have := τ_alg (n := n) 1; simp only [pow_zero, one_apply, eq_comm (a := a)]; split_ifs <;> simp_all
  | succ k ih => rw [pow_succ', mul_apply, map_sum, ← pow_succ', pow_succ, mul_apply]; simp [τ_mul, h, ih]
theorem harishChandraValue_of_sub_mem (lam : Fin n → ℕ) {z : U𝔤 n} {P : R n} (t : τ z = z) (h : z - ev P ∈ SupportedRightIdeal fun a b => wtB n a < wtB n b) :
    HarishChandraValue lam z (MvPolynomial.aeval (fun i => (lam i : ℝ)) P) := by
  unfold HarishChandraValue
  generalize hS : Submodule.span (U𝔤 n) (_ : Set (U𝔤 n)) = S
  have h1 : ∀ u ∈ SupportedRightIdeal fun a b => wtB n a < wtB n b, τ u ∈ S := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨Y, v, s, rfl⟩ := hu
      rw [τ_mul, envelopingTranspose_incl, ← hS]
      refine Submodule.smul_mem _ (τ v) (Submodule.subset_span (.inl ⟨tr Y, fun a b l => ?_, rfl⟩))
      have : Y.val b a = 0 := by_contra fun z => absurd (s _ _ z) (not_lt.2 l)
      simp [tr, this]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a b _ hb => rw [map_smul, Algebra.smul_def]; exact S.smul_mem _ hb
  have h2 : ∀ P : R n, ev P - algebraMap ℝ _ (MvPolynomial.aeval (fun i => (lam i : ℝ)) P) ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; simp
    | add p q a b => convert add_mem a b using 1; simp; abel
    | mul_X p i a =>
      have : ev (MvPolynomial.X i) - algebraMap ℝ _ (lam i : ℝ) ∈ S := by
        rw [← hS]
        refine Submodule.subset_span (.inr ⟨pi (e (.inl i) (.inl i)), Pi.single i 1, ?_, ?_⟩)
        · rw [symplecticProjection_diagonal_matrixUnit]; congr 1; funext d; cases d <;> simp [dv, Pi.single_apply, eq_comm]
        · simp [ev_X, Pi.single_apply, CartanGenerator, j_eq, io]; abel
      convert add_mem (S.smul_mem (ev p) this) (S.smul_mem (algebraMap ℝ _ (lam i : ℝ)) a) using 1
      simp only [map_mul, MvPolynomial.aeval_X, smul_eq_mul, mul_sub]
      rw [Algebra.commutes (lam i : ℝ), Algebra.commutes (lam i : ℝ)]; abel
  have := h1 _ h
  rw [map_sub, t, τ_ev] at this
  simpa using add_mem this (h2 P)
theorem mul_mem_supportedRightIdeal_of_commute {p} {m x : U𝔤 n} (c : ∀ Y : 𝔤 n, (∀ a b, Y.val a b ≠ 0 → p a b) → io Y * m = m * io Y)
    (h : x ∈ SupportedRightIdeal p) : m * x ∈ SupportedRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu => obtain ⟨Y, v, s, rfl⟩ := hu; exact Submodule.subset_span ⟨Y, m * v, s, by rw [← mul_assoc, ← c Y s, mul_assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
def CommutesWithLevi (ν : I n → ℤ) (m : U𝔤 n) : Prop := ∀ Z : 𝔤 n, (∀ a d, Z.val a d ≠ 0 → ν a = ν d) → io Z * m = m * io Z
def CentralImageSubalgebra (ν : I n → ℤ) : Subalgebra ℝ (R n) where
  carrier := {P | ∃ z m, z ∈ Subalgebra.center ℝ (U𝔤 n) ∧ τ z = z ∧ CommutesWithLevi ν m ∧ z - m ∈ SupportedRightIdeal (fun a b => ν a < ν b) ∧
    m - ev P ∈ SupportedRightIdeal fun a b => ν a = ν b ∧ wtB n a < wtB n b}
  algebraMap_mem' c := ⟨algebraMap ℝ _ c, algebraMap ℝ _ c, Subalgebra.algebraMap_mem _ c, τ_alg c,
    fun _ _ => (Algebra.commutes _ _).symm, by simp, by rw [AlgHom.commutes]; simp⟩
  add_mem' := by
    rintro P P' ⟨z, m, a1, a2, a3, a4, a5⟩ ⟨z', m', b1, b2, b3, b4, b5⟩
    exact ⟨z + z', m + m', add_mem a1 b1, by rw [map_add, a2, b2], fun Z h => by rw [mul_add, add_mul, a3 Z h, b3 Z h],
      by convert add_mem a4 b4 using 1; abel, by convert add_mem a5 b5 using 1; rw [map_add]; abel⟩
  mul_mem' := by
    rintro P P' ⟨z, m, a1, a2, a3, a4, a5⟩ ⟨z', m', b1, b2, b3, b4, b5⟩
    have c := Subalgebra.mem_center_iff.1 b1
    refine ⟨z * z', m' * m, mul_mem a1 b1, by rw [τ_mul, a2, b2, c],
      fun Z h => by rw [← mul_assoc, b3 Z h, mul_assoc, a3 Z h, mul_assoc], ?_, ?_⟩
    · convert add_mem (supportedRightIdeal_mul_mem a4 z') (supportedRightIdeal_mul_mem b4 m) using 1; rw [sub_mul, sub_mul, c m]; abel
    · convert add_mem (mul_mem_supportedRightIdeal_of_commute (fun Y s => b3 Y fun a d t => (s a d t).1) a5) (supportedRightIdeal_mul_mem b5 (ev P)) using 1
      rw [mul_comm P, map_mul]; noncomm_ring
theorem sum_mem_centralImageSubalgebra {ν : I n → ℤ} (s : IsSwapAntisymmetric ν) (mono : ∀ a b, ν a < ν b → wtB n a < wtB n b) (k) : ∑ a, sp k a ∈ CentralImageSubalgebra ν := by
  refine ⟨trace (EnvelopingMatrixSequence (fun _ _ => True) (fun _ _ => False) k), trace (EnvelopingMatrixSequence (fun a c => ν a = ν c) (fun a c => ν a < ν c) k),
    Subalgebra.mem_center_iff.2 fun u => ?_, by simp [trace, τ_Sq], fun Z z => (cm_Sq Z
      (fun a d t c => by simp [z a d t]) (fun a d t c => by simp [z a d t]) k).trace, ?_, ?_⟩
  · induction u using U_ind with
    | h1 c => exact Algebra.commutes _ _
    | h2 X => exact (cm_Sq X (by simp) (by simp) k).trace
    | h3 x y a b => rw [mul_assoc, b, ← mul_assoc, a, mul_assoc]
    | h4 x y a b => rw [add_mul, mul_add, a, b]
  · have := red (τ := 0) (fun _ => by simp) s (qE := fun _ _ => True) (qL := fun _ _ => False)
      (qE' := fun a c => ν a = ν c) (qL' := fun a c => ν a < ν c) (fun _ _ => False) (by simp) (by simp) (by simp)
      (by simp) (by simp) k
    rw [← trace_sub]
    exact Submodule.sum_mem _ fun a _ => by simpa using this a a (by simp)
  · have := red s asB (qE := fun a c => ν a = ν c) (qL := fun a c => ν a < ν c) (qE' := fun a c => a = c)
      (qL' := fun a c => wtB n a < wtB n c) (· < ·) (by simp) (by simp) (by simp)
      (fun a c => ⟨by rintro rfl; simp, fun h => borelWeight_injective₂ h.2⟩)
      (fun a c => by have := mono a c; have := mono c a; omega) k
    rw [map_sum, ← trace_diagonal, ← Sq_diag, ← trace_sub]
    exact Submodule.sum_mem _ fun a _ => this a a (by simp)
theorem act_act (w w' : WW n) (P) : act w (act w' P) = act (w.1 * w'.1, fun i => w'.2 i * w.2 (w'.1 i)) P :=
  congrArg (fun f : R n →ₐ[ℝ] R n => f P) (show (act w).comp (act w') = _ from
    MvPolynomial.algHom_ext fun i => by simp [act, mul_assoc])
open Polynomial in
theorem key {ν : I n → ℤ} (s : IsSwapAntisymmetric ν) (mono : ∀ a b, ν a < ν b → wtB n a < wtB n b) (lam : Fin n → ℕ) (l : R n)
    (hl : CommutesWithLevi ν (ev l)) {B : Type} [Ring B] [Algebra ℝ B] (A : U𝔤 n →ₐ[ℝ] B)
    (hA : ∀ z ∈ Subalgebra.center ℝ (U𝔤 n), ∀ c, HarishChandraValue lam z c → A z = algebraMap ℝ _ c) :
    ∃ u ∈ SupportedRightIdeal fun a b => ν a < ν b,
      aeval (A (ev l)) (∏ w : WW n, (X - C (MvPolynomial.aeval (fun i => (lam i : ℝ)) (act w l)))) = A u := by
  set Q : (R n)[X] := ∏ w : WW n, (X - C (act w l)) with hQ
  have inv : ∀ k w, act w (Q.coeff k) = Q.coeff k := fun k w => by
    have : Q.map (act w : R n →+* R n) = Q := by
      simp only [hQ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, act_act]
      refine Fintype.prod_bijective (fun w' : WW n => ((w.1 * w'.1, fun i => w'.2 i * w.2 (w'.1 i)) : WW n))
        (Finite.injective_iff_bijective.1 ?_) _ _ fun _ => rfl
      rintro ⟨p, e⟩ ⟨p', e'⟩ h
      obtain rfl : p = p' := mul_left_cancel (congrArg Prod.fst h)
      exact Prod.ext rfl (funext fun i => mul_right_cancel (congrFun (congrArg Prod.snd h) i))
    conv_rhs => rw [← this, coeff_map]
    rfl
  choose z m h1 h2 h3 h4 h5 using fun k => inv_mem (CentralImageSubalgebra ν) (sum_mem_centralImageSubalgebra s mono) _ (inv k)
  have Q0 : Q.eval l = 0 := by
    rw [hQ, eval_prod]; refine Finset.prod_eq_zero (Finset.mem_univ (1, 1)) ?_
    rw [show act (1, 1) = AlgHom.id ℝ (R n) from MvPolynomial.algHom_ext fun i => by simp [act]]; simp
  have m0 : ∑ k ∈ Finset.range (Q.natDegree + 1), m k * ev l ^ k = 0 := by
    refine hc_inj (wtB n) (p := fun a b => ν a = ν b ∧ wtB n a < wtB n b) (fun _ _ h => h.2) ?_ fun Y t => ?_
    · rw [← sub_zero (∑ k ∈ _, _), ← map_zero ev, ← Q0, eval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun k _ => by simpa [sub_mul] using supportedRightIdeal_mul_mem (h5 k) (ev l ^ k)
    · have t' : ∀ a d, Y.val a d ≠ 0 → ν a = ν d := fun a d x => (t a d x).1.symm
      exact Commute.sum_right _ _ _ fun k _ => Commute.mul_right (h3 k Y t') (Commute.pow_right (hl Y t') k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), (z k - m k) * ev l ^ k, Submodule.sum_mem _ fun k _ => supportedRightIdeal_mul_mem (h4 k) _, ?_⟩
  let f : R n →+* ℝ := (MvPolynomial.aeval (fun i => (lam i : ℝ)) : R n →ₐ[ℝ] ℝ)
  have : ∏ w : WW n, (X - C (MvPolynomial.aeval (fun i => (lam i : ℝ)) (act w l))) = Q.map f := by
    simp [hQ, Polynomial.map_prod, f]
  rw [this, aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [sub_mul, Finset.sum_sub_distrib, m0, sub_zero, map_sum, map_mul, map_pow, coeff_map, Algebra.smul_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA _ (h1 k) _ (harishChandraValue_of_sub_mem lam (h2 k) (P := Q.coeff k) ?_)]; rfl
  have I : ∀ {p : I n → I n → Prop}, (∀ a b, p a b → wtB n a < wtB n b) → SupportedRightIdeal p ≤ SupportedRightIdeal fun a b => wtB n a < wtB n b :=
    fun h => Submodule.span_mono (by rintro _ ⟨Y, u, t, rfl⟩; exact ⟨Y, u, fun a b x => h _ _ (t a b x), rfl⟩)
  simpa using add_mem (I mono (h4 k)) (I (fun _ _ h => h.2) (h5 k))
end LocalHarmonicAnalysis.Hs
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open SymplecticTransfer AdelicSymplecticBasics
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (σ : URep G)
theorem cs_sq {X : Type} [MeasurableSpace X] (m : Measure X) {φ : X → ℝ≥0∞} (h : Measurable φ) :
    (∫⁻ x, φ x ∂m) ^ 2 ≤ m univ * ∫⁻ x, φ x ^ 2 ∂m := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two (f := fun _ => 1) (g := φ)
    aemeasurable_const h.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at this
  refine (pow_le_pow_left' this 2).trans (le_of_eq ?_)
  simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem avg {α : G → ℂ} (c : Continuous α) (s : HasCompactSupport α) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u w : σ.E,
    ∫ g, α g • σ.ρ g u ∂μ = u → ∀ g, ‖σ.co u w g‖ₑ ^ 2 ≤ C * ∫⁻ x in tsupport α, ‖σ.co u w (g * x)‖ₑ ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := c.bounded_above_of_compact_support s
  refine ⟨ENNReal.ofReal M ^ 2 * μ (tsupport α), ENNReal.mul_ne_top (by simp) s.measure_lt_top.ne, fun u w h g => ?_⟩
  have i : Integrable (fun x => α x • σ.ρ x u) μ := (c.smul (σ.cont u)).integrable_of_hasCompactSupport s.smul_right
  have e : σ.co u w g = ∫ x, α x * σ.co u w (g * x) ∂μ := by
    rw [URep.co, ← inv_inv g, ← WhittakerFunctionals.rho_adj]
    conv_lhs => rw [← h, ← integral_inner i]
    simp only [inner_smul_right, WhittakerFunctionals.rho_adj, inv_inv, URep.co, map_mul]; rfl
  have m : Measurable fun x => ‖σ.co u w (g * x)‖ₑ := ((WhittakerFunctionals.co_cont σ u w).comp (continuous_const_mul g)).measurable.enorm
  have b : ‖σ.co u w g‖ₑ ≤ ENNReal.ofReal M * ∫⁻ x in tsupport α, ‖σ.co u w (g * x)‖ₑ ∂μ := by
    rw [e, ← lintegral_const_mul _ m, ← lintegral_indicator (isClosed_tsupport α).measurableSet]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
    by_cases hx : x ∈ tsupport α
    · rw [indicator_of_mem hx, enorm_mul]; gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine (pow_le_pow_left' b 2).trans ?_
  rw [mul_pow, mul_assoc]; gcongr
  simpa using cs_sq (μ.restrict (tsupport α)) m
theorem spread (N : Subgroup G) [LocallyCompactSpace N] (ν : Measure N) [ν.IsHaarMeasure] {F : G → ℝ≥0∞}
    (mF : Measurable F) {B : Set G} (cB : IsCompact B) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h1 : ∀ g, F g ≤ C * ∫⁻ x in B, F (g * x) ∂μ) (h2 : ∀ g, F g ≤ C * ∫⁻ y in B, F (y⁻¹ * g) ∂μ) :
    ∃ (D : ℝ≥0∞) (S : Set G), D ≠ ∞ ∧ IsCompact S ∧ ∀ a,
      F a ≤ D * ν {m | a⁻¹ * m * a ∈ B * B⁻¹} * ∫⁻ g in S * {a} * S, F g ∂μ := by
  obtain ⟨B0, c0, n0⟩ := exists_compact_mem_nhds (1 : N)
  have p0 : ν B0 ≠ 0 := (Measure.measure_pos_of_mem_nhds ν n0).ne'
  have c0' : IsCompact ((↑) '' B0 : Set G) := c0.image continuous_subtype_val
  set B1 := ((↑) '' B0 : Set G) * B with hB1
  have c1 : IsCompact B1 := c0'.mul cB
  refine ⟨(ν B0)⁻¹ * (C * C * μ B1), B1⁻¹ * ((↑) '' B0) ∪ B,
    ENNReal.mul_ne_top (by simpa) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC) c1.measure_lt_top.ne),
    (c1.inv.mul c0').union cB, fun a => ?_⟩
  let Φ := fun g => ∫⁻ y in B1, F (y⁻¹ * g) ∂μ
  have mΦ : Measurable Φ := Measurable.lintegral_prod_right' (f := fun p : G × G => F (p.2⁻¹ * p.1)) (by fun_prop)
  let Z : Set (N × G) := {p | a⁻¹ * (p.1 : G)⁻¹ * p.2 ∈ B}
  have mZ : MeasurableSet Z := (cB.isClosed.preimage (by fun_prop)).measurableSet
  have k : ∀ m ∈ B0, F a ≤ C * C * ∫⁻ g, Z.indicator (fun p => Φ p.2) (m, g) ∂μ := fun m hm => by
    have a1 : ∫⁻ y in B, F (y⁻¹ * a) ∂μ ≤ ∫⁻ y in B1, F (y⁻¹ * (m * a)) ∂μ := by
      rw [← lintegral_indicator cB.measurableSet, ← lintegral_indicator c1.measurableSet,
        ← lintegral_mul_left_eq_self (B1.indicator _) (m : G)]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem (show m * y ∈ B1 from Set.mul_mem_mul ⟨m, hm, rfl⟩ hy)]; simp [mul_assoc]
      · simp [hy]
    have a2 : ∫⁻ y in B1, F (y⁻¹ * (m * a)) ∂μ ≤ C * ∫⁻ x in B, Φ (m * a * x) ∂μ := by
      refine (lintegral_mono fun y => h1 _).trans ?_
      rw [lintegral_const_mul' _ _ hC, lintegral_lintegral_swap (by fun_prop)]
      simp only [Φ, mul_assoc, le_refl]
    have a3 : ∫⁻ x in B, Φ (m * a * x) ∂μ = ∫⁻ g, Z.indicator (fun p => Φ p.2) (m, g) ∂μ := by
      rw [← lintegral_indicator cB.measurableSet, ← lintegral_mul_left_eq_self (fun g => Z.indicator _ (m, g)) (m * a)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem (show _ ∈ Z by simpa [Z, mul_assoc] using hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show _ ∉ Z by simpa [Z, mul_assoc] using hx)]
    rw [← a3, mul_assoc]
    exact (h2 a).trans (by gcongr; exact a1.trans a2)
  set T : Set G := ((↑) '' B0) * {a} * B with hT
  have cT : IsCompact T := (c0'.mul isCompact_singleton).mul cB
  set v := ν {m | a⁻¹ * m * a ∈ B * B⁻¹}
  have k2 : ∫⁻ m in B0, ∫⁻ g, Z.indicator (fun p => Φ p.2) (m, g) ∂μ ∂ν ≤ v * ∫⁻ g in T, Φ g ∂μ := by
    rw [lintegral_lintegral_swap (f := fun m g => Z.indicator (fun p => Φ p.2) (m, g))
      ((mΦ.comp measurable_snd).indicator mZ).aemeasurable,
      ← lintegral_const_mul _ mΦ, ← lintegral_indicator cT.measurableSet]
    refine lintegral_mono fun g => ?_
    by_cases q : ∃ m0 ∈ B0, (m0, g) ∈ Z
    · obtain ⟨m0, q0, q⟩ := q
      rw [indicator_of_mem (show g ∈ T from ⟨_, Set.mul_mem_mul ⟨m0, q0, rfl⟩ rfl, _, q, by group⟩)]
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [show (fun m => Z.indicator (fun p => Φ p.2) (m, g)) = {m | (m, g) ∈ Z}.indicator fun _ => Φ g from rfl,
        lintegral_indicator_const (s := {m | (m, g) ∈ Z}) (measurable_prodMk_right mZ), mul_comm]
      gcongr
      rw [← measure_preimage_mul ν m0]
      exact measure_mono fun m hm => ⟨_, q, _, inv_mem_inv.2 hm, by simp [mul_assoc]⟩
    · rw [setLIntegral_congr_fun c0.measurableSet (g := fun _ => 0) fun m hm =>
        indicator_of_notMem (fun z => q ⟨m, hm, z⟩) _]
      simp
  have k3 : ∫⁻ g in T, Φ g ∂μ ≤ μ B1 * ∫⁻ g in (B1⁻¹ * ((↑) '' B0) ∪ B) * {a} * (B1⁻¹ * ((↑) '' B0) ∪ B), F g ∂μ := by
    have cS := (((c1.inv.mul c0').union cB).mul (isCompact_singleton (x := a))).mul ((c1.inv.mul c0').union cB)
    rw [lintegral_lintegral_swap (by fun_prop), mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' c1.measurableSet fun y hy => ?_
    rw [← lintegral_indicator cT.measurableSet, ← lintegral_indicator cS.measurableSet,
      ← lintegral_mul_left_eq_self (indicator (_ * _) F) y⁻¹]
    refine lintegral_mono fun g => ?_
    by_cases q : g ∈ T
    · obtain ⟨_, ⟨m, hm, _, rfl, rfl⟩, b, hb, rfl⟩ := id q
      rw [indicator_of_mem q, indicator_of_mem]
      exact ⟨_, Set.mul_mem_mul (.inl (Set.mul_mem_mul (inv_mem_inv.2 hy) hm)) rfl, b, .inr hb, by simp [mul_assoc]⟩
    · simp [q]
  have k4 := setLIntegral_mono' (μ := ν) c0.measurableSet k
  rw [setLIntegral_const, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hC)] at k4
  rw [mul_assoc, mul_assoc, ← ENNReal.mul_le_iff_le_inv p0 c0.measure_lt_top.ne, mul_comm]
  refine k4.trans ?_
  calc _ ≤ C * C * (v * (μ B1 * _)) := by gcongr; exact k2.trans (by gcongr)
    _ = _ := by ring
theorem tail {F : G → ℝ≥0∞} (mF : Measurable F) (fin : ∫⁻ g, F g ∂μ ≠ ∞) {S : Set G} (cS : IsCompact S) {a : ℝ → G}
    (h : Tendsto a atTop (cocompact G)) : Tendsto (fun t => ∫⁻ g in S * {a t} * S, F g ∂μ) atTop (𝓝 0) := by
  have c := fun t => ((cS.mul (isCompact_singleton (x := a t))).mul cS).measurableSet
  simp only [← lintegral_indicator (c _)]
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun t => (S * {a t} * S).indicator F) (f := fun _ => 0) F (.of_forall fun t => mF.indicator (c t))
    (.of_forall fun t => .of_forall fun g => indicator_le_self _ _ g) fin (.of_forall fun g => ?_)
  · simpa using this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h ((cS.inv.mul (isCompact_singleton (x := g))).mul cS.inv).compl_mem_cocompact] with t ht
  refine (indicator_of_notMem ?_ _).symm
  rintro ⟨_, ⟨s, hs, _, rfl, rfl⟩, s', hs', rfl⟩
  exact ht ⟨_, Set.mul_mem_mul (inv_mem_inv.2 hs) rfl, _, inv_mem_inv.2 hs', by simp [mul_assoc]⟩
end abs
variable {n : ℕ}
theorem decay (σ : URep (Sp n ℝ)) (h2 : ∃ u, u ≠ 0 ∧ MemLp (σ.co u u) 2 (haarAny _)) {u u' : σ.E}
    (hu : σ.IsKFiniteVector (Kre n) u) (hu' : σ.IsKFiniteVector (Kre n) u') :
    (∃ C, ∀ H, Real.exp (AutomorphicComparison.weylVectorEval H) * ‖σ.co u u' (dgR H)‖ ≤ C) ∧ ∀ (a : ℝ → Fin n → ℝ) (i : Fin n),
      Tendsto (fun t => a t i) atTop atTop →
      Tendsto (fun t => Real.exp (AutomorphicComparison.weylVectorEval (a t)) * ‖σ.co u u' (dgR (a t))‖) atTop (𝓝 0) := by
  have := WhittakerFunctionals.symplecticReal_haar_isMulRightInvariant (n := n) (haarAny _) inferInstance
  have := locallyCompactSpace_closed_subgroup (unipotentRadicalSp_closed (n := n) (A := ℝ) (wtB n))
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := HarishChandraAdmissibility.exists_smooth_conjInvariant_fixing_kFinite (haarAny _) (HarishChandraAdmissibility.symplecticMatrixGroup n) σ (fun b : Bool => if b then u else u')
    (fun b => by cases b <;> simpa) univ_mem
  have cα : Continuous α := by
    rw [funext a2]; exact a1.continuous.comp (HarishChandraAdmissibility.symplecticMatrixGroup n).emb.continuous
  obtain ⟨C, hC, av⟩ := avg (haarAny _) σ cα a3
  have sym : ∀ x y g, ‖σ.co x y g‖ₑ = ‖σ.co y x g⁻¹‖ₑ := fun x y g => by
    rw [WhittakerFunctionals.co_inv, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  have mF : Measurable fun g => ‖σ.co u' u g‖ₑ ^ 2 := (WhittakerFunctionals.co_cont σ u' u).measurable.enorm.pow_const 2
  have fin : ∫⁻ g, ‖σ.co u' u g‖ₑ ^ 2 ∂haarAny _ ≠ ∞ := by
    have := ((WhittakerFunctionals.orth σ _ h2).choose_spec.2 u' u u u).1.eLpNorm_lt_top
    replace this := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) this
    simpa using this.ne
  obtain ⟨D, S, hD, cS, b⟩ := spread (haarAny _) (HarishChandraXi₂.NN n) (HarishChandraXi₂.ν0 n) mF a3 hC (av u' u (a4 false))
    (fun g => by simpa only [sym u' u, mul_inv_rev, inv_inv] using av u u' (a4 true) g⁻¹)
  let K : Set (HarishChandraXi₂.NN n) := (↑) ⁻¹' (tsupport α * (tsupport α)⁻¹)
  have cK : IsCompact K := (unipotentRadicalSp_closed (wtB n)).isClosedEmbedding_subtypeVal.isCompact_preimage (a3.mul a3.inv)
  have hD' : D * HarishChandraXi₂.ν0 n K ≠ ∞ := ENNReal.mul_ne_top hD cK.measure_lt_top.ne
  have k : ∀ H, (Real.exp (AutomorphicComparison.weylVectorEval H) * ‖σ.co u u' (dgR H)‖) ^ 2 ≤
      (D * HarishChandraXi₂.ν0 n K * ∫⁻ g in S * {(dgR H)⁻¹} * S, ‖σ.co u' u g‖ₑ ^ 2 ∂haarAny _).toReal := fun H => by
    have b := b (dgR H)⁻¹
    have e := congrArg (fun m => m K) (HarishChandraXi₂.haar_map_torusConj (HarishChandraXi₂.ν0 n) H)
    simp only [Measure.map_apply (HarishChandraXi₂.continuous_torusConj H).measurable cK.measurableSet, Measure.smul_apply, smul_eq_mul] at e
    rw [inv_inv, ← sym] at b
    erw [e] at b
    refine (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hD'
      ((setLIntegral_le_lintegral _ _).trans_lt fin.lt_top).ne)).1 ?_
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (mul_le_mul_right b _).trans (le_of_eq ?_)
    have : ENNReal.ofReal (Real.exp (AutomorphicComparison.weylVectorEval H) ^ 2) * ENNReal.ofReal (Real.exp (-(2 * HarishChandraXi₂.rho H))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]; simp [HarishChandraXi₂.rho]
    rw [mul_left_comm D, mul_assoc, ← mul_assoc, this, one_mul]
  refine ⟨⟨√(D * HarishChandraXi₂.ν0 n K * ∫⁻ g, ‖σ.co u' u g‖ₑ ^ 2 ∂haarAny _).toReal, fun H => Real.le_sqrt_of_sq_le ((k H).trans
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hD' fin) (by gcongr; exact Measure.restrict_le_self)))⟩, fun a i ha => ?_⟩
  have t : Tendsto (fun t => (dgR (a t))⁻¹) atTop (cocompact _) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun Q cQ => ?_
    obtain ⟨M, hM⟩ := (cQ.image (continuous_symplectic_entry (n := n) (A := ℝ) (.inr i) (.inr i))).bddAbove
    filter_upwards [(Real.tendsto_exp_atTop.comp ha).eventually_gt_atTop M] with t ht q
    have := hM ⟨_, q, rfl⟩
    simp only [IntegrableIdempotent.realDiagonal_inv, HeightCountXiIntegral.coe_realDiagonalTorus] at this
    simp at this ht; linarith
  have l := (ENNReal.tendsto_toReal (by simp)).comp (ENNReal.Tendsto.const_mul (tail _ mF fin cS t) (.inr hD'))
  simp only [mul_zero, ENNReal.toReal_zero] at l
  exact squeeze_zero (fun _ => by positivity) (fun t => Real.le_sqrt_of_sq_le (k _)) (by simpa using l.sqrt)
end LocalHarmonicAnalysis.Hs
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Hs
open AutomorphicRepresentationsGL.Sp SymplecticTransfer AdelicSymplecticBasics AutomorphicComparison
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-simp] Fintype.sum_sum_type
variable {n : ℕ}
theorem exp_mul_neg (X : M n) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, NormedSpace.exp_zero]
theorem exp_intertw {a : Sp n ℝ} {X X' : M n} (h : a.val * X = X' * a.val) :
    a.val * NormedSpace.exp X = NormedSpace.exp X' * a.val := by
  have u : IsUnit a.val := ⟨⟨a.val, a⁻¹.val, congrArg Subtype.val (mul_inv_cancel a), congrArg Subtype.val (inv_mul_cancel a)⟩, rfl⟩
  have d := (isUnit_iff_isUnit_det _).1 u
  rw [show X' = a.val * X * a.val⁻¹ by rw [h, mul_nonsing_inv_cancel_right _ _ d], Matrix.exp_conj _ _ u,
    nonsing_inv_mul_cancel_right _ _ d]
def eS (X : 𝔤 n) (t : ℝ) : Sp n ℝ := ⟨NormedSpace.exp (t • X.val), SymplecticGroup.mem_iff'.2 (by
  have := exp_intertw (a := ⟨J (Fin n) ℝ, SymplecticGroup.J_mem _ _⟩) (X := -(t • X.val)) (X' := (t • X.val)ᵀ)
    (by simp [mem_g.1 X.2])
  rw [← Matrix.exp_transpose]
  exact (congrArg (· * _) this).symm.trans (by rw [Matrix.mul_assoc, exp_mul_neg, Matrix.mul_one]))⟩
structure Dat (σ : URep (Sp n ℝ)) where
  Y : Submodule ℝ σ.E
  L : 𝔤 n →ₗ⁅ℝ⁆ Module.End ℝ Y
  der : ∀ (X : 𝔤 n) (γ : ℝ → Sp n ℝ) (u : Y), (∀ t, (γ t).val = NormedSpace.exp (t • X.val)) →
    HasDerivAt (fun t => σ.ρ (γ t) u) (L X u : σ.E) 0
variable {σ : URep (Sp n ℝ)} (d : Dat σ)
def Dat.A : U𝔤 n →ₐ[ℝ] Module.End ℝ d.Y := UniversalEnvelopingAlgebra.lift ℝ d.L
theorem Dat.envelopingAction_incl (X : 𝔤 n) : d.A (io X) = d.L X := envelopingLift_incl _ _
def coL (w : σ.E) (g : Sp n ℝ) : σ.E →L[ℝ] ℂ :=
  ((innerSL ℂ w).comp (σ.ρ g).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
theorem matrixCoefficientFunctional_apply (w : σ.E) (g x) : coL w g x = σ.co x w g := rfl
theorem co_mul (x w : σ.E) (g h) : σ.co x w (g * h) = σ.co (σ.ρ h x) w g := by rw [URep.co, map_mul]; rfl
theorem Dat.move (Z : 𝔤 n) (c : ℝ) (a : Sp n ℝ) (h : a.val * Z.val = c • Z.val * a.val) (w v : d.Y) :
    σ.co (d.L Z w) v a = -c * σ.co w (d.L Z v) a := by
  have h1 := (coL (v : σ.E) a).hasFDerivAt.comp_hasDerivAt 0 (d.der Z (eS Z) w fun _ => rfl)
  have h2 := (d.der ((-c) • Z) (eS _) v fun _ => rfl).inner ℂ (hasDerivAt_const 0 (σ.ρ a w))
  have e : ∀ s, eS ((-c) • Z) s * (a * eS Z s) = a := fun s => Subtype.ext (by
    show NormedSpace.exp (s • ((-c) • Z.val)) * (a.val * NormedSpace.exp (s • Z.val)) = a.val
    rw [exp_intertw (X' := s • c • Z.val) (by simp [h]), ← Matrix.mul_assoc, neg_smul, smul_neg, exp_mul_neg,
      Matrix.one_mul])
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => by
    simp only [Function.comp, matrixCoefficientFunctional_apply, ← co_mul, WhittakerFunctionals.rho_adj]
    rw [URep.co, eq_inv_mul_of_mul_eq (e s), map_mul]; rfl))
  rw [matrixCoefficientFunctional_apply] at this
  rw [this, map_smul, URep.co]
  simp [← Complex.coe_smul, inner_smul_left]
def Dat.f (v v' : d.Y) (H : Fin n → ℝ) : ℂ := (Real.exp (weylVectorEval H) : ℂ) * σ.co v v' (dgR H)
theorem Dat.f_add (v w v' : d.Y) (H) : d.f (v + w) v' H = d.f v v' H + d.f w v' H := by
  simp [Dat.f, ← matrixCoefficientFunctional_apply, mul_add]
theorem Dat.f_smul (c : ℝ) (v v' : d.Y) (H) : d.f (c • v) v' H = c * d.f v v' H := by
  simp [Dat.f, ← matrixCoefficientFunctional_apply, mul_left_comm]
def lp (i : Fin n) : R n := ∑ j ∈ Finset.Iic i, MvPolynomial.X j
def X0 (i : Fin n) : 𝔤 n := ∑ j ∈ Finset.Iic i, pi (e (.inl j) (.inl j))
theorem coweightElement_val (i : Fin n) : (X0 i).val = diagonal (wtL (om i)) := by
  rw [X0, AddSubmonoidClass.coe_finsetSum]
  ext a b
  simp only [symplecticProjection_diagonal_matrixUnit, Matrix.sum_apply, diagonal_apply]
  split_ifs
  · cases a <;> simp [dv, wtL, om] <;> split_ifs <;> simp
  · simp
theorem ev_lp (i : Fin n) : ev (lp i) = io (X0 i) + algebraMap ℝ _ (weylVectorEval (om i)) := by
  simp only [lp, X0, map_sum, ev_X, Finset.sum_add_distrib, weylVectorEval, om, CartanGenerator, j_eq]
  rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter, Finset.sum_filter]
  congr 1; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem maximalParabolicWeight_eq_coweight (i : Fin n) (a) : (maximalParabolicWeight n (i + 1) a : ℝ) = wtL (om i) a := by
  cases a <;> simp [maximalParabolicWeight, wtL, om, Nat.lt_succ_iff] <;> split_ifs <;> simp
theorem asQ (k) : IsSwapAntisymmetric (maximalParabolicWeight n k) := fun a => by cases a <;> simp [maximalParabolicWeight] <;> split_ifs <;> simp
theorem borelWeight_lt_of_maximalParabolicWeight_lt (k) (a b : I n) (h : maximalParabolicWeight n k a < maximalParabolicWeight n k b) : wtB n a < wtB n b := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [maximalParabolicWeight, wtB, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs at h <;> omega
theorem cm_lp (i : Fin n) : CommutesWithLevi (maximalParabolicWeight n (i + 1)) (ev (lp i)) := fun Z z => by
  rw [ev_lp, mul_add, add_mul, Algebra.commutes, add_left_inj, ← sub_eq_zero, incl_commutator_eq_incl_lie,
    show ⁅Z, X0 i⁆ = 0 from Subtype.ext ?_, map_zero]
  show Z.val * (X0 i).val - (X0 i).val * Z.val = 0
  ext a b
  by_cases h : Z.val a b = 0
  · simp [coweightElement_val, h]
  · simp [coweightElement_val, ← maximalParabolicWeight_eq_coweight, z a b h, mul_comm]
theorem halfSumRoots_add_smul (H H' : Fin n → ℝ) (t : ℝ) : weylVectorEval (H + t • H') = weylVectorEval H + t * weylVectorEval H' := by
  simp only [weylVectorEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem Dat.deriv (v v' : d.Y) (H) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => d.f v v' (H + t • om i)) (d.f (d.A (ev (lp i)) v) v' (H + t • om i)) t := by
  have h0 := d.der (X0 i) (fun s => dgR (s • om i)) v fun s => by
    rw [WhittakerFunctionals.realDiagonalSp_val, coweightElement_val, ← diagonal_smul, Matrix.exp_diagonal]; congr 1; funext a
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]; cases a <;> simp [wtL]
  have h1 := ((coL (v' : σ.E) (dgR (H + t • om i))).hasFDerivAt.comp_hasDerivAt 0 h0)
  rw [← sub_self t] at h1
  have h2 : HasDerivAt (fun s : ℝ => σ.co v v' (dgR (H + s • om i))) _ t :=
    (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [Function.comp, matrixCoefficientFunctional_apply, ← co_mul, ← realDiagonal_add]; congr 2; module)
  have h3 := ((((hasDerivAt_id t).mul_const (weylVectorEval (om i))).const_add (weylVectorEval H)).exp.ofReal_comp).mul h2
  simp only [Dat.f, halfSumRoots_add_smul]
  refine h3.congr_deriv ?_
  simp [ev_lp, d.envelopingAction_incl, ← matrixCoefficientFunctional_apply, Module.algebraMap_end_apply]; ring
def Dat.Gd (η : (Fin n → ℝ) → ℝ) : Submodule ℝ d.Y where
  carrier := {v | ∀ v', ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ H, InPositiveChamber H → ‖d.f v v' H‖ ≤ C * Real.exp (η H) * (1 + ‖H‖) ^ q}
  zero_mem' v' := ⟨0, 0, le_rfl, fun H _ => by simp [Dat.f, URep.co]⟩
  add_mem' ha hb v' := by
    obtain ⟨C, q, c, h⟩ := ha v'
    obtain ⟨C', q', c', h'⟩ := hb v'
    refine ⟨C + C', max q q', by positivity, fun H hH => ?_⟩
    have : 1 ≤ 1 + ‖H‖ := by simp
    rw [d.f_add, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h H hH).trans ?_) ((h' H hH).trans ?_)) <;> gcongr <;> simp
  smul_mem' c v ha v' := by
    obtain ⟨C, q, c', h⟩ := ha v'
    refine ⟨|c| * C, q, by positivity, fun H hH => ?_⟩
    rw [d.f_smul, norm_mul, mul_assoc, mul_assoc, ← mul_assoc C]; simp only [Complex.norm_real, Real.norm_eq_abs]
    gcongr; exact h H hH
theorem Dat.boundedGrowthSpace_mono {η η' : (Fin n → ℝ) → ℝ} (h : ∀ H, InPositiveChamber H → η H ≤ η' H) : d.Gd η ≤ d.Gd η' := fun _ hv v' =>
  let ⟨C, q, c, b⟩ := hv v'
  ⟨C, q, c, fun H hH => (b H hH).trans (by gcongr; exact h H hH)⟩
theorem weight_sub_le_neg_simpleRoot {H : Fin n → ℝ} (h : InPositiveChamber H) (i : Fin n) {a b : I n} (l : maximalParabolicWeight n (i + 1) a < maximalParabolicWeight n (i + 1) b) :
    wtL H a - wtL H b ≤ -al i H := by
  rcases a with a | a <;> rcases b with b | b <;> have := h.2 a <;> have := h.2 b <;>
    simp only [maximalParabolicWeight, wtL, Sum.elim_inl, Sum.elim_inr, Nat.lt_succ_iff, ← Fin.le_def] at l ⊢ <;> split_ifs at l with p q q <;>
    first | omega | linarith [simpleRoot_le_sub_of_chamber h i q p] | linarith [simpleRoot_le_sub_of_chamber h i p q] | linarith [al_le_apply_of_cham h i p] | linarith [al_le_apply_of_cham h i q]
theorem Dat.gain {η} (h : d.Gd η = ⊤) (i : Fin n) {u} (hu : u ∈ SupportedRightIdeal fun a b => maximalParabolicWeight n (i + 1) a < maximalParabolicWeight n (i + 1) b) (v) :
    d.A u v ∈ d.Gd fun H => η H - al i H := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨Y, w, s, rfl⟩ := hu
    have : io Y = (2⁻¹ : ℝ) • ∑ a, ∑ b, Y.val a b • j (e a b) := by
      simp only [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single]
      rw [map_smul, j_g, smul_smul]; simp
    simp only [this, map_mul, map_smul, map_sum, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
    by_cases z : Y.val a b = 0
    · simp [z]
    refine Submodule.smul_mem _ _ fun v' => ?_
    obtain ⟨C, q, c, k⟩ := (h ▸ Submodule.mem_top : d.A w v ∈ d.Gd η) (d.L (pi (e a b)) v')
    refine ⟨C, q, c, fun H hH => ?_⟩
    beta_reduce
    rw [j_eq, d.envelopingAction_incl, Dat.f, d.move _ (Real.exp (wtL H a - wtL H b)), mul_left_comm, norm_mul]
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_neg_add (η H), Real.exp_add,
        mul_left_comm, mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 (weight_sub_le_neg_simpleRoot hH i (s a b z))) (k H hH) (norm_nonneg _) (Real.exp_pos _).le
    ext x y
    simp only [WhittakerFunctionals.realDiagonalSp_val, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases t : (pi (e a b)).val x y = 0
    · simp [t]
    rw [mul_right_comm, ← Real.exp_add]; congr 2
    rcases pi_e_ne t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ring
    · cases a <;> cases b <;> simp [wtL] <;> ring
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb
end LocalHarmonicAnalysis.Hs
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
namespace Hs
open AutomorphicRepresentationsGL.Sp SymplecticTransfer AdelicSymplecticBasics AutomorphicComparison
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {σ : URep (Sp n ℝ)} (d : Dat σ)
def ell (θ H : Fin n → ℝ) : ℝ := ∑ j, θ j * al j H
theorem ell_add (θ H : Fin n → ℝ) (i : Fin n) (t : ℝ) : ell θ (H + t • om i) = ell θ H + θ i * t := by
  simp [ell, simpleRoot_add_smul_coweight, mul_add, Finset.sum_add_distrib]
theorem simpleRootCombination_update (θ H : Fin n → ℝ) (i : Fin n) (s : ℝ) : ell (Function.update θ i s) H = ell θ H + (s - θ i) * al i H := by
  rw [ell, ell, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Function.update_self]
  ring
theorem Dat.one {θ : Fin n → ℝ} (h : d.Gd (ell θ) = ⊤) (i : Fin n) {s r : ℝ} (hs : s < 0) (hr : r ≤ s ∨ 0 ≤ r)
    (dec : ∀ v v' H, Tendsto (fun t : ℝ => d.f v v' (H + t • om i)) atTop (𝓝 0)) {v : d.Y}
    (hv : d.A (ev (lp i)) v - r • v ∈ d.Gd (ell (Function.update θ i s))) : v ∈ d.Gd (ell (Function.update θ i s)) := by
  intro v'
  obtain ⟨C, q, c, b⟩ := hv v'
  have der : ∀ H t, HasDerivAt (fun t : ℝ => d.f v v' (H + t • om i))
      (d.f (d.A (ev (lp i)) v - r • v) v' (H + t • om i) + r * d.f v v' (H + t • om i)) t := fun H t => by
    rw [← d.f_smul, ← d.f_add, sub_add_cancel]; exact d.deriv v v' H i t
  generalize d.A (ev (lp i)) v - r • v = w at b der
  rcases hr with hr | hr
  · obtain ⟨C0, q0, c0, b0⟩ := (h ▸ Submodule.mem_top : v ∈ d.Gd (ell θ)) v'
    refine ⟨C0 + C, max q0 (q + 1), by positivity, fun H hH => ?_⟩
    have t0 := cham_iff_al_nonneg.1 hH i
    have tH : al i H ≤ 1 + ‖H‖ := by
      linarith [al_le_apply_of_cham hH i le_rfl, (le_abs_self _).trans (norm_le_pi_norm H i)]
    obtain ⟨H', e, z, h'⟩ : ∃ H', H = H' + al i H • om i ∧ al i H' = 0 ∧ InPositiveChamber H' :=
      ⟨H + (-al i H) • om i, by module, by simp [simpleRoot_add_smul_coweight, -neg_smul], cham_add_smul_om hH i le_rfl⟩
    generalize al i H = t at e t0 tH
    have nm : ∀ x ∈ Set.Icc 0 t, ‖H' + x • om i‖ ≤ ‖H‖ := fun x hx => by
      have := norm_mono (cham_add_smul_om h' i (t := x) (by linarith [hx.1])) i (t := t - x) (by linarith [hx.2])
      rwa [add_assoc, ← add_smul, add_sub_cancel, ← e] at this
    have k := norm_le_of_linear_ode (der H') hr t0 (M := C * Real.exp (ell θ H') * (1 + ‖H‖) ^ q) fun x hx => by
      refine (b _ (cham_add_smul_om h' i (by linarith [hx.1]))).trans ?_
      rw [ell_add, simpleRootCombination_update, z, Function.update_self, mul_zero, add_zero, Real.exp_add, ← mul_assoc, mul_right_comm]
      gcongr; exact nm x hx
    have k0 := b0 H' h'
    have n0 := nm 0 ⟨le_rfl, t0⟩
    simp only [← e, zero_smul, add_zero] at k n0
    have o : 1 ≤ 1 + ‖H‖ := by simp
    refine k.trans ?_
    conv_rhs => rw [e, ell_add, simpleRootCombination_update, z, Function.update_self, mul_zero, add_zero, Real.exp_add, ← e]
    calc _ ≤ Real.exp (s * t) * (C0 * Real.exp (ell θ H') * (1 + ‖H‖) ^ max q0 (q + 1) +
          C * Real.exp (ell θ H') * (1 + ‖H‖) ^ max q0 (q + 1)) := by
          gcongr _ * (?_ + ?_)
          · refine k0.trans ?_
            gcongr _ * ?_
            exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ o (le_max_left _ _))
          · rw [mul_assoc]; gcongr _ * ?_
            refine le_trans ?_ (pow_le_pow_right₀ o (le_max_right _ _))
            rw [pow_succ]; gcongr
      _ = _ := by ring
  · have hγ : 0 < -s / 2 := by linarith
    obtain ⟨K, k0, hK⟩ := pow_le_exp q hγ
    refine ⟨C * K / (-s / 2), q, by positivity, fun H hH => ?_⟩
    have t0 := cham_iff_al_nonneg.1 hH i
    have k := norm_le_of_linear_ode_of_tendsto_zero (t := 0) (der H) hr hγ (dec v v' H)
      (M := C * K * Real.exp (ell (Function.update θ i s) H) * (1 + ‖H‖) ^ q) fun x hx => by
      refine (b _ (cham_add_smul_om hH i (by linarith))).trans ?_
      have : 1 + ‖H + x • om i‖ ≤ (1 + ‖H‖) * (1 + x) := by
        have := norm_add_le H (x • om i)
        rw [norm_smul, Real.norm_of_nonneg hx] at this
        nlinarith [norm_fundamentalCoweight_le_one i, norm_nonneg H]
      rw [ell_add, Function.update_self, Real.exp_add, show -(-s / 2) * (x - 0) = s * x + -s / 2 * x by ring, Real.exp_add]
      calc _ ≤ C * (Real.exp _ * Real.exp _) * ((1 + ‖H‖) ^ q * (K * Real.exp (-s / 2 * x))) := by
            gcongr _ * ?_
            refine (pow_le_pow_left₀ (by positivity) this _).trans ?_
            rw [mul_pow]; gcongr; exact hK x hx
        _ = _ := by ring
    simp only [zero_smul, add_zero] at k
    exact k.trans (le_of_eq (by ring))
def rt (lam : Fin n → ℕ) (i : Fin n) (w : WW n) : ℝ := ∑ j ∈ Finset.Iic i, ((w.2 j : ℤ) : ℝ) * lam (w.1 j)
open Polynomial in
theorem Dat.step {lam : Fin n → ℕ}
    (hA : ∀ z ∈ Subalgebra.center ℝ (U𝔤 n), ∀ c, HarishChandraValue lam z c → d.A z = algebraMap ℝ _ c)
    {θ : Fin n → ℝ} (h : d.Gd (ell θ) = ⊤) (i : Fin n) {s : ℝ} (hs : s < 0) (hθ : θ i - 1 ≤ s)
    (hr : ∀ w, rt lam i w < 0 → rt lam i w ≤ s)
    (dec : ∀ v v' H, Tendsto (fun t : ℝ => d.f v v' (H + t • om i)) atTop (𝓝 0)) :
    d.Gd (ell (Function.update θ i s)) = ⊤ := by
  obtain ⟨u, hu, e⟩ := key (asQ (i + 1)) (borelWeight_lt_of_maximalParabolicWeight_lt _) lam (lp i) (cm_lp i) d.A hA
  have e' : ∀ w, MvPolynomial.aeval (fun i => (lam i : ℝ)) (act w (lp i)) = rt lam i w := fun w => by simp [act, lp, rt]
  simp only [e'] at e
  have k : ∀ (S : Finset (WW n)) v, aeval (d.A (ev (lp i))) (∏ w ∈ S, (X - C (rt lam i w))) v ∈
      d.Gd (ell (Function.update θ i s)) → v ∈ d.Gd (ell (Function.update θ i s)) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert w S hw ih =>
      intro v hv
      rw [Finset.prod_insert hw, mul_comm, map_mul, Module.End.mul_apply] at hv
      refine d.one h i hs ((lt_or_ge (rt lam i w) 0).imp (hr w) id) dec ?_
      simpa [Module.algebraMap_end_apply] using ih _ hv
  refine eq_top_iff.2 fun v _ => k Finset.univ v ?_
  rw [e]
  refine d.boundedGrowthSpace_mono (fun H hH => ?_) (d.gain h i hu v)
  rw [simpleRootCombination_update]; nlinarith [cham_iff_al_nonneg.1 hH i]
theorem Dat.mono {θ θ' : Fin n → ℝ} (h : d.Gd (ell θ) = ⊤) (l : θ ≤ θ') : d.Gd (ell θ') = ⊤ :=
  eq_top_iff.2 (h.ge.trans (d.boundedGrowthSpace_mono fun _ hH => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (l j) (cham_iff_al_nonneg.1 hH j)))
theorem Dat.all {lam : Fin n → ℕ}
    (hA : ∀ z ∈ Subalgebra.center ℝ (U𝔤 n), ∀ c, HarishChandraValue lam z c → d.A z = algebraMap ℝ _ c)
    (h : d.Gd (ell 0) = ⊤) {μ : Fin n → ℝ} (hr : ∀ i w, rt lam i w < 0 → rt lam i w ≤ μ i)
    (dec : ∀ i v v' H, Tendsto (fun t : ℝ => d.f v v' (H + t • om i)) atTop (𝓝 0)) : d.Gd (ell μ) = ⊤ := by
  have k1 : ∀ i θ, d.Gd (ell θ) = ⊤ → θ i = 0 → d.Gd (ell (Function.update θ i (μ i))) = ⊤ := fun i θ h z => by
    rcases le_or_gt 0 (μ i) with l | l
    · exact d.mono h (le_update_iff.2 ⟨z ▸ l, fun _ _ => le_rfl⟩)
    have : ∀ k : ℕ, d.Gd (ell (Function.update θ i (max (μ i) (-k)))) = ⊤ := fun k => by
      induction k with
      | zero => rwa [Nat.cast_zero, neg_zero, max_eq_right l.le, ← z, Function.update_eq_self]
      | succ k ih =>
        have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
        have := d.step hA ih i (s := max (μ i) (-(k + 1 : ℕ))) (max_lt l (by push_cast; linarith)) (by
          rw [Function.update_self, sub_le_iff_le_add, ← max_add_add_right]; push_cast
          exact max_le_max (by linarith) (by linarith)) (fun w a => (hr i w a).trans (le_max_left _ _)) (dec i)
        rwa [Function.update_idem] at this
    obtain ⟨k, hk⟩ := exists_nat_ge (-μ i)
    have := this k
    rwa [max_eq_left (by linarith)] at this
  have k2 : ∀ S : Finset (Fin n), d.Gd (ell fun j => if j ∈ S then μ j else 0) = ⊤ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact h
    | insert i S hi ih =>
      convert k1 i _ ih (if_neg hi) using 3
      funext j; by_cases e : j = i <;> simp [e]
  simpa using k2 Finset.univ
theorem sum_mul_coweight_eq_sum_Iic (η : Fin n → ℝ) (i : Fin n) : ∑ j, η j * om i j = ∑ j ∈ Finset.Iic i, η j := by
  rw [← Finset.filter_ge_eq_Iic, Finset.sum_filter]; simp [om]
theorem simpleRootCombination_coweight_eq_sum_mul (η H : Fin n → ℝ) : ell (fun i => ∑ j, η j * om i j) H = ∑ j, η j * H j := by
  conv_rhs => rw [← sum_simpleRoot_smul_coweight H]
  simp only [ell, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem orb_basis {u : σ.E} (hu : σ.IsKFiniteVector (Kre n) u) : ∃ (m : ℕ) (b : Fin m → σ.E), (∀ i, σ.IsKFiniteVector (Kre n) (b i)) ∧
    ∀ k ∈ Kre n, ∃ c : Fin m → ℂ, (∀ i, ‖c i‖ ≤ ‖u‖) ∧ σ.ρ k u = ∑ i, c i • b i := by
  let W := Submodule.span ℂ ((fun k => σ.ρ k u) '' (Kre n : Set _))
  have : FiniteDimensional ℂ W := hu
  have inv : ∀ k ∈ Kre n, ∀ x ∈ W, σ.ρ k x ∈ W := fun k hk x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨k', h', rfl⟩ := hx; exact Submodule.subset_span ⟨k * k', mul_mem hk h', by simp only [map_mul]; rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  let b := stdOrthonormalBasis ℂ W
  refine ⟨_, fun i => b i, fun i => Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩; exact inv k hk _ (b i).2)), fun k hk => ?_⟩
  let x : W := ⟨σ.ρ k u, Submodule.subset_span ⟨k, hk, rfl⟩⟩
  refine ⟨fun i => inner ℂ (b i) x, fun i => (norm_inner_le_norm _ _).trans (le_of_eq ?_), ?_⟩
  · rw [b.orthonormal.1 i, one_mul]; exact (σ.ρ k).norm_map u
  · simpa using congrArg Subtype.val (b.sum_repr' x).symm
end Hs
open Hs AutomorphicRepresentationsGL.Sp SymplecticTransfer AdelicSymplecticBasics AutomorphicComparison
theorem hecht_schmid_leading_exponents : HechtSchmidLeadingExponents := by
  rintro n σ lam - ⟨h2, Y, L, hY, hL, hA⟩
  let d : Dat σ := ⟨Y, L, hL⟩
  refine ⟨{ν | (∃ (p : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ), ν = fun i => ((e i : ℤ) : ℝ) * lam (p i)) ∧
    ∀ i, ∑ j ∈ Finset.Iic i, ν j < 0}, fun _ h => h, fun η hη u u' hu hu' => ?_⟩
  have nf : ∀ v v' H, ‖d.f v v' H‖ = Real.exp (weylVectorEval H) * ‖σ.co v v' (dgR H)‖ := fun v v' H => by simp [Dat.f]
  have dc := fun v v' : d.Y => decay σ h2 ((hY _).1 v.2) ((hY _).1 v'.2)
  have G := d.all (lam := lam) hA (μ := fun i => ∑ j, η j * Hs.om i j) (eq_top_iff.2 fun v _ v' =>
    let ⟨C, h⟩ := (dc v v').1
    ⟨C, 0, le_trans (by positivity) (h 0), fun H _ => by simpa [ell, nf] using h H⟩) (fun i w hw => by
      obtain ⟨p, e, a, b⟩ := sort_ex lam w.1 w.2 i hw
      have := hη _ ⟨⟨p, e, rfl⟩, a⟩ _ (cham_om i)
      rwa [sum_mul_coweight_eq_sum_Iic, b] at this) fun i v v' H => by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [nf]
      exact (dc v v').2 _ i (by simpa [Hs.om] using tendsto_atTop_add_const_left _ (H i) tendsto_id)
  obtain ⟨m, b, kb, hb⟩ := orb_basis hu
  obtain ⟨m', b', kb', hb'⟩ := orb_basis hu'
  choose C q c0 h using fun i j => (G ▸ Submodule.mem_top : (⟨b i, (hY _).2 (kb i)⟩ : d.Y) ∈ d.Gd _) ⟨b' j, (hY _).2 (kb' j)⟩
  refine ⟨∑ i, ∑ j, ‖u‖ * ‖u'‖ * C i j, ∑ i, ∑ j, q i j, fun H hH k hk k' hk' => ?_⟩
  obtain ⟨c, c1, e⟩ := hb k' hk'
  obtain ⟨c', c1', e'⟩ := hb' k⁻¹ (inv_mem hk)
  have : σ.co u u' (k * dgR H * k') = inner ℂ (σ.ρ k⁻¹ u') (σ.ρ (dgR H) (σ.ρ k' u)) := by
    rw [WhittakerFunctionals.rho_adj, inv_inv, URep.co, map_mul, map_mul]; rfl
  rw [this, e, e']
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  have k := h i j H hH
  rw [nf, simpleRootCombination_coweight_eq_sum_mul, ← le_div_iff₀' (Real.exp_pos _)] at k
  have qq : q i j ≤ ∑ i, ∑ j, q i j := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, q i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have := c0 i j
  rw [norm_mul, norm_mul, RCLike.norm_conj, Real.exp_sub]
  calc _ ≤ ‖u‖ * (‖u'‖ * (C i j * Real.exp (∑ j, η j * H j) * (1 + ‖H‖) ^ (∑ i, ∑ j, q i j) / Real.exp (weylVectorEval H))) := by
        gcongr
        · exact c1 i
        · exact c1' j
        · refine k.trans ?_
          gcongr; simp
    _ = _ := by ring
end LocalHarmonicAnalysis
end
end
