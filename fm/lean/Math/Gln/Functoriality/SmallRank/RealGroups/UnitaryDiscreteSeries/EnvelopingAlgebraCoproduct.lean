import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
abbrev I (n : ℕ) := Fin n
abbrev M (n : ℕ) := Matrix (I n) (I n) ℂ
abbrev GlEnvelopingAlgebra (n : ℕ) := UniversalEnvelopingAlgebra ℂ (M n)
def io : M n →ₗ[ℂ] GlEnvelopingAlgebra n := (UniversalEnvelopingAlgebra.ι ℂ : M n →ₗ⁅ℂ⁆ GlEnvelopingAlgebra n).toLinearMap
theorem lift_envelopingInclusion {A : Type*} [Ring A] [Algebra ℂ A] (f : M n →ₗ⁅ℂ⁆ A) (Y) :
    UniversalEnvelopingAlgebra.lift ℂ f (io Y) = f Y := UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
theorem envelopingInclusion_commutator (X Y : M n) : io X * io Y - io Y * io X = io (X * Y - Y * X) :=
  ((UniversalEnvelopingAlgebra.ι ℂ : M n →ₗ⁅ℂ⁆ GlEnvelopingAlgebra n).map_lie X Y).symm
def up : M n →ₐ[ℂ] Matrix (I n) (I n) (GlEnvelopingAlgebra n) := (Algebra.ofId ℂ (GlEnvelopingAlgebra n)).mapMatrix
@[simp] theorem up_apply (A : M n) (a b) : up A a b = algebraMap ℂ _ (A a b) := rfl
abbrev sc (z : GlEnvelopingAlgebra n) : Matrix (I n) (I n) (GlEnvelopingAlgebra n) := diagonal fun _ => z
theorem up_mul (A : M n) (N : Matrix (I n) (I n) (GlEnvelopingAlgebra n)) (a b) : (up A * N) a b = ∑ c, A a c • N c b := by
  simp [mul_apply, Algebra.smul_def]
theorem mul_up (A : M n) (N : Matrix (I n) (I n) (GlEnvelopingAlgebra n)) (a b) : (N * up A) a b = ∑ c, A c b • N a c := by
  simp [mul_apply, Algebra.smul_def, Algebra.commutes]
theorem up_sc (A : M n) (z) : up A * sc z = sc z * up A := by
  ext a b; simp [Algebra.commutes]
theorem sc_add (x y : GlEnvelopingAlgebra n) : sc (x + y) = sc x + sc y := (diagonal_add _ _).symm
theorem sc_mul (x y : GlEnvelopingAlgebra n) : sc (x * y) = sc x * sc y := (diagonal_mul_diagonal _ _).symm
theorem sc_smul (c : ℂ) (x : GlEnvelopingAlgebra n) : sc (c • x) = c • sc x := by rw [sc, sc, ← diagonal_smul]; rfl
def dl (Y : M n) : Matrix (I n) (I n) (GlEnvelopingAlgebra n) := up Y + sc (io Y)
def δ : GlEnvelopingAlgebra n →ₐ[ℂ] Matrix (I n) (I n) (GlEnvelopingAlgebra n) := UniversalEnvelopingAlgebra.lift ℂ
  { toFun := dl
    map_add' := fun X Y => by
      show up (X + Y) + _ = _
      simp only [dl, map_add, sc_add]; abel
    map_smul' := fun c X => by
      show up (c • X) + _ = _
      simp only [dl, map_smul, sc_smul, smul_add, RingHom.id_apply]
    map_lie' := fun {X Y} => by
      show up (X * Y - Y * X) + sc (io (X * Y - Y * X)) = dl X * dl Y - dl Y * dl X
      rw [← envelopingInclusion_commutator]
      simp only [dl, map_sub, map_mul, mul_add, add_mul, up_sc, diagonal_mul_diagonal, ← diagonal_sub]
      abel }
theorem coproduct_envelopingInclusion (Y : M n) : δ (io Y) = dl Y := lift_envelopingInclusion _ _
inductive Fil : ℕ → GlEnvelopingAlgebra n → Prop
  | zero d : Fil d 0
  | one : Fil 1 1
  | add {d x y} : Fil d x → Fil d y → Fil d (x + y)
  | smul {d x} (c : ℂ) : Fil d x → Fil d (c • x)
  | succ {d x} : Fil d x → Fil (d + 1) x
  | mul {d x} (X : M n) : Fil d x → Fil (d + 1) (io X * x)
def FiltrationSubmodule₂ (d : ℕ) : Submodule ℂ (GlEnvelopingAlgebra n) := ⟨⟨⟨{x | Fil d x}, .add⟩, .zero d⟩, fun c _ => .smul c⟩
theorem Fil.mono {d e} {x : GlEnvelopingAlgebra n} (h : Fil d x) (k : d ≤ e) : Fil e x := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem U_ind {P : GlEnvelopingAlgebra n → Prop} (h1 : ∀ c, P (algebraMap ℂ _ c)) (h2 : ∀ X, P (io X))
    (h3 : ∀ x y, P x → P y → P (x * y)) (h4 : ∀ x y, P x → P y → P (x + y)) (z) : P z := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℂ (M n) t = z := Quotient.exists_rep z
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact h1 r
  | ι x => exact h2 x
  | mul a b ha hb => rw [map_mul]; exact h3 _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h4 _ _ ha hb
theorem fil_ex (z : GlEnvelopingAlgebra n) : ∃ d, Fil d z := by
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
theorem fil_low {d} {x : GlEnvelopingAlgebra n} (h : Fil d x) : (d = 0 → x = 0) ∧ (d = 1 → ∃ c, x = algebraMap ℂ _ c) := by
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
def Φ : Matrix (I n) (I n) (GlEnvelopingAlgebra n) →ₗ[ℂ] GlEnvelopingAlgebra n where
  toFun N := ∑ a, ∑ b, io (single a b 1) * N a b
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]
theorem Φ_up (A : M n) (z) : Φ (up A * sc z) = io A * z := by
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Finset.sum_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk, mul_diagonal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (A a b) = A a b • single a b (1 : ℂ) by simp, map_smul]
  simp [← Algebra.smul_def]
theorem Φ_fil {d} {N : Matrix (I n) (I n) (GlEnvelopingAlgebra n)} (h : ∀ a b, Fil d (N a b)) : Fil (d + 1) (Φ N) :=
  show ∑ a, ∑ b, io (single a b 1) * N a b ∈ FiltrationSubmodule₂ _ from
  (FiltrationSubmodule₂ _).sum_mem fun a _ => (FiltrationSubmodule₂ _).sum_mem fun b _ => (h a b).mul (single a b 1)
theorem euler {d} {z : GlEnvelopingAlgebra n} (h : Fil d z) : (∀ a b, Fil (d - 1) ((δ z - sc z) a b)) ∧
    Fil (d - 1) (Φ (δ z - sc z) - ((d - 1) : ℂ) • z) := by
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
    convert (a.2.mono (Nat.sub_le d 1)).add (h.smul (-1)) using 1
    · simp
    push_cast; module
  | @mul d x X h a =>
    obtain rfl | ⟨d, rfl⟩ : d = 0 ∨ ∃ e, d = e + 1 := by cases d <;> simp
    · simp [(fil_low h).1 rfl, Fil.zero]
    simp only [Nat.add_sub_cancel] at a ⊢
    set N := δ x - sc x with hN
    have e : δ (io X * x) - sc (io X * x) = up X * sc x + up X * N + sc (io X) * N := by
      rw [map_mul, coproduct_envelopingInclusion, dl, hN, sc_mul]; noncomm_ring
    have f1 : ∀ p q, Fil d ((up X * N) p q) := fun p q => by
      rw [up_mul]; exact (FiltrationSubmodule₂ _).sum_mem fun c _ => (a.1 _ _).smul _
    rw [e]
    refine ⟨fun p q => ((?_ : Fil _ _).add (f1 p q).succ).add ?_, ?_⟩
    · simpa [← Algebra.smul_def] using h.smul _
    · simpa using (a.1 p q).mul X
    have g : Φ (sc (io X) * N) = io X * Φ N - ∑ p, ∑ q, io (X * single p q 1 - single p q 1 * X) * N p q := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, diagonal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← envelopingInclusion_commutator]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by noncomm_ring
    have f2 : Fil (d + 1) (∑ p, ∑ q, io (X * single p q 1 - single p q 1 * X) * N p q) :=
      (FiltrationSubmodule₂ _).sum_mem fun p _ => (FiltrationSubmodule₂ _).sum_mem fun q _ => (a.1 p q).mul _
    rw [map_add, map_add, Φ_up, g]
    convert ((Φ_fil f1).add (a.2.mul X)).add (f2.smul (-1)) using 1
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc]; push_cast; module
def Good (wt : I n → ℤ) {κ : Type} [Fintype κ] [DecidableEq κ] (φ : GlEnvelopingAlgebra n →ₐ[ℂ] Matrix κ κ ℂ) (w : κ → ℤ) : Prop :=
  (∀ Y Y' : M n, Y' = Yᴴ → φ (io Y') = (φ (io Y))ᴴ) ∧
  ∀ Y : M n, (∀ a b, Y a b ≠ 0 → wt b < wt a) → ∀ x y, φ (io Y) x y ≠ 0 → w y < w x
def VanishesInWeightRepresentations (wt : I n → ℤ) (z : GlEnvelopingAlgebra n) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : GlEnvelopingAlgebra n →ₐ[ℂ] Matrix κ κ ℂ) w, Good wt φ w → φ z = 0
theorem VanishesInWeightRepresentations.δ {wt} {z : GlEnvelopingAlgebra n} (h : VanishesInWeightRepresentations wt z) (a b) : VanishesInWeightRepresentations wt ((δ z - sc z) a b) := fun κ _ _ φ w g => by
  let ψ : GlEnvelopingAlgebra n →ₐ[ℂ] Matrix (I n × κ) (I n × κ) ℂ :=
    (compAlgEquiv (I n) κ ℂ ℂ).toAlgHom.comp (φ.mapMatrix.comp Hs.δ)
  have e : ∀ u x y, ψ u x y = φ (Hs.δ u x.1 y.1) x.2 y.2 := fun _ _ _ => rfl
  have e' : ∀ Y x y, ψ (io Y) x y = Y x.1 y.1 * (1 : Matrix κ κ ℂ) x.2 y.2 +
      if x.1 = y.1 then φ (io Y) x.2 y.2 else 0 := fun Y x y => by
    rw [e, coproduct_envelopingInclusion]; simp [dl, diagonal_apply, algebraMap_matrix_apply, one_apply]; split_ifs <;> simp
  have := h _ ψ (fun x => wt x.1 + w x.2) ⟨fun Y Y' t => ?_, fun Y t x y s => ?_⟩
  · have h2 : φ (Hs.δ z a b) = 0 := by ext x y; exact (e z (a, x) (b, y)).symm.trans (by rw [this]; rfl)
    simp [h2, diagonal_apply]; split_ifs <;> simp [h κ φ w g]
  · ext x y; rw [conjTranspose_apply, e', e', g.1 Y Y' t, t]; simp [one_apply, eq_comm, apply_ite (starRingEnd ℂ)]
  · rw [e'] at s
    by_cases k : x.1 = y.1
    · have : Y x.1 y.1 = 0 := by_contra fun z => by have := t _ _ z; rw [k] at this; omega
      have := g.2 Y t x.2 y.2 (by rw [this] at s; simpa [k] using s)
      simp only [k]; omega
    · simp only [k, if_false, add_zero, ne_eq, mul_eq_zero, not_or, one_apply, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at s
      have := t _ _ s.1
      simp only [s.2]; omega
theorem VanishesInWeightRepresentations.zero {wt} {z : GlEnvelopingAlgebra n} (h : VanishesInWeightRepresentations wt z) : z = 0 := by
  obtain ⟨d, f⟩ := fil_ex z
  induction d generalizing z with
  | zero => exact (fil_low f).1 rfl
  | succ d ih =>
    rcases d with _ | d
    · obtain ⟨c, rfl⟩ := (fil_low f).2 rfl
      have := h Unit (UniversalEnvelopingAlgebra.lift ℂ 0) 0 ⟨fun _ _ _ => by simp [lift_envelopingInclusion], fun _ _ _ _ => by simp [lift_envelopingInclusion]⟩
      rw [AlgHom.commutes] at this
      have := congrFun₂ this () ()
      simp [algebraMap_matrix_apply] at this; simp [this]
    have e := euler f
    have : Hs.δ z - sc z = 0 := by ext a b; exact ih (h.δ a b) (e.1 a b)
    have e2 := e.2
    rw [this] at e2
    refine ih h ?_
    convert e2.smul (-((d + 1) : ℂ)⁻¹) using 1
    · simp
    rw [map_zero, zero_sub, smul_neg, neg_smul, neg_neg, smul_smul]; push_cast
    rw [add_sub_cancel_right, inv_mul_cancel₀ (by norm_cast), one_smul]
abbrev E (a b : I n) : GlEnvelopingAlgebra n := io (single a b 1)
def MatrixUnitRightIdeal (p : I n → I n → Prop) : Submodule ℂ (GlEnvelopingAlgebra n) :=
  Submodule.span ℂ {x | ∃ (a b : I n) (u : _), p a b ∧ x = E a b * u}
theorem hc_inj {p : I n → I n → Prop} (hp : ∀ a b, p a b → a < b) {z : GlEnvelopingAlgebra n} (h : z ∈ MatrixUnitRightIdeal p)
    (c : ∀ a b, p a b → E b a * z = z * E b a) : z = 0 := by
  refine VanishesInWeightRepresentations.zero (wt := fun a => ((a : ℕ) : ℤ)) fun κ _ _ φ w g => by_contra fun ne => ?_
  obtain ⟨x, hx, mx⟩ := Finset.exists_max_image (Finset.univ.filter fun x => ∃ y, φ z y x ≠ 0) w (by
    by_contra q; refine ne ?_; ext y x; by_contra s; exact q ⟨x, by simpa using ⟨y, s⟩⟩)
  have key : ∀ u ∈ MatrixUnitRightIdeal p, ∀ y, ((φ u)ᴴ * φ z) y x = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, b, v, s, rfl⟩ := hu
      intro y
      rw [map_mul, conjTranspose_mul, ← g.1 (single a b 1) (single b a 1) (by simp), Matrix.mul_assoc, ← map_mul,
        c a b s, map_mul, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases k : φ (E b a) t x = 0
      · rw [k, mul_zero]
      have := g.2 _ (fun a' b' e => by
        have := hp _ _ s
        rw [single_apply] at e
        split_ifs at e with q
        · obtain ⟨rfl, rfl⟩ := q; exact Int.ofNat_lt.2 this
        · simp at e) t x k
      rw [mul_apply, Finset.sum_eq_zero fun r _ => ?_, zero_mul]
      by_contra q
      have := mx t (by simpa using ⟨r, right_ne_zero_of_mul q⟩)
      omega
    | zero => simp
    | add a b _ _ ha hb => intro y; simp [Matrix.add_mul, ha y, hb y]
    | smul a b _ hb => intro y; simp [hb y]
  obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hx).2
  have := key z h x
  simp only [mul_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
  norm_cast at this
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _] at this
  exact hy (by simpa using this y (Finset.mem_univ _))
end UnitaryWhittaker.Hs
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
abbrev EnvelopingAlgebraMatrix (n : ℕ) := Matrix (I n) (I n) (GlEnvelopingAlgebra n)
theorem matrixUnit_commutator (x y a c : I n) : E x y * E a c - E a c * E x y =
    (if y = a then E x c else 0) - if x = c then E a y else 0 := by
  rw [envelopingInclusion_commutator, map_sub]; congr 1
  · split_ifs with h
    · subst h; simp
    · simp [single_mul_single_of_ne, h]
  · split_ifs with h
    · subst h; simp
    · simp [single_mul_single_of_ne, Ne.symm h]
def ad (x y : I n) : EnvelopingAlgebraMatrix n := sc (E x y) - single y x 1
theorem ad_iff {x y : I n} {N : EnvelopingAlgebraMatrix n} : Commute (ad x y) N ↔ ∀ a b, E x y * N a b - N a b * E x y =
    (if y = a then N x b else 0) - if x = b then N a y else 0 := by
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  have h1 : (single y x (1 : GlEnvelopingAlgebra n) * N) a b = if y = a then N x b else 0 := by
    simp [mul_apply, single_apply, ite_and]
  have h2 : (N * single y x (1 : GlEnvelopingAlgebra n)) a b = if x = b then N a y else 0 := by
    simp [mul_apply, single_apply, ite_and]
  simp only [ad, sub_mul, mul_sub, Matrix.sub_apply, h1, h2, diagonal_mul, mul_diagonal]
  exact sub_eq_sub_iff_sub_eq_sub
def Eν (ν : I n → ℤ) : EnvelopingAlgebraMatrix n := of fun a c => if ν c = ν a then E a c else 0
def EnvelopingMatrixSequence₂ (ν : I n → ℤ) : ℕ → EnvelopingAlgebraMatrix n
  | 0 => 1
  | k + 1 => (Eν ν + diagonal fun a => ∑ c, if ν c < ν a then 1 else 0) * EnvelopingMatrixSequence₂ ν k -
      diagonal fun a => ∑ c, if ν c < ν a then EnvelopingMatrixSequence₂ ν k c c else 0
theorem Sq_succ (ν : I n → ℤ) (k a b) : EnvelopingMatrixSequence₂ ν (k + 1) a b = ∑ c, if ν c = ν a then E a c * EnvelopingMatrixSequence₂ ν k c b else
    if ν c < ν a then EnvelopingMatrixSequence₂ ν k a b - if a = b then EnvelopingMatrixSequence₂ ν k c c else 0 else 0 := by
  rw [EnvelopingMatrixSequence₂, add_mul, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_apply, Finset.sum_mul, diagonal_apply,
    show ∀ f : I n → GlEnvelopingAlgebra n, (if a = b then ∑ c, f c else 0) = ∑ c, if a = b then f c else 0 from
      fun f => by split_ifs <;> simp, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Eν, of_apply]
  split_ifs <;> first | omega | simp
theorem cm_diag {x y : I n} {f : I n → GlEnvelopingAlgebra n} (h : f x = f y) (c : ∀ a, E x y * f a = f a * E x y) :
    Commute (ad x y) (diagonal f) := ad_iff.2 fun a b => by
  simp only [diagonal_apply]
  by_cases p : y = a <;> by_cases q : x = b
  · subst p q; by_cases r : y = x
    · subst r; simp [c]
    · simp [r, h]
  · subst p; simp [q]; split_ifs <;> simp [c]
  · subst q; simp [p, Ne.symm p]; split_ifs <;> simp [c]
  · simp [p, q]; split_ifs <;> simp [c]
theorem cm_tr {x y : I n} {N : EnvelopingAlgebraMatrix n} (h : Commute (ad x y) N) (p : I n → Prop) [DecidablePred p] (e : p x ↔ p y) :
    E x y * (∑ c, if p c then N c c else 0) = (∑ c, if p c then N c c else 0) * E x y := by
  rw [← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (g := fun c => (if y = c then if p c then N x c else 0 else 0) -
      if x = c then if p c then N c y else 0 else 0) fun c _ => by
      have := ad_iff.1 h c c
      by_cases q : p c <;> simp [q, this], Finset.sum_sub_distrib]
  simp [e]
theorem cm_Sq {ν : I n → ℤ} {x y : I n} (h : ν x = ν y) (k) : Commute (ad x y) (EnvelopingMatrixSequence₂ ν k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih =>
    refine (Commute.mul_right (Commute.add_right (ad_iff.2 fun a b => ?_) (cm_diag (by simp only [h]) fun a => ?_))
      ih).sub_right (cm_diag (by simp only [h]) fun a => cm_tr ih _ (by rw [h]))
    · simp only [Eν, of_apply]
      by_cases q : ν b = ν a
      · simp only [q, if_true, matrixUnit_commutator]; congr 1 <;> split_ifs with r s <;> first | rfl | (subst r; omega)
      · simp only [q, if_false, mul_zero, zero_mul, sub_zero]
        split_ifs <;> first | (subst_vars; omega) | simp
    · exact Commute.sum_right _ _ _ fun c _ => by split_ifs <;> simp
theorem matrixUnitRightIdeal_mul_mem {p} {x : GlEnvelopingAlgebra n} (h : x ∈ MatrixUnitRightIdeal p) (y) : x * y ∈ MatrixUnitRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu => obtain ⟨a, b, v, s, rfl⟩ := hu; exact Submodule.subset_span ⟨a, b, v * y, s, mul_assoc ..⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb
theorem matrixUnit_mul_mem_matrixUnitRightIdeal {p : I n → I n → Prop} {x y : I n} (z : ∀ c, (p y c → p x c) ∧ (p c x → p c y))
    {u : GlEnvelopingAlgebra n} (h : u ∈ MatrixUnitRightIdeal p) : E x y * u ∈ MatrixUnitRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, v, s, rfl⟩ := hu
    rw [show E x y * (E a b * v) = E a b * (E x y * v) + (E x y * E a b - E a b * E x y) * v by noncomm_ring,
      matrixUnit_commutator, sub_mul]
    refine add_mem (Submodule.subset_span ⟨a, b, _, s, rfl⟩) (sub_mem ?_ ?_) <;> split_ifs with q
    · subst q; exact Submodule.subset_span ⟨_, _, _, (z _).1 s, rfl⟩
    · simp
    · subst q; exact Submodule.subset_span ⟨_, _, _, (z _).2 s, rfl⟩
    · simp
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
theorem bd_Sq (ν : I n → ℤ) (k) : ∀ a b, ν a ≠ ν b → EnvelopingMatrixSequence₂ ν k a b = 0 := by
  induction k with
  | zero => intro a b r; simp [EnvelopingMatrixSequence₂, one_apply]; rintro rfl; simp at r
  | succ k ih =>
    intro a b r
    have : a ≠ b := by rintro rfl; simp at r
    rw [Sq_succ]; refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with q
    · rw [ih c b (by omega), mul_zero]
    · simp [ih a b r, this]
    · rfl
theorem red {τ ν : I n → ℤ} (mono : ∀ a b, τ a < τ b → ν a < ν b) (k) : ∀ a b, ν a ≤ ν b →
    EnvelopingMatrixSequence₂ τ k a b - EnvelopingMatrixSequence₂ ν k a b ∈ MatrixUnitRightIdeal fun a b => τ a = τ b ∧ ν a < ν b := by
  induction k with
  | zero => intro a b _; simp [EnvelopingMatrixSequence₂]
  | succ k ih =>
    intro a b hr
    rw [Sq_succ, Sq_succ, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun c _ => ?_
    have t : (EnvelopingMatrixSequence₂ τ k a b - if a = b then EnvelopingMatrixSequence₂ τ k c c else 0) - (EnvelopingMatrixSequence₂ ν k a b - if a = b then EnvelopingMatrixSequence₂ ν k c c else 0) ∈
        MatrixUnitRightIdeal fun a b => τ a = τ b ∧ ν a < ν b := by
      split_ifs
      · convert sub_mem (ih a b hr) (ih c c le_rfl) using 1; abel
      · simpa using ih a b hr
    have m1 := mono a c
    have m2 := mono c a
    rcases lt_trichotomy (τ c) (τ a) with l | l | l
    · rwa [if_neg l.ne, if_pos l, if_neg (m2 l).ne, if_pos (m2 l)]
    swap
    · rw [if_neg l.ne', if_neg l.not_gt, if_neg (m1 l).ne', if_neg (m1 l).not_gt]; simp
    rw [if_pos l]
    rcases lt_trichotomy (ν c) (ν a) with q | q | q
    · have c1 := ad_iff.1 (cm_Sq (ν := τ) l.symm k) c b
      have c2 := ih c b (by omega)
      rw [bd_Sq ν k c b (by omega), sub_zero] at c2
      rw [if_neg q.ne, if_pos q, eq_add_of_sub_eq c1, if_pos rfl]
      convert add_mem t (matrixUnitRightIdeal_mul_mem c2 (E a c)) using 1
      abel
    · rw [if_pos q, ← mul_sub]
      exact matrixUnit_mul_mem_matrixUnitRightIdeal (fun x => by omega) (ih c b (by omega))
    · rw [if_neg q.ne', if_neg q.not_gt, sub_zero]
      exact Submodule.subset_span ⟨_, _, _, ⟨l.symm, q⟩, rfl⟩
theorem Sq_zero (k) : EnvelopingMatrixSequence₂ (0 : I n → ℤ) k = ElementaryImageMatrix io ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', ← ih, EnvelopingMatrixSequence₂]; simp [Eν, ElementaryImageMatrix]
end UnitaryWhittaker.Hs
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace Topology
open SymplecticTransfer LocalHarmonicAnalysis
def Ωe (g : UC (SplitHermitianForm₃ κ)) : PolynomialGaussianSpace κ ≃ₗ[ℂ] PolynomialGaussianSpace κ := LinearEquiv.ofLinearMap (Ω g) (Ω g⁻¹)
  (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
  (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
def ρ0 (g : UC (SplitHermitianForm₃ κ)) : L2 κ ≃ₗᵢ[ℂ] L2 κ := (Ωe g).extendOfIsometry j j dense dense (Ω_norm g)
theorem ρ0_j (g : UC (SplitHermitianForm₃ κ)) (f) : ρ0 g (j f) = j (Ω g f) := LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f
def ρ : UC (SplitHermitianForm₃ κ) →* (L2 κ ≃ₗᵢ[ℂ] L2 κ) := MonoidHom.mk' ρ0 fun g k => LinearIsometryEquiv.ext fun x => by
  refine congrFun (dense.equalizer (ρ0 (g * k)).continuous (ρ0 g * ρ0 k).continuous (funext fun f => ?_)) x
  simp only [Function.comp, LinearIsometryEquiv.coe_mul, ρ0_j, map_mul, Module.End.mul_apply]
theorem ρ_j (g : UC (SplitHermitianForm₃ κ)) (f) : ρ g (j f) = j (Ω g f) := ρ0_j g f
theorem adj_a (I) (h f : PolynomialGaussianSpace κ) : ⟪j h, j (a I f)⟫_ℂ = ⟪j (R (st (ea I)) h), j f⟫_ℂ := by rw [← R_ea_apply, adj_R']
theorem adj_b (I) (h f : PolynomialGaussianSpace κ) : ⟪j h, j (b I f)⟫_ℂ = ⟪j (R (st (eb I)) h), j f⟫_ℂ := by rw [← R_eb_apply, adj_R']
theorem mat_cont : Continuous (mat : UC (SplitHermitianForm₃ κ) → _) := Units.continuous_val.comp continuous_subtype_val
theorem wc (f : PolynomialGaussianSpace κ) : ∀ h, Continuous fun g => ⟪j h, j (Ω g f)⟫_ℂ := by
  induction f using polynomialGaussianSpace_induction with
  | hG Z hZ => intro h; simp only [Ω_G]; exact cont_G h hZ
  | h0 => intro h; simp only [map_zero]; exact continuous_const
  | ha f f' h1 h2 => intro h; simp only [map_add, inner_add_right]; exact (h1 h).add (h2 h)
  | hs c f h1 => intro h; simp only [map_smul, inner_smul_right]; exact continuous_const.mul (h1 h)
  | h1 i f h1 =>
    intro h; simp only [Ω_a, map_sum, map_smul, inner_sum, inner_smul_right, adj_a]
    exact continuous_finsetSum _ fun J _ => (mat_cont.matrix_elem _ _).mul (h1 _)
  | h2 i f h1 =>
    intro h; simp only [Ω_b, map_sum, map_smul, inner_sum, inner_smul_right, adj_b]
    exact continuous_finsetSum _ fun J _ => ((mat_cont.comp continuous_inv).matrix_elem _ _).mul (h1 _)
theorem sc (f : PolynomialGaussianSpace κ) : Continuous fun g => j (Ω g f) := continuous_iff_continuousAt.2 fun g0 => by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ g, ‖j (Ω g f) - j (Ω g0 f)‖ = √(‖j f‖ ^ 2 - 2 * (⟪j (Ω g0 f), j (Ω g f)⟫_ℂ).re + ‖j f‖ ^ 2) := fun g => by
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), @norm_sub_sq ℂ, Ω_norm, Ω_norm]; rfl
  have h0 := e g0
  rw [sub_self, norm_zero] at h0
  simp only [e]; rw [h0]
  have := wc f (Ω g0 f)
  exact (show Continuous fun g => √(‖j f‖ ^ 2 - 2 * (⟪j (Ω g0 f), j (Ω g f)⟫_ℂ).re + ‖j f‖ ^ 2) by
    fun_prop).tendsto g0
theorem ρ_cont (x : L2 κ) : Continuous fun g => ρ g x := continuous_of_uniform_approx_of_continuous fun u hu => by
  obtain ⟨ε, hε, H⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨f, hf⟩ := dense.exists_dist_lt x hε
  exact ⟨_, sc f, fun g => H (by rwa [← ρ_j, LinearIsometryEquiv.dist_map])⟩
def dΩ (X : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) : Module.End ℂ (PolynomialGaussianSpace κ) := ∑ I, ∑ J, X I J • (a I * b J)
theorem dΩ_app (X) (f : PolynomialGaussianSpace κ) : dΩ X f = ∑ I, ∑ J, X I J • a I (b J f) := by simp [dΩ]
theorem aa' (I J) (f : PolynomialGaussianSpace κ) : a I (a J f) = a J (a I f) := LinearMap.congr_fun (aa I J) f
theorem bb' (I J) (f : PolynomialGaussianSpace κ) : b I (b J f) = b J (b I f) := LinearMap.congr_fun (bb I J) f
theorem ba'' (I J) (f : PolynomialGaussianSpace κ) : b I (a J f) = a J (b I f) + if I = J then f else 0 := by
  have := LinearMap.congr_fun (ba I J) f
  split_ifs at this ⊢ <;> simpa using this
theorem dΩ_a (X K) (f : PolynomialGaussianSpace κ) : dΩ X (a K f) = ∑ I, X I K • a I f + a K (dΩ X f) := by
  simp only [dΩ_app, ba'', map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib, apply_ite (a _), map_zero,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, aa' K]
  exact add_comm _ _
theorem dΩ_b (X K) (f : PolynomialGaussianSpace κ) : dΩ X (b K f) = ∑ J, (-X) K J • b J f + b K (dΩ X f) := by
  simp only [dΩ_app, ba'', map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib,
    smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    bb' K, Matrix.neg_apply, polynomialGaussian_neg_smul, Finset.sum_neg_distrib]
  abel
theorem dΩ_G (X : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) (Z hZ) : dΩ X (G Z hZ) =
    Q (X.toBlocks₁₁ * Z + X.toBlocks₁₂ - Z * (X.toBlocks₂₁ * Z + X.toBlocks₂₂)) (G Z hZ) -
      (X.toBlocks₂₁ * Z + X.toBlocks₂₂).trace • G Z hZ := by
  have h1 : ∀ I, ∑ J, X I J • a I (b J (G Z hZ)) = ∑ k, (X * fromRows Z (1 : Matrix κ κ ℂ) : Matrix _ κ ℂ) I k • a I (b (.inr k) (G Z hZ)) := by
    intro I
    simp only [Fintype.sum_sum_type, b_G, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_apply,
      fromRows_apply_inl, fromRows_apply_inr, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_smul, Finset.sum_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have h2 : X * fromRows Z 1 = fromRows (X.toBlocks₁₁ * Z + X.toBlocks₁₂) (X.toBlocks₂₁ * Z + X.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks X]
    rw [fromBlocks_mul_fromRows]; simp
  have h3 : ∀ i k, a (.inr i) (b (.inr k) (G Z hZ)) =
      -∑ l, Z l i • a (.inl l) (b (.inr k) (G Z hZ)) - if i = k then G Z hZ else 0 := fun i k => by
    have := ba'' (.inr k) (.inr i) (G Z hZ)
    simp only [a_G, map_neg, map_sum, map_smul, ba'', reduceCtorEq, if_false, add_zero, Sum.inr.injEq,
      eq_comm (a := k)] at this
    rw [this, add_sub_cancel_right]
  generalize X.toBlocks₁₁ * Z + X.toBlocks₁₂ = M at *
  generalize X.toBlocks₂₁ * Z + X.toBlocks₂₂ = N at *
  have sms : ∀ (c : ℂ) (f g : PolynomialGaussianSpace κ), c • (f - g) = c • f - c • g := smul_sub
  simp only [dΩ_app, h1, h2]
  simp only [Fintype.sum_sum_type, fromRows_apply_inl, fromRows_apply_inr, h3, Q, sms, smn,
    smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.sub_apply, polynomialGaussian_sub_smul,
    mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, trace, diag, Finset.sum_neg_distrib]
  have : ∑ i, ∑ k, ∑ l, (N i k * Z l i) • a (.inl l) (b (.inr k) (G Z hZ)) =
      ∑ l, ∑ k, ∑ i, (Z l i * N i k) • a (.inl l) (b (.inr k) (G Z hZ)) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; simp only [mul_comm]
  rw [this]; abel
variable {X : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ} {γ : ℝ → UC (SplitHermitianForm₃ κ)} (hγ : IsOneParameterSubgroup₂ X γ)
theorem mat_inj {g k : UC (SplitHermitianForm₃ κ)} (h : mat g = mat k) : g = k := Subtype.ext (Units.ext h)
include hγ
theorem γ_zero : γ 0 = 1 := mat_inj (by rw [hγ, zero_smul, NormedSpace.exp_zero, mat_one])
theorem γ_add (s t : ℝ) : γ (s + t) = γ s * γ t := mat_inj (by
  rw [mat_mul, hγ, hγ, hγ, add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)])
theorem hasMatrixDerivAt_curve : HasMatrixDerivAt (fun t => mat (γ t)) X 0 := by
  rw [show (fun t => mat (γ t)) = _ from funext hγ]; exact HasMatrixDerivAt.exp X
theorem γ_MD' : HasMatrixDerivAt (fun t => mat (γ t)⁻¹) (-X) 0 := by
  have := (hasMatrixDerivAt_curve hγ).inv (fun s => isUnit_det_of_right_inverse (mul_inv (γ s))) (by rw [γ_zero hγ, mat_one])
  simpa only [inv_eq_right_inv (mul_inv _)] using this
open scoped Matrix.Norms.Operator in
theorem γ_cont : Continuous γ := by
  have h : Continuous fun t => mat (γ t) := by
    rw [show (fun t => mat (γ t)) = _ from funext hγ]
    exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨h, ?_⟩) fun t => (γ t).2
  show Continuous fun t => mat (γ t)⁻¹
  simp only [inv_eq]
  exact (continuous_const.matrix_mul h.matrix_conjTranspose).matrix_mul continuous_const
theorem wd0 (f : PolynomialGaussianSpace κ) : ∀ h, HasDerivAt (fun t => ⟪j h, j (Ω (γ t) f)⟫_ℂ) ⟪j h, j (dΩ X f)⟫_ℂ 0 := by
  induction f using polynomialGaussianSpace_induction with
  | hG Z hZ =>
    intro h
    have hN : HasMatrixDerivAt (fun t => LowerBlockAffineMap (γ t) Z) (X.toBlocks₂₁ * Z + X.toBlocks₂₂) 0 := by
      rw [← add_zero (X.toBlocks₂₁ * Z), ← Matrix.mul_zero (mat (γ 0)).toBlocks₂₁]
      exact HasMatrixDerivAt.add (HasMatrixDerivAt.mul (Z' := X.toBlocks₂₁) (fun i k => hasMatrixDerivAt_curve hγ (.inr i) (.inl k)) (HasMatrixDerivAt.const Z 0))
        (W' := X.toBlocks₂₂) (fun i k => hasMatrixDerivAt_curve hγ (.inr i) (.inr k))
    have hM : HasMatrixDerivAt (fun t => MoebiusNumerator (γ t) Z) (X.toBlocks₁₁ * Z + X.toBlocks₁₂) 0 := by
      rw [← add_zero (X.toBlocks₁₁ * Z), ← Matrix.mul_zero (mat (γ 0)).toBlocks₁₁]
      exact HasMatrixDerivAt.add (HasMatrixDerivAt.mul (Z' := X.toBlocks₁₁) (fun i k => hasMatrixDerivAt_curve hγ (.inl i) (.inl k)) (HasMatrixDerivAt.const Z 0))
        (W' := X.toBlocks₁₂) (fun i k => hasMatrixDerivAt_curve hγ (.inl i) (.inr k))
    have e0 : LowerBlockAffineMap (γ 0) Z = 1 := by rw [γ_zero hγ, N_one]
    have h1 := hM.mul (hN.inv (fun s => N_unit _ hZ) e0)
    obtain ⟨C, hC⟩ := (dec h).bdd
    have h2 := (hN.det.fun_inv (N_unit _ hZ).ne_zero).fun_mul (der_int (Complex.continuous_conj.comp (cont h)) (C := C)
      (by simpa using hC) h1 (Hp_mo (γ 0) hZ))
    simp only [Ω_G, TransformedGaussian, map_smul, inner_smul_right, inner_j_eq_integral]
    refine h2.congr_deriv ?_
    have e1 : G _ (Hp_mo (γ 0) hZ) = G Z hZ := G_congr (by rw [γ_zero hγ, moebiusAction_one₂]) _ _
    rw [← inner_j_eq_integral, dΩ_G, map_sub, map_smul, inner_sub_right, inner_smul_right, inner_j_eq_integral, inner_j_eq_integral]
    erw [e1]
    simp only [γ_zero hγ, N_one, M_one, G]
    simp [sub_eq_add_neg, add_comm, -neg_add_rev]
  | h0 => intro h; simp only [map_zero, inner_zero_right]; exact hasDerivAt_const _ _
  | ha f f' h1 h2 => intro h; simp only [map_add, inner_add_right]; exact (h1 h).add (h2 h)
  | hs c f h1 => intro h; simp only [map_smul, inner_smul_right]; exact (h1 h).const_mul c
  | h1 i f h1 =>
    intro h
    simp only [Ω_a, dΩ_a, map_add, inner_add_right, map_sum, map_smul, inner_sum, inner_smul_right, adj_a]
    refine (HasDerivAt.fun_sum fun J _ => (hasMatrixDerivAt_curve hγ J _).fun_mul (h1 _)).congr_deriv ?_
    simp [γ_zero hγ, mat_one, one_apply, Finset.sum_add_distrib, -Fintype.sum_sum_type]
  | h2 i f h1 =>
    intro h
    simp only [Ω_b, dΩ_b, map_add, inner_add_right, map_sum, map_smul, inner_sum, inner_smul_right, adj_b]
    refine (HasDerivAt.fun_sum fun J _ => (γ_MD' hγ _ J).fun_mul (h1 _)).congr_deriv ?_
    simp [γ_zero hγ, mat_one, one_apply, Finset.sum_add_distrib, -Fintype.sum_sum_type]
theorem wd1 (f h : PolynomialGaussianSpace κ) (t : ℝ) :
    HasDerivAt (fun s => ⟪j h, j (Ω (γ s) f)⟫_ℂ) ⟪j h, j (Ω (γ t) (dΩ X f))⟫_ℂ t := by
  have e : ∀ F, ⟪j h, j (Ω (γ t) F)⟫_ℂ = ⟪j (Ω (γ t)⁻¹ h), j F⟫_ℂ := fun F => by
    rw [← inner_Omega_Omega (γ t) _ F, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have e2 : ∀ s, Ω (γ s) f = Ω (γ t) (Ω (γ (s - t)) f) := fun s => by
    rw [← Module.End.mul_apply, ← map_mul, ← γ_add hγ, add_sub_cancel]
  have := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact wd0 hγ f (Ω (γ t)⁻¹ h))
  simp only [← e, ← e2] at this
  exact this
theorem der (f : PolynomialGaussianSpace κ) : HasDerivAt (fun t => ρ (γ t) (j f)) (j (dΩ X f)) 0 := by
  have hc : Continuous fun t => j (Ω (γ t) (dΩ X f)) := (sc _).comp (γ_cont hγ)
  have e : ∀ t, ρ (γ t) (j f) = j f + ∫ s in (0 : ℝ)..t, j (Ω (γ s) (dΩ X f)) := fun t => by
    refine dense.eq_of_inner_right ℂ fun h => ?_
    have := (innerSL ℂ (j h)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    simp only [innerSL_apply_apply] at this
    rw [inner_add_right, ← this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => wd1 hγ f h s)
      ((continuous_const.inner hc).intervalIntegrable _ _), γ_zero hγ, map_one, ρ_j]
    simp
  simp only [e]
  have := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (j f)
  simpa [γ_zero hγ] using this
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.O
variable {κ : Type} [Fintype κ] [DecidableEq κ]
open scoped InnerProductSpace Topology
open SymplecticTransfer LocalHarmonicAnalysis Filter
theorem line (f : PolynomialGaussianSpace κ) {v : κ → ℂ} (hv : v ≠ 0) (x) : ‖f.1 x‖ₑ ≤ ∫⁻ t : ℝ, ‖(D v f).1 (x + t • v)‖ₑ := by
  by_cases ht : ∫⁻ t : ℝ, ‖(D v f).1 (x + t • v)‖ₑ = ⊤
  · rw [ht]; exact le_top
  have hc := cont (D v f)
  have hi : Integrable fun t : ℝ => (D v f).1 (x + t • v) :=
    ⟨Continuous.aestronglyMeasurable (by fun_prop), lt_top_iff_ne_top.2 ht⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f.1 (x + t • v)) ((D v f).1 (x + t • v)) t := fun t => by
    have := (diff f (x + t • v)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add x)
    rw [one_smul] at this; exact this
  obtain ⟨C, c, hc0, H⟩ := dec f
  have h1 : Tendsto (fun t : ℝ => ‖x + t • v‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_)
      (tendsto_atTop_add_const_right _ (-‖x‖) (tendsto_id.atTop_mul_const (norm_pos_iff.2 hv)))
    have := norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left, norm_smul] at this
    have h2 : t * ‖v‖ ≤ ‖t‖ * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)
    simp only [id]; linarith
  have h2 : Tendsto (fun t : ℝ => f.1 (x + t • v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => H _) ?_
    rw [← mul_zero C]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).comp h1).const_mul_atTop hc0)).const_mul C
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t) hi.integrableOn h2
  rw [zero_smul, add_zero, zero_sub] at this
  rw [← enorm_neg, ← this]
  exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
theorem coord (f : PolynomialGaussianSpace κ) (i : κ) (x) : ‖f.1 x‖ₑ ≤
    ∫⁻ z : ℂ, ‖(D (Pi.single i Complex.I) (D (Pi.single i 1) f)).1 (Function.update x i z)‖ₑ := by
  set F := D (Pi.single i Complex.I) (D (Pi.single i 1) f) with hF
  have hc := cont F
  have hm : Measurable fun z : ℂ => ‖F.1 (Function.update x i (x i + z))‖ₑ :=
    (hc.comp (continuous_const.update i (continuous_const.add continuous_id))).measurable.enorm
  rw [← lintegral_add_left_eq_self _ (x i), ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hm,
    Measure.volume_eq_prod, lintegral_prod _ (by exact (hm.comp (MeasurableEquiv.measurable _)).aemeasurable)]
  refine (line f (v := Pi.single i 1) (by simp) x).trans (lintegral_mono fun s => ?_)
  refine (line _ (v := Pi.single i Complex.I) (by simp) _).trans (lintegral_mono fun t => le_of_eq ?_)
  refine congrArg (fun y => ‖F.1 y‖ₑ) (funext fun k => ?_)
  by_cases h : k = i
  · subst h; apply Complex.ext <;> simp
  · simp [h]
def Good (A : Module.End ℂ (PolynomialGaussianSpace κ)) : Prop := (∀ f, Continuous fun g => j (A (Ω g f))) ∧
  ∃ r : ℕ, ∀ f, ∃ C, ∀ g, ‖j (A (Ω g f))‖ ≤ C * nrm g ^ r
def Gd (B : Module.End ℂ (PolynomialGaussianSpace κ)) : Prop := ∀ A, Good A → Good (A * B)
theorem one_le_nrm (g : UC (SplitHermitianForm₃ κ)) : 1 ≤ nrm g := le_add_of_nonneg_right (by positivity)
theorem Good.one : Good (1 : Module.End ℂ (PolynomialGaussianSpace κ)) := ⟨sc, 0, fun f => ⟨‖j f‖, fun g => by simp [Ω_norm]⟩⟩
theorem Gd.good {B : Module.End ℂ (PolynomialGaussianSpace κ)} (h : Gd B) : Good B := one_mul B ▸ h 1 Good.one
theorem Gd.one : Gd (1 : Module.End ℂ (PolynomialGaussianSpace κ)) := fun A h => by rwa [mul_one]
theorem Gd.mul {A B : Module.End ℂ (PolynomialGaussianSpace κ)} (h : Gd A) (h' : Gd B) : Gd (A * B) := fun E hE => by
  rw [← mul_assoc]; exact h' _ (h _ hE)
theorem Gd.pow {A : Module.End ℂ (PolynomialGaussianSpace κ)} (h : Gd A) (n : ℕ) : Gd (A ^ n) := by
  induction n with
  | zero => exact Gd.one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem Gd.smul {A : Module.End ℂ (PolynomialGaussianSpace κ)} (h : Gd A) (c : ℂ) : Gd (c • A) := fun E hE => by
  obtain ⟨h1, r, h2⟩ := h E hE
  simp only [Good, mul_smul_comm, LinearMap.smul_apply, map_smul]
  refine ⟨fun f => (h1 f).const_smul c, r, fun f => ?_⟩
  obtain ⟨C, hC⟩ := h2 f
  exact ⟨‖c‖ * C, fun g => by rw [norm_smul, mul_assoc]; gcongr; exact hC g⟩
theorem Gd.add {A B : Module.End ℂ (PolynomialGaussianSpace κ)} (h : Gd A) (h' : Gd B) : Gd (A + B) := fun E hE => by
  obtain ⟨h1, r, h2⟩ := h E hE
  obtain ⟨h3, r', h4⟩ := h' E hE
  simp only [Good, mul_add, LinearMap.add_apply, map_add]
  refine ⟨fun f => (h1 f).add (h3 f), r + r', fun f => ?_⟩
  obtain ⟨C, hC⟩ := h2 f
  obtain ⟨C', hC'⟩ := h4 f
  refine ⟨|C| + |C'|, fun g => (norm_add_le _ _).trans ?_⟩
  have := one_le_nrm g
  rw [add_mul]
  refine add_le_add ((hC g).trans ?_) ((hC' g).trans ?_) <;>
    exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ this (by omega)) (by positivity) (abs_nonneg _)
theorem Gd.sum {α : Type} (s : Finset α) {A : α → Module.End ℂ (PolynomialGaussianSpace κ)} (h : ∀ i, Gd (A i)) : Gd (∑ i ∈ s, A i) :=
  Finset.sum_induction A Gd (fun _ _ => Gd.add) (zero_smul ℂ (1 : Module.End ℂ (PolynomialGaussianSpace κ)) ▸ Gd.one.smul 0) fun i _ => h i
theorem Gd.of {B : Module.End ℂ (PolynomialGaussianSpace κ)} (c : UC (SplitHermitianForm₃ κ) → κ ⊕ κ → ℂ) (E : κ ⊕ κ → Module.End ℂ (PolynomialGaussianSpace κ))
    (hc : ∀ J, Continuous fun g => c g J) (hb : ∀ g J, ‖c g J‖ ≤ nrm g)
    (h : ∀ g f, Ω g⁻¹ (B f) = ∑ J, c g J • E J (Ω g⁻¹ f)) : Gd B := fun A ⟨h1, r, h2⟩ => by
  have e : ∀ g f, j ((A * B) (Ω g f)) = ∑ J, c g J • j (A (Ω g (E J f))) := fun g f => by
    have := congrArg (Ω g) (h g (Ω g f))
    simp only [← Module.End.mul_apply (Ω _) (Ω _), ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one,
      Module.End.one_apply] at this
    simp only [Module.End.mul_apply, this, map_sum, map_smul]
  simp only [Good, e]
  refine ⟨fun f => continuous_finsetSum _ fun J _ => (hc J).smul (h1 _), r + 1, fun f => ?_⟩
  choose C hC using h2
  refine ⟨∑ J, C (E J f), fun g => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [norm_smul, pow_succ, ← mul_assoc, mul_comm]
  exact mul_le_mul (hC _ g) (hb g J) (norm_nonneg _) ((norm_nonneg _).trans (hC _ g))
theorem ent_le (g : UC (SplitHermitianForm₃ κ)) (I J) : ‖mat g I J‖ ≤ nrm g :=
  (Finset.single_le_sum (f := fun J => ‖mat g I J‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ J)).trans
    ((Finset.single_le_sum (f := fun I => ∑ J, ‖mat g I J‖) (fun _ _ => by positivity) (Finset.mem_univ I)).trans
      (le_add_of_nonneg_left zero_le_one))
theorem inv_le (g : UC (SplitHermitianForm₃ κ)) (I J) : ‖mat g⁻¹ I J‖ ≤ nrm g := by
  have hs : ∀ I J, ‖SplitHermitianForm₃ κ I J‖ ≤ 1 := fun I J => by
    rcases I with i | i <;> rcases J with k | k <;> by_cases h : i = k <;> simp [SplitHermitianForm₃, one_apply, h]
  rw [inv_eq]; simp only [mul_apply, Finset.sum_mul, nrm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun K _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun L _ => ?_)).trans (le_add_of_nonneg_left zero_le_one))
  rw [norm_mul, norm_mul, conjTranspose_apply, norm_star]
  calc _ ≤ 1 * ‖mat g K L‖ * 1 := by gcongr <;> exact hs _ _
    _ = _ := by ring
theorem gd_operator_a (I : κ ⊕ κ) : Gd (a I) := Gd.of (fun g J => mat g⁻¹ J I) a
  (fun _ => (mat_cont.comp continuous_inv).matrix_elem _ _) (fun g _ => inv_le g _ _) fun g f => Ω_a g⁻¹ I f
theorem gd_operator_b (I : κ ⊕ κ) : Gd (b I) := Gd.of (fun g J => mat g I J) b
  (fun _ => mat_cont.matrix_elem _ _) (fun g _ => ent_le g _ _) fun g f => by rw [Ω_b, inv_inv]
theorem gd_W_one (i : κ) : Gd (W 1 i) := by
  have := (gd_operator_a (.inr i)).smul (-(Real.pi * Complex.I))
  rwa [a, Sum.elim_inr, smul_smul, neg_mul_neg, mul_inv_cancel₀ piI, one_smul] at this
theorem gd_D_single_one (i : κ) : Gd (D (Pi.single i 1)) := by
  convert (gd_W_one i).add (gd_operator_b (.inl i)) using 1
  ext f x; simp [b, W]; ring
theorem gd_D_single_I (i : κ) : Gd (D (Pi.single i Complex.I)) := by
  convert ((gd_W_one i).smul (-Complex.I)).add ((gd_operator_b (.inl i)).smul Complex.I) using 1
  ext f x; simp [b, W]; ring_nf; simp
def Wt : Module.End ℂ (PolynomialGaussianSpace κ) := 1 + ∑ i, (Real.pi * Complex.I : ℂ)⁻¹ • (a (.inl i) * b (.inr i))
theorem gd_operator_Wt : Gd (Wt (κ := κ)) := Gd.one.add (Gd.sum _ fun _ => ((gd_operator_a _).mul (gd_operator_b _)).smul _)
theorem Wt_le (f : PolynomialGaussianSpace κ) (x) : (1 + ‖x‖ ^ 2) * ‖f.1 x‖ ≤ ‖(Wt f).1 x‖ := by
  have e : (Wt f).1 x = ((1 + ∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) * f.1 x := by
    simp only [Wt, a, b, Sum.elim_inl, Sum.elim_inr, mul_smul_comm, smul_smul, inv_mul_cancel₀ piI, one_smul,
      LinearMap.add_apply, LinearMap.sum_apply, Module.End.one_apply, Module.End.mul_apply, Submodule.coe_add,
      Pi.add_apply, sum_val, X_val, Pi.star_apply, RCLike.star_def, ← mul_assoc, Complex.mul_conj']
    push_cast; rw [add_mul, one_mul, Finset.sum_mul]
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
theorem Wt_pow (n : ℕ) (f : PolynomialGaussianSpace κ) (x) : (1 + ‖x‖ ^ 2) ^ n * ‖f.1 x‖ ≤ ‖((Wt ^ n) f).1 x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ n, pow_succ' _ n, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (Wt_le _ x)
theorem exists_sobolev_bound (s : Finset κ) : ∃ A, Gd A ∧ ∀ (f : PolynomialGaussianSpace κ) x,
    ‖f.1 x‖ₑ ≤ (∫⋯∫⁻_s, fun y => ‖(A f).1 y‖ₑ ∂fun _ => volume) x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Gd.one, fun f x => by simp⟩
  | insert i s hi ih =>
    obtain ⟨A, hA, H⟩ := ih
    refine ⟨_, (gd_D_single_I i).mul ((gd_D_single_one i).mul hA), fun f x => (H f x).trans ?_⟩
    rw [lmarginal_insert' _ (cont _).measurable.enorm hi]
    exact lmarginal_mono (fun y => coord (A f) i y) x
theorem exists_sobolev_pointwise_bound : ∃ (B : Module.End ℂ (PolynomialGaussianSpace κ)) (C : ℝ), Gd B ∧ 0 ≤ C ∧ ∀ f x, ‖f.1 x‖ ≤ C * ‖j (B f)‖ := by
  obtain ⟨A, hA, H⟩ := exists_sobolev_bound (Finset.univ : Finset κ)
  set n := Fintype.card κ + 1
  set w : (κ → ℂ) → ℝ := fun x => ((1 + ‖x‖ ^ 2) ^ n)⁻¹ with hw
  have hm : AEStronglyMeasurable w volume := int_w.1
  have hw2 : MemLp w 2 := by
    rw [memLp_two_iff_integrable_sq hm]
    refine int_w.mono' (hm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))
  refine ⟨Wt ^ n * A, (eLpNorm w 2 volume).toReal, (gd_operator_Wt.pow n).mul hA, by positivity, fun f x => ?_⟩
  set F := (Wt ^ n * A : Module.End ℂ (PolynomialGaussianSpace κ)) f with hF
  have h1 : ‖f.1 x‖ₑ ≤ eLpNorm w 2 volume * eLpNorm F.1 2 volume := by
    refine (H f x).trans ?_
    rw [lmarginal_univ]
    refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm (r := 1) hm (memLp F).aestronglyMeasurable)
    refine le_trans ?_ lintegral_enorm_le_eLpNorm_one
    refine lintegral_mono fun y => enorm_le_iff_norm_le.2 ?_
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (by positivity), hw, le_inv_mul_iff₀ (by positivity)]
    exact Wt_pow n _ y
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hw2.eLpNorm_ne_top (memLp F).eLpNorm_ne_top) h1
  rwa [toReal_enorm, ENNReal.toReal_mul, ← Lp.norm_toLp _ (memLp F)] at this
theorem grow (A : ℕ) : ∃ r : ℝ, ∀ f : PolynomialGaussianSpace κ, ∃ C, ∀ g x, ‖(Ω g f).1 x‖ ≤ C * nrm g ^ r * (1 + ‖x‖) ^ (-(A : ℝ)) := by
  obtain ⟨B, C, hB, hC, H⟩ := exists_sobolev_pointwise_bound (κ := κ)
  obtain ⟨-, r, hr⟩ := (hB.mul (gd_operator_Wt.pow A)).good
  refine ⟨r, fun f => ?_⟩
  obtain ⟨C', h⟩ := hr f
  refine ⟨2 ^ A * C * C', fun g x => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, le_mul_inv_iff₀' (by positivity)]
  calc _ ≤ (2 * (1 + ‖x‖ ^ 2)) ^ A * ‖(Ω g f).1 x‖ := by gcongr; nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
    _ ≤ 2 ^ A * (C * (C' * nrm g ^ r)) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Wt_pow A _ x).trans ((H _ x).trans (mul_le_mul_of_nonneg_left (h g) hC)))
        (by positivity)
    _ = _ := by ring
theorem continuous_action_apply_prod (f : PolynomialGaussianSpace κ) : Continuous fun p : UC (SplitHermitianForm₃ κ) × (κ → ℂ) => (Ω p.1 f).1 p.2 := by
  obtain ⟨B, C, hB, -, H⟩ := exists_sobolev_pointwise_bound (κ := κ)
  have hc := hB.good.1 f
  refine continuous_iff_continuousAt.2 fun p0 => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 := cont (Ω p0.1 f)
  have h1 : Continuous fun p : UC (SplitHermitianForm₃ κ) × (κ → ℂ) => C * ‖j (B (Ω p.1 f)) - j (B (Ω p0.1 f))‖ +
    ‖(Ω p0.1 f).1 p.2 - (Ω p0.1 f).1 p0.2‖ :=
    (continuous_const.mul ((hc.comp continuous_fst).sub continuous_const).norm).add
      ((h0.comp continuous_snd).sub continuous_const).norm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using h1.tendsto p0)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((Ω p0.1 f).1 p.2) _).trans (add_le_add_left ?_ _)
  rw [← map_sub, ← map_sub]
  exact H (Ω p.1 f - Ω p0.1 f) p.2
end UnitaryWhittaker.O
end
end
section
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker
open O
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def osc (κ : Type) [Fintype κ] [DecidableEq κ] : OscillatorRepresentation κ where
  ρ := O.ρ
  cont := ρ_cont
  j := O.j
  j_ae := O.j_ae
  Ω := O.Ω
  jΩ := ρ_j
  a := O.a
  b := O.b
  a_eq := O.a_eq
  b_eq := O.b_eq
  aa := O.aa
  bb := O.bb
  ba := ba'
  Ωa g I := LinearMap.ext fun f => by simp [Ω_a]
  Ωb g I := LinearMap.ext fun f => by simp [Ω_b, -Fintype.sum_sum_type]
  Ωγ g Z f h e := ⟨N_unit g h, Hp_mo g h, by rw [show f = G Z h from Subtype.ext e, Ω_G]; rfl⟩
  ΩP g f hg := Ω_P g hg f
  der _ _ hγ f := O.der hγ f
  cont2 := O.continuous_action_apply_prod
  grow := O.grow
theorem stOsc : OscillatorRepresentationExists := fun κ _ _ => ⟨osc κ⟩
theorem moment_zero {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → κ → ℂ} {G : Y → ℂ} (hp : Measurable p)
    (hi : ∀ R : ℝ, Integrable (fun y => G y * Real.exp (R * ‖p y‖)) μ)
    (h0 : ∀ P : MvPolynomial (κ ⊕ κ) ℂ, ∫ y, G y * MvPolynomial.eval (Sum.elim (p y) (star (p y))) P ∂μ = 0)
    {φ : (κ → ℂ) → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : ∫ y, G y * φ (p y) ∂μ = 0 :=
  integral_eq_zero_of_moments_eq_zero hp hi h0 hφ hC
theorem moment_zero_gam {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {p : Y → κ → ℂ} {F : Y → ℂ}
    (hp : Measurable p) {Z : Matrix κ κ ℂ} (hZ : InHermitianUpperHalfSpace Z) (A : ℕ)
    (hi : Integrable (fun y => F y * (((1 + ‖p y‖) ^ A : ℝ) : ℂ)⁻¹) μ)
    (h0 : ∀ P : MvPolynomial (κ ⊕ κ) ℂ,
      ∫ y, F y * (MvPolynomial.eval (Sum.elim (p y) (star (p y))) P * gam Z (p y)) ∂μ = 0)
    {φ : (κ → ℂ) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ) : ∫ y, F y * φ (p y) ∂μ = 0 := by
  have hg := gam_cont Z
  have hne : ∀ x, gam Z x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hc : Continuous fun x => (gam Z x)⁻¹ * φ x := (hg.inv₀ hne).mul hφ
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs.mul_left
  have := integral_eq_zero_of_moments_eq_zero (G := fun y => F y * gam Z (p y)) hp (fun R => ?_)
    (fun P => by simpa only [mul_assoc, mul_comm (gam _ _)] using h0 P) hc.measurable hC
  · simpa only [mul_assoc, mul_inv_cancel_left₀ (hne _)] using this
  obtain ⟨B, hB⟩ := ((dec_gam hZ).mul (m := fun x => (((1 + ‖x‖) ^ A * Real.exp (R * ‖x‖) : ℝ) : ℂ))
    (A := 1) (R := A + R) fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul, add_mul, Real.exp_add, Real.exp_nat_mul]
      gcongr; linarith [Real.add_one_le_exp ‖x‖]).bdd
  have hm : Measurable fun x : κ → ℂ => (((1 + ‖x‖) ^ A * Real.exp (R * ‖x‖) : ℝ) : ℂ) * gam Z x :=
    Continuous.measurable (by fun_prop)
  refine (hi.mul_bdd (hm.comp hp).aestronglyMeasurable (.of_forall fun y => hB _)).congr (.of_forall fun y => ?_)
  have : (((1 + ‖p y‖) ^ A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + ‖p y‖) ^ A ≠ 0)
  simp only [Function.comp, Complex.ofReal_mul]
  field_simp
end UnitaryWhittaker
end
end
