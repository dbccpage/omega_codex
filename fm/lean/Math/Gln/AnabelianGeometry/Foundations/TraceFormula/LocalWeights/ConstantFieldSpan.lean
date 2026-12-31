import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.BoundedMatrices
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} (X : Ce ka K)

abbrev MatrixBaseChangeHom : Matrix (Fin k) (Fin k) K →+* Matrix (Fin k) (Fin k) X.L := (algebraMap K X.L).mapMatrix
abbrev MatrixTwistHom : Matrix (Fin k) (Fin k) X.L →+* Matrix (Fin k) (Fin k) X.L := (X.θ : X.L →+* X.L).mapMatrix
def ConstantExtensionSpan (S : Set (Matrix (Fin k) (Fin k) K)) : Submodule X.kb (Matrix (Fin k) (Fin k) X.L) := Submodule.span X.kb (MatrixBaseChangeHom X '' S)
def MatrixGaloisTrace (y : Matrix (Fin k) (Fin k) X.L) : Matrix (Fin k) (Fin k) X.L := ∑ a ∈ Finset.range X.n, (MatrixTwistHom X)^[a] y
variable {X}

theorem matrixBaseChangeHom_mem_constantExtensionSpan {S : Set (Matrix (Fin k) (Fin k) K)} {y} (h : y ∈ S) : MatrixBaseChangeHom X y ∈ ConstantExtensionSpan X S := Submodule.subset_span ⟨y, h, rfl⟩

theorem constantExtensionSpan_le {S : Set (Matrix (Fin k) (Fin k) K)} {W} (h : ∀ y ∈ S, MatrixBaseChangeHom X y ∈ W) : ConstantExtensionSpan X S ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem constantExtensionSpan_mono {S T : Set (Matrix (Fin k) (Fin k) K)} (h : S ⊆ T) : ConstantExtensionSpan X S ≤ ConstantExtensionSpan X T :=
  constantExtensionSpan_le fun _ hy => matrixBaseChangeHom_mem_constantExtensionSpan (h hy)

theorem bilin_mem_of_mem_constantExtensionSpan (f : Matrix (Fin k) (Fin k) X.L →ₗ[X.kb] Matrix (Fin k) (Fin k) X.L →ₗ[X.kb] Matrix (Fin k) (Fin k) X.L)
    {S T : Set (Matrix (Fin k) (Fin k) K)} {W : Submodule X.kb (Matrix (Fin k) (Fin k) X.L)}
    (h : ∀ a ∈ S, ∀ b ∈ T, f (MatrixBaseChangeHom X a) (MatrixBaseChangeHom X b) ∈ W) {a b} (ha : a ∈ ConstantExtensionSpan X S) (hb : b ∈ ConstantExtensionSpan X T) : f a b ∈ W :=
  constantExtensionSpan_le (W := W.comap (f.flip b)) (fun a ha => constantExtensionSpan_le (W := W.comap (f _)) (h a ha) hb) ha

theorem mul_mem_constantExtensionSpan_of_mul_mem {S T U : Set (Matrix (Fin k) (Fin k) K)} (h : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) {a b}
    (ha : a ∈ ConstantExtensionSpan X S) (hb : b ∈ ConstantExtensionSpan X T) : a * b ∈ ConstantExtensionSpan X U :=
  bilin_mem_of_mem_constantExtensionSpan (LinearMap.mul _ _) (fun a ha b hb => by
    rw [LinearMap.mul_apply', ← map_mul]; exact matrixBaseChangeHom_mem_constantExtensionSpan (h a ha b hb)) ha hb

theorem lie_commutator_mem_of_mem_constantExtensionSpan {S T : Set (Matrix (Fin k) (Fin k) K)} {W : Submodule X.kb (Matrix (Fin k) (Fin k) X.L)}
    (h : ∀ a ∈ S, ∀ b ∈ T, MatrixBaseChangeHom X (a * b - b * a) ∈ W) {a b}
    (ha : a ∈ ConstantExtensionSpan X S) (hb : b ∈ ConstantExtensionSpan X T) : a * b - b * a ∈ W :=
  bilin_mem_of_mem_constantExtensionSpan (LinearMap.mul _ _ - (LinearMap.mul _ _).flip) (fun a ha b hb => by
    have := h a ha b hb
    rw [map_sub, map_mul, map_mul] at this; exact this) ha hb

theorem matrixTwistHom_matrixBaseChangeHom (y : Matrix (Fin k) (Fin k) K) : MatrixTwistHom X (MatrixBaseChangeHom X y) = MatrixBaseChangeHom X y := by
  ext a b; simp

theorem matrixTwistHom_smul (hX : X.IsValidConstantExtension) (c : X.kb) (y : Matrix (Fin k) (Fin k) X.L) : MatrixTwistHom X (c • y) = c ^ Nat.card ka • MatrixTwistHom X y := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, ← hX.2.2.2.2.2.1]; rfl

theorem matrixBaseChangeHom_smul (hX : X.IsValidConstantExtension) (c : ka) (y : Matrix (Fin k) (Fin k) K) : MatrixBaseChangeHom X (c • y) = algebraMap ka X.kb c • MatrixBaseChangeHom X y := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, hX.2.2.2.2.1, map_mul]

theorem twist_mem_constantExtensionSpan (hX : X.IsValidConstantExtension) {S : Set (Matrix (Fin k) (Fin k) K)} {y} (h : y ∈ ConstantExtensionSpan X S) : MatrixTwistHom X y ∈ ConstantExtensionSpan X S := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨s, hs, rfl⟩ := hy; rw [matrixTwistHom_matrixBaseChangeHom]; exact matrixBaseChangeHom_mem_constantExtensionSpan hs
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [matrixTwistHom_smul hX]; exact Submodule.smul_mem _ _ ha

theorem matrixGaloisTrace_smul_baseChange (hX : X.IsValidConstantExtension) (c : X.kb) (y : Matrix (Fin k) (Fin k) K) :
    MatrixGaloisTrace X (c • MatrixBaseChangeHom X y) = MatrixBaseChangeHom X (Algebra.trace ka X.kb c • y) := by
  have := hX.1
  rw [matrixBaseChangeHom_smul hX, FiniteField.algebraMap_trace_eq_sum_pow, hX.2.2.2.1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply', ih (by simp_all; omega), matrixTwistHom_smul hX, matrixTwistHom_matrixBaseChangeHom, pow_succ, pow_mul]

theorem matrixGaloisTrace_add (y z : Matrix (Fin k) (Fin k) X.L) : MatrixGaloisTrace X (y + z) = MatrixGaloisTrace X y + MatrixGaloisTrace X z := by
  simp only [MatrixGaloisTrace, iterate_map_add, Finset.sum_add_distrib]

theorem exists_matrixGaloisTrace_smul_eq (hX : X.IsValidConstantExtension) {S : Submodule ka (Matrix (Fin k) (Fin k) K)} {y} (h : y ∈ ConstantExtensionSpan X S) (c : X.kb) :
    ∃ s ∈ S, MatrixGaloisTrace X (c • y) = MatrixBaseChangeHom X s := by
  induction h using Submodule.span_induction generalizing c with
  | mem y hy => obtain ⟨s, hs, rfl⟩ := hy; exact ⟨_, S.smul_mem _ hs, matrixGaloisTrace_smul_baseChange hX c s⟩
  | zero => exact ⟨0, zero_mem _, by simpa using matrixGaloisTrace_smul_baseChange (k := k) hX c 0⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs, e⟩ := ha c
    obtain ⟨s', hs', e'⟩ := hb c
    exact ⟨s + s', add_mem hs hs', by rw [smul_add, matrixGaloisTrace_add, e, e', map_add]⟩
  | smul d a _ ha => rw [smul_smul]; exact ha _

theorem matrixBaseChangeHom_injective : Function.Injective (MatrixBaseChangeHom X (k := k)) := Matrix.map_injective (algebraMap K X.L).injective

theorem mem_of_matrixBaseChangeHom_mem_constantExtensionSpan (hX : X.IsValidConstantExtension) {S : Submodule ka (Matrix (Fin k) (Fin k) K)} {y} (h : MatrixBaseChangeHom X y ∈ ConstantExtensionSpan X S) : y ∈ S := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  obtain ⟨c, hc⟩ := Algebra.trace_surjective ka X.kb 1
  obtain ⟨s, hs, e⟩ := exists_matrixGaloisTrace_smul_eq hX h c
  rw [matrixGaloisTrace_smul_baseChange hX, hc, one_smul] at e
  rwa [matrixBaseChangeHom_injective e]

theorem constantExtensionSpan_le_boundedValuationMatrices {x : P ka K} {V} (h : liesOverPlace₄ X x V) (s : K) :
    ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation s)) ≤ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L s)) := constantExtensionSpan_le fun y hy a b => by
  obtain ⟨c, hc⟩ := (x.1.valuation_le_iff _ _).1 (hy a b)
  refine (V.1.valuation_le_iff _ _).2 ⟨⟨algebraMap K X.L c, ?_⟩, ?_⟩
  · have : c.1 ∈ V.1.comap (algebraMap K X.L) := by rw [h]; exact c.2
    exact this
  · simp [← hc]

theorem mem_constantExtensionSpan_boundedValuationMatrices {x : P ka K} (hs : ∀ a, (∀ V, liesOverPlace₄ X x V → a ∈ V.1) → a ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K)))
    {s : K} (h0 : s ≠ 0) {y} (hy : ∀ V, liesOverPlace₄ X x V → y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L s))) :
    y ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation s)) := by
  have h1 : algebraMap K X.L s ≠ 0 := by simpa using h0
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  have h2 := hs (y a b / algebraMap K X.L s) fun V hV => by
    obtain ⟨c, hc⟩ := (V.1.valuation_le_iff _ _).1 (hy V hV a b)
    rw [← hc, mul_div_cancel_right₀ _ h1]; exact c.2
  rw [← div_mul_cancel₀ (y a b) h1]
  generalize y a b / algebraMap K X.L s = w at h2
  induction h2 using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨o, ho, rfl⟩ := hw
    have : single a b (o * s) ∈ BoundedValuationMatrices k x (x.1.valuation s) := fun i j => by
      rw [Matrix.single_apply]; split_ifs
      · exact (x.1.valuation_le_iff _ _).2 ⟨⟨o, ho⟩, rfl⟩
      · simp
    simpa using matrixBaseChangeHom_mem_constantExtensionSpan (X := X) this
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul, Matrix.single_add]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc, ← Matrix.smul_single]; exact Submodule.smul_mem _ _ hu
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
