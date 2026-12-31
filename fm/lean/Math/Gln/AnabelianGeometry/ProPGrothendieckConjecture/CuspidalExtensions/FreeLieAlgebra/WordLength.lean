import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.FreeLieAlgebra.GeneratorElimination

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Classical FreeAlgebra
section
variable {Y k : Type} [Ring k]
def wordLengthsSatisfy (q : ℕ → Prop) (f : MonoidAlgebra k (FreeMonoid Y)) : Prop := ∀ w : FreeMonoid Y, ¬ q w.length → f.coeff w = 0
theorem wordLengthsSatisfy_mul {q q' q'' : ℕ → Prop} {f g : MonoidAlgebra k (FreeMonoid Y)} (hf : wordLengthsSatisfy q f) (hg : wordLengthsSatisfy q' g)
    (h : ∀ a b, q a → q' b → q'' (a + b)) : wordLengthsSatisfy q'' (f * g) := by
  intro w hw
  by_contra hne
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset f g (Finsupp.mem_support_iff.2 hne))
  rw [Finsupp.mem_support_iff] at ha hb
  exact hw (by rw [FreeMonoid.length_mul]; exact h _ _ (by_contra fun h => ha (hf a h)) (by_contra fun h => hb (hg b h)))
theorem wordLengthsSatisfy_single {q : ℕ → Prop} {w : FreeMonoid Y} (h : q w.length) (a : k) : wordLengthsSatisfy q (MonoidAlgebra.single w a) := by
  intro u hu
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl
  exact hu h
end
variable {R Y : Type} [CommRing R]
abbrev freeAlgebraWordEquiv : FreeAlgebra R Y ≃ₐ[R] MonoidAlgebra R (FreeMonoid Y) := equivMonoidAlgebraFreeMonoid
def wordRightInclusion : (FreeAlgebra R Y) →ₐ[R] MonoidAlgebra (FreeAlgebra R Y) (FreeMonoid Y) := (MonoidAlgebra.mapAlgHom _ (Algebra.ofId R (FreeAlgebra R Y))).comp (freeAlgebraWordEquiv (R := R) (Y := Y)).toAlgHom
def freeAlgebraCoproduct : (FreeAlgebra R Y) →ₐ[R] MonoidAlgebra (FreeAlgebra R Y) (FreeMonoid Y) := lift R fun y => wordRightInclusion (ι R y) + MonoidAlgebra.single 1 (ι R y)
def freeAlgebraWordCoeff (w : FreeMonoid Y) : (FreeAlgebra R Y) →ₗ[R] R where
  toFun a := (freeAlgebraWordEquiv a).coeff w
  map_add' a b := by simp
  map_smul' r a := by simp
def coproductWordCoeff (w : FreeMonoid Y) : (FreeAlgebra R Y) →ₗ[R] (FreeAlgebra R Y) where
  toFun a := (freeAlgebraCoproduct a).coeff w
  map_add' a b := by simp
  map_smul' r a := by simp
theorem wordRightInclusion_coeff (a : (FreeAlgebra R Y)) (w : FreeMonoid Y) : (wordRightInclusion a).coeff w = algebraMap R (FreeAlgebra R Y) (freeAlgebraWordCoeff w a) := by
  simp [wordRightInclusion, freeAlgebraWordCoeff, MonoidAlgebra.coeff_mapAlgHom]
theorem freeAlgebraWordEquiv_generator (y : Y) : freeAlgebraWordEquiv (ι R y) = MonoidAlgebra.single (FreeMonoid.of y) 1 := by
  simp [equivMonoidAlgebraFreeMonoid]
theorem wordRightInclusion_ι (y : Y) : wordRightInclusion (ι R y) = MonoidAlgebra.single (FreeMonoid.of y) (1 : (FreeAlgebra R Y)) := by
  simp [wordRightInclusion, freeAlgebraWordEquiv_generator]
theorem wordRightInclusion_comm (a b : (FreeAlgebra R Y)) : wordRightInclusion a * MonoidAlgebra.single 1 b = MonoidAlgebra.single 1 b * wordRightInclusion a := by
  ext w
  rw [MonoidAlgebra.coeff_mul_single_one, MonoidAlgebra.coeff_single_one_mul, wordRightInclusion_coeff, Algebra.commutes]
def leftNormedBracket (y : Y) (l : List Y) : (FreeAlgebra R Y) := (l.map (ι R)).foldl (fun a b => a * b - b * a) (ι R y)
theorem leftNormedBracket_cat (y y' : Y) (l : List Y) : (leftNormedBracket y (l ++ [y']) : (FreeAlgebra R Y)) = leftNormedBracket y l * ι R y' - ι R y' * leftNormedBracket y l := by
  simp [leftNormedBracket]
variable (R Y) in
def leftNormedBracketSpan : Submodule R (FreeAlgebra R Y) := Submodule.span R (Set.range fun z : Y × List Y => leftNormedBracket z.1 z.2)
theorem leftNormedBracketSpan_B (y : Y) (l : List Y) : leftNormedBracket y l ∈ leftNormedBracketSpan R Y := Submodule.subset_span ⟨(y, l), rfl⟩
theorem leftNormedBracketSpan_ind (P : (FreeAlgebra R Y) → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (r : R) a, P a → P (r • a))
    (hb : ∀ y l, P (leftNormedBracket y l)) (v : (FreeAlgebra R Y)) (hv : v ∈ leftNormedBracketSpan R Y) : P v := by
  induction hv using Submodule.span_induction with
  | mem a h => obtain ⟨z, rfl⟩ := h; exact hb _ _
  | zero => exact h0
  | add a b _ _ h h' => exact ha _ _ h h'
  | smul r a _ h => exact hs _ _ h
theorem commutator_mem_leftNormedBracketSpan (v : (FreeAlgebra R Y)) (hv : v ∈ leftNormedBracketSpan R Y) : ∀ u ∈ leftNormedBracketSpan R Y, u * v - v * u ∈ leftNormedBracketSpan R Y := by
  have h1 : ∀ y, ∀ u ∈ leftNormedBracketSpan R Y, u * ι R y - ι R y * u ∈ leftNormedBracketSpan R Y := fun y =>
    leftNormedBracketSpan_ind _ (by simp) (fun a b h h' => by convert Submodule.add_mem _ h h' using 1; noncomm_ring)
      (fun r a h => by convert Submodule.smul_mem _ r h using 1; simp [smul_sub]) fun y' l => by rw [← leftNormedBracket_cat]; exact leftNormedBracketSpan_B _ _
  refine leftNormedBracketSpan_ind (fun v => ∀ u ∈ leftNormedBracketSpan R Y, u * v - v * u ∈ leftNormedBracketSpan R Y) (by simp)
    (fun a b h h' u hu => by convert Submodule.add_mem _ (h u hu) (h' u hu) using 1; noncomm_ring)
    (fun r a h u hu => by convert Submodule.smul_mem _ r (h u hu) using 1; simp [smul_sub]) (fun y l => ?_) v hv
  induction l using List.reverseRecOn with
  | nil => exact h1 y
  | append_singleton l y' ih =>
    intro u hu
    rw [leftNormedBracket_cat]
    convert Submodule.sub_mem _ (h1 y' _ (ih u hu)) (ih _ (h1 y' u hu)) using 1
    noncomm_ring
theorem leftNormedBracketSpan_prim (v : (FreeAlgebra R Y)) (hv : v ∈ leftNormedBracketSpan R Y) : freeAlgebraCoproduct v = wordRightInclusion v + MonoidAlgebra.single 1 v := by
  refine leftNormedBracketSpan_ind (fun v => freeAlgebraCoproduct v = wordRightInclusion v + MonoidAlgebra.single 1 v) (by simp)
    (fun a b h h' => by simp only [map_add, h, h', MonoidAlgebra.single_add]; abel)
    (fun r a h => by simp only [map_smul, h, smul_add, MonoidAlgebra.smul_single]) (fun y l => ?_) v hv
  have h1 : ∀ y, freeAlgebraCoproduct (ι R y : (FreeAlgebra R Y)) = wordRightInclusion (ι R y) + MonoidAlgebra.single 1 (ι R y) := fun y => by simp [freeAlgebraCoproduct]
  induction l using List.reverseRecOn with
  | nil => exact h1 y
  | append_singleton l y' ih =>
    have hs : ∀ a b : (FreeAlgebra R Y), (MonoidAlgebra.single 1 (a * b - b * a) : MonoidAlgebra (FreeAlgebra R Y) (FreeMonoid Y)) =
        MonoidAlgebra.single 1 a * MonoidAlgebra.single 1 b - MonoidAlgebra.single 1 b * MonoidAlgebra.single 1 a := fun a b => by
      simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_sub]
    rw [leftNormedBracket_cat, hs]
    simp only [map_sub, map_mul, ih, h1, mul_add, add_mul, wordRightInclusion_comm]
    abel
theorem leftNormedBracket_hom (y : Y) (l : List Y) : wordLengthsSatisfy (· = l.length + 1) (freeAlgebraWordEquiv (leftNormedBracket y l : FreeAlgebra R Y)) := by
  have h1 : ∀ y : Y, wordLengthsSatisfy (· = 1) (freeAlgebraWordEquiv (ι R y)) := fun y => by rw [freeAlgebraWordEquiv_generator]; exact wordLengthsSatisfy_single (q := (· = 1)) (w := FreeMonoid.of y) rfl (1 : R)
  induction l using List.reverseRecOn with
  | nil => exact h1 y
  | append_singleton l y' ih =>
    intro w hw
    rw [leftNormedBracket_cat, map_sub, map_mul, map_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      wordLengthsSatisfy_mul (q'' := (· = (l ++ [y']).length + 1)) ih (h1 y') (by intro a b h h'; simp [h, h']) w hw,
      wordLengthsSatisfy_mul (q'' := (· = (l ++ [y']).length + 1)) (h1 y') ih (by intro a b h h'; simp [h, h']; omega) w hw, sub_zero]
variable (R Y) in
def coproductGapSubalgebra (d : ℕ) : Subalgebra R (FreeAlgebra R Y) where
  carrier := {a | wordLengthsSatisfy (d ≤ ·) (freeAlgebraCoproduct a - MonoidAlgebra.single 1 a)}
  mul_mem' := by
    intro a b ha hb w hw
    have : freeAlgebraCoproduct (a * b) - MonoidAlgebra.single 1 (a * b) =
        (freeAlgebraCoproduct a - MonoidAlgebra.single 1 a) * freeAlgebraCoproduct b + MonoidAlgebra.single 1 a * (freeAlgebraCoproduct b - MonoidAlgebra.single 1 b) := by
      rw [mul_sub, MonoidAlgebra.single_mul_single, map_mul, mul_one]; noncomm_ring
    rw [this, MonoidAlgebra.coeff_add, Finsupp.add_apply, wordLengthsSatisfy_mul (q' := fun _ => True) ha (by simp [wordLengthsSatisfy]) (by intros; omega) w hw,
      wordLengthsSatisfy_mul (q := fun _ => True) (by simp [wordLengthsSatisfy]) hb (by intros; omega) w hw, add_zero]
  add_mem' := by
    intro a b ha hb w hw
    have h := ha w hw
    have h' := hb w hw
    simp only [map_add, MonoidAlgebra.single_add, add_sub_add_comm, MonoidAlgebra.coeff_add, Finsupp.add_apply, h, h', add_zero]
  algebraMap_mem' r := by
    intro w _
    simp [MonoidAlgebra.coe_algebraMap]
theorem coproductGapSubalgebra_der (w : FreeMonoid Y) (hw : 0 < w.length) (a : (FreeAlgebra R Y)) (ha : a ∈ coproductGapSubalgebra R Y w.length) (b : (FreeAlgebra R Y)) (hb : b ∈ coproductGapSubalgebra R Y w.length) :
    coproductWordCoeff w (a * b) = a * coproductWordCoeff w b + coproductWordCoeff w a * b := by
  have h1 : ∀ c : (FreeAlgebra R Y), (MonoidAlgebra.single 1 c : MonoidAlgebra (FreeAlgebra R Y) (FreeMonoid Y)).coeff w = 0 := fun c =>
    wordLengthsSatisfy_single (q := (· = 0)) rfl c w hw.ne'
  have : freeAlgebraCoproduct (a * b) = (freeAlgebraCoproduct a - MonoidAlgebra.single 1 a) * (freeAlgebraCoproduct b - MonoidAlgebra.single 1 b) +
      MonoidAlgebra.single 1 a * freeAlgebraCoproduct b + freeAlgebraCoproduct a * MonoidAlgebra.single 1 b - MonoidAlgebra.single 1 (a * b) := by
    rw [← mul_one (1 : FreeMonoid Y), ← MonoidAlgebra.single_mul_single, map_mul, mul_one]; noncomm_ring
  change (freeAlgebraCoproduct (a * b)).coeff w = a * (freeAlgebraCoproduct b).coeff w + (freeAlgebraCoproduct a).coeff w * b
  rw [this, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h1, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, wordLengthsSatisfy_mul (q'' := (w.length < ·)) ha hb (by intros; omega) w (by simp),
    MonoidAlgebra.coeff_mul_single_one, MonoidAlgebra.coeff_single_one_mul]
  simp
theorem coproductWordCoeff_L (w : FreeMonoid Y) (hw : 0 < w.length) (a : (FreeAlgebra R Y)) (ha : a ∈ leftNormedBracketSpan R Y) : coproductWordCoeff w a = algebraMap R (FreeAlgebra R Y) (freeAlgebraWordCoeff w a) := by
  change (freeAlgebraCoproduct a).coeff w = _
  rw [leftNormedBracketSpan_prim a ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, wordRightInclusion_coeff, wordLengthsSatisfy_single (q := (· = 0)) rfl a w hw.ne', add_zero]
theorem coproductGapSubalgebra_L (d : ℕ) (a : (FreeAlgebra R Y)) (ha : a ∈ leftNormedBracketSpan R Y) (h : wordLengthsSatisfy (d ≤ ·) (freeAlgebraWordEquiv a)) : a ∈ coproductGapSubalgebra R Y d := by
  intro w hw
  rw [leftNormedBracketSpan_prim a ha, add_sub_cancel_right, wordRightInclusion_coeff, show freeAlgebraWordCoeff w a = 0 from h w hw, map_zero]
end ProPGrothendieck.CuspidalExtension
