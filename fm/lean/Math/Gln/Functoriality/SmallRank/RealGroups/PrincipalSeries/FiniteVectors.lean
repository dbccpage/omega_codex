import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
section
open Matrix
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
variable {N : ℕ}
def UnitaryFiniteFunctions : Subalgebra ℂ (GL (Fin N) ℂ → ℂ) where
  carrier := {f | AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)) f}
  mul_mem' := by
    intro f g hf hg
    have hf' : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) := hf
    have hg' : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k g) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) := hg
    have h := Submodule.FG.mul (Module.Finite.iff_fg.1 hf') (Module.Finite.iff_fg.1 hg')
    have := Module.Finite.iff_fg.2 h
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ))) *
      Submodule.span ℂ ((fun k => SymplecticTransfer.rt k g) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
  add_mem' := by
    intro f g hf hg
    have hf' : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) := hf
    have hg' : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k g) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) := hg
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ))) ⊔
      Submodule.span ℂ ((fun k => SymplecticTransfer.rt k g) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
  algebraMap_mem' := by
    intro c
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {algebraMap ℂ (GL (Fin N) ℂ → ℂ) c}) (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    rfl
theorem mem_unitaryFiniteFunctions {f : GL (Fin N) ℂ → ℂ} : f ∈ UnitaryFiniteFunctions (N := N) ↔ AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)) f := Iff.rfl
theorem ent_mem (a b : Fin N) : (fun g : GL (Fin N) ℂ => g.val a b) ∈ UnitaryFiniteFunctions (N := N) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun c : Fin N => fun g : GL (Fin N) ℂ => g.val a c)
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ (Set.range fun c : Fin N => fun g : GL (Fin N) ℂ => g.val a c)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : SymplecticTransfer.rt k (fun g : GL (Fin N) ℂ => g.val a b) = ∑ c, k.val c b • fun g : GL (Fin N) ℂ => g.val a c := by
    funext g
    simp [SymplecticTransfer.rt, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  show SymplecticTransfer.rt k _ ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
theorem conj_entry_mem_FA (a b : Fin N) : (fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (g.val a b)) ∈ UnitaryFiniteFunctions (N := N) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun c : Fin N => fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (g.val a c))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ (Set.range fun c : Fin N => fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (g.val a c))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : SymplecticTransfer.rt k (fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (g.val a b)) =
      ∑ c, (starRingEnd ℂ) (k.val c b) • fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (g.val a c) := by
    funext g
    simp [SymplecticTransfer.rt, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  show SymplecticTransfer.rt k _ ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
theorem det_mem {m : Type} [Fintype m] [DecidableEq m] (A : m → m → GL (Fin N) ℂ → ℂ) (h : ∀ a b, A a b ∈ UnitaryFiniteFunctions (N := N)) :
    (fun g => (Matrix.of fun a b => A a b g).det) ∈ UnitaryFiniteFunctions (N := N) := by
  have e : (fun g => (Matrix.of fun a b => A a b g).det) =
      ∑ σ : Equiv.Perm m, algebraMap ℂ (GL (Fin N) ℂ → ℂ) ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i := by
    funext g
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [e]
  exact sum_mem fun σ _ => mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun i _ => h _ _)
def Gd (c f : GL (Fin N) ℂ → ℂ) : Prop :=
  AutomorphicRepresentationsGL.SmoothG f ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)) f ∧
    (∀ b g : GL (Fin N) ℂ, b.val.BlockTriangular id → f (b * g) = c b * f g) ∧ f 1 ≠ 0
theorem Gd.one : Gd (N := N) (fun _ => 1) (fun _ => 1) :=
  ⟨⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, (UnitaryFiniteFunctions (N := N)).one_mem, fun _ _ _ => by simp, one_ne_zero⟩
theorem Gd.mul {c c' f f' : GL (Fin N) ℂ → ℂ} (h : Gd c f) (h' : Gd c' f') :
    Gd (fun b => c b * c' b) (fun g => f g * f' g) := by
  obtain ⟨⟨F, a1, a2⟩, a3, a4, a5⟩ := h
  obtain ⟨⟨F', b1, b2⟩, b3, b4, b5⟩ := h'
  refine ⟨⟨fun x => F x * F' x, a1.mul b1, fun g => by show f g * f' g = F _ * F' _; rw [a2, b2]⟩, (UnitaryFiniteFunctions (N := N)).mul_mem a3 b3, fun b g hb => ?_,
    mul_ne_zero a5 b5⟩
  show f (b * g) * f' (b * g) = (c b * c' b) * (f g * f' g)
  rw [a4 b g hb, b4 b g hb]
  ring
theorem Gd.pow {c f : GL (Fin N) ℂ → ℂ} (h : Gd c f) (m : ℕ) : Gd (fun b => c b ^ m) (fun g => f g ^ m) := by
  induction m with
  | zero => simpa using Gd.one
  | succ m ih => simpa only [pow_succ] using ih.mul h
theorem Gd.prod {ι : Type} (s : Finset ι) {c f : ι → GL (Fin N) ℂ → ℂ} (h : ∀ i, Gd (c i) (f i)) :
    Gd (fun b => ∏ i ∈ s, c i b) (fun g => ∏ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gd.one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih
theorem Gd.congr {c c' f : GL (Fin N) ℂ → ℂ} (h : Gd c f)
    (e : ∀ b : GL (Fin N) ℂ, b.val.BlockTriangular id → c b = c' b) : Gd c' f :=
  ⟨h.1, h.2.1, fun b g hb => by rw [h.2.2.1 b g hb, e b hb], h.2.2.2⟩
def ps (k : ℤ) (w z : ℂ) : ℂ := (z / ‖z‖) ^ k * (‖z‖ : ℂ) ^ w
theorem nr0 {z : ℂ} (h : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
theorem ps_mul (k : ℤ) (w : ℂ) {z z' : ℂ} (h : z ≠ 0) (h' : z' ≠ 0) : ps k w (z * z') = ps k w z * ps k w z' := by
  have e : z * z' / (‖z * z'‖ : ℂ) = z / ‖z‖ * (z' / ‖z'‖) := by
    rw [norm_mul, Complex.ofReal_mul]
    field_simp [nr0 h, nr0 h']
  have e2 : ((‖z * z'‖ : ℝ) : ℂ) ^ w = (‖z‖ : ℂ) ^ w * (‖z'‖ : ℂ) ^ w := by
    rw [norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  rw [ps, e, e2, mul_zpow, ps, ps]
  ring
theorem ps_inv (k : ℤ) (w : ℂ) {z : ℂ} (h : z ≠ 0) : ps k w z * ps (-k) (-w) z = 1 := by
  have h1 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero h (nr0 h)
  have h2 : (‖z‖ : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun q => nr0 h q.1
  rw [ps, ps, _root_.zpow_neg, Complex.cpow_neg]
  field_simp
theorem ps_nat (m : ℕ) (w : ℂ) {z : ℂ} (h : z ≠ 0) : ps m w z = z ^ m * (‖z‖ : ℂ) ^ (2 * ((w - m) / 2)) := by
  have e : (‖z‖ : ℂ) ^ w = (‖z‖ : ℂ) ^ m * (‖z‖ : ℂ) ^ (2 * ((w - m) / 2)) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (nr0 h)]
    congr 1
    ring
  rw [ps, e, zpow_natCast, div_pow]
  have := pow_ne_zero m (nr0 h)
  field_simp
theorem powerCharacter_neg_nat (m : ℕ) (w : ℂ) {z : ℂ} (h : z ≠ 0) :
    ps (-(m : ℤ)) w z = (starRingEnd ℂ) z ^ m * (‖z‖ : ℂ) ^ (2 * ((w - m) / 2)) := by
  have e : (‖z‖ : ℂ) ^ w = (‖z‖ : ℂ) ^ m * (‖z‖ : ℂ) ^ (2 * ((w - m) / 2)) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (nr0 h)]
    congr 1
    ring
  have e2 : (z / (‖z‖ : ℂ))⁻¹ = (starRingEnd ℂ) z / ‖z‖ := by
    have : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    field_simp [nr0 h]
    linear_combination -this
  rw [ps, e, _root_.zpow_neg, zpow_natCast, ← inv_pow, e2, div_pow]
  have := pow_ne_zero m (nr0 h)
  field_simp
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open Matrix
open scoped ContDiff ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
variable {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
def rw' (g : Matrix (Fin N) (Fin N) ℂ) : Matrix {a // p a} (Fin N) ℂ := g.submatrix Subtype.val id
def bl (g : Matrix (Fin N) (Fin N) ℂ) : Matrix {a // p a} {a // p a} ℂ := g.submatrix Subtype.val Subtype.val
def mM (g : Matrix (Fin N) (Fin N) ℂ) : ℂ := (bl p g).det
def rowGramDeterminant (g : Matrix (Fin N) (Fin N) ℂ) : ℂ := (rw' p g * (rw' p g)ᴴ).det
def dg (b : Matrix (Fin N) (Fin N) ℂ) : ℂ := ∏ c ∈ Finset.univ.filter p, b c c
variable {p}
theorem rw_mul (hp : ∀ a c, a ≤ c → p a → p c) {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id)
    (g : Matrix (Fin N) (Fin N) ℂ) : rw' p (b * g) = bl p b * rw' p g := by
  ext a c
  simp only [rw', bl, submatrix_apply, id, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have : ∑ i : {x // ¬ p x}, b a.1 i.1 * g i.1 c = 0 := Finset.sum_eq_zero fun i _ => by
    have : i.1 < a.1 := not_le.1 fun h => i.2 (hp _ _ h a.2)
    rw [hb this, zero_mul]
  rw [this, add_zero]
theorem det_block_eq_diagonal_prod {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id) : (bl p b).det = dg p b := by
  have h : (bl p b).IsUpperTriangular := fun i j (h : j < i) => hb (show j.1 < i.1 from h)
  rw [det_of_isUpperTriangular h, dg, Finset.prod_subtype (p := p) (Finset.univ.filter p) (by simp) (fun c => b c c)]
  rfl
theorem minor_triangular_mul (hp : ∀ a c, a ≤ c → p a → p c) {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id)
    (g : Matrix (Fin N) (Fin N) ℂ) : mM p (b * g) = dg p b * mM p g := by
  have e : bl p (b * g) = bl p b * bl p g := by
    ext a c
    exact congrFun (congrFun (rw_mul hp hb g) a) c.1
  rw [mM, e, det_mul, det_block_eq_diagonal_prod hb, mM]
theorem dD_blockTriangular_mul (hp : ∀ a c, a ≤ c → p a → p c) {b : Matrix (Fin N) (Fin N) ℂ} (hb : b.BlockTriangular id)
    (g : Matrix (Fin N) (Fin N) ℂ) : rowGramDeterminant p (b * g) = ((‖dg p b‖ ^ 2 : ℝ) : ℂ) * rowGramDeterminant p g := by
  have e : rw' p (b * g) * (rw' p (b * g))ᴴ = bl p b * (rw' p g * (rw' p g)ᴴ) * (bl p b)ᴴ := by
    rw [rw_mul hp hb, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [rowGramDeterminant, e, det_mul, det_mul, det_conjTranspose, det_block_eq_diagonal_prod hb, rowGramDeterminant, Complex.star_def]
  have : dg p b * (starRingEnd ℂ) (dg p b) = ((‖dg p b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← this]
  ring
theorem dD_mul_unitary {k : Matrix (Fin N) (Fin N) ℂ} (hk : k * kᴴ = 1) (g : Matrix (Fin N) (Fin N) ℂ) :
    rowGramDeterminant p (g * k) = rowGramDeterminant p g := by
  have e : rw' p (g * k) = rw' p g * k := by
    ext a c
    rfl
  have e2 : rw' p g * k * (rw' p g * k)ᴴ = rw' p g * (rw' p g)ᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, Matrix.one_mul]
  rw [rowGramDeterminant, e, e2, rowGramDeterminant]
theorem re_dD_pos_of_det_ne_zero {g : Matrix (Fin N) (Fin N) ℂ} (h : g.det ≠ 0) : 0 < (rowGramDeterminant p g).re := by
  have u : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 h)
  have li : LinearIndependent ℂ g.row := linearIndependent_rows_iff_isUnit.2 u
  have inj : Function.Injective (rw' p g).vecMul := vecMul_injective_iff.2 (li.comp Subtype.val Subtype.val_injective)
  exact (Complex.lt_def.1 (PosDef.mul_conjTranspose_self _ inj).det_pos).1
theorem minor_one₂ : mM p (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [mM, bl, submatrix_one _ Subtype.val_injective, det_one]
theorem diagonal_prod_ne_zero {b : GL (Fin N) ℂ} (hb : b.val.BlockTriangular id) : dg p b.val ≠ 0 := by
  have h : b.val.IsUpperTriangular := hb
  have d := b.det_ne_zero
  rw [det_of_isUpperTriangular h, Finset.prod_ne_zero_iff] at d
  exact Finset.prod_ne_zero_iff.2 fun c _ => d c (Finset.mem_univ c)
theorem mul_conjTranspose_eq_one_of_mem_unitary {k : GL (Fin N) ℂ} (h : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : k.val * k.valᴴ = 1 := by
  have : k.valᴴ * k.val = 1 := by
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => simp
    | mul x y _ _ hx hy =>
      rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.valᴴ, hx, Matrix.one_mul, hy]
    | inv x _ hx =>
      have e : (x⁻¹).val = x.valᴴ := by
        have : x⁻¹.val * x.val = 1 := by simp
        exact (left_inv_eq_right_inv this (mul_eq_one_comm.1 hx)).symm ▸ rfl
      rw [e, conjTranspose_conjTranspose]
      exact mul_eq_one_comm.1 hx
  exact mul_eq_one_comm.1 this
variable (p)
theorem contDiff_bl (a c : {a // p a}) : ContDiff ℝ ∞ fun x : Fin N → Fin N → ℂ => bl p (Matrix.of x) a c := by
  simp only [bl, submatrix_apply, of_apply]
  exact contDiff_apply_apply ℝ ℂ _ _
theorem contDiff_mM : ContDiff ℝ ∞ fun x : Fin N → Fin N → ℂ => mM p (Matrix.of x) := AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries (contDiff_bl p)
theorem contDiff_dD : ContDiff ℝ ∞ fun x : Fin N → Fin N → ℂ => rowGramDeterminant p (Matrix.of x) := by
  refine AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun a b => ?_
  simp only [rw', mul_apply, submatrix_apply, conjTranspose_apply, of_apply, id]
  refine ContDiff.sum fun c _ => (contDiff_apply_apply ℝ ℂ _ _).mul ?_
  exact (Complex.conjCLE.contDiff (n := ∞)).comp (contDiff_apply_apply ℝ ℂ _ _)
variable {p}
theorem gdM (hp : ∀ a c, a ≤ c → p a → p c) :
    Gd (fun b : GL (Fin N) ℂ => dg p b.val) (fun g => mM p g.val) := by
  refine ⟨⟨fun x => mM p (Matrix.of x), (contDiff_mM p).contDiffOn, fun g => rfl⟩, ?_, fun b g hb => ?_, ?_⟩
  · have := det_mem (N := N) (fun (a c : {a // p a}) (g : GL (Fin N) ℂ) => g.val a.1 c.1) fun a c => ent_mem _ _
    exact mem_unitaryFiniteFunctions.1 this
  · show mM p (b * g).val = dg p b.val * mM p g.val
    rw [Units.val_mul, minor_triangular_mul hp hb]
  · show mM p (1 : GL (Fin N) ℂ).val ≠ 0
    rw [Units.val_one, minor_one₂]
    exact one_ne_zero
theorem gdC (hp : ∀ a c, a ≤ c → p a → p c) :
    Gd (fun b : GL (Fin N) ℂ => (starRingEnd ℂ) (dg p b.val)) (fun g => (starRingEnd ℂ) (mM p g.val)) := by
  refine ⟨⟨fun x => (starRingEnd ℂ) (mM p (Matrix.of x)),
    ((Complex.conjCLE.contDiff (n := ∞)).comp (contDiff_mM p)).contDiffOn, fun g => rfl⟩, ?_, fun b g hb => ?_, ?_⟩
  · have := det_mem (N := N) (fun (a c : {a // p a}) (g : GL (Fin N) ℂ) => (starRingEnd ℂ) (g.val a.1 c.1)) fun a c => conj_entry_mem_FA _ _
    have e : (fun g : GL (Fin N) ℂ => (starRingEnd ℂ) (mM p g.val)) =
        fun g => (Matrix.of fun (a c : {a // p a}) => (starRingEnd ℂ) (g.val a.1 c.1)).det := by
      funext g
      show (starRingEnd ℂ) (bl p g.val).det = _
      rw [RingHom.map_det]
      rfl
    rw [e]
    exact mem_unitaryFiniteFunctions.1 this
  · show (starRingEnd ℂ) (mM p (b * g).val) = (starRingEnd ℂ) (dg p b.val) * (starRingEnd ℂ) (mM p g.val)
    rw [Units.val_mul, minor_triangular_mul hp hb, map_mul]
  · show (starRingEnd ℂ) (mM p (1 : GL (Fin N) ℂ).val) ≠ 0
    rw [Units.val_one, minor_one₂, map_one]
    exact one_ne_zero
theorem gdD (hp : ∀ a c, a ≤ c → p a → p c) (s : ℂ) :
    Gd (fun b : GL (Fin N) ℂ => (‖dg p b.val‖ : ℂ) ^ (2 * s))
      (fun g => Complex.exp (s * (Real.log (rowGramDeterminant p g.val).re : ℝ))) := by
  refine ⟨⟨fun x => Complex.exp (s * (Real.log (rowGramDeterminant p (Matrix.of x)).re : ℝ)), ?_, fun g => rfl⟩, ?_, fun b g hb => ?_,
    Complex.exp_ne_zero _⟩
  · intro x hx
    have c1 : ContDiffWithinAt ℝ ∞ (fun x : Fin N → Fin N → ℂ => (rowGramDeterminant p (Matrix.of x)).re) {x | (Matrix.of x).det ≠ 0} x :=
      (Complex.reCLM.contDiff.comp (contDiff_dD p)).contDiffWithinAt
    have c2 := c1.log (re_dD_pos_of_det_ne_zero (p := p) hx).ne'
    have c3 := (Complex.ofRealCLM.contDiff (n := ∞)).comp_contDiffWithinAt c2
    exact Complex.contDiff_exp.comp_contDiffWithinAt (contDiff_const.contDiffWithinAt.mul c3)
  · set f : GL (Fin N) ℂ → ℂ := fun g => Complex.exp (s * (Real.log (rowGramDeterminant p g.val).re : ℝ)) with hf
    have := FiniteDimensional.span_singleton ℂ f
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f}) (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    have : SymplecticTransfer.rt k f = f := by
      funext g
      simp only [SymplecticTransfer.rt, hf, Units.val_mul, dD_mul_unitary (mul_conjTranspose_eq_one_of_mem_unitary hk)]
    exact this
  · have d0 := diagonal_prod_ne_zero (p := p) hb
    have r0 : 0 < ‖dg p b.val‖ := norm_pos_iff.2 d0
    have e : (rowGramDeterminant p (b * g).val).re = ‖dg p b.val‖ ^ 2 * (rowGramDeterminant p g.val).re := by
      rw [Units.val_mul, dD_blockTriangular_mul hp hb, Complex.re_ofReal_mul]
    show Complex.exp (s * (Real.log (rowGramDeterminant p (b * g).val).re : ℝ)) = (‖dg p b.val‖ : ℂ) ^ (2 * s) * Complex.exp (s * (Real.log (rowGramDeterminant p g.val).re : ℝ))
    rw [e, Real.log_mul (pow_ne_zero _ r0.ne') (re_dD_pos_of_det_ne_zero g.det_ne_zero).ne', Real.log_pow,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 r0.ne'), ← Complex.exp_add, ← Complex.ofReal_log r0.le]
    congr 1
    push_cast
    ring
theorem core (hp : ∀ a c, a ≤ c → p a → p c) (k : ℤ) (w : ℂ) :
    ∃ f, Gd (fun b : GL (Fin N) ℂ => ps k w (dg p b.val)) f := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨_, (((gdM hp).pow m).mul (gdD hp ((w - m) / 2))).congr fun b hb => (ps_nat m w (diagonal_prod_ne_zero hb)).symm⟩
  · exact ⟨_, (((gdC hp).pow m).mul (gdD hp ((w - m) / 2))).congr fun b hb => (powerCharacter_neg_nat m w (diagonal_prod_ne_zero hb)).symm⟩
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
variable {N : ℕ}
theorem complexCharacter_mul_norm_cpow (k : ℤ) (u r : ℂ) {z : ℂ} (h : z ≠ 0) :
    AutomorphicRepresentationsGL.chC k u z * (‖z‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * r) = ps k (2 * u + 2 * r) z := by
  rw [AutomorphicRepresentationsGL.chC, ps, Complex.finrank_real_complex, Complex.cpow_add _ _ (nr0 h), mul_assoc]
  norm_num
theorem diagonal_prod_split (a : Fin N) (b : Matrix (Fin N) (Fin N) ℂ) :
    dg (fun c => a ≤ c) b = b a a * dg (fun c => a < c) b := by
  have e : Finset.univ.filter (fun c => a ≤ c) = insert a (Finset.univ.filter fun c => a < c) := by
    ext c
    simp [le_iff_lt_or_eq, eq_comm, or_comm]
  rw [dg, dg, e, Finset.prod_insert (by simp)]
theorem exists_function_for_diagonal_character (a : Fin N) (k : ℤ) (w : ℂ) : ∃ f, Gd (fun b : GL (Fin N) ℂ => ps k w (b.val a a)) f := by
  obtain ⟨f1, h1⟩ := core (N := N) (p := fun c => a ≤ c) (fun x y h h' => le_trans h' h) k w
  obtain ⟨f2, h2⟩ := core (N := N) (p := fun c => a < c) (fun x y h h' => lt_of_lt_of_le h' h) (-k) (-w)
  refine ⟨_, (h1.mul h2).congr fun b hb => ?_⟩
  have n0 := diagonal_prod_ne_zero (p := fun c => a ≤ c) hb
  have n2 := diagonal_prod_ne_zero (p := fun c => a < c) hb
  rw [diagonal_prod_split] at n0 ⊢
  rw [ps_mul k w (left_ne_zero_of_mul n0) n2, mul_assoc, ps_inv k w n2, mul_one]
theorem diag_ne {b : GL (Fin N) ℂ} (hb : b.val.BlockTriangular id) (a : Fin N) : b.val a a ≠ 0 := by
  have h : b.val.IsUpperTriangular := hb
  have d := b.det_ne_zero
  rw [det_of_isUpperTriangular h, Finset.prod_ne_zero_iff] at d
  exact d a (Finset.mem_univ a)
theorem exists_mem_principalSeries_ne_zero (N : ℕ) (p : Fin N → ℤ × ℂ) : ∃ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2), f ≠ 0 := by
  choose f hf using fun a : Fin N => exists_function_for_diagonal_character a (p a).1 (2 * (p a).2 + 2 * AutomorphicRepresentationsGL.rhoB N a)
  have G := Gd.prod Finset.univ hf
  refine ⟨fun g => ∏ i, f i g, ?_, fun e => G.2.2.2 (congrFun e 1)⟩
  unfold AutomorphicRepresentationsGL.principalSeriesKFinite
  refine Set.mem_setOf.2 ⟨G.1, G.2.1, fun b g hb => ?_⟩
  rw [G.2.2.1 b g hb]
  congr 1
  exact Finset.prod_congr rfl fun a _ => (complexCharacter_mul_norm_cpow _ _ _ (diag_ne hb a)).symm
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open AutomorphicRepresentationsGL (matrixExpGL SmoothG)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_neg expG_val ent InvertibleMatrixSet ent_mem isOpen_invertibleMatrixSet contDiff_det_of_entries)
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
structure LF {A : Type} (u : A → GL ι 𝕜 → ℂ) (d : A → (ι → ι → 𝕜) → A) : Prop where
  cont : ∀ α, Continuous (u α)
  der : ∀ α Y g, HasDerivAt (fun t => u α (g * matrixExpGL (Matrix.of Y) t)) (u (d α Y) g) 0
  add : ∀ α Y Y' g, u (d α (Y + Y')) g = u (d α Y) g + u (d α Y') g
  smul : ∀ α (c : ℝ) Y g, u (d α (c • Y)) g = (c : ℂ) * u (d α Y) g
variable {A : Type} {u : A → GL ι 𝕜 → ℂ} {d : A → (ι → ι → 𝕜) → A}
def LF.lv (h : LF u d) (α : A) (g : GL ι 𝕜) : (ι → ι → 𝕜) →ₗ[ℝ] ℂ where
  toFun Y := u (d α Y) g
  map_add' Y Y' := h.add α Y Y' g
  map_smul' c Y := by rw [h.smul]; simp
theorem LF.at (h : LF u d) (α g Y t) :
    HasDerivAt (fun s => u α (g * matrixExpGL (Matrix.of Y) s)) (u (d α Y) (g * matrixExpGL (Matrix.of Y) t)) t := by
  have h1 := h.der α Y (g * matrixExpGL (Matrix.of Y) t)
  have h2 : HasDerivAt (fun s => u α (g * matrixExpGL (Matrix.of Y) t * matrixExpGL (Matrix.of Y) s))
      (u (d α Y) (g * matrixExpGL (Matrix.of Y) t)) (t - t) := by rwa [sub_self]
  have h3 := h2.comp_sub_const t t
  have e : (fun x => u α (g * matrixExpGL (Matrix.of Y) t * matrixExpGL (Matrix.of Y) (x - t))) =
      fun s => u α (g * matrixExpGL (Matrix.of Y) s) := by
    funext x
    rw [mul_assoc, ← expG_add, add_sub_cancel]
  rwa [e] at h3
theorem continuous_expG_matrix (t : ℝ) : Continuous fun Y : ι → ι → 𝕜 => matrixExpGL (Matrix.of Y) t := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (Matrix ι ι 𝕜) := FiniteDimensional.complete 𝕜 _
  have c : ∀ (t : ℝ) a b, Continuous fun Y : ι → ι → 𝕜 => (matrixExpGL (Matrix.of Y) t).val a b := fun t a b => by
    simp only [expG_val]
    have h1 : Continuous fun Y : ι → ι → 𝕜 => ((t : 𝕜) • (Matrix.of Y : Matrix ι ι 𝕜)) :=
      (continuous_id : Continuous fun Y : ι → ι → 𝕜 => (Matrix.of Y : Matrix ι ι 𝕜)).const_smul (t : 𝕜)
    have h2 := (NormedSpace.exp_continuous (𝔸 := Matrix ι ι 𝕜)).comp h1
    exact h2.matrix_elem a b
  exact SymplecticTransfer.cont_gl (c t) fun a b => by
    simp only [← expG_neg]; exact c _ a b
theorem expG_eq_expG_smul_one (Y : ι → ι → 𝕜) (s : ℝ) : matrixExpGL (Matrix.of Y) s = matrixExpGL (Matrix.of ((s : 𝕜) • Y)) 1 :=
  Units.ext (by simp only [expG_val]; congr 1; simp)
theorem LF.expand (h : LF u d) (α g) (Y : ι → ι → 𝕜) : u (d α Y) g = ∑ i, (((Module.finBasis ℝ (ι → ι → 𝕜)).repr Y i : ℝ) : ℂ) *
    u (d α (Module.finBasis ℝ (ι → ι → 𝕜) i)) g := by
  have := congrArg (h.lv α g) ((Module.finBasis ℝ (ι → ι → 𝕜)).sum_repr Y)
  rw [map_sum] at this
  simp only [map_smul] at this
  rw [← show h.lv α g Y = u (d α Y) g from rfl, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.real_smul]; rfl
theorem LF.fd0 (h : LF u d) (α) (g₀ : GL ι 𝕜) :
    HasFDerivAt (fun Y : ι → ι → 𝕜 => u α (g₀ * matrixExpGL (Matrix.of Y) 1)) (LinearMap.toContinuousLinearMap (h.lv α g₀)) 0 := by
  let b := Module.finBasis ℝ (ι → ι → 𝕜)
  let r : _ → ((ι → ι → 𝕜) →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  set Cc : ℝ := ∑ i, ‖r i‖
  have C0 : 0 ≤ Cc := Finset.sum_nonneg fun i _ => norm_nonneg _
  have e0 : matrixExpGL (Matrix.of (0 : ι → ι → 𝕜)) 1 = 1 := Units.ext (by simp [expG_val])
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun η hη => ?_)
  have θ0 : 0 < η / (Cc + 1) := by positivity
  have ev : ∀ᶠ Y in 𝓝 (0 : ι → ι → 𝕜), ∀ i, ‖u (d α (b i)) (g₀ * matrixExpGL (Matrix.of Y) 1) - u (d α (b i)) g₀‖ ≤ η / (Cc + 1) := by
    refine eventually_all.2 fun i => ?_
    have c : Continuous fun Y : ι → ι → 𝕜 => u (d α (b i)) (g₀ * matrixExpGL (Matrix.of Y) 1) :=
      (h.cont _).comp (continuous_const.mul (continuous_expG_matrix 1))
    have t := c.tendsto 0
    simp only [e0, mul_one] at t
    filter_upwards [t.eventually (Metric.closedBall_mem_nhds _ θ0)] with Y hY
    simpa [dist_eq_norm] using hY
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  filter_upwards [Metric.ball_mem_nhds (0 : ι → ι → 𝕜) δ0] with Y hY
  simp only [sub_zero, e0, mul_one]
  set L := h.lv α g₀ with hL
  have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖u (d α Y) (g₀ * matrixExpGL (Matrix.of Y) s) - L Y‖ ≤ η * ‖Y‖ := fun s hs => by
    have hsY : (s : 𝕜) • Y ∈ Metric.ball (0 : ι → ι → 𝕜) δ := by
      rw [mem_ball_zero_iff, norm_smul] at *
      have : ‖(s : 𝕜)‖ ≤ 1 := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hs.1]; exact hs.2
      nlinarith [norm_nonneg Y, norm_nonneg (s : 𝕜)]
    have B := hδ _ hsY
    rw [← expG_eq_expG_smul_one] at B
    have e1 : u (d α Y) (g₀ * matrixExpGL (Matrix.of Y) s) - L Y = ∑ i, ((b.repr Y i : ℝ) : ℂ) *
        (u (d α (b i)) (g₀ * matrixExpGL (Matrix.of Y) s) - u (d α (b i)) g₀) := by
      rw [show L Y = u (d α Y) g₀ from rfl, h.expand, h.expand α g₀ Y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    have e2 : ∀ i, ‖((b.repr Y i : ℝ) : ℂ) * (u (d α (b i)) (g₀ * matrixExpGL (Matrix.of Y) s) - u (d α (b i)) g₀)‖ ≤
        ‖r i‖ * ‖Y‖ * (η / (Cc + 1)) := fun i => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((r i).le_opNorm Y) (B i) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun i _ => e2 i).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : Cc * (η / (Cc + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [norm_nonneg Y]
  let ψ : ℝ → ℂ := fun s => u α (g₀ * matrixExpGL (Matrix.of Y) s) - (s : ℂ) * L Y
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (u (d α Y) (g₀ * matrixExpGL (Matrix.of Y) s) - L Y) (Set.Icc 0 1) s := fun s _ => by
    have a : HasDerivAt (fun s : ℝ => (s : ℂ) * L Y) (L Y) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const (L Y)
    exact ((h.at α g₀ Y s).sub a).hasDerivWithinAt
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simp only [ψ, expG_zero, mul_one, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul,
    Real.norm_eq_abs, abs_one] at this
  rw [LinearMap.coe_toContinuousLinearMap']
  have e3 : u α (g₀ * matrixExpGL (Matrix.of Y) 1) - u α g₀ - L Y = u α (g₀ * matrixExpGL (Matrix.of Y) 1) - L Y - u α g₀ := by ring
  rw [e3]
  exact this
theorem exists_log : ∃ lg : (ι → ι → 𝕜) → (ι → ι → 𝕜), HasFDerivAt lg (ContinuousLinearMap.id ℝ _) (ent (1 : GL ι 𝕜)) ∧
    lg (ent (1 : GL ι 𝕜)) = 0 ∧ ∀ᶠ x in 𝓝 (ent (1 : GL ι 𝕜)), ∀ a b, (matrixExpGL (Matrix.of (lg x)) 1).val a b = x a b := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (Matrix ι ι 𝕜) := FiniteDimensional.complete ℝ _
  let e : (ι → ι → 𝕜) ≃L[ℝ] Matrix ι ι 𝕜 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let ex : (ι → ι → 𝕜) → (ι → ι → 𝕜) := fun Y => e.symm (NormedSpace.exp (e Y))
  have h1 : HasStrictFDerivAt (NormedSpace.exp : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) (1 : Matrix ι ι 𝕜 →L[ℝ] _) (e 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  have h2 := e.symm.hasStrictFDerivAt.comp _ (h1.comp _ e.hasStrictFDerivAt)
  have hs : HasStrictFDerivAt ex ((ContinuousLinearEquiv.refl ℝ (ι → ι → 𝕜)) : (ι → ι → 𝕜) →L[ℝ] _) 0 := by
    refine h2.congr_fderiv ?_
    ext Y a b
    change e.symm (e Y) a b = Y a b
    rw [e.symm_apply_apply]
  have e0 : ex 0 = ent (1 : GL ι 𝕜) := by
    simp only [ex, map_zero, NormedSpace.exp_zero]
    rfl
  have t := hs.to_localInverse
  have r := hs.eventually_right_inverse
  have l := hs.localInverse_apply_image
  rw [e0] at t r l
  refine ⟨_, t.hasFDerivAt, l, r.mono fun x hx a b => ?_⟩
  have := congrFun (congrFun hx a) b
  simp only [expG_val]
  simpa [ex, e] using this
open Classical in
def entryCoordinateExtension (f : GL ι 𝕜 → ℂ) (x : ι → ι → 𝕜) : ℂ :=
  if hx : x ∈ InvertibleMatrixSet 𝕜 ι then f (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx) else 0
theorem hat_ent (f : GL ι 𝕜 → ℂ) (g : GL ι 𝕜) : entryCoordinateExtension f (ent g) = f g := by
  rw [entryCoordinateExtension, dif_pos (ent_mem g)]
  exact congrArg f (Units.ext rfl)
def dG (g : GL ι 𝕜) : (ι → ι → 𝕜) →L[ℝ] (ι → ι → 𝕜) := LinearMap.toContinuousLinearMap
  { toFun := fun V a b => ((g⁻¹).val * Matrix.of V) a b
    map_add' := fun V V' => by
      funext a b
      change _ = ((g⁻¹).val * Matrix.of V) a b + ((g⁻¹).val * Matrix.of V') a b
      rw [show Matrix.of (V + V') = Matrix.of V + Matrix.of V' from rfl, Matrix.mul_add]
      rfl
    map_smul' := fun c V => by
      funext a b
      simp [Matrix.mul_apply, Finset.smul_sum] }
theorem inverseTranslate_apply (g : GL ι 𝕜) (V a b) : dG g V a b = ((g⁻¹).val * Matrix.of V) a b := rfl
theorem LF.fd (h : LF u d) (α) (g₀ : GL ι 𝕜) :
    HasFDerivAt (entryCoordinateExtension (u α)) ((LinearMap.toContinuousLinearMap (h.lv α g₀)).comp (dG g₀)) (ent g₀) := by
  obtain ⟨lg, l1, l2, l3⟩ := exists_log (𝕜 := 𝕜) (ι := ι)
  have e1 : dG g₀ (ent g₀) = ent (1 : GL ι 𝕜) := by
    funext a b
    show ((g₀⁻¹).val * g₀.val) a b = _
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hc : Tendsto (dG g₀) (𝓝 (ent g₀)) (𝓝 (ent (1 : GL ι 𝕜))) := by
    have := (dG g₀).continuous.tendsto (ent g₀)
    rwa [e1] at this
  have hY : HasFDerivAt (fun x => lg (dG g₀ x)) (dG g₀) (ent g₀) := by
    have : HasFDerivAt lg (ContinuousLinearMap.id ℝ _) (dG g₀ (ent g₀)) := by rwa [e1]
    simpa using this.comp (ent g₀) (dG g₀).hasFDerivAt
  have Y0 : lg (dG g₀ (ent g₀)) = 0 := by rw [e1, l2]
  have h0 : HasFDerivAt (fun Y : ι → ι → 𝕜 => u α (g₀ * matrixExpGL (Matrix.of Y) 1))
      (LinearMap.toContinuousLinearMap (h.lv α g₀)) (lg (dG g₀ (ent g₀))) := by
    rw [Y0]; exact h.fd0 α g₀
  have hcomp := h0.comp (ent g₀) hY
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually l3, isOpen_invertibleMatrixSet.mem_nhds (ent_mem g₀)] with x hx hU
  show entryCoordinateExtension (u α) x = u α (g₀ * matrixExpGL (Matrix.of (lg (dG g₀ x))) 1)
  rw [entryCoordinateExtension, dif_pos hU]
  refine congrArg (u α) (Units.ext ?_)
  have e2 : (matrixExpGL (Matrix.of (lg (dG g₀ x))) 1).val = (g₀⁻¹).val * Matrix.of x :=
    Matrix.ext fun a b => hx a b
  rw [Units.val_mul, e2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rfl
theorem contDiffOn_matrix_inv_entry (a c : ι) : ContDiffOn ℝ ∞ (fun x : ι → ι → 𝕜 => (Matrix.of x)⁻¹ a c) (InvertibleMatrixSet 𝕜 ι) := by
  have e : (fun x : ι → ι → 𝕜 => (Matrix.of x)⁻¹ a c) = fun x => ((Matrix.of x).det)⁻¹ * ((Matrix.of x).adjugate a c) := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  refine ContDiffOn.mul (ContDiffOn.inv (AutomorphicRepresentationsGL.Loc.contDiff_det_matrixOf (𝕜 := 𝕜)).contDiffOn fun x hx => hx) (ContDiff.contDiffOn ?_)
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries fun i j => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · simp only [Matrix.of_apply]; fun_prop
theorem LF.smooth (h : LF u d) (α : A) : SmoothG (u α) := by
  let b := Module.finBasis ℝ (ι → ι → 𝕜)
  have mk : ∀ x (hx : x ∈ InvertibleMatrixSet 𝕜 ι), ent (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx) = x := fun x hx => rfl
  have dif : ∀ α, DifferentiableOn ℝ (entryCoordinateExtension (u α)) (InvertibleMatrixSet 𝕜 ι) := fun α x hx => by
    have := h.fd α (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx)
    rw [mk] at this
    exact this.differentiableAt.differentiableWithinAt
  have key : ∀ n : ℕ, ∀ α, ContDiffOn ℝ n (entryCoordinateExtension (u α)) (InvertibleMatrixSet 𝕜 ι) := by
    intro n
    induction n with
    | zero => exact fun α => contDiffOn_zero.2 (dif α).continuousOn
    | succ n ih =>
      intro α
      have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [e, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_invertibleMatrixSet]
      refine ⟨dif α, by simp, contDiffOn_clm_apply.2 fun V => ?_⟩
      have cD : ContDiffOn ℝ n (fun x : ι → ι → 𝕜 => (fun a c => ((Matrix.of x)⁻¹ * Matrix.of V) a c : ι → ι → 𝕜)) (InvertibleMatrixSet 𝕜 ι) := by
        refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun c => ?_
        simp only [Matrix.mul_apply]
        exact ContDiffOn.sum fun k _ => ((contDiffOn_matrix_inv_entry a k).of_le (by exact_mod_cast le_top)).mul contDiffOn_const
      have cs : ContDiffOn ℝ n (fun x => ∑ i, (((b.coord i) (fun a c => ((Matrix.of x)⁻¹ * Matrix.of V) a c) : ℝ) : ℂ) *
          entryCoordinateExtension (u (d α (b i))) x) (InvertibleMatrixSet 𝕜 ι) := by
        refine ContDiffOn.sum fun i _ => ContDiffOn.mul ?_ (ih _)
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp_contDiffOn cD)
      refine cs.congr fun x hx => ?_
      have F := h.fd α (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx)
      rw [mk] at F
      rw [F.fderiv]
      show u (d α (dG _ V)) _ = _
      rw [h.expand]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 : entryCoordinateExtension (u (d α (b i))) x = u (d α (b i)) (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx) := by
        conv_lhs => rw [← mk x hx]
        exact hat_ent _ _
      have e3 : dG (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx) V = fun a c => ((Matrix.of x)⁻¹ * Matrix.of V) a c := by
        funext a c
        rw [inverseTranslate_apply, Matrix.coe_units_inv]
        rfl
      rw [e2, e3]
      rfl
  exact ⟨entryCoordinateExtension (u α), contDiffOn_infty.2 fun n => key n α, fun g => (hat_ent _ g).symm⟩
end TwistedTraceFormula.S.BlockUnipotentRadical
end
end
