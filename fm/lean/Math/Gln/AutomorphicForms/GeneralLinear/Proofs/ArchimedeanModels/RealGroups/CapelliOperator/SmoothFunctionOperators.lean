import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.AngularPart

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliDeterminantFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

section pure

theorem prod_apply {M : Type} [AddCommGroup M] {ι : Type} (F : ι → AddMonoid.End M) (l : List ι) (f : M) :
    (l.map F).prod f = l.foldr (fun b h => F b h) f := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.prod_cons, List.foldr_cons, ← ih]; rfl

theorem prod_conj {R : Type} [Ring R] (m : Rˣ) {ι : Type} (F : ι → R) (l : List ι) :
    (l.map fun b => (↑m⁻¹ : R) * F b * m).prod = ↑m⁻¹ * (l.map F).prod * m := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]; simp [mul_assoc]

theorem columnDet_units_conj {R : Type} [Ring R] {n : ℕ} (m : Rˣ) (d : Fin n → Fin n → R) :
    columnDeterminant (fun i j => (↑m⁻¹ : R) * d i j * m) = ↑m⁻¹ * columnDeterminant d * m := by
  simp only [columnDeterminant, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_conj m fun b => d (σ b) b, mul_smul_comm, smul_mul_assoc]

end pure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev Sm (f : GL (Fin n) 𝕜 → ℂ) : Prop := SmoothAt (MonoidHom.id (GL (Fin n) 𝕜)) f

theorem smoothGL_const (c : ℂ) : Sm (fun _ : GL (Fin n) 𝕜 => c) :=
  fun _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩

variable (hp : PartialDerivativeRulesOnGroup)
include hp

theorem smoothGL_mul {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') : Sm fun g => f g * f' g :=
  ((hp 𝕜 n f hf).2.2.1 f' hf').1
theorem smoothGL_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') : Sm fun g => f g + f' g :=
  ((hp 𝕜 n f hf).2.2.1 f' hf').2.1
theorem smoothGL_partialDeriv {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (k b : Fin n) : Sm (pd k b f) := (hp 𝕜 n f hf).1 k b
theorem partialDerivGL_mul {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (k b : Fin n) (g : GL (Fin n) 𝕜) :
    pd k b (fun g => f g * f' g) g = pd k b f g * f' g + f g * pd k b f' g :=
  (((hp 𝕜 n f hf).2.2.1 f' hf').2.2 k b g).1
theorem partialDerivGL_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (k b : Fin n) (g : GL (Fin n) 𝕜) :
    pd k b (fun g => f g + f' g) g = pd k b f g + pd k b f' g :=
  (((hp 𝕜 n f hf).2.2.1 f' hf').2.2 k b g).2
theorem smoothGL_entry (k b : Fin n) : Sm (fun g : GL (Fin n) 𝕜 => cc (g.val k b)) :=
  ((hp 𝕜 n _ (smoothGL_const 0)).2.2.2.1 k b).1
theorem partialDerivGL_entry (k b k' b' : Fin n) (g : GL (Fin n) 𝕜) :
    pd k' b' (fun g : GL (Fin n) 𝕜 => cc (g.val k b)) g = if k' = k ∧ b' = b then 1 else 0 :=
  ((hp 𝕜 n _ (smoothGL_const 0)).2.2.2.1 k b).2 k' b' g

def SS (hp : PartialDerivativeRulesOnGroup) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : AddSubgroup (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | Sm f}
  zero_mem' := smoothGL_const 0
  add_mem' := fun hf hg => smoothGL_add hp hf hg
  neg_mem' := fun {f} hf => by
    have := smoothGL_mul hp (smoothGL_const (-1)) hf
    simp only [neg_mul, one_mul] at this
    exact this

def MultiplicationOperator (a : GL (Fin n) 𝕜 → ℂ) (ha : Sm a) : AddMonoid.End (SS hp 𝕜 n) :=
  AddMonoidHom.mk' (fun f => ⟨fun g => a g * f.1 g, smoothGL_mul hp ha f.2⟩)
    (fun f f' => Subtype.ext (funext fun g => mul_add _ _ _))

def PartialDerivativeEnd (k b : Fin n) : AddMonoid.End (SS hp 𝕜 n) :=
  AddMonoidHom.mk' (fun f => ⟨pd k b f.1, smoothGL_partialDeriv hp f.2 k b⟩)
    (fun f f' => Subtype.ext (funext fun g => partialDerivGL_add hp f.2 f'.2 k b g))

def ev (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) : AddMonoid.End (SS hp 𝕜 n) →+ ℂ :=
  AddMonoidHom.mk' (fun A => (A f).1 g) (fun _ _ => rfl)
theorem ev_apply (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) (A : AddMonoid.End (SS hp 𝕜 n)) : ev hp f g A = (A f).1 g := rfl

abbrev X (k a : Fin n) : AddMonoid.End (SS hp 𝕜 n) := MultiplicationOperator hp (fun g => cc (g.val k a)) (smoothGL_entry hp k a)

theorem weylOperator₃ : Wey (X hp (𝕜 := 𝕜) (n := n)) (PartialDerivativeEnd hp) := by
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · exact AddMonoidHom.ext fun f => Subtype.ext (funext fun g => mul_left_comm _ _ _)
  · exact AddMonoidHom.ext fun f => Subtype.ext ((hp 𝕜 n f.1 f.2).2.1 i j k l)
  · refine AddMonoidHom.ext fun f => Subtype.ext (funext fun g => ?_)
    have h := partialDerivGL_mul hp (smoothGL_entry hp k l) f.2 i j g
    rw [partialDerivGL_entry hp] at h
    show pd i j (fun g => cc (g.val k l) * f.1 g) g - cc (g.val k l) * pd i j f.1 g = _
    rw [h]
    split_ifs
    · simp; rfl
    · simp; rfl

theorem columnDet_apply_eq_sum_perm (A : Fin n → Fin n → AddMonoid.End (SS hp 𝕜 n)) (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    (columnDeterminant A f).1 g = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
      ((List.finRange n).foldr (fun b h => A (σ b) b h) f).1 g := by
  rw [← ev_apply, columnDeterminant, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ev_apply, prod_apply, zsmul_eq_mul]

theorem foldr_val {ι : Type} (F : ι → SS hp 𝕜 n → SS hp 𝕜 n) (F' : ι → (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ)
    (h : ∀ b f, (F b f).1 = F' b f.1) (l : List ι) (f : SS hp 𝕜 n) : (l.foldr F f).1 = l.foldr F' f.1 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, List.foldr_cons, h, ih]

end GeneralLinearForms.Proofs₂.CapelliDeterminantFormula
