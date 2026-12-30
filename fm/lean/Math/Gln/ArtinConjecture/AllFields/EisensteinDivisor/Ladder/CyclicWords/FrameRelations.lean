import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Four
variable {n : ℕ} {L Γ ι : Type} [Field L] [Fintype ι] [DecidableEq ι]

theorem rel_eq (c : Γ → ι → L) (g : Option ι → Γ) (i) :
    rel c g i = (Matrix.of fun j (a : Option ι) => a.elim 0 (c (g j))).adjugate none i := by
  rw [← Matrix.transpose_apply (Matrix.adjugate _), Matrix.adjugate_transpose, Matrix.adjugate_apply,
    ← Matrix.det_transpose, rel]
  congr 1; ext j a; cases a <;> simp [Pi.single_apply]

theorem sum_rel (c : Γ → ι → L) (g : Option ι → Γ) (a : ι) : ∑ i, rel c g i * c (g i) a = 0 := by
  have := congrFun₂ (Matrix.adjugate_mul (Matrix.of fun j (a : Option ι) => a.elim 0 (c (g j)))) none (some a)
  simpa [rel_eq, Matrix.mul_apply] using this

theorem rel_none' (c : Γ → ι → L) (g : Option ι → Γ) : rel c g none = frameDet c (g ∘ some) := by
  rw [rel, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0,0} ι).symm]
  have := Matrix.det_fromBlocks_zero₁₂ (Matrix.of fun a => c ((g ∘ some) a)) (Matrix.of fun _ : Unit => c (g none)) 1
  rw [Matrix.det_one, mul_one] at this
  rw [frameDet, ← this]
  congr 1; ext (i | i) (j | j) <;> simp

variable [Monoid Γ]

def dC (ξ : Derivation ℤ L L) : Cone n (0 : L) →+ Cone n (0 : L) where
  toFun a := ⟨a.m.map ξ⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
@[simp] theorem dC_m_apply (ξ : Derivation ℤ L L) (a : Cone n (0 : L)) (i k) : (dC ξ a).m i k = ξ (a.m i k) := rfl
theorem dC_eq_zero_iff {ξ : Derivation ℤ L L} {a : Cone n (0 : L)} : dC ξ a = 0 ↔ ∀ i k, ξ (a.m i k) = 0 := by
  simp [Cone.ext_iff, ← Matrix.ext_iff]
@[simp] theorem coneDerivation_one (ξ : Derivation ℤ L L) : dC ξ (1 : Cone n (0 : L)) = 0 := by
  ext; simp [Matrix.one_apply, apply_ite ξ]
theorem coneDerivation_mul (ξ : Derivation ℤ L L) (a b : Cone n (0 : L)) : dC ξ (a * b) = dC ξ a * b + a * dC ξ b := by
  ext i k
  simp only [dC_m_apply, Cone.mul_m, Cone.add_m, Matrix.add_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coneStructureConst; split_ifs <;> simp; ring
theorem coneDerivation_smul (ξ : Derivation ℤ L L) (c : L) (a : Cone n (0 : L)) : dC ξ (c • a) = ξ c • a + c • dC ξ a := by
  ext; simp; ring

theorem dC_eq_zero_of_mem_closure {ξ : Derivation ℤ L L} {x : ConeRepresentation n Γ L} {X : Set Γ} (h : ∀ g ∈ X, dC ξ (x g) = 0) {g}
    (hg : g ∈ Submonoid.closure X) : dC ξ (x g) = 0 := by
  induction hg using Submonoid.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul a b _ _ ha hb => simp [coneDerivation_mul, ha, hb]

theorem mem_closure {α : Type} {X : Set (FreeMonoid α)} {w : FreeMonoid α}
    (h : ∀ a ∈ w.toList, FreeMonoid.of a ∈ X) : w ∈ Submonoid.closure X := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact one_mem _
  | _ a w ih => exact mul_mem (Submonoid.subset_closure (h a (by simp))) (ih fun b hb => h b (by simp [hb]))

def coords : Cone n (0 : L) ≃ₗ[L] (Full n → L) where
  toFun a c := a.m c.1 c.2
  invFun v := ⟨Matrix.of fun i k => v (i, k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

structure Frame (x : ConeRepresentation n Γ L) (f : Full n → Γ) where
  b : Module.Basis (Full n) L (Cone n (0 : L))
  eq : ∀ c, x (f c) = b c
  ne : frameDet (full x) f ≠ 0

theorem nonempty_frame {x : ConeRepresentation n Γ L} {f : Full n → Γ} (hf : frameDet (full x) f ≠ 0) : Nonempty (Frame x f) := by
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hf
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank h (by simp)).map coords.symm, fun c => ?_, hf⟩
  rw [Module.Basis.map_apply, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl

variable (L) in
def wd : Γ →* MonoidAlgebra L Γ := MonoidAlgebra.of L Γ
def lin {M : Type} [AddCommGroup M] [Module L M] (e : Γ → M) : MonoidAlgebra L Γ →ₗ[L] M :=
  (MonoidAlgebra.basis Γ L).constr L e
@[simp] theorem lin_wd {M : Type} [AddCommGroup M] [Module L M] (e : Γ → M) (g) : lin e (wd L g) = e g :=
  (MonoidAlgebra.basis Γ L).constr_basis L e g
def alg {B : Type} [Ring B] [Algebra L B] (x : Γ →* B) : MonoidAlgebra L Γ →ₐ[L] B := MonoidAlgebra.lift _ _ _ x
@[simp] theorem alg_wd {B : Type} [Ring B] [Algebra L B] (x : Γ →* B) (g) : alg x (wd L g) = x g :=
  MonoidAlgebra.lift_of _ _

@[elab_as_elim] theorem wd_ind {P : MonoidAlgebra L Γ → Prop} (a) (w : ∀ g, P (wd L g))
    (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (c : L) a, P a → P (c • a)) : P a :=
  MonoidAlgebra.induction_on a w add smul

theorem lin_comm {e : Γ → L} (he : IsTrace e) (a b : MonoidAlgebra L Γ) : lin e (a * b) = lin e (b * a) := by
  induction a using wd_ind with
  | w g => induction b using wd_ind with
    | w h => rw [← map_mul, ← map_mul, lin_wd, lin_wd, he]
    | add a b ha hb => simp [mul_add, add_mul, ha, hb]
    | smul c a ha => simp [ha]
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  | smul c a ha => simp [ha]

def relationElement (x : ConeRepresentation n Γ L) (g : Option (Full n) → Γ) : MonoidAlgebra L Γ := ∑ i, rel (full x) g i • wd L (g i)

theorem alg_relationElement (x : ConeRepresentation n Γ L) (g) : alg x (relationElement x g) = 0 := by
  apply coords.injective
  ext c
  simp only [relationElement, map_sum, map_smul, alg_wd, map_zero, Finset.sum_apply]
  exact sum_rel (full x) g c

theorem pairing_eq (x : ConeRepresentation n Γ L) (E : MonoidAlgebra L Γ →ₗ[L] L) (g h) :
    pairing (full x) (fun w => E (wd L w)) g h = E (relationElement x g * relationElement x h) := by
  simp only [pairing, onRel, relationElement, Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, map_mul, smul_eq_mul]

def loc (𝒟 : Fields L) (x : ConeRepresentation n Γ L) (X : Set Γ) : Subfield L where
  carrier := {s | Local 𝒟 x X s}
  zero_mem' ξ _ _ := by simp
  one_mem' ξ _ _ := by simp
  add_mem' ha hb ξ h H := by simp [ha ξ h H, hb ξ h H]
  mul_mem' ha hb ξ h H := by simp [ha ξ h H, hb ξ h H]
  neg_mem' ha ξ h H := by simp [ha ξ h H]
  inv_mem' a ha ξ h H := by simp [Derivation.leibniz_inv, ha ξ h H]

namespace Frame
variable {x : ConeRepresentation n Γ L} {f : Full n → Γ} (F : Frame x f) {𝒟 : Fields L}

theorem deriv_repr {ξ : Derivation ℤ L L} (h : ∀ c, dC ξ (x (f c)) = 0) (y c) :
    ξ (F.b.repr y c) = F.b.repr (dC ξ y) c := by
  simp only [F.eq] at h
  conv_rhs => rw [← F.b.sum_repr y, map_sum (dC ξ)]
  simp only [coneDerivation_smul, h, smul_zero, add_zero, F.b.repr_sum_self]

theorem repr_mem {X : Set Γ} (hX : ∀ c, f c ∈ X) {g} (hg : g ∈ Submonoid.closure X) (c) :
    F.b.repr (x g) c ∈ loc 𝒟 x X := fun ξ _ H => by
  simp only [← dC_eq_zero_iff] at H
  rw [F.deriv_repr fun c => H _ (hX c), dC_eq_zero_of_mem_closure H hg]; simp

def sec : Cone n (0 : L) →ₗ[L] MonoidAlgebra L Γ := F.b.constr L fun c => wd L (f c)
theorem sec_apply (y) : F.sec y = ∑ c, F.b.repr y c • wd L (f c) := by simp [sec]
@[simp] theorem alg_sec (y) : alg x (F.sec y) = y := by simp [sec_apply, F.eq]
def z : MonoidAlgebra L Γ →ₗ[L] MonoidAlgebra L Γ := LinearMap.id - F.sec ∘ₗ (alg x).toLinearMap
theorem z_apply (a) : F.z a = a - F.sec (alg x a) := rfl
theorem z_frame (c) : F.z (wd L (f c)) = 0 := by rw [z_apply, alg_wd, F.eq, sec, F.b.constr_basis, sub_self]

def form (e : Γ → L) (g h : Γ) : L := lin e (F.z (wd L g) * F.z (wd L h))

theorem form_eq (e : Γ → L) (g h : Γ) : F.form e g h = (e (g * h) - ∑ d, F.b.repr (x h) d * e (g * f d)) -
    ∑ c, F.b.repr (x g) c * (e (f c * h) - ∑ d, F.b.repr (x h) d * e (f c * f d)) := by
  have : ∀ g, lin e (wd L g * F.z (wd L h)) = e (g * h) - ∑ d, F.b.repr (x h) d * e (g * f d) := fun g => by
    simp only [z_apply, sec_apply, mul_sub, Finset.mul_sum, mul_smul_comm, ← map_mul, map_sub, map_sum, map_smul,
      lin_wd, alg_wd, smul_eq_mul]
  rw [form, z_apply]
  simp only [sec_apply, sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul, this, alg_wd, smul_eq_mul]

theorem relationElement_frame (g : Γ) : relationElement x (fun i => i.elim g f) = frameDet (full x) f • F.z (wd L g) := by
  have : ∀ t, relationElement x t = F.z (relationElement x t) := fun t => by simp [z_apply, alg_relationElement]
  rw [this]
  simp [relationElement, z_frame, rel_none', Function.comp_def]

theorem form_mem {e : Γ → L} (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h))
    {X : Set Γ} (hX : ∀ c, f c ∈ X) {g h} (hg : g ∈ Submonoid.closure X) (hh : h ∈ Submonoid.closure X) :
    F.form e g h ∈ loc 𝒟 x X := by
  have h1 : pairing (full x) e (fun i => i.elim g f) (fun i => i.elim h f) ∈ loc 𝒟 x X := fun ξ hξ H => by
    refine hloc _ _ ξ hξ ?_
    simp only [← dC_eq_zero_iff] at H ⊢
    rintro _ (⟨_ | c, rfl⟩ | ⟨_ | c, rfl⟩)
    exacts [dC_eq_zero_of_mem_closure H hg, H _ (hX c), dC_eq_zero_of_mem_closure H hh, H _ (hX c)]
  have h2 : frameDet (full x) f ∈ loc 𝒟 x X := by
    rw [frameDet, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun c _ ξ _ H => H _ (hX _) _ _)
  have h3 := pairing_eq x (lin e) (fun i => i.elim g f) (fun i => i.elim h f)
  simp only [lin_wd, F.relationElement_frame, smul_mul_smul_comm, map_smul, smul_eq_mul] at h3
  have := div_mem h1 (mul_mem h2 h2)
  rwa [h3, mul_div_cancel_left₀ _ (mul_ne_zero F.ne F.ne)] at this

end Frame
end ArtinAllFields.EisensteinLadder.Four
