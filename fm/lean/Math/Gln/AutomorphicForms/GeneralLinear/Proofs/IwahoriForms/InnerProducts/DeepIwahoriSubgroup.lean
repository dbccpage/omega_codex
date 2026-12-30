import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.CharacterAveraging
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.CosetRepresentativesKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey (IwahoriCarrier inv_mem_iwahoriCarrier)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def ItS (v : Pl k) (n : ℕ) (t : v.adicCompletion k) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | κ ∈ KO v n ∧ ∀ a b : Fin n, b < a → ‖κ.val a b‖ ≤ ‖t‖}

theorem mem_IwS_of_mem_ItS {t : v.adicCompletion k} (h1 : ‖t‖ < 1) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ ItS v n t) : x ∈ IwahoriCarrier v n :=
  ⟨hx.1, fun a b h => (hx.2 a b h).trans_lt h1⟩

theorem mle {p q : v.adicCompletion k} {r : ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ r) : ‖p * q‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_mul hp hq (norm_nonneg _) zero_le_one).trans (one_mul r).le

theorem dg1 (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriCarrier v n) (b : Fin n) : ‖x.val b b‖ = 1 := by
  have xb := (C.ko v x).1 hx.1
  have hX : ∀ a b, ‖(x⁻¹).val a b‖ ≤ 1 := fun a b => (xb a b).2
  have hi := inv_mem_iwahoriCarrier Bs C hx
  refine le_antisymm (xb _ _).1 (not_lt.1 fun hlt => ?_)
  have e : ∑ c, (x⁻¹).val b c * x.val c b = 1 := by
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
  have : ‖∑ c, (x⁻¹).val b c * x.val c b‖ < 1 := norm_sum_lt_one_adicCompletion Bs _ _ fun c _ => by
    rcases lt_trichotomy c b with h | h | h
    · rw [mul_comm]; exact mul_lt (xb _ _).1 (hi.2 b c h)
    · subst h; exact mul_lt (hX _ _) hlt
    · exact mul_lt (hX _ _) (hx.2 c b h)
  rw [e, norm_one] at this; exact lt_irrefl _ this

theorem mul_mem_deepIwahoriSet (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {x y : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ ItS v n t) (hy : y ∈ ItS v n t) : x * y ∈ ItS v n t := by
  refine ⟨mul_mem hx.1 hy.1, fun a b hab => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  refine norm_sum_le_adicCompletion₂ Bs v _ _ (norm_nonneg _) fun c _ => ?_
  by_cases hc : c < a
  · rw [mul_comm]; exact mle ((C.ko v y).1 hy.1 _ _).1 (hx.2 a c hc)
  · exact mle ((C.ko v x).1 hx.1 _ _).1 (hy.2 c b (lt_of_lt_of_le hab (not_lt.1 hc)))

theorem inv_mem_deepIwahoriSet (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (h1 : ‖t‖ < 1) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ ItS v n t) : x⁻¹ ∈ ItS v n t := by
  have xb := (C.ko v x).1 hx.1
  have hX : ∀ a b, ‖(x⁻¹).val a b‖ ≤ 1 := fun a b => (xb a b).2
  have e : ∀ a b, (x⁻¹).val a b * x.val b b + ∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := fun a b => by
    rw [Finset.add_sum_erase _ (fun c => (x⁻¹).val a c * x.val c b) (Finset.mem_univ b), ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨inv_mem hx.1, fun a b hab => ?_⟩
  revert a
  refine WellFoundedLT.induction (motive := fun b => ∀ a, b < a → ‖(x⁻¹).val a b‖ ≤ ‖t‖) b fun b IH a hab => ?_
  have sm : ‖∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b‖ ≤ ‖t‖ := by
    refine norm_sum_le_adicCompletion₂ Bs v _ _ (norm_nonneg _) fun c hc => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
    · rw [mul_comm]; exact mle (xb _ _).1 (IH c h a (h.trans hab))
    · exact mle (hX _ _) (hx.2 c b h)
  have h2 : (x⁻¹).val a b * x.val b b = -∑ c ∈ Finset.univ.erase b, (x⁻¹).val a c * x.val c b := by
    have := e a b
    rw [Matrix.one_apply_ne hab.ne'] at this
    exact eq_neg_of_add_eq_zero_left this
  have h3 : ‖(x⁻¹).val a b * x.val b b‖ ≤ ‖t‖ := by rw [h2, norm_neg]; exact sm
  rwa [norm_mul, dg1 Bs C (mem_IwS_of_mem_ItS h1 hx), mul_one] at h3

def DeepIwahoriSubgroup (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (t : v.adicCompletion k) (h1 : ‖t‖ < 1) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := ItS v n t
  mul_mem' := fun hx hy => mul_mem_deepIwahoriSet Bs C hx hy
  one_mem' := ⟨one_mem _, fun a b hab => by rw [Units.val_one, Matrix.one_apply_ne hab.ne']; simp⟩
  inv_mem' := fun hx => inv_mem_deepIwahoriSet Bs C h1 hx

theorem norm_mul_diag_sub_le_of_mem_deepIwahoriSet (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {x y : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ ItS v n t) (hy : y ∈ ItS v n t) (a : Fin n) :
    ‖(x * y).val a a - x.val a a * y.val a a‖ ≤ ‖t‖ := by
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ (fun c => x.val a c * y.val c a) (Finset.mem_univ a), add_sub_cancel_left]
  refine norm_sum_le_adicCompletion₂ Bs v _ _ (norm_nonneg _) fun c hc => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h | h
  · rw [mul_comm]; exact mle ((C.ko v y).1 hy.1 _ _).1 (hx.2 a c h)
  · exact mle ((C.ko v x).1 hx.1 _ _).1 (hy.2 c a h)

def dd (κ : GL (Fin n) (v.adicCompletion k)) (a : Fin n) : (v.adicCompletion k)ˣ := if h : κ.val a a ≠ 0 then Units.mk0 _ h else 1

theorem diagonalEntryUnit_val (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ IwahoriCarrier v n) (a : Fin n) : (dd x a).val = x.val a a := by
  have h : x.val a a ≠ 0 := norm_ne_zero_iff.1 (by rw [dg1 Bs C hx]; exact one_ne_zero)
  rw [dd, dif_pos h]; rfl

theorem xi_close {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (a : ℕ) (u w : (v.adicCompletion k)ˣ) (hw : ‖w.val‖ = 1)
    (h : ‖u.val - w.val‖ ≤ ‖t‖) : ξ a u = ξ a w := by
  have h1 : ξ a (u * w⁻¹) = 1 := by
    refine hCh.2.2.1 a _ ?_
    have : (u * w⁻¹).val - 1 = (u.val - w.val) * (w⁻¹).val := by
      rw [sub_mul, Units.val_mul, Units.mul_inv]
    rw [this, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hw, inv_one, mul_one]; exact h
  rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1

def chi (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hCh : IsUnitaryCharactersOfLevel v t ξ) : DeepIwahoriSubgroup Bs C v t hCh.2.1 →* ℂˣ where
  toFun κ := ∏ a : Fin n, ξ a (dd κ.1 a)
  map_one' := Finset.prod_eq_one fun a _ => by
    have : dd (1 : GL (Fin n) (v.adicCompletion k)) a = 1 := Units.ext (by
      rw [diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS hCh.2.1 (DeepIwahoriSubgroup Bs C v t hCh.2.1).one_mem)]; simp)
    show ξ a (dd (1 : GL (Fin n) (v.adicCompletion k)) a) = 1
    rw [this, map_one]
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← map_mul]
    have hx := mem_IwS_of_mem_ItS hCh.2.1 x.2
    have hy := mem_IwS_of_mem_ItS hCh.2.1 y.2
    refine xi_close hCh a _ _ ?_ ?_
    · rw [Units.val_mul, norm_mul, diagonalEntryUnit_val Bs C hx, diagonalEntryUnit_val Bs C hy, dg1 Bs C hx, dg1 Bs C hy, one_mul]
    · rw [Units.val_mul, diagonalEntryUnit_val Bs C hx, diagonalEntryUnit_val Bs C hy, diagonalEntryUnit_val Bs C (mem_IwS_of_mem_ItS hCh.2.1 (x * y).2)]
      exact norm_mul_diag_sub_le_of_mem_deepIwahoriSet Bs C x.2 y.2 a

end GeneralLinearForms.Proofs₂.RamifiedCosetRepresentatives
