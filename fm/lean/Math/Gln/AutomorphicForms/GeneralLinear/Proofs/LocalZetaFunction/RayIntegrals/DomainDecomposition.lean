import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.CoefficientInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayIntegralEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_add_le_max_adic (Bs : AdeleComponentProperties k) (x y : v.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((Bs.nrm v x).2.2 y).2

theorem one_bd (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem inv_bd (Bs : AdeleComponentProperties k) (g : GL (Fin n) (v.adicCompletion k)) (r : ℝ) (hr : r < 1) (h : ∀ a b, ‖(g.val - 1) a b‖ ≤ r) (a b) :
    ‖g⁻¹.val a b‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n)) (fun p => ‖g⁻¹.val p.1 p.2‖) ⟨(a, b), Finset.mem_univ _⟩
  have hm : 1 < ‖g⁻¹.val p.1 p.2‖ := lt_of_lt_of_le hcon (hp (a, b) (Finset.mem_univ _))
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h a b)
  have e : g⁻¹.val = 1 + -((g.val - 1) * g⁻¹.val) := by
    rw [sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have h1 := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_mul_entry_le₃ Bs v (g.val - 1) g⁻¹.val hr0 (norm_nonneg _) h (fun a b => hp (a, b) (Finset.mem_univ _)) p.1 p.2
  have h2 : ‖g⁻¹.val p.1 p.2‖ ≤ max 1 (r * ‖g⁻¹.val p.1 p.2‖) := by
    conv_lhs => rw [e]
    rw [Matrix.add_apply, Matrix.neg_apply]
    refine (norm_add_le_max_adic Bs _ _).trans (max_le_max (one_bd _ _) ?_)
    rw [norm_neg]; exact h1
  rcases le_max_iff.1 h2 with h3 | h3
  · linarith
  · nlinarith

def RayDomain (v : Pl k) (n : ℕ) (t : v.adicCompletion k) : Set (Mx n (v.adicCompletion k)) :=
  {x | ∀ a b : Fin n, if a.val = 0 then ‖x a b‖ ≤ 1 else ‖x a b - (if a = b then 1 else 0)‖ ≤ ‖t‖}

def kap (i0 : Fin n) (x : Mx n (v.adicCompletion k)) : Matrix (Fin n) (Fin n) (v.adicCompletion k) :=
  (of x).updateRow i0 (Pi.single i0 1)

theorem kap_near {t : v.adicCompletion k} {i0 : Fin n} (h0 : i0.val = 0) {x} (hx : x ∈ RayDomain v n t) (a b : Fin n) :
    ‖(kap i0 x - 1) a b‖ ≤ ‖t‖ := by
  rw [Matrix.sub_apply, kap, Matrix.one_apply]
  by_cases ha : a = i0
  · subst ha
    rw [Matrix.updateRow_self, Pi.single_apply]
    simp [eq_comm]
  · rw [Matrix.updateRow_ne ha]
    have := hx a b
    rwa [if_neg (fun h => ha (Fin.ext (h.trans h0.symm)))] at this

theorem kap_det (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {i0 : Fin n} (h0 : i0.val = 0) {x} (hx : x ∈ RayDomain v n t) :
    ‖(kap i0 x).det‖ = 1 := by
  have h1 := GeneralLinearForms.Proofs₂.CutoffVectorConstruction.det_near Bs (kap i0 x) (norm_nonneg t) ht.le (kap_near h0 hx)
  apply le_antisymm
  · have := norm_add_le_max_adic Bs ((kap i0 x).det - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (h1.trans ht.le) le_rfl)
  · have := norm_add_le_max_adic Bs (kap i0 x).det (-((kap i0 x).det - 1))
    rw [show (kap i0 x).det + -((kap i0 x).det - 1) = 1 by ring, norm_one, norm_neg] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · linarith

theorem int_of (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {x} (hx : x ∈ RayDomain v n t) (a b : Fin n) : ‖x a b‖ ≤ 1 := by
  have := hx a b
  split_ifs at this with h1 h2
  · exact this
  · have h3 := norm_add_le_max_adic Bs (x a b - 1) 1
    rw [sub_add_cancel, norm_one] at h3
    exact h3.trans (max_le (this.trans ht.le) le_rfl)
  · rw [sub_zero] at this; exact this.trans ht.le

theorem dec (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {i0 : Fin n} (h0 : i0.val = 0) {x}
    (hx : x ∈ RayDomain v n t) (hu : IsUnit (of x)) :
    ∃ (β : Blk n 1 → v.adicCompletion k) (τ : (v.adicCompletion k)ˣ) (κ : GL (Fin n) (v.adicCompletion k)),
      (∀ p, ‖β p‖ ≤ 1) ∧ κ ∈ PrincipalCongruenceSubgroup₉ v n t ∧ hu.unit = uni β * blockScalarDiagonal 1 τ * κ := by
  have hd : (kap i0 x).det ≠ 0 := fun h => by have := kap_det Bs ht h0 hx; rw [h, norm_zero] at this; exact zero_ne_one this
  set κ : GL (Fin n) (v.adicCompletion k) := GeneralLinearGroup.mkOfDetNeZero (kap i0 x) hd with hκd
  have hκv : κ.val = kap i0 x := rfl
  have hnear : ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t‖ := kap_near h0 hx
  have hinv := inv_bd Bs κ ‖t‖ ht hnear
  have hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    refine ⟨(C.ko v κ).2 fun a b => ⟨?_, hinv a b⟩, hnear⟩
    have := norm_add_le_max_adic Bs ((κ.val - 1) a b) ((1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b)
    rw [← Matrix.add_apply, sub_add_cancel] at this
    exact this.trans (max_le ((hnear a b).trans ht.le) (one_bd a b))
  set Z : GL (Fin n) (v.adicCompletion k) := hu.unit * κ⁻¹ with hZ
  have hZv : Z.val = of x * κ⁻¹.val := rfl
  have hrow : ∀ a, a ≠ i0 → ∀ b, Z.val a b = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by
    intro a ha b
    have e : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) = κ.val * κ⁻¹.val := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [e, hZv, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hκv, kap, Matrix.updateRow_ne ha]
  have hint : ∀ b, ‖Z.val i0 b‖ ≤ 1 := fun b => by
    have := GeneralLinearForms.Proofs₂.TorusLaurentExpansion.norm_mul_entry_le₃ Bs v (of x) κ⁻¹.val zero_le_one zero_le_one (int_of Bs ht hx) hinv i0 b
    rwa [mul_one] at this
  have hτ : Z.val i0 i0 ≠ 0 := fun h => by
    have : Z.val.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i0 fun a => by
      by_cases ha : a = i0
      · rw [ha, h]
      · rw [hrow a ha, Matrix.one_apply_ne ha]
    exact (Matrix.isUnit_iff_isUnit_det _).1 Z.isUnit |>.ne_zero this
  refine ⟨fun p => Z.val p.1.1 p.1.2, Units.mk0 _ hτ, κ, fun p => ?_, hκ, ?_⟩
  · have : p.1.1 = i0 := Fin.ext (by have := p.2.1; omega)
    show ‖Z.val p.1.1 p.1.2‖ ≤ 1
    rw [this]; exact hint _
  · rw [← mul_inv_eq_iff_eq_mul, ← hZ]
    apply Units.ext
    refine Matrix.ext fun a b => ?_
    show Z.val a b = ((1 + blk fun p : Blk n 1 => Z.val p.1.1 p.1.2) * Matrix.diagonal fun a : Fin n => if a.val < 1 then (Units.mk0 _ hτ : (v.adicCompletion k)ˣ).val else 1) a b
    rw [Matrix.mul_diagonal, Matrix.add_apply]
    by_cases ha : a = i0
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp [blk, h0]
      · have hb' : ¬ b.val < 1 := fun h => hb (Fin.ext (by omega))
        simp [blk, h0, hb', Matrix.one_apply_ne (Ne.symm hb)]
    · have ha' : ¬ a.val < 1 := fun h => ha (Fin.ext (by omega))
      have ha2 : a.val ≠ 0 := by omega
      rw [hrow a ha]
      by_cases hb : a = b
      · subst hb; simp [blk, ha2]
      · simp [blk, ha2, Matrix.one_apply_ne hb]

end GeneralLinearForms.Proofs₂.RayIntegralEvaluation
