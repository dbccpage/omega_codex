import Gln.ForMathlib.WittJet.Ball
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet
open scoped NNReal

noncomputable section

namespace Valuation

variable {ι K S : Type*} {p : ℕ} [Fact p.Prime] [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ}
  {v : Valuation S ℝ≥0} {x : ι → WittVector p S} {w : ι → ℝ} {c s t ρ σ : ℝ}

section Origin

variable [v.IsTrivialOn K] {F : JetRing S dep}

omit [Fact p.Prime] in
theorem mem_ball_polydiscNorm_const :
    F ∈ (v.polydiscNorm (coordWeight p dep fun _ ↦ ρ)).ball K c ↔
      ∀ I, F.coeff I ∈ v.ball K (c + monomialWeight p I * ρ) := by
  simp only [mem_ball_polydiscNorm, coordWeight_const, nsmul_eq_mul]

theorem taylor_mem_ball (hF : F ∈ (v.polydiscNorm (coordWeight p dep w)).ball K c) :
    taylor p S dep F ∈
    ((v.polydiscNorm (coordWeight p dep w)).polydiscNorm (coordWeight p dep w)).ball K c := by
  rw [taylor, translate_eq_eval]
  exact eval_mem_ball_of_mem_ball_polydiscNorm
    (by simp) (fun l ↦ (wittSizeLE_genericWittPoint l).map_C.add (wittSizeLE_genericWittPoint l)) hF

end Origin

variable {F : JetRing K dep}

variable (v x w) in
def wittDiscNorm : Valuation (JetRing K dep) ℝ≥0 :=
  (v.polydiscNorm (coordWeight p dep w)).comap (translate (K := K) dep x : JetRing K dep →+* _)

variable [v.IsTrivialOn K]

instance : (v.wittDiscNorm x w : Valuation (JetRing K dep) _).IsTrivialOn K := comap_isTrivialOn _

theorem mem_ball_wittDiscNorm_iff_translate :
    F ∈ (v.wittDiscNorm x w).ball K c ↔ translate dep x F ∈
    (v.polydiscNorm (coordWeight p dep w)).ball K c := Iff.rfl

theorem mem_ball_wittDiscNorm_iff_hasseDeriv : F ∈ (v.wittDiscNorm x w).ball K c ↔
    ∀ I, eval K dep x (hasseDeriv p K I F) ∈ v.ball K (c + I.weight (coordWeight p dep w)) := by
  simp only [mem_ball_wittDiscNorm_iff_translate, mem_ball_polydiscNorm, coeff_translate]

theorem mem_ball_wittDiscNorm_const_iff_hasseDeriv : F ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K c ↔
    ∀ I, eval K dep x (hasseDeriv p K I F) ∈ v.ball K (c + monomialWeight p I * ρ) := by
  simp only [mem_ball_wittDiscNorm_iff_hasseDeriv, coordWeight_const, nsmul_eq_mul]

theorem hasseDeriv_mem_ball_wittDiscNorm (hF : F ∈ (v.wittDiscNorm x w).ball K c) (I) :
    hasseDeriv p K I F ∈ (v.wittDiscNorm x w).ball K (c + I.weight (coordWeight p dep w)) := by
  have cauchy := mem_ball_polydiscNorm.1 (taylor_mem_ball (K := K) (F := translate dep x F) hF) I
  rwa [← hasseDeriv_eq_coeff_taylor, ← translate_hasseDeriv] at cauchy

theorem mem_ball_wittDiscNorm_of_mem_totalWeightLE {k : ℕ} (hs : 0 ≤ s)
    (hx : ∀ l, v.WittSizeLE K (dep l) s (x l))
    (hw : ∀ l, -w l ≤ s) (hF : F ∈ totalWeightLE p K dep k) :
    F ∈ (v.wittDiscNorm x w).ball K (k * s) := by
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, ← nsmul_eq_mul]
  exact eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs
    (fun l ↦ (hx l).map_C.add ((wittSizeLE_genericWittPoint l).mono (hw l))) hF

variable (v x) in
def HasOrderAt (t c : ℝ) (F : JetRing K dep) : Prop :=
  ∀ I, monomialWeight p I < t → (translate dep x F).coeff I ∈ v.ball K c

theorem HasOrderAt.mono (hF : v.HasOrderAt x t c F) (le : c ≤ s) : v.HasOrderAt x t s F :=
  fun I low ↦ ball_mono le (hF I low)

theorem HasOrderAt.mem_ball (order : v.HasOrderAt x t (c - t * ρ) F) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hx : ∀ l, v.WittSizeLE K (dep l) s (x l)) {k : ℕ} (hF : F ∈ totalWeightLE p K dep k)
    (hc : k * s ≤ c) : F ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K (c - t * ρ) := by
  have on_unit_disc : F ∈ (v.wittDiscNorm x fun _ ↦ 0).ball K c :=
    ball_mono hc (mem_ball_wittDiscNorm_of_mem_totalWeightLE hs hx (by simp [hs]) hF)
  rw [mem_ball_wittDiscNorm_iff_translate, mem_ball_polydiscNorm_const] at on_unit_disc ⊢
  intro I
  obtain low | high := lt_or_ge (monomialWeight p I : ℝ) t
  · exact ball_mono (le_add_of_nonneg_right (by positivity)) (order I low)
  · exact ball_mono (by nlinarith) (on_unit_disc I)

end Valuation

namespace WittJet

open Valuation

variable {p : ℕ} {ι K : Type*} [Field K] {dep : ι → ℕ} {F : JetRing K dep} {y : ℝ} {d : ℕ}

open Classical in
variable (p K dep) in
def weightValuation : Valuation (JetRing K dep) ℝ≥0 := polydiscNorm 1 (coordWeight p dep fun _ ↦ -1)

instance :
    (weightValuation p K dep).IsTrivialOn K := inferInstanceAs (IsTrivialOn K (polydiscNorm ..))

theorem mem_ball_weightValuation :
    F ∈ (weightValuation p K dep).ball K y ↔ ∀ a ∈ F.support, monomialWeight p a ≤ y := by
  simp [weightValuation, mem_ball_polydiscNorm_const, mem_ball_one]

theorem mem_ball_weightValuation_natCast :
    F ∈ (weightValuation p K dep).ball K d ↔ F ∈ totalWeightLE p K dep d := by
  simp [mem_ball_weightValuation, mem_weightLE]

theorem nonneg_of_mem_ball_weightValuation (ne : F ≠ 0)
    (hF : F ∈ (weightValuation p K dep).ball K y) : 0 ≤ y :=
  have ⟨a, ha⟩ := support_nonempty.2 ne
  (monomialWeight p a).cast_nonneg.trans (mem_ball_weightValuation.1 hF a ha)

theorem weightValuation_ne_zero (ne : F ≠ 0) : weightValuation p K dep F ≠ 0 := fun zero ↦
  neg_one_lt_zero.not_ge (nonneg_of_mem_ball_weightValuation ne (mem_ball_of_map_eq_zero zero))

variable [Fact p.Prime]

theorem hasseDeriv_mem_ball_weightValuation (hF : F ∈ (weightValuation p K dep).ball K y) (I) :
    hasseDeriv p K I F ∈ (weightValuation p K dep).ball K (y - monomialWeight p I) := by
  simpa using! mem_ball_polydiscNorm_const.1 (taylor_mem_ball hF) I

theorem hasseDeriv_mem_totalWeightLE (hF : F ∈ totalWeightLE p K dep d) (I) :
    hasseDeriv p K I F ∈ totalWeightLE p K dep d := mem_ball_weightValuation_natCast.1 <|
  ball_mono (by simp) (hasseDeriv_mem_ball_weightValuation (mem_ball_weightValuation_natCast.2 hF) I)

theorem hasseDeriv_eq_C_of_le_monomialWeight {I} (hF : F ∈ totalWeightLE p K dep d)
    (hI : d ≤ monomialWeight p I) :
    hasseDeriv p K I F = C (F.coeff I) := by
  have weight_zero : hasseDeriv p K I F ∈ totalWeightLE p K dep 0 :=
    mem_ball_weightValuation_natCast.1 <|
    ball_mono (by simpa) (hasseDeriv_mem_ball_weightValuation (mem_ball_weightValuation_natCast.2 hF) I)
  conv_rhs => rw [← translate_zero (p := p) F, coeff_translate, eval_zero]
  exact eq_C_of_mem_weightLE_zero (by simp [coordWeight, NeZero.pos p]) weight_zero

end WittJet
