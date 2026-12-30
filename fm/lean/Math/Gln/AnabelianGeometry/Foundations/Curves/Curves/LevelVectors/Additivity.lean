import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Descent
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Defs

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ}

def LevelVectorLimitHypotheses (B : FormsClassesData io G h) : Prop :=
  B.Cls ∧
  (∀ (e : Fin h → ℤ_[q]) (m : ℕ) (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb),
    ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
      D - B.tl e m ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧ (∀ P ∈ D.support, ¬ G.RedAt P W)) ∧
  (∀ (e : Fin h → ℤ_[q]) (m : ℕ), ∃ c : Fin h → ℂ_[q], (∀ j, ‖c j‖ ≤ 1) ∧ B.KeyAt e m c) ∧
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ) (c c' : Fin h → ℂ_[q]), (∀ j, ‖c j‖ ≤ 1) →
    (∀ j, ‖c' j‖ ≤ 1) → B.KeyAt e m c → B.KeyAt e m c' → ∀ j, ‖c j - c' j‖ ≤ ‖(q : ℂ_[q])‖ ^ m

variable {B : FormsClassesData io G h}

theorem levelVector_of_succ (H : LevelVectorLimitHypotheses B) {e : Fin h → ℤ_[q]} {m : ℕ} {c c' : Fin h → ℂ_[q]}
    (h1 : B.KeyAt e (m + 1) c) (h2 : B.KeyAt e m c') : B.KeyAt e m c :=
  divisorLevelVector_of_succ (H.1 e m).2.2.1 (H.2.1 e (m + 1)) h1 h2

theorem levelVector_add (H : LevelVectorLimitHypotheses B) {e e' : Fin h → ℤ_[q]} {m : ℕ} {c1 c2 : Fin h → ℂ_[q]}
    (h1 : B.KeyAt e m c1) (h2 : B.KeyAt e' m c2) : B.KeyAt (e + e') m (c1 + c2) := by
  obtain ⟨c'', -, hc''⟩ := H.2.2.1 (e + e') m
  have hX := (Prin E FZ).neg_mem ((H.1 e m).2.2.2.1 e')
  have he : -(B.tl (e + e') m - B.tl e m - B.tl e' m) = B.tl e m + B.tl e' m - B.tl (e + e') m := by
    abel
  rw [he] at hX
  exact divisorLevelVector_add hX (H.2.1 e m) (H.2.1 e' m) h1 h2 hc''

theorem levelVector_zero (H : LevelVectorLimitHypotheses B) (m : ℕ) : B.KeyAt 0 m 0 := by
  obtain ⟨c0, hb, hc0⟩ := H.2.2.1 0 m
  have h2 := levelVector_add H hc0 hc0
  rw [add_zero] at h2
  have hb2 : ∀ j, ‖(c0 + c0) j‖ ≤ 1 := fun j =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb j) (hb j))
  have hu := H.2.2.2 0 m c0 (c0 + c0) hb hb2 hc0 h2
  refine divisorLevelVector_of_norm_sub_le hc0 fun j => ?_
  have := hu j
  rw [Pi.add_apply, sub_add_cancel_left, norm_neg] at this
  rw [Pi.zero_apply, zero_sub, norm_neg]
  exact this

theorem levelVector_nsmul (H : LevelVectorLimitHypotheses B) {e : Fin h → ℤ_[q]} {m : ℕ} {c : Fin h → ℂ_[q]}
    (hc : B.KeyAt e m c) (n : ℕ) : B.KeyAt (n • e) m (n • c) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact levelVector_zero H m
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact levelVector_add H ih hc

theorem levelVector_sum (H : LevelVectorLimitHypotheses B) {ι : Type} (s : Finset ι) (v : ι → Fin h → ℤ_[q])
    (w : ι → Fin h → ℂ_[q]) {m : ℕ} (hw : ∀ i ∈ s, B.KeyAt (v i) m (w i)) :
    B.KeyAt (∑ i ∈ s, v i) m (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact levelVector_zero H m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact levelVector_add H (hw a (Finset.mem_insert_self a s))
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))

theorem levelVector_of_congr_mod_pow (H : LevelVectorLimitHypotheses B) {e e' : Fin h → ℤ_[q]} {m : ℕ} {c : Fin h → ℂ_[q]}
    (he : ∀ j, ∃ a : ℤ_[q], e j - e' j = (q : ℤ_[q]) ^ m * a) (hc : B.KeyAt e m c) :
    B.KeyAt e' m c :=
  divisorLevelVector_of_sub_mem_prin ((H.1 e m).2.2.2.2 e' he) hc

end K
end PadicSections
