import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Degree

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.CurvePicardCorrespondences
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem wd_rep_add_div {x : J X} {D H : Dv k X.F} {h : X.F} (hx : Rep x D) (hh : IsDiv X h H) : Rep x (D + H) := by
  have h0 : Rep (0 : J X) (0 : Dv k X.F) := by simpa using rep_zsmul hx 0
  have hz : H ∈ DegreeZeroDivisors₂ X := (mem_Dz_iff_deg_eq_zero H).2 (deg_isDiv hh)
  have h1 : Rep (degreeZeroDivisorClass ⟨H, hz⟩) H := ⟨hz, rfl⟩
  have h2 : degreeZeroDivisorClass ⟨H, hz⟩ = 0 := (divisorClass_eq_iff_isDiv_sub_of_rep h1 h0).2 ⟨h, by rwa [sub_zero]⟩
  rw [h2] at h1
  simpa using divisorClass_rep_add hx h1

theorem wd_move (x : J X) (S : Finset (Place k X.F)) : ∃ D : Dv k X.F, Rep x D ∧ ∀ V ∈ S, D V = 0 := by
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  rcases S.eq_empty_or_nonempty with rfl | ⟨W, hW⟩
  · exact ⟨D, hD, by simp⟩
  obtain ⟨f, hf⟩ := approx S (fun _ => (0 : X.F)) (fun V => - D V)
  simp only [sub_zero] at hf
  refine ⟨D + dv k f, wd_rep_add_div hD (isDiv_dv_of_ne_zero (hf W hW).1), fun V hV => ?_⟩
  rw [Finsupp.add_apply, principalDivisor_apply₂, (hf V hV).2, add_neg_cancel]

theorem wd_rep_nsmul {x : J X} {D : Dv k X.F} (hx : Rep x D) (n : ℕ) : Rep (n • x) (n • D) := by
  simpa using rep_zsmul hx (n : ℤ)

theorem wd_rep_deg {x : J X} {D : Dv k X.F} (hx : Rep x D) : deg D = 0 := (mem_Dz_iff_deg_eq_zero D).1 hx.1

theorem wd_fun {x : J X} {D : Dv k X.F} {n : ℕ} (hx : Rep x D) (hn : n • x = 0) : ∃ f : X.F, IsDiv X f (n • D) := by
  have h0 : Rep (0 : J X) (0 : Dv k X.F) := by simpa using rep_zsmul hx 0
  simpa using (divisorClass_eq_iff_isDiv_sub_of_rep (wd_rep_nsmul hx n) h0).1 hn

theorem wd_isDiv_pow {f : X.F} {D : Dv k X.F} (h : IsDiv X f D) (n : ℕ) : IsDiv X (f ^ n) (n • D) :=
  ⟨pow_ne_zero _ h.1, fun V => by rw [ord_pow, ← h.2 V, Finsupp.smul_apply, nsmul_eq_mul]⟩

theorem un_of_isDiv_of_disjointSupports {f : X.F} {D E : Dv k X.F} {n : ℕ} (h : IsDiv X f (n • D)) (hd : DisjointSupports D E) : IsUnitOnSupport f E :=
  ⟨h.1, fun V hV => by rw [← h.2 V, Finsupp.smul_apply, (hd V).resolve_right hV, smul_zero]⟩

omit [IsAlgClosed k] in
theorem disjointSupports_symm {D E : Dv k X.F} (h : DisjointSupports D E) : DisjointSupports E D := fun V => (h V).symm

theorem exists_rep_disjointSupports_pair (x : J X) (E E' : Dv k X.F) : ∃ D : Dv k X.F, Rep x D ∧ DisjointSupports D E ∧ DisjointSupports D E' := by
  classical
  obtain ⟨D, hD, h⟩ := wd_move x (E.support ∪ E'.support)
  refine ⟨D, hD, fun V => ?_, fun V => ?_⟩
  · by_cases hV : E V = 0
    · exact Or.inr hV
    · exact Or.inl (h V (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hV)))
  · by_cases hV : E' V = 0
    · exact Or.inr hV
    · exact Or.inl (h V (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hV)))

theorem wd_ev_same {f f' : X.F} {D E : Dv k X.F} (h : IsDiv X f D) (h' : IsDiv X f' D) (hu : IsUnitOnSupport f E) (hE : deg E = 0) :
    ev f' E = ev f E := by
  obtain ⟨c, hc⟩ := const_of_regular (k := k) (f := f' / f) fun V => by
    rw [ord_div V h'.1 h.1, ← h.2 V, ← h'.2 V, sub_self]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact div_ne_zero h'.1 h.1 hc
  have e : f' = algebraMap k X.F c * f := by rw [← hc, div_mul_cancel₀ _ h.1]
  rw [e, ev_mul ⟨by simpa using hc0, fun V _ => ord_const V c⟩ hu, ev_const hc0, hE, zpow_zero, one_mul]

end
end AbsoluteGrothendieck.PicTorsionPairing
