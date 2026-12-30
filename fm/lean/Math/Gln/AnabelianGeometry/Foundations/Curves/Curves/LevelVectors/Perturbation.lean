import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Defs
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.DivisionByPrimeDlog

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem norm_sub_sum_le_of_perturb_coeff {q : ℕ} [Fact q.Prime] {g : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : ℂ_[q])
    (β c c' : Fin g → ℂ_[q]) (hβ : ∀ j, ‖β j‖ ≤ 1)
    (h : ‖x - ∑ j, c j * β j‖ ≤ r) (hc : ∀ j, ‖c' j - c j‖ ≤ r) : ‖x - ∑ j, c' j * β j‖ ≤ r := by
  have he : x - ∑ j, c' j * β j = (x - ∑ j, c j * β j) + ∑ j, (c j - c' j) * β j := by
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  rw [he]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro j _
  rw [norm_mul, norm_sub_rev]
  calc ‖c' j - c j‖ * ‖β j‖ ≤ r * 1 := mul_le_mul (hc j) (hβ j) (norm_nonneg _) hr
    _ = r := mul_one r

theorem norm_sub_sum_le_of_three_bounds {q : ℕ} [Fact q.Prime] {g : ℕ} {r : ℝ} (x y : ℂ_[q])
    (β c c'' : Fin g → ℂ_[q])
    (h1 : ‖x - ∑ j, c'' j * β j‖ ≤ r) (h2 : ‖y - ∑ j, c'' j * β j‖ ≤ r)
    (h3 : ‖y - ∑ j, c j * β j‖ ≤ r) : ‖x - ∑ j, c j * β j‖ ≤ r := by
  have he : x - ∑ j, c j * β j =
      (x - ∑ j, c'' j * β j) + (-(y - ∑ j, c'' j * β j) + (y - ∑ j, c j * β j)) := by ring
  rw [he]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
  rwa [norm_neg]

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {g : ℕ} {et : Fin g → KaehlerDifferential E FZ}

theorem divisorLevelVector_of_sub_mem_prin {X X' : HDiv E FZ} {m : ℕ} {c : Fin g → ℂ_[q]} (hX : X - X' ∈ Prin E FZ)
    (h : OmGen_KeyAt G et X m c) : OmGen_KeyAt G et X' m c := by
  intro D f hf hdiv hD
  have h' := (Prin E FZ).sub_mem hD hX
  rw [sub_sub_sub_cancel_right] at h'
  exact h D f hf hdiv h'

theorem divisorLevelVector_of_norm_sub_le {X : HDiv E FZ} {m : ℕ} {c c' : Fin g → ℂ_[q]}
    (h : OmGen_KeyAt G et X m c) (hc : ∀ j, ‖c' j - c j‖ ≤ ‖(q : ℂ_[q])‖ ^ m) :
    OmGen_KeyAt G et X m c' := by
  intro D f hf hdiv hD hA hA' W tp ex hex hoff
  obtain ⟨gg, b, h1, h2, h3⟩ := h D f hf hdiv hD hA hA' W tp ex hex hoff
  exact ⟨gg, b, h1, h2, fun n => norm_sub_sum_le_of_perturb_coeff (by positivity) _ _ _ _
    (fun j => dlogDiscDivision_norm_le_one _) (h3 n) hc⟩

theorem levelVector_of_agree_on_test_function {X : HDiv E FZ} {m : ℕ} {c c'' : Fin g → ℂ_[q]}
    (h : OmGen_KeyAt G et X m c'')
    (hW : ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb,
      ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
        D - X ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧ (∀ P ∈ D.support, ¬ G.RedAt P W) ∧
        ∀ (tp : FZ) (ex : G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap io)),
          G.IsDiscExp2 W tp ex → ∃ (gg : G.discRing2 W) (b : Fin g → G.discRing2 W),
            PadicSections.O.dlog (k := E) f = (gg : FZ) • KaehlerDifferential.D E FZ tp ∧
            (∀ j, et j = (b j : FZ) • KaehlerDifferential.D E FZ tp) ∧
            ∀ n : ℕ, ‖io ((PowerSeries.coeff n (ex gg) : (PadicComplexInt q).comap io) : E) -
              ∑ j, c j * io ((PowerSeries.coeff n (ex (b j)) : (PadicComplexInt q).comap io) : E)‖ ≤
              ‖(q : ℂ_[q])‖ ^ m) :
    OmGen_KeyAt G et X m c := by
  intro D f hf hdiv hD hA hA' W tp ex hex hoff
  obtain ⟨D', f', hf', hdiv', hD', hA2, hA2', hoff', hb⟩ := hW W
  obtain ⟨gg, b, h1, h2, h3⟩ := h D f hf hdiv hD hA hA' W tp ex hex hoff
  obtain ⟨gg', b', h1', h2', h3'⟩ := h D' f' hf' hdiv' hD' hA2 hA2' W tp ex hex hoff'
  obtain ⟨gg2, b2, h1'', h2'', h3''⟩ := hb tp ex hex
  by_cases hz : KaehlerDifferential.D E FZ tp = 0
  · refine ⟨0, 0, ?_, fun j => ?_, fun n => ?_⟩
    · rw [h1, hz, smul_zero, smul_zero]
    · rw [h2 j, hz, smul_zero, smul_zero]
    · simp
  · have hinj := smul_left_injective FZ hz
    have hbb : ∀ j, b2 j = b j := fun j => Subtype.ext (hinj ((h2'' j).symm.trans (h2 j)))
    have hbb' : ∀ j, b' j = b j := fun j => Subtype.ext (hinj ((h2' j).symm.trans (h2 j)))
    have hgg : gg2 = gg' := Subtype.ext (hinj (h1''.symm.trans h1'))
    refine ⟨gg, b, h1, h2, fun n => ?_⟩
    have e3 := h3' n
    have e4 := h3'' n
    simp only [hbb, hbb', hgg] at e3 e4
    exact norm_sub_sum_le_of_three_bounds _ _ _ _ _ (h3 n) e3 e4

end K
end PadicSections
