import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace GluedLiftFiniteSums
section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r}

theorem nearOriginSubgroup_lift_mono {d d' : ℝ} (hd : d ≤ d') : NearOriginSubgroup E.la.1 d ≤ NearOriginSubgroup E.la.1 d' :=
  AddSubgroup.closure_mono fun q hq x y hc =>
    ⟨(hq x y hc).1, (hq x y hc).2.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩

theorem legendre_readsClassesAsPointsNearZero : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2

theorem u7d_add {p p' : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {J J' : CoverHom E S} (h : IsReadOnPointsBy E S p J) (h' : IsReadOnPointsBy E S p' J') :
    IsReadOnPointsBy E S (p + p') (J + J') := by
  obtain ⟨δ, hδ, hR⟩ := h
  obtain ⟨δ', hδ', hR'⟩ := h'
  refine ⟨max δ δ', max_lt hδ hδ', fun z n s hs hz => ?_⟩
  have e1 : E.toSv.at ((J + J') z) n = E.toSv.at (J z) n + E.toSv.at (J' z) n := rfl
  have e3 : E.γ (E.toSv.at (J z) n + E.toSv.at (J' z) n) = E.γ (E.toSv.at (J z) n) + E.γ (E.toSv.at (J' z) n) :=
    legendre_readsClassesAsPointsNearZero.2.1 _ ((J z).1 n).2 _ ((J' z).1 n).2
  rw [e1, e3]
  have e2 : (s.sum fun q m => m • ((p + p') q.1 q.2 - (p + p') q.1 0)) =
      (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) + s.sum fun q m => m • (p' q.1 q.2 - p' q.1 0) := by
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro q _
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, smul_add]
  rw [e2]
  have := add_mem (nearOriginSubgroup_lift_mono (le_max_left δ δ') (hR z n s hs hz)) (nearOriginSubgroup_lift_mono (le_max_right δ δ') (hR' z n s hs hz))
  convert this using 1
  abel

theorem u7d_zero : IsReadOnPointsBy E S (0 : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (0 : CoverHom E S) := by
  refine ⟨0, zero_lt_one, fun z n s _ _ => ?_⟩
  have g0 : E.γ 0 = 0 := by
    have h0 : (0 : E.C.toCe.Q) ∈ E.C.toCe.G 1 := zero_mem _
    have := legendre_readsClassesAsPointsNearZero.2.1 _ h0 _ h0
    rw [add_zero] at this
    exact left_eq_add.1 this
  have e1 : E.toSv.at ((0 : CoverHom E S) z) n = 0 := rfl
  rw [e1, g0]
  have e2 : (s.sum fun q m => m • ((0 : Fin (r + 1) → ℂ_[l] → Pt E.la.1) q.1 q.2 - (0 : Fin (r + 1) → ℂ_[l] → Pt E.la.1) q.1 0)) = 0 := by
    simp
  rw [e2, sub_zero]
  exact zero_mem _

theorem u7d_sum {ι : Type} (t : Finset ι) (q : ι → Fin (r + 1) → ℂ_[l] → Pt E.la.1) (J : ι → CoverHom E S)
    (h : ∀ i ∈ t, IsReadOnPointsBy E S (q i) (J i)) : IsReadOnPointsBy E S (∑ i ∈ t, q i) (∑ i ∈ t, J i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (u7d_zero (E := E) (S := S))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact u7d_add (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end S
end GluedLiftFiniteSums
end PadicSections.G.LocalCurveModels
