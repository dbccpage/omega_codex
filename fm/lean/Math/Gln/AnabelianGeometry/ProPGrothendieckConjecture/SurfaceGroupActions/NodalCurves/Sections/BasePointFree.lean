import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.GenusNodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_fw_eq_one_of_not_br (Y : GenusWeightedGraph) (K : Type) [Field K] (η : Y.H) (hη : ¬ Y.Br η) :
    ∃ (a : Y.H → K) (θ : Y.H), Y.HalfEdgeWeightCondition a ∧ a η = 1 ∧ Y.s θ = Y.s η ∧ ∀ ζ, Y.s ζ = Y.s η → ζ ≠ η → ζ ≠ θ → a ζ = 0 := by
  let e : Y.H → Y.H → K := fun θ ζ => (if θ = ζ then 1 else 0) - (if Y.ι θ = ζ then 1 else 0)
  have e1 : ∀ θ ζ, e θ (Y.ι ζ) = -e θ ζ := fun θ ζ => by
    have a : θ = Y.ι ζ ↔ Y.ι θ = ζ := ⟨fun h => by rw [h, (Y.inv ζ).1], fun h => by rw [← h, (Y.inv θ).1]⟩
    have b : Y.ι θ = Y.ι ζ ↔ θ = ζ := ⟨fun h => by rw [← (Y.inv θ).1, h, (Y.inv ζ).1], fun h => by rw [h]⟩
    simp only [e, a, b, neg_sub]
  have e2 : ∀ θ u, ∑ ζ with Y.s ζ = u, e θ ζ = (if Y.s θ = u then 1 else 0) - (if Y.s (Y.ι θ) = u then 1 else 0) :=
    fun θ u => by simp [e, Finset.sum_sub_distrib]
  have e3 : e η η = 1 := by simp [e, (Y.inv η).2]
  have e4 : ∀ θ ζ, ζ ≠ θ → ζ ≠ Y.ι θ → e θ ζ = 0 := fun θ ζ h h' => by simp [e, h.symm, h'.symm]
  by_cases hl : Y.s (Y.ι η) = Y.s η
  · exact ⟨e η, Y.ι η, ⟨e1 η, fun u => by rw [e2, hl, sub_self]⟩, e3, hl, fun ζ _ => e4 η ζ⟩
  let A : Set Y.V := {w | w ≠ Y.s η ∧ ∃ a : Y.H → K, (∀ ζ, a (Y.ι ζ) = -a ζ) ∧ a η = 1 ∧
    (∀ ζ, Y.s ζ = Y.s η → ζ ≠ η → a ζ = 0) ∧
    ∀ u, ∑ ζ with Y.s ζ = u, a ζ = (if Y.s η = u then 1 else 0) - (if w = u then 1 else 0)}
  have h1 : Y.s (Y.ι η) ∈ A := ⟨hl, e η, e1 η, e3, fun ζ h h' => e4 η ζ h' (by rintro rfl; exact hl h), e2 η⟩
  have h2 : ∃ θ, θ ≠ η ∧ Y.s θ ∉ A ∧ Y.s (Y.ι θ) ∈ A := by
    by_contra hc
    refine hη ⟨Aᶜ, fun θ => ⟨fun h => ?_, ?_⟩⟩
    · by_contra hn
      exact hc ⟨θ, hn, h.1, not_not.mp h.2⟩
    · rintro rfl
      exact ⟨fun h => h.1 rfl, not_not.mpr h1⟩
  obtain ⟨θ, hθ, hA, hv, a, a1, a2, a3, a4⟩ := h2
  have b1 : ∀ ζ, (a - e θ) (Y.ι ζ) = -(a - e θ) ζ := fun ζ => by
    rw [Pi.sub_apply, Pi.sub_apply, a1, e1]
    ring
  have b0 : ∀ ζ, Y.s ζ = Y.s η → ζ ≠ θ → e θ ζ = 0 := fun ζ h h' => e4 θ ζ h' (by rintro rfl; exact hv h)
  have b2 : (a - e θ) η = 1 := by rw [Pi.sub_apply, a2, b0 η rfl hθ.symm, sub_zero]
  have b3 : ∀ ζ, Y.s ζ = Y.s η → ζ ≠ η → ζ ≠ θ → (a - e θ) ζ = 0 := fun ζ h h' h'' => by
    rw [Pi.sub_apply, a3 ζ h h', b0 ζ h h'', sub_zero]
  have b4 : ∀ u, ∑ ζ with Y.s ζ = u, (a - e θ) ζ = (if Y.s η = u then 1 else 0) - (if Y.s θ = u then 1 else 0) :=
    fun u => by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, a4, e2]
      ring
  have b5 : Y.s θ = Y.s η := by
    by_contra hn
    exact hA ⟨hn, a - e θ, b1, b2, fun ζ h h' => b3 ζ h h' (by rintro rfl; exact hn h), b4⟩
  exact ⟨a - e θ, θ, ⟨b1, fun u => by rw [b4, b5, sub_self]⟩, b2, b5, b3⟩

theorem ordw_nonneg_of_re_eq_zero {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {f : X.Fn} (hf : f ∈ X.W) (z : X.Pt)
    (h : ∀ η, X.nd η = z → NodalCurve.re f η = 0) : 0 ≤ formOrder₂ z.2 (f z.1) := by
  by_cases hz : z ∈ Set.range X.nd
  · obtain ⟨η, rfl⟩ := hz
    exact (gen_node X hf η).mp (h η rfl)
  · have h3 := (gen_mem _ _).mp ((gen_lo X f).mp hf.1 z.1) z.2
    rwa [if_neg (by rw [mem_componentNodes]; exact hz)] at h3

theorem noBasePoint_of_flowExistence : FunctionAndNormValues₂ → FlowExistence → DualisingSheafSections → NoBasePoint := by
  intro _ hF _ k _ _ _ X ⟨v, P⟩ hL hB
  rcases Nat.eq_zero_or_pos (gen k (X.C v).F) with hg | hg
  · obtain ⟨η, hη, hb⟩ := hL.resolve_left (by change ¬ 0 < gen k (X.C v).F; omega)
    obtain ⟨a, θ, ha, a1, a2, a3⟩ := exists_fw_eq_one_of_not_br X.G k η hb
    obtain ⟨f, hf, hr⟩ := (gen_flow X a).mp ha
    have ex : ∀ ζ : X.H, (X.nd ζ).1 = v → ∃ Q, X.nd ζ = ⟨v, Q⟩ := by
      rintro ζ rfl
      exact ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ := ex η hη
    obtain ⟨R, hR⟩ := ex θ (a2.trans hη)
    have h0 : f v ≠ 0 := fun h => by
      have h1 := (zero_at_node_iff_residue_eq_zero X hf η).mp (Or.inl (by rw [hQ]; exact h))
      rw [hr] at h1
      exact one_ne_zero (a1.symm.trans h1)
    have h1 : -(Finsupp.single Q 1 + Finsupp.single R 1) ≤ dw k (f v) := fun U => by
      have h3 := (gen_mem _ _).mp ((gen_lo X f).mp hf.1 v) U
      have h4 : Q ≠ U → R ≠ U → 0 ≤ formOrder₂ U (f v) := fun b c => ordw_nonneg_of_re_eq_zero hf ⟨v, U⟩ fun ζ hζ => by
        rw [hr]
        refine a3 ζ ((congrArg Sigma.fst hζ).trans hη.symm) ?_ ?_
        · rintro rfl
          exact b (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (hQ.symm.trans hζ))
        · rintro rfl
          exact c (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (hR.symm.trans hζ))
      have h5 : -1 ≤ formOrder₂ U (f v) := by split_ifs at h3 <;> omega
      rw [form_divisor_apply_eq_formOrder, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with b c c
      · omega
      · omega
      · omega
      · have := h4 b c
        omega
    have h2 := eq_of_le_of_deg h1 (by rw [deg_form_divisor_eq_two_genus_sub_two h0, hg, deg_neg, deg_add, deg_single, deg_single]; simp)
    refine ⟨f, hf, h0, le_antisymm ?_ (ordw_nonneg_of_re_eq_zero hf _ fun ζ hζ => ?_)⟩
    · change dw k (f v) P ≤ 0
      rw [← h2, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega
    · rw [hr]
      exact ((hF X.G k).1 ζ).mp (hB ζ hζ) a ha
  · have h1 := (sep hg).1 P
    have h2 : ¬ FormSubspaceOfDivisor (0 : Dv k (X.C v).F) ≤ FormSubspaceOfDivisor (Finsupp.single P 1) := fun h => by
      have := finiteDimensional_WS (Finsupp.single P 1 : Dv k (X.C v).F)
      have h3 := Submodule.finrank_mono h
      rw [← dm_WW_eq_finrank_WS, ← dm_WW_eq_finrank_WS] at h3
      unfold gen at h1
      omega
    obtain ⟨g, hg0, hg1⟩ := SetLike.not_le_iff_exists.mp h2
    rw [mem_zero_divisor_iff_ordw_nonneg] at hg0
    rw [mem_formSubspaceOfDivisor_iff, not_or, not_forall] at hg1
    obtain ⟨hg1, U, hU⟩ := hg1
    have h0 : ∀ z : X.Pt, 0 ≤ formOrder₂ z.2 ((Pi.single v g : X.Fn) z.1) := by
      rintro ⟨w, U'⟩
      by_cases h : w = v
      · subst h
        simpa using hg0 U'
      · simp [h, ordw_zero_eq_zero]
    have h3 : ∀ η, NodalCurve.re (Pi.single v g : X.Fn) η = 0 := fun η => resF_eq_zero_of_ordw_nonneg _ (h0 _)
    refine ⟨Pi.single v g, ⟨fun z => Or.inr ?_, fun η => by rw [h3, h3, neg_zero]⟩, by simpa using hg1, ?_⟩
    · have := h0 z
      unfold NodalCurve.lo
      split_ifs <;> omega
    · have := hg0 U
      rw [Finsupp.single_apply] at hU
      split_ifs at hU with h
      · subst h
        simp only [Pi.single_eq_same]
        omega
      · omega
end ProPGrothendieck.NodalCurveReduction
