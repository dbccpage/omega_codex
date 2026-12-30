import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Equivalence
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

theorem Separates.enlarge {v : AbsoluteValue Qbar ℝ} {u u' : Set F} {c c' : ℝ} {K : IntermediateField Qbar F}
    {z : Point F} {S : Set (Point F)} (h : Separates v u c K z S) (hu : u ⊆ u') (hc : c ≤ c') :
    Separates v u' c' K z S :=
  h.imp fun _ h => ⟨h.1, (h.2.1.mono hc).mono_set hu, h.2.2⟩

namespace Tower
variable (T : Tower p F)

structure Extensions : Prop where
  atP : T.SeparationAtP
  fibre : T.FibreSeparation
  top : T.InequivalentSeparation ⊤
  tower : T.InequivalentSeparation T.tower
  square : T.SquareInterpolation
  classes : T.ClassSeparation

structure Separating (u : Set F) (h : Place → ℝ) : Prop where
  finite : u.Finite
  one_mem : 1 ∈ u
  integrable : Integrable h
  nonneg : ∀ w, 0 ≤ h w
  atP : ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ w : Place, w.1 = some ⟨p, Fact.out⟩ →
    ∀ z ∈ T.domain u, ∀ S ⊆ T.domain u, S.Finite → (∀ z' ∈ S, ¬ Point.SameCentre (Z ⊔ T.tower) T.t z z') →
      Separates w.abs u (Real.exp (h w)) (Z ⊔ T.tower) z S
  fibre : ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ z ∈ T.domain u, ∀ w : Place, w.IsAway p →
    Separates w.abs u (Real.exp (h w)) Z z {z' | Point.SameCentre T.X T.t z z' ∧ ¬ Point.SameCentre Z T.t z z'}
  inequivalent : ∀ K, K = ⊤ ∨ K = T.tower → ∀ z ∈ T.domain u, ∀ S ⊆ T.domain u, S.Finite →
    (∀ z' ∈ S, ¬ Point.Equivalent T.X₀ K T.t z z') →
      ∀ᵐ w : Place, w.IsAway p → Separates w.abs u (Real.exp (h w)) K z S
  square : ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ S : Finset (Point F), ↑S ⊆ T.domain u →
    (S : Set (Point F)).Pairwise (fun z z' => ¬ Point.SameCentre (Z ⊔ T.tower) T.t z z') →
    ∀ᵐ w : Place, w.1 = none → ∀ a : Point F → Qbar, ∑ z ∈ S, w.abs (a z) ^ 2 ≤ 1 →
      ∃ f ∈ Z ⊔ T.tower, Dominated w.abs u (Real.exp (h w)) f ∧ ∀ z ∈ S, z f = a z
  classes : ∀ z ∈ T.domain u, ∃ f ∈ sections T.tower u, ∀ z' ∈ T.domain u,
    Point.Equivalent T.X₀ T.tower T.t z z' →
      (Point.SameCentre T.X T.t z z' → z' f = 1) ∧ (¬ Point.SameCentre T.X T.t z z' → z' f = 0)

variable {T}

theorem Extensions.exists_separating (E : T.Extensions) {z : Point F} (hz : z ∈ T.interior) :
    ∃ u : Set F, u.Finite ∧ z ∈ T.domain u ∧
      ∀ h₀ : Place → ℝ, Integrable h₀ → ∃ h, h₀ ≤ h ∧ T.Separating u h := by
  obtain ⟨u₀, f₀, z₀, H₀⟩ := T.exists_domain_subset hz
  obtain ⟨u₁, c₁, f₁, z₁, H₁⟩ := E.atP z u₀ f₀ z₀
  obtain ⟨u₂, h₂, f₂, z₂, i₂, H₂⟩ := E.fibre z hz
  obtain ⟨u₃, h₃, f₃, z₃, i₃, H₃⟩ := E.top z hz
  obtain ⟨u₄, h₄, f₄, z₄, i₄, H₄⟩ := E.tower z hz
  obtain ⟨u₅, c₅, f₅, z₅, H₅⟩ := E.square z hz
  obtain ⟨u₆, f₆, z₆, H₆⟩ := E.classes z hz
  obtain ⟨u, hu, hzu, hs⟩ : ∃ u : Set F, u.Finite ∧ u ⊆ z.stalk T.X T.t ∧
      insert 1 (u₁ ∪ u₂ ∪ u₃ ∪ u₄ ∪ u₅ ∪ u₆) ⊆ u := by
    refine ⟨_, by simp [f₁, f₂, f₃, f₄, f₅, f₆], ?_, subset_rfl⟩
    simp only [Set.insert_subset_iff, Set.union_subset_iff, and_assoc]
    exact ⟨(z.localRing T.isLinearSystem).one_mem, z₁, z₂, z₃, z₄, z₅, z₆⟩
  simp only [Set.insert_subset_iff, Set.union_subset_iff, and_assoc] at hs
  obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆⟩ := hs
  have dom {u' : Set F} (h : u' ⊆ u) : T.domain u ⊆ T.domain u' := fun _ hz => h.trans hz
  have const (v : Option Nat.Primes) (c : ℝ) :
      ∃ h : Place → ℝ, Integrable h ∧ ∀ w : Place, w.1 = v → c ≤ Real.exp (h w) := by
    classical
    exact ⟨_, Place.integrable_comp_fst (hasSum_ite_eq v c).summable, fun w hw => by
      simp only [hw, ite_true]; linarith [Real.add_one_le_exp c]⟩
  obtain ⟨h₁, i₁, b₁⟩ := const (some ⟨p, Fact.out⟩) c₁
  obtain ⟨h₅, i₅, b₅⟩ := const none c₅
  refine ⟨u, hu, hzu, fun h₀ i₀ => ?_⟩
  obtain ⟨h, hi, hle⟩ : ∃ h : Place → ℝ, Integrable h ∧ 0 ⊔ h₀ ⊔ h₁ ⊔ h₂ ⊔ h₃ ⊔ h₄ ⊔ h₅ ≤ h :=
    ⟨_, ((((((integrable_zero _ _ _).sup i₀).sup i₁).sup i₂).sup i₃).sup i₄).sup i₅, le_rfl⟩
  simp only [sup_le_iff, and_assoc] at hle
  obtain ⟨l, l₀, l₁, l₂, l₃, l₄, l₅⟩ := hle
  refine ⟨h, l₀, hu, s₀, hi, l, fun Z hZ hX w hw z hz S hS hf hn => ?_, fun Z hZ hX z hz w hw => ?_, ?_,
    fun Z hZ hX S hS hp => ?_, fun z hz => ?_⟩
  · exact (H₁ Z hZ hX (fun z hz σ hσ f _ => T.isUnramified_top (H₀ hz) σ hσ f trivial) w.abs
      (Place.isNonarchimedean (hw ▸ Option.some_ne_none _)) (Place.abs_prime hw) z (dom s₁ hz) S
      (hS.trans (dom s₁)) hf hn).enlarge s₁ ((b₁ w hw).trans (Real.exp_monotone (l₁ w)))
  · exact (H₂ Z hZ hX z (dom s₂ hz) w hw).enlarge s₂ (Real.exp_monotone (l₂ w))
  · rintro K (rfl | rfl) z hz S hS hf hn
    · exact (H₃ z (dom s₃ hz) S (hS.trans (dom s₃)) hf hn).mono fun w H hw =>
        (H hw).enlarge s₃ (Real.exp_monotone (l₃ w))
    · exact (H₄ z (dom s₄ hz) S (hS.trans (dom s₄)) hf hn).mono fun w H hw =>
        (H hw).enlarge s₄ (Real.exp_monotone (l₄ w))
  · exact (H₅ Z hZ hX S (hS.trans (dom s₅)) hp).mono fun w H hw a ha => (H hw a ha).imp fun f h =>
      ⟨h.1, (h.2.1.mono ((b₅ w hw).trans (Real.exp_monotone (l₅ w)))).mono_set s₅, h.2.2⟩
  · exact (H₆ z (dom s₆ hz)).imp fun f h => ⟨sections_mono le_rfl s₆ h.1, fun z' hz' => h.2 z' (dom s₆ hz')⟩

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
