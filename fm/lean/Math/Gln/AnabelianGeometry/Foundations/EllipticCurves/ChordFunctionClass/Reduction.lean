import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ChordFunctionClassFormula : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (xs : ℤ → IntegerSubring₃ k) (x y : E.K),
    (∀ i, ‖xs i‖ ≤ 1) → xs (-2) = 1 → (∀ i < -2, xs i = 0) →
    (∀ i, E.C.co x 0 i = (xs i : ℂ_[l]) ∧ E.C.co y 0 i = -((xs (i + 1) : ℂ_[l]))) →
    x ∈ E.C.A → y ∈ E.C.A → y ^ 2 = x * (x - 1) * (x - E.C.c E.la.1) →
    ∃ δ' < (1 : ℝ), ∀ (p₀ p₁ : Pt E.la.1) x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → ‖x₀‖ ≤ 1 → ‖y₀‖ = 1 →
      ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
      ∃ g ∈ E.C.toCe.G 1, E.γ g = p₁ - p₀ ∧ g + E.C.toCe.cl (ep E.toSv x y x₀ y₀ x₁ y₁) ∈ E.C.toCe.G δ'

section U8A
variable {K : Type} [NormedCommRing K]

theorem class_filtration_mono (C : Ce K) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : C.G δ₁ ≤ C.G δ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem nearOriginSubgroup_mono₃ {S : Type} [NormedField S] (a : S) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : NearOriginSubgroup a δ₁ ≤ NearOriginSubgroup a δ₂ :=
  AddSubgroup.closure_mono fun _ hp x y hc =>
    ⟨(hp x y hc).1, (hp x y hc).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

end U8A

section U8B
theorem LtL_U8_A_u8_of (h : ChordFunctionClassFormula) : U8 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S'
  obtain ⟨-, -, -, -, -, hW, hGa⟩ := E.ok
  obtain ⟨-, -, xs, hxs1, hxs2, hxs3, hXY⟩ := hW
  have hι : E.C.ι = (IntegerSubring₃ k).subtype := E.V.md.1
  set fx : LaurentCoefficientFamily 0 ℂ_[l] := fun _ i => ((xs i : IntegerSubring₃ k) : ℂ_[l]) with hfx
  set fy : LaurentCoefficientFamily 0 ℂ_[l] := fun _ i => -((xs (i + 1) : IntegerSubring₃ k) : ℂ_[l]) with hfy
  have hb : ∀ i, ‖((xs i : IntegerSubring₃ k) : ℂ_[l])‖ ≤ 1 := fun i => hxs1 i
  have hz : ∀ i < -2, ((xs i : IntegerSubring₃ k) : ℂ_[l]) = 0 := fun i hi => by rw [hxs3 i hi]; rfl
  obtain ⟨X, hX⟩ := (E.C.rg fx).2 ⟨⟨1, fun _ i => hb i⟩, fun _ =>
    tendsto_const_nhds.congr' (Filter.eventually_atBot.2 ⟨-3, fun i hi => (hz i (by omega)).symm⟩)⟩
  obtain ⟨Y, hY⟩ := (E.C.rg fy).2 ⟨⟨1, fun _ i => by simpa [hfy] using hb (i + 1)⟩, fun _ =>
    tendsto_const_nhds.congr' (Filter.eventually_atBot.2 ⟨-4, fun i hi => by
      show (0 : ℂ_[l]) = -((xs (i + 1) : IntegerSubring₃ k) : ℂ_[l]); rw [hz (i + 1) (by omega), neg_zero]⟩)⟩
  have hcX : ∀ j i, E.C.co X j i = ((xs i : IntegerSubring₃ k) : ℂ_[l]) := fun j i => by rw [hX]
  have hcY : ∀ j i, E.C.co Y j i = -((xs (i + 1) : IntegerSubring₃ k) : ℂ_[l]) := fun j i => by rw [hY]
  have hla : E.C.ι E.la = E.la.1 := by rw [hι]; rfl
  obtain ⟨hXA, hYA, hEq⟩ := hXY ℂ_[l] E.K E.C X Y (fun i => by
    refine ⟨?_, ?_⟩
    · rw [hcX, hι]; rfl
    · rw [hcY, hι]; rfl)
  rw [hla] at hEq
  have hOb : ∀ c : IntegerSubring₃ k, (c : ℂ_[l]) ∈ k.1 := fun c =>
    (Subring.closure_le (t := k.1.toSubring)).2 (fun _ hc => hc.1) c.2
  obtain ⟨δ₀, hδ₀, hep⟩ := h l f k ρ R Ω κ P b a ε E xs X Y hxs1 hxs2 hxs3
    (fun i => ⟨hcX 0 i, hcY 0 i⟩) hXA hYA hEq
  refine ⟨X, Y, ⟨hXA, hYA, ?_, ?_, hEq, fun j => ⟨fun n => ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact (E.C.nr X 1 zero_le_one).2 fun j i => by rw [hcX]; exact hb i
  · exact (E.C.nr Y 1 zero_le_one).2 fun j i => by rw [hcY, norm_neg]; exact hb (i + 1)
  · rw [hcX]; exact hOb _
  · rw [hcY]; exact neg_mem (hOb _)
  · intro hn
    simp only [Pi.one_apply, Nat.cast_one, mul_one] at hn
    rw [hcX, hz n hn, norm_zero]; exact one_pos
  · intro hn
    simp only [Pi.one_apply, Nat.cast_one, mul_one] at hn
    rw [hcY, hz (n + 1) (by omega), neg_zero, norm_zero]; exact one_pos
  · intro _
    simp only [Pi.one_apply, Nat.cast_one, mul_one]
    rw [hcX, hxs2]; exact norm_one
  intro δ hδ
  have hGE : ∀ δ ≥ (0 : ℝ), E.γ '' E.C.toCe.G δ = NearOriginSubgroup E.la.1 δ := hGa.2.2.1
  have hinj : Set.InjOn E.γ (E.C.toCe.G 1) := hGa.1
  have hadd : ∀ g ∈ E.C.toCe.G 1, ∀ g' ∈ E.C.toCe.G 1, E.γ (g + g') = E.γ g + E.γ g' := hGa.2.1
  let φ : Pt E.la.1 → E.C.toCe.Q := fun p =>
    if hp : ∃ g ∈ E.C.toCe.G 1, E.γ g = p then hp.choose else 0
  have hφ : ∀ g ∈ E.C.toCe.G 1, φ (E.γ g) = g := by
    intro g hg
    have hp : ∃ g' ∈ E.C.toCe.G 1, E.γ g' = E.γ g := ⟨g, hg, rfl⟩
    simp only [φ, dif_pos hp]
    exact hinj hp.choose_spec.1 hg hp.choose_spec.2
  have hφ1 : ∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ E.C.toCe.G 1 ∧ E.γ (φ p) = p := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ : p ∈ E.γ '' (E.C.toCe.G 1 : Set _) := by rw [hGE 1 zero_le_one]; exact hp
    rw [hφ g hg]; exact ⟨hg, rfl⟩
  set δ' := max (max δ 0) δ₀ with hδ'
  have hδ'1 : δ' < 1 := max_lt (max_lt hδ one_pos) hδ₀
  have hG0 : E.C.toCe.G (max δ 0) ≤ E.C.toCe.G δ' := class_filtration_mono _ (le_max_left _ _)
  have hG1 : E.C.toCe.G (max δ 0) ≤ E.C.toCe.G 1 := class_filtration_mono _ (max_le hδ.le zero_le_one)
  have hGδ₀ : E.C.toCe.G δ₀ ≤ E.C.toCe.G δ' := class_filtration_mono _ (le_max_right _ _)
  refine ⟨δ', hδ'1, φ, fun p hp => ⟨(hφ1 p hp).1, fun hpδ => ?_, fun p' hp' => ?_⟩, fun z n => ?_, ?_⟩
  · have hpδ' : p ∈ NearOriginSubgroup E.la.1 (max δ 0) := nearOriginSubgroup_mono₃ _ (le_max_left _ _) hpδ
    obtain ⟨g, hg, rfl⟩ : p ∈ E.γ '' (E.C.toCe.G (max δ 0) : Set _) := by
      rw [hGE _ (le_max_right _ _)]; exact hpδ'
    rw [hφ g (hG1 hg)]; exact hG0 hg
  · obtain ⟨h1, h2⟩ := hφ1 p hp
    obtain ⟨h1', h2'⟩ := hφ1 p' hp'
    have hs : φ (p + p') = φ p + φ p' := by
      have := hφ (φ p + φ p') (add_mem h1 h1')
      rw [hadd _ h1 _ h1', h2, h2'] at this
      exact this
    rw [hs, add_sub_cancel_left, sub_self]; exact zero_mem _
  · have hm : E.toSv.at z n ∈ E.C.toCe.G 1 := (z.1 n).2
    rw [LinearMap.id_apply, hφ _ hm, sub_self]; exact zero_mem _
  · intro p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hO hy hx1 hy1
    obtain ⟨g, hg, hγ, hsum⟩ := hep p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hO.1 hy hx1 hy1
    rw [← hγ, hφ g hg]; exact hGδ₀ hsum
end U8B
end PadicSections.G.LocalCurveModels
