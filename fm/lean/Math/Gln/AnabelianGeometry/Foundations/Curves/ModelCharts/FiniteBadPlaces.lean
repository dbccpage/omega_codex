import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.DominatingModel
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.PolynomialExistence
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXR1
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem finite_poles_or_bad_places (h3 : M3) (M : GaussModel b F) (i : Fin M.n) (g g' : M.Fb i) :
    {W : HPlace κ (M.Fb i) | g ∉ W.1 ∨ g' ∉ W.1 ∨ ¬ M.Gd ⟨i, W⟩}.Finite := by
  have hac : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, hu, hd, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hp : ∀ g : M.Fb i, {W : HPlace κ (M.Fb i) | g ∉ W.1}.Finite := by
    intro g
    by_cases hg : g = 0
    · exact Set.finite_empty.subset fun W hW => (hW (by rw [hg]; exact W.1.zero_mem)).elim
    · refine (Sa.finite_places_valuation_lt_one₂ hu hd (inv_ne_zero hg)).subset fun W hW => ?_
      have h1 : 1 < W.1.valuation g := by
        rw [← not_le, W.1.valuation_le_one_iff]; exact hW
      show W.1.valuation g⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
  have hb : {W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}.Finite :=
    ((h3 l Ω κ F b M).1.preimage (fun _ _ _ _ h => by simpa using h))
  exact ((hp g).union ((hp g').union hb)).subset fun W hW => hW

theorem exists_lift_pair_red_eq_zero_off_part (h1 : M1) (h2 : M2) (h3 : M3) (h6 : M6) (M : GaussModel b F) (i₀ : Fin M.n) (gx gy : M.Fb i₀) :
    ∃ x y : F, (∀ i', x ∈ M.V i' ∧ y ∈ M.V i') ∧ M.red i₀ x = gx ∧ M.red i₀ y = gy ∧ ∀ i' ≠ i₀, M.red i' x = 0 ∧ M.red i' y = 0 := by
  have hac : IsAlgClosed κ := b.ok.1.2.1
  have hE := specialFibreParamValues_holds h2
  set P := {W : HPlace κ (M.Fb i₀) | gx ∉ W.1 ∨ gy ∉ W.1 ∨ ¬ M.Gd ⟨i₀, W⟩} with hPdef
  have hPf : P.Finite := finite_poles_or_bad_places h3 M i₀ gx gy
  let v₁ : HPlace κ (M.Fb i₀) → κ := fun W => if h : ∃ c, Val W (M.red i₀ M.t) c then h.choose else 0
  obtain ⟨c₁, hc₁⟩ := (hPf.image v₁).infinite_compl.nonempty
  obtain ⟨d₁, hd₁⟩ := b.ok.2.1 c₁
  set m₁ : Polynomial b.O := X - C d₁
  have hm₁ : m₁.Monic := monic_X_sub_C d₁
  have hd₁' : 0 < m₁.natDegree := by rw [natDegree_X_sub_C]; exact one_pos
  obtain ⟨k₁, hk₁⟩ := h6 l Ω κ F b M m₁ hm₁ hd₁'
  set M₁ : GaussModel b F := {M with t := (m₁.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ff := k₁}
  have hreg : ∀ W ∈ P, M.red i₀ M₁.t ∈ W.1 := by
    intro W hW
    have E0 := hE l Ω κ F b M m₁ hm₁ hd₁' ⟨i₀, W⟩
    by_cases ht : M.red i₀ M.t ∈ W.1
    · have hex : ∃ c, Val W (M.red i₀ M.t) c := E0.1 ht
      have hv : Val W (M.red i₀ M.t) (v₁ W) := by
        have e : v₁ W = hex.choose := dif_pos hex
        rw [e]; exact hex.choose_spec
      refine (E0.2.2 (v₁ W) hv).2 ?_
      simp only [m₁, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C, hd₁]
      intro h0
      exact hc₁ ⟨W, hW, (sub_eq_zero.1 h0)⟩
    · exact E0.2.1 ht
  let v₂ : HPlace κ (M.Fb i₀) → κ := fun W => if h : ∃ c, Val W (M.red i₀ M₁.t) c then h.choose else 0
  have hv₂ : ∀ W ∈ P, Val W (M.red i₀ M₁.t) (v₂ W) := by
    intro W hW
    have hex : ∃ c, Val W (M.red i₀ M₁.t) c :=
      (hE l Ω κ F b M₁ (X : Polynomial b.O) monic_X (by simp) ⟨i₀, W⟩).1 (hreg W hW)
    have e : v₂ W = hex.choose := dif_pos hex
    rw [e]; exact hex.choose_spec
  let d : κ → b.O := fun c => (b.ok.2.1 c).choose
  have hd : ∀ c, b.r (d c) = c := fun c => (b.ok.2.1 c).choose_spec
  set A₂ := (hPf.image v₂).toFinset
  set m₂ : Polynomial b.O := X * ∏ c ∈ A₂, (X - C (d c))
  have hm₂ : m₂.Monic := monic_X.mul (monic_prod_of_monic _ _ fun c _ => monic_X_sub_C _)
  have hd₂ : 0 < m₂.natDegree := by
    rw [monic_X.natDegree_mul (monic_prod_of_monic _ _ fun c _ => monic_X_sub_C _), natDegree_X]
    omega
  obtain ⟨k₂, hk₂⟩ := h6 l Ω κ F b M₁ m₂ hm₂ hd₂
  set M₂ : GaussModel b F := {M₁ with t := (m₂.eval₂ (ArtinSchreierPicard.up b.O) M₁.t)⁻¹, ff := k₂}
  have hpole : ∀ W ∈ P, M.red i₀ M₂.t ∉ W.1 := by
    intro W hW
    have E1 := hE l Ω κ F b M₁ m₂ hm₂ hd₂ ⟨i₀, W⟩
    have h' := E1.2.2 (v₂ W) (hv₂ W hW)
    intro hin
    have hne := h'.1 hin
    apply hne
    simp only [m₂, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, eval_mul, eval_X,
      eval_prod, eval_sub, eval_C, hd]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero ((hPf.image v₂).mem_toFinset.2 ⟨W, hW, rfl⟩) (sub_self _))
  obtain ⟨-, m₃, hm₃⟩ := h3 l Ω κ F b M₂
  have hGd : ∀ w, M₂.Gd w ↔ M.Gd w := fun w => ((hk₂ w).2).trans ((hk₁ w).2)
  have key : ∀ g₀ : M.Fb i₀, (∀ W, g₀ ∉ W.1 → W ∈ P) → ∃ x : F, (∀ i', x ∈ M.V i') ∧ M.red i₀ x = g₀ ∧ ∀ i' ≠ i₀, M.red i' x = 0 := by
    intro g₀ hg₀
    let g : ∀ i, M₂.Fb i := Function.update (0 : ∀ i, M.Fb i) i₀ g₀
    have hg : ∀ w : M₂.SpecialFibrePlace, M₂.red w.1 M₂.t ∈ w.2.1 → g w.1 ∈ w.2.1 ∧
        (¬ M₂.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (g w.1) ≤ w.2.1.valuation s ^ m₃) := by
      rintro ⟨j, W⟩ hw
      by_cases hj : j = i₀
      · subst j
        have hWP : W ∉ P := fun hWP => hpole W hWP hw
        have hgW : g₀ ∈ W.1 := by by_contra hc; exact hWP (hg₀ W hc)
        have hGW : M.Gd ⟨i₀, W⟩ := by
          by_contra hc; exact hWP (Or.inr (Or.inr hc))
        refine ⟨by simpa [g] using hgW, fun hbad => absurd ((hGd _).2 hGW) hbad⟩
      · have e : g j = 0 := by simp [g, Function.update_of_ne hj]
        refine ⟨by rw [e]; exact W.1.zero_mem, fun _ s _ => by rw [e, map_zero]; exact zero_le⟩
    obtain ⟨x, hxI, hxr⟩ := hm₃ M₂.t (Or.inl rfl) g hg
    have hNm := (((h1 l Ω κ F b M₂ M₂.t (Or.inl rfl)).1 x).1 hxI).1
    refine ⟨x, fun i' => hNm i', ?_, fun i' hi' => ?_⟩
    · have := hxr i₀
      simp only [g, Function.update_self] at this
      exact this
    · have := hxr i'
      simp only [g, Function.update_of_ne hi', Pi.zero_apply] at this
      exact this
  obtain ⟨x, hxV, hx0, hx1⟩ := key gx fun W hW => Or.inl hW
  obtain ⟨y, hyV, hy0, hy1⟩ := key gy fun W hW => Or.inr (Or.inl hW)
  exact ⟨x, y, fun i' => ⟨hxV i', hyV i'⟩, hx0, hy0, fun i' hi' => ⟨hx1 i' hi', hy1 i' hi'⟩⟩
end PXR1
end PadicSections.G.LocalCurveModels
