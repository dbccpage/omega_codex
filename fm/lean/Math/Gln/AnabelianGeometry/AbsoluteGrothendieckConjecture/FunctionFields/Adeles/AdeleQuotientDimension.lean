import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles.CodimensionStep

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ad_chain (n : ℕ) : ∀ D E : Dv k F, D ≤ E → deg E - deg D = n →
    (FiniteDimensional k (AA k F ⧸ ad_W E) → FiniteDimensional k (AA k F ⧸ ad_W D) ∧
      (Module.finrank k (AA k F ⧸ ad_W D) : ℤ) = Module.finrank k (AA k F ⧸ ad_W E) + (deg E - deg D) -
        ((dm k (LL E) : ℤ) - dm k (LL D))) ∧
    ((dm k (LL E) : ℤ) - dm k (LL D) = deg E - deg D → ad_W E = ad_W D) := by
  induction n with
  | zero =>
    intro D E hDE hd
    have : D = E := eq_of_le_of_deg hDE (by omega)
    subst this
    exact ⟨fun h => ⟨h, by ring⟩, fun _ => rfl⟩
  | succ n ih =>
    intro D E hDE hd
    have hne : D ≠ E := by rintro rfl; omega
    obtain ⟨P, hP⟩ : ∃ P, D P < E P := by
      by_contra hc
      push Not at hc
      exact hne (le_antisymm hDE fun V => hc V)
    classical
    have hD'E : D + Finsupp.single P 1 ≤ E := by
      intro V
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hDE V; omega
    have hdeg : deg (D + Finsupp.single P 1) = deg D + 1 := by rw [deg_add, deg_single]
    obtain ⟨ih1, ih2⟩ := ih _ _ hD'E (by omega)
    have hs1 := dim_riemannRoch_add_single_le D P
    have hs2 := dim_riemannRoch_mono (ad_le_step D P)
    have hdiff := dim_riemannRoch_sub_le_deg_sub hD'E
    refine ⟨fun hf => ?_, fun hl => ?_⟩
    · obtain ⟨hf1, hr1⟩ := ih1 hf
      obtain ⟨hf2, hr2⟩ := ad_step D P hf1
      refine ⟨hf2, ?_⟩
      omega
    · have hWa := ad_caseA D P (by omega)
      rw [← hWa]
      exact ih2 (by omega)

theorem ad_top {γ : ℤ} (hγ : IsRiemannGenus k F γ) :
    ∃ D0 : Dv k F, deg D0 + 1 - γ = dm k (LL D0) ∧ ad_W D0 = ⊤ := by
  obtain ⟨hR, D0, hD0⟩ := hγ
  refine ⟨D0, hD0, eq_top_iff.mpr fun α _ => ?_⟩
  have hfin : (Function.support fun V : Place k F => max 0 (-ord V (α.1 V))).Finite := by
    refine (show {V : Place k F | α.1 V ∉ V.1}.Finite from α.2).subset fun V hV => ?_
    intro hm
    rw [mem_iff_ord] at hm
    rw [Function.mem_support] at hV
    exact hV (max_eq_left (by omega))
  let N : Dv k F := Finsupp.ofSupportFinite _ hfin
  have hE : D0 ≤ D0 ⊔ N := le_sup_left
  have hα : α ∈ ad_A (D0 ⊔ N) := (ad_mem_A _ _).mpr fun V => by
    by_cases h0 : α.1 V = 0
    · exact Or.inl h0
    right
    have h1 : N V ≤ (D0 ⊔ N) V := (le_sup_right : N ≤ D0 ⊔ N) V
    have h2 : N V = max 0 (-ord V (α.1 V)) := rfl
    omega
  have hRE := hR (D0 ⊔ N)
  have hd := dim_riemannRoch_sub_le_deg_sub hE
  have hWE := (ad_chain (deg (D0 ⊔ N) - deg D0).toNat D0 (D0 ⊔ N) hE
    (by have := deg_mono hE; omega)).2 (by omega)
  rw [← hWE]
  exact Submodule.mem_sup_left hα

theorem ad_main {γ : ℤ} (hγ : IsRiemannGenus k F γ) (D : Dv k F) : FiniteDimensional k (AA k F ⧸ ad_W D) ∧
    (Module.finrank k (AA k F ⧸ ad_W D) : ℤ) = dm k (LL D) - deg D + γ - 1 := by
  obtain ⟨D0, hD0, htop⟩ := ad_top hγ
  have hE0 : D0 ≤ D ⊔ D0 := le_sup_right
  have hDE : D ≤ D ⊔ D0 := le_sup_left
  have hWE : ad_W (D ⊔ D0) = ⊤ := eq_top_iff.mpr (by rw [← htop]; exact ad_W_mono hE0)
  have hq := ad_quot_top (ad_W (D ⊔ D0)) hWE
  obtain ⟨hf, hr⟩ := (ad_chain (deg (D ⊔ D0) - deg D).toNat D (D ⊔ D0) hDE
    (by have := deg_mono hDE; omega)).1 hq.1
  refine ⟨hf, ?_⟩
  have hR := hγ.1 (D ⊔ D0)
  have hd := dim_riemannRoch_sub_le_deg_sub hE0
  rw [hr, hq.2]
  push_cast
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
