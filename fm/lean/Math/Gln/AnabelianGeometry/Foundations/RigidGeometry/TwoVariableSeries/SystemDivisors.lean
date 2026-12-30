import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem isLineDatum_mono {r d : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} {C : PolarGapLaurentChart D S K}
    {T T' : Set S} {ρ : ℝ} {t : Fin (d + 1) → K} {u : K} {ν : Fin (r + 1) → ℤ} (h : IsLineDatum C T ρ t u ν) (hT : ∀ x ∈ T, x ∈ T') : IsLineDatum C T' ρ t u ν := by
  obtain ⟨h0, v, y, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h0, v, y, h1, h2, h3, h4, h5, fun j n => ⟨hT _ (h6 j n).1, hT _ (h6 j n).2.1, hT _ (h6 j n).2.2.1, fun i => hT _ ((h6 j n).2.2.2 i)⟩⟩
theorem exists_finiteExtension_upper_bound {l : ℕ} [Fact l.Prime] (k₁ k₂ : FinitePadicSubfield l) : ∃ k₃ : FinitePadicSubfield l, k₁.1 ≤ k₃.1 ∧ k₂.1 ≤ k₃.1 := by
  have := k₁.2; have := k₂.2
  exact ⟨⟨k₁.1 ⊔ k₂.1, inferInstance⟩, le_sup_left, le_sup_right⟩
def Gd : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (Y : Fin (r + 1) → Set Ω)
    (t : Fin (r + 1) → Ω → Fin (d + 1) → S'.K) (u : Fin (r + 1) → Ω → S'.K) (Δ : Fin (r + 1) → Ω → HDiv Ω F'),
  (∀ j, ∀ z ∈ Y j, LineDatumHasDivisor X' (t j z) (u j z) (Δ j z)) → (∀ j, ∀ z ∈ Y j, ∀ z' ∈ Y j, HDiv.deg (Δ j z) = HDiv.deg (Δ j z')) →
  ∃ n n' m : ℕ, (∀ j, ∀ z ∈ Y j, ∃ s ≠ 0, IsTwistedSectionAtLevel S'.C (t j z) (u j z) n (X'.ex s)) ∧ ∀ j, ∀ z ∈ Y j, ∀ (p : ℕ) (s : F') (o : Fin (r' + 1) → ℤ) (h : Fin p → F'),
    s ≠ 0 → IsTwistedSectionAtLevel S'.C (t j z) (u j z) n (X'.ex s) → (∀ j', HasOrderAt₄ S'.C (X'.ex s * u j z) j' (o j')) → (∀ i, h i ≠ 0) →
    (∀ x, x ∈ Submodule.span Ω (Set.range h) ↔ ExpansionIsSectionAtLevel X' m x ∧ ∀ s', IsTwistedSectionAtLevel S'.C (t j z) (u j z) n' (X'.ex s') → ∃ q, ExpansionIsSectionAtLevel X' q (x * s' / s)) →
    ∃ (E : Fin p → HDiv Ω F') (Es D : HDiv Ω F'), (∀ i, IsPrincipalDivisorOf (h i) (E i)) ∧ (∀ V, IsLeast (Set.range fun i => E i V) (D V)) ∧ IsPrincipalDivisorOf s Es ∧
      D = Es + Δ j z - ∑ j', (o j' + m) • Finsupp.single (X'.Q j' 0) 1
theorem PT_of (hGa : ExponentialIdealsStatement) (hDe : TwoVariableSeriesStatementOne) (hIo : TwoVariableSeriesStatementTwo) (hSy : LinearSystemOverCurveStatement) (hGd : Gd) : Patching₃ := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' W n T α w hA hH
  obtain ⟨N, d, d', t₁, t₂, u₁, u₂, ν, hN, hTw, hz⟩ := hGa l f r r' k ρ R Ω κ P b S S' a ε E W n T α w hA hH
  have h0 : ∀ j : Fin (r + 1), ‖b.j 0‖ < 1 := fun j => by simp
  have hΔ : ∀ j z, ∃ Δ : HDiv Ω F', ‖b.j z‖ < 1 → LineDatumHasDivisor X' (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) Δ := by
    intro j z
    by_cases hz1 : ‖b.j z‖ < 1
    · obtain ⟨k', e, hLd, -⟩ := hz j z hz1
      obtain ⟨Δ, hD⟩ := hDe l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d' k' _ _ ν hLd
      exact ⟨Δ, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hz1⟩
  choose Δ hΔ using hΔ
  have hIoz : ∀ j z, ‖b.j z‖ < 1 → HDiv.deg (Δ j z) = HDiv.deg (Δ j 0) ∧
      ∃ h, X'.io ⟨QuotientAddGroup.mk (Δ j z - Δ j 0), h⟩ - N • ∑ i, (T i).ep j (b.j z) ∈ S'.C.toCe.G ρ := by
    intro j z hz1
    obtain ⟨k1, e, hLd1, hU, hco, hcl, hid⟩ := hz j z hz1
    obtain ⟨k0, e0, hLd0, -⟩ := hz j 0 (h0 j)
    obtain ⟨k2, hk1, hk0⟩ := exists_finiteExtension_upper_bound k1 k0
    have L1 := isLineDatum_mono hLd1 (fun x hx => hk1 hx)
    have L0 := isLineDatum_mono hLd0 (fun x hx => hk0 hx)
    simp only [map_zero] at L0
    have hD0 := hΔ j 0 (h0 j)
    simp only [map_zero] at hD0
    obtain ⟨hdeg, h, hmem⟩ := hIo l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d' k2 _ _ _ _ ν e (Δ j z) (Δ j 0) L1 L0 hU
      (fun j' m => hk1 (hco j' m)) hid (hΔ j z hz1) hD0
    exact ⟨hdeg, h, by rw [← hcl]; exact hmem⟩
  obtain ⟨n₁, n₂, m₀, hex, hGd'⟩ := hGd l f r r' k ρ R Ω κ P b S' F' M' τ' X' d' (fun j => {z | ‖b.j z‖ < 1})
    (fun j z i => PT_ev W (t₂ i) j (b.j z)) (fun j z => PT_ev W u₂ j (b.j z)) Δ (fun j z hz => hΔ j z hz)
    (fun j z hz z' hz' => (hIoz j z hz).1.trans (hIoz j z' hz').1.symm)
  obtain ⟨p, p', c, g, Z, o, hZ, hS⟩ := hSy l f r r' k ρ R Ω κ P b S S' F' M' τ' X' F M τ X W d d' n₁ n₂ m₀ t₁ t₂ u₁ u₂ ν
    (fun j z q s => IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t₂ i) j (b.j z)) (PT_ev W u₂ j (b.j z)) q (X'.ex s)) hTw (fun _ _ _ _ => Iff.rfl)
    (fun j z hz => hex j z hz)
  rcases p with _ | p
  · refine ⟨0, 0, fun _ _ => 0, fun _ => 0, (N : ℤ), by exact_mod_cast hN.ne', Z, hZ, fun j => ⟨fun _ => 0, fun z hzZ z' _ h1 _ => ?_⟩⟩
    exfalso
    obtain ⟨s, v, hs0, hsi, hor, _, hnz, hspan⟩ := hS j z hzZ h1
    obtain ⟨E, _, _, _, hL, _⟩ := hGd' j z h1 0 s (o j) (fun i => ∑ q, v i q • g q) hs0 hsi hor hnz hspan
    obtain ⟨i, _⟩ := (hL (X'.Q 0 0)).1
    exact i.elim0
  have hDz : ∀ j z, ∃ D : HDiv Ω F', z ∉ Z → ‖b.j z‖ < 1 → IsBaseDivisor c g (X.Q j z) D ∧
      ∃ Es ∈ Prin Ω F', D = Es + Δ j z - ∑ j', (o j j' + m₀) • Finsupp.single (X'.Q j' 0) 1 := by
    intro j z
    by_cases hc : z ∉ Z ∧ ‖b.j z‖ < 1
    · obtain ⟨s, v, hs0, hsi, hor, hval, hnz, hspan⟩ := hS j z hc.1 hc.2
      obtain ⟨E, Es, D, hE, hL, hEs, hD⟩ := hGd' j z hc.2 (p + 1) s (o j) (fun i => ∑ q, v i q • g q) hs0 hsi hor hnz hspan
      exact ⟨D, fun _ _ => ⟨⟨v, E, fun i => ⟨hval i, hE i⟩, hL⟩, Es, ⟨s, hEs.1, hEs.2⟩, hD⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose D hD using hDz
  refine ⟨p, p', c, g, (N : ℤ), by exact_mod_cast hN.ne', Z, hZ, fun j => ⟨D j, fun z hzZ z' hz'Z h1 h1' => ?_⟩⟩
  obtain ⟨hB, Es, hEs, hDe1⟩ := hD j z hzZ h1
  obtain ⟨-, Es', hEs', hDe2⟩ := hD j z' hz'Z h1'
  obtain ⟨-, hz0, hmz⟩ := hIoz j z h1
  obtain ⟨-, hz0', hmz'⟩ := hIoz j z' h1'
  have hq : (QuotientAddGroup.mk (D j z - D j z') : Pic Ω F') =
      QuotientAddGroup.mk (Δ j z - Δ j 0) - QuotientAddGroup.mk (Δ j z' - Δ j 0) := by
    rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
    have e1 : -(D j z - D j z') + (Δ j z - Δ j 0 - (Δ j z' - Δ j 0)) = -(Es - Es') := by rw [hDe1, hDe2]; abel
    rw [e1]; exact neg_mem (sub_mem hEs hEs')
  have hmem : (QuotientAddGroup.mk (D j z - D j z') : Pic Ω F') ∈ M'.SameDiscClasses := by rw [hq]; exact sub_mem hz0 hz0'
  refine ⟨hB, hmem, ?_⟩
  have hsub : (⟨QuotientAddGroup.mk (D j z - D j z'), hmem⟩ : M'.SameDiscClasses) = ⟨_, hz0⟩ - ⟨_, hz0'⟩ := Subtype.ext hq
  rw [hsub, map_sub]
  have e2 := sub_mem hmz hmz'
  convert e2 using 1
  simp only [Finset.sum_sub_distrib, smul_sub, natCast_zsmul]
  abel
end PadicSections.G.LocalCurveModels.Q
