import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section PXRM2
variable {K : Type} [NormedCommRing K]
theorem unitClass_one₂ (C : Ce K) : C.cl 1 = 0 := by
  unfold Ce.cl
  rw [dif_pos isUnit_one]
  have : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
  rw [this]
  rfl
theorem isUnit_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  have e : ∏ i ∈ s, f i = ((∏ i ∈ s, (hf i).unit : Kˣ) : K) := by simp [Units.coe_prod]
  rw [e]
  exact Units.isUnit _
theorem unitClass_prod (hN1 : N1) (C : Ce K) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, IsUnit (f i)) :
    C.cl (∏ i ∈ s, f i) = ∑ i ∈ s, C.cl (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [unitClass_one₂]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ((hN1 K C).2.1 _ _ (hf a) (isUnit_prod s f hf)).1, ih]
variable {r : ℕ} {S : Type} [NormedCommRing S]
theorem chartReading_pt_near (L : Lr r S K) (j : Fin (r + 1)) (z : S) : ‖L.pt j z - 1‖ ≤ ‖z‖ := by
  have hb : ∀ j' i, ‖(Pi.single j (Pi.single (-1) z) : LaurentCoefficientFamily r S) j' i‖ ≤ ‖z‖ := by
    intro j' i
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i = -1
      · subst h2
        simp
      · simp [h2]
    · simp [h1]
  have ht : ∀ j', Tendsto ((Pi.single j (Pi.single (-1) z) : LaurentCoefficientFamily r S) j') atBot (nhds 0) := by
    intro j'
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_le_atBot (-2 : ℤ)] with i hi
    by_cases h1 : j' = j
    · subst h1
      have : i ≠ -1 := by omega
      simp [this]
    · simp [h1]
  have hex : ∃ x, L.co x = Pi.single j (Pi.single (-1) z) := (L.rg _).2 ⟨⟨‖z‖, hb⟩, ht⟩
  have hco : L.co (L.of (Pi.single j (Pi.single (-1) z))) = Pi.single j (Pi.single (-1) z) := epsilon_spec hex
  have e : L.pt j z - 1 = -(L.of (Pi.single j (Pi.single (-1) z))) := by
    unfold Lr.pt
    ring
  rw [e, norm_neg]
  exact (L.nr _ _ (norm_nonneg z)).2 (fun j' i => by rw [hco]; exact hb j' i)
end PXRM2
section PXRM3
theorem G1_span (hW1 : W1) (hN1 : N1) {r : ℕ} {O : Type} [NormedCommRing O] {D : PolarGapData r O} {S K : Type} [NormedField S] [NormedCommRing K]
    (hS : IsAlgClosed S) (C : PolarGapLaurentChart D S K) (g : C.toCe.G 1) :
    g ∈ AddSubgroup.closure {x : C.toCe.G 1 | ∃ j z, ‖z‖ < 1 ∧ (x : C.toCe.Q) = C.toCe.cl (C.pt j z)} := by
  obtain ⟨z, hz, hz1, -, hg⟩ := (((hN1 K C.toCe).2.2 1 zero_le_one).1 g).1 g.2
  obtain ⟨N, hN, hW⟩ := hW1 r O D
  have hF : IsAlgClosed (⊤ : Subfield S) := IsAlgClosed.of_ringEquiv S _ Subfield.topEquiv.symm
  obtain ⟨y, hy, hprod⟩ := hW S K C ⊤ z hF hz hz1 (fun _ _ => Subfield.mem_top _)
  have hy1 : ∀ j i, ‖y j i‖ < 1 := fun j i => by
    by_contra h
    have h' : 1 ≤ ‖y j i‖ := not_lt.mp h
    have h2 := (hy j i).2
    have h3 : 1 ≤ ‖y j i‖ ^ N := one_le_pow₀ h'
    linarith
  have hle : ∀ p : Fin (r + 1) × Fin N, ‖C.pt p.1 (y p.1 p.2) - 1‖ < 1 := fun p =>
    lt_of_le_of_lt (chartReading_pt_near C.toLr _ _) (hy1 _ _)
  have hunit : ∀ p : Fin (r + 1) × Fin N, IsUnit (C.pt p.1 (y p.1 p.2)) := fun p => by
    obtain ⟨v, -, hv, -⟩ := (hN1 K C.toCe).1 _ (hle p)
    exact ⟨⟨_, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩
  have hmem : ∀ p : Fin (r + 1) × Fin N, C.toCe.cl (C.pt p.1 (y p.1 p.2)) ∈ C.toCe.G 1 := fun p =>
    AddSubgroup.subset_closure ⟨_, ⟨hle p, le_of_lt (hle p)⟩, rfl⟩
  have hpp : ∏ j, ∏ i, C.pt j (y j i) = ∏ p : Fin (r + 1) × Fin N, C.pt p.1 (y p.1 p.2) :=
    (Fintype.prod_prod_type (fun p : Fin (r + 1) × Fin N => C.pt p.1 (y p.1 p.2))).symm
  have hsum : (g : C.toCe.Q) = ∑ p : Fin (r + 1) × Fin N, C.toCe.cl (C.pt p.1 (y p.1 p.2)) := by
    rw [hg, hprod, hpp, unitClass_prod hN1 C.toCe _ _ hunit]
  have hg' : g = ∑ p : Fin (r + 1) × Fin N, (⟨_, hmem p⟩ : C.toCe.G 1) := by
    apply Subtype.ext
    rw [hsum, AddSubmonoidClass.coe_finsetSum]
  rw [hg']
  exact sum_mem fun p _ => AddSubgroup.subset_closure ⟨p.1, y p.1 p.2, hy1 _ _, rfl⟩
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}
theorem partClass_mem_degreeZero (hW1 : W1) (hN1 : N1) (U : TiltedModelCover X Y) (z : S.Z) (n : ℕ) (i : Fin M.n) : U.mu z n i ∈ P0 B (U.L i) := by
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  unfold TiltedModelCover.mu
  suffices h : ∀ g : U.C.toCe.G 1, U.m g i ∈ P0 B (U.L i) from h _
  intro g
  have hsp := G1_span hW1 hN1 hB U.C g
  induction hsp using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, w, hw, hgw⟩ := hg
    have e : g = ⟨U.C.toCe.cl (U.C.pt j w), hgw ▸ g.2⟩ := Subtype.ext hgw
    rw [e, (U.pt j w hw).1]
    by_cases hi : i = (X.w j).1
    · subst hi
      rw [Pi.single_eq_same]
      exact AddSubgroup.subset_closure ⟨_, _, rfl⟩
    · rw [Pi.single_eq_of_ne hi]
      exact zero_mem _
  | zero => simp only [map_zero, Pi.zero_apply]; exact zero_mem _
  | add g g' _ _ h1 h2 => simp only [map_add, Pi.add_apply]; exact add_mem h1 h2
  | neg g _ h => simp only [map_neg, Pi.neg_apply]; exact neg_mem h
end PXRM3
end PadicSections.G.LocalCurveModels
