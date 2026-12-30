import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.StatementsFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.RemovingPoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.BasePoints
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem boundedPoleForms_le_of_le {E E' : HDiv k F} (h : E ≤ E') : BoundedPoleForms k F E ≤ BoundedPoleForms k F E' := by
  apply Submodule.span_mono
  intro ω hω V t ht
  obtain ⟨a, ha, hav⟩ := hω V t ht
  refine ⟨a, ha, hav.trans ?_⟩
  have hne := Voc_unif_ne_zero V ht
  obtain ⟨n, hn⟩ : ∃ n : ℕ, E' V - E V = n :=
    ⟨(E' V - E V).toNat, (Int.toNat_of_nonneg (sub_nonneg.2 (Finsupp.le_def.1 h V))).symm⟩
  have e : -(E V) = -(E' V) + (n : ℤ) := by omega
  rw [e, zpow_add₀ hne, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le n)

private theorem iterate_divisor_push_single (pi : ConstantPreservingAut₃ k F) (V : HPlace k F) (n : ℕ) :
    (HDiv.push pi)^[n] (Finsupp.single V 1) = Finsupp.single ((HPlace.push pi)^[n] V) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

private theorem iterate_divisor_addHom_map_add (f : HDiv k F →+ HDiv k F) (n : ℕ) (x y : HDiv k F) :
    (⇑f)^[n] (x + y) = (⇑f)^[n] x + (⇑f)^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

private theorem deg_add_divisor_eq (E E' : HDiv k F) : (E + E').deg = E.deg + E'.deg :=
  (degHom k F).map_add E E'

private theorem divisor_deg_single_one_eq (V : HPlace k F) :
    HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = V.deg := by
  simp [HDiv.deg, Finsupp.sum_single_index]

end

theorem differentialBasePointsFiniteFbar_of_zerosFinite (hZ : DifferentialZerosFiniteFbar) : DifferentialBasePointsFiniteFbar := by
  intro k F _ _ _ _ hk hF D hD
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  refine ((hZ k F hk hF ω hω0).union D.support.finite_toSet).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hDV : D V = 0
  · left
    intro t ht
    have h1 : ω ∈ BoundedPoleForms k F (D - Finsupp.single V 1) := by rw [hV]; exact hω
    obtain ⟨h, he, hv⟩ := formIn_of_mem_boundedPoleForms h1 V t ht
    refine ⟨h, he, ?_⟩
    have h2 : -((D - Finsupp.single V 1 : HDiv k F) V) = 1 := by simp [hDV]
    rw [h2, zpow_one] at hv
    exact hv.trans_lt ht.1
  · right
    exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hDV)

theorem effectiveDivisorPointRemoval_of_riemannRochFbar (hDeg : PlaceDegreeEqOne.{0}) (hP : CoprimePeriodPlacesExist.{0}) (hK : NonprincipalSpecialityIndexFbar)
    (hB : DifferentialBasePointsFiniteFbar) (hR : RiemannRochGenusSubOneFbar) : EffectiveDivisorPointRemoval.{0} := by
  intro q k F _ _ _ _ _ hq hfin hF pi s hs hpi hadj P0 hP0 g hg hg2 hgq C hC hCD
  have hkb : PadicSections.V.IsAlgebraicOverFiniteField k := isAlgebraicOverFiniteField_of_pow_eq_self q hq hfin
  have hfd : ∀ D ∈ C, FiniteDimensional k (BoundedPoleForms k F (-D)) := by
    intro D hD
    apply Module.finite_of_finrank_pos
    have := hK k F hkb hF g hg D (hCD D hD).1 (hCD D hD).2
    omega
  have claim : ∀ n : ℕ, (n : ℤ) ≤ g - 1 → ∃ (E : HDiv k F) (b : ℕ), 0 < b ∧
      Nat.Coprime b (2 * q) ∧ (∀ V, 0 ≤ E V) ∧ E.deg = n ∧ (HDiv.push pi)^[b] E = E ∧
      ∀ D ∈ C, (Module.finrank k (BoundedPoleForms k F (-(D + E))) : ℤ) ≤ g - 1 - n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, 1, one_pos, Nat.coprime_one_left _, fun _ => le_rfl, ?_, ?_, ?_⟩
      · simp [HDiv.deg]
      · simp
      · intro D hD
        rw [add_zero, hK k F hkb hF g hg D (hCD D hD).1 (hCD D hD).2]
        simp
    | succ n ih =>
      intro hn
      obtain ⟨E, b, hb, hbc, hE0, hEd, hEb, hEC⟩ := ih (by omega)
      set Z : Set (HPlace k F) := ⋃ D ∈ {D ∈ C | BoundedPoleForms k F (-(D + E)) ≠ ⊥},
        {V | BoundedPoleForms k F (-(D + E) - Finsupp.single V 1) = BoundedPoleForms k F (-(D + E))} with hZdef
      have hZ : Z.Finite :=
        (hC.subset (Set.sep_subset _ _)).biUnion fun D hD => hB k F hkb hF _ hD.2
      obtain ⟨V, hVZ, b', hb', hb'c, hVb⟩ :=
        hP q k F hq hfin hF pi s hs hpi hadj P0 hP0 g hg hgq Z hZ
      have hs0 : ∀ W, 0 ≤ (Finsupp.single V (1 : ℤ) : HDiv k F) W := by
        intro W
        classical
        rw [Finsupp.single_apply]
        split_ifs <;> omega
      refine ⟨E + Finsupp.single V 1, b * b', Nat.mul_pos hb hb', Nat.Coprime.mul hbc hb'c,
        ?_, ?_, ?_, ?_⟩
      · intro W
        have h1 := hE0 W
        have h2 := hs0 W
        simp only [Finsupp.add_apply]
        omega
      · rw [deg_add_divisor_eq, hEd, divisor_deg_single_one_eq, hDeg k F hF V]
        push_cast
        ring
      · have hE' : (⇑(HDiv.push pi))^[b * b'] E = E :=
          Function.IsPeriodicPt.mul_const hEb b'
        have hV' : (HPlace.push pi)^[b * b'] V = V :=
          Function.IsPeriodicPt.const_mul hVb b
        rw [iterate_divisor_addHom_map_add, iterate_divisor_push_single, hE', hV']
      · intro D hD
        have hsub : -(D + (E + Finsupp.single V 1)) = -(D + E) - Finsupp.single V 1 := by abel
        rw [hsub]
        have hle1 : -(D + E) ≤ -D := by
          rw [Finsupp.le_def]
          intro W
          have := hE0 W
          simp only [Finsupp.neg_apply, Finsupp.add_apply]
          omega
        have hle2 : -(D + E) - Finsupp.single V 1 ≤ -(D + E) := by
          rw [Finsupp.le_def]
          intro W
          have := hs0 W
          simp only [Finsupp.sub_apply]
          omega
        have := hfd D hD
        have : FiniteDimensional k (BoundedPoleForms k F (-(D + E))) :=
          Submodule.finiteDimensional_of_le (boundedPoleForms_le_of_le hle1)
        have hold := hEC D hD
        by_cases h0 : BoundedPoleForms k F (-(D + E)) = ⊥
        · have hbot : BoundedPoleForms k F (-(D + E) - Finsupp.single V 1) = ⊥ :=
            eq_bot_iff.2 (h0 ▸ boundedPoleForms_le_of_le hle2)
          rw [hbot, finrank_bot]
          push_cast
          omega
        · have hlt : BoundedPoleForms k F (-(D + E) - Finsupp.single V 1) < BoundedPoleForms k F (-(D + E)) := by
            refine lt_of_le_of_ne (boundedPoleForms_le_of_le hle2) ?_
            intro heq
            apply hVZ
            rw [hZdef, Set.mem_iUnion₂]
            exact ⟨D, ⟨hD, h0⟩, heq⟩
          have h3 := Submodule.finrank_lt_finrank_of_lt hlt
          push_cast
          omega
  have hn : (((g - 1).toNat : ℕ) : ℤ) = g - 1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨E, b, hb, hbc, hE0, hEd, hEb, hEC⟩ := claim (g - 1).toNat (by omega)
  refine ⟨E, b, hb, hbc, hE0, by rw [hEd, hn], hEb, fun D hD => ?_⟩
  have h1 := hEC D hD
  have h2 : Module.finrank k (BoundedPoleForms k F (-(D + E))) = 0 := by omega
  have hdeg : (E + D).deg = g - 1 := by
    rw [deg_add_divisor_eq, hEd, (hCD D hD).1, hn, add_zero]
  have h3 : Module.finrank k (LSp (E + D)) = 0 := by
    rw [hR k F hkb hF g hg (E + D) hdeg, add_comm E D]
    exact h2
  have := (hg.1 (E + D)).1
  exact Submodule.finrank_eq_zero.1 h3

end O
end PadicSections
