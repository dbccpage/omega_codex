import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.T
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers.SplitMultiplicityOne
def MultiplicityOneCoprimeTo (N : ℕ) : Prop := ∀ (K : Fld) [NumberField K] (A B : Isob K),
  (∀ᶠ w in cofinite, (fQ w).Coprime N → satI A w = satI B w) → A = B
theorem eq_zero_of_disjoint_of_satake_eq (I : In) {N : ℕ} (hS : MultiplicityOneCoprimeTo N) (K : Fld) [NumberField K] {l : ℕ} (hl : l.Prime) (A B : Isob K)
    (h : ∀ᶠ w in cofinite, (fQ w).Coprime (l * N) → satI A w = satI B w) (dis : ∀ ρ, ρ ∈ A → ρ ∈ B → False) : A = 0 := by
  by_contra hA
  have hG := I.glob
  have s1 : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, SphI A w := AutomorphicTensorProduct.sph_ev I A
  have Qc : ∀ᶠ v : AutomorphicTensorProduct.Pl Q0 in cofinite, (∀ w ∈ ov (rationals_le K) v, SphI A w) ∧
      ∀ P : Ideal Zb, P.under (𝓞 Q0) = v.asIdeal → Ine P ≤ Gal K :=
    ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := rationals_le K)).1 s1).and (ClassFieldsTheory.A.ram_ae Q0 K)
  obtain ⟨κ, v, ⟨hs, hI⟩, hκ, hr⟩ := ex_kap hl Qc
  let χ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) κ
  have u0 : ∀ᶠ p : AutomorphicTensorProduct.Pl Q0 in cofinite, ∃ z, lch κ p = nu _ z := by
    filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (cf (Hecke.one Q0).cusp one_pos),
      BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (cf ((Hecke.one Q0).cusp.tw κ) one_pos)] with p a b
    exact sph_unr hG _ one_pos κ a b
  have u1 := TotallyRealFunctoriality.x2.eventually_cofinite_under₂ (rationals_le K) u0
  have key : A + twI χ B = B + twI χ A := hS K _ _ (by
    filter_upwards [h, u1, TotallyRealFunctoriality.eventually_satake_twist hG χ A, TotallyRealFunctoriality.eventually_satake_twist hG χ B] with w h1 hz tA tB cop
    obtain ⟨z, hz⟩ := hz
    rw [TotallyRealFunctoriality.satakeOfIsobaric_add, TotallyRealFunctoriality.satakeOfIsobaric_add, tA, tB]
    by_cases d : l ∣ fQ w
    · have e := localChar_compNorm_eq_one (rationals_le K) κ hκ hz d
      have e1 : ((lch χ w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = 1 := by
        show ((lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) κ) w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = 1
        rw [e]; rfl
      simp only [e1, mul_one, Multiset.map_id']
      exact add_comm _ _
    · rw [h1 (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hl).2 d).symm cop)])
  obtain ⟨ρ, hρ⟩ := Multiset.exists_mem_of_ne_zero hA
  have m : ρ ∈ B + twI χ A := key ▸ Multiset.mem_add.2 (.inl hρ)
  rcases Multiset.mem_add.1 m with m | m
  · exact dis ρ hρ m
  obtain ⟨ρ', hρ', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨w, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le K) v
  have mw : w ∈ ov (rationals_le K) (und (rationals_le K) w) := BaseChangeAndInduction.mem_placesOver₆.2 rfl
  exact compNorm_ramified_of_ramified (rationals_le K) κ hI hr (sph_unr hG ρ'.f ρ'.2 χ (hs w mw ρ' hρ') (hs w mw _ hρ))
theorem multiplicityOneCoprimeTo_prime_mul (I : In) {N l : ℕ} (hl : l.Prime) (hS : MultiplicityOneCoprimeTo N) : MultiplicityOneCoprimeTo (l * N) := by
  intro K _ A B h
  have add : ∀ (X Y : Isob K) v, satI (X + Y) v = satI X v + satI Y v := TotallyRealFunctoriality.satakeOfIsobaric_add
  have e : (A - B) + B = (B - A) + A := by
    have := Multiset.union_comm A B
    rwa [Multiset.union_def, Multiset.union_def] at this
  have h' : ∀ᶠ w in cofinite, (fQ w).Coprime (l * N) → satI (A - B) w = satI (B - A) w := h.mono fun w hw d => by
    have := congrArg (fun X => satI X w) e
    simp only [add] at this
    rw [hw d] at this
    exact add_right_cancel this
  have dis : ∀ ρ, ρ ∈ A - B → ρ ∈ B - A → False := fun ρ h1 h2 => by
    have c1 := Multiset.count_pos.2 h1
    have c2 := Multiset.count_pos.2 h2
    rw [Multiset.count_sub] at c1 c2
    omega
  have z1 : A - B = 0 := eq_zero_of_disjoint_of_satake_eq I hS K hl _ _ h' dis
  have z2 : B - A = 0 := eq_zero_of_disjoint_of_satake_eq I hS K hl _ _ (h'.mono fun _ a d => (a d).symm) fun ρ a b => dis ρ b a
  exact le_antisymm (tsub_eq_zero_iff_le.1 z1) (tsub_eq_zero_iff_le.1 z2)
theorem strongMultiplicityOneCoprime_of_inputs (I : In) : Q.StrongMultiplicityOneCoprime := by
  have H : ∀ N : ℕ, 0 < N → MultiplicityOneCoprimeTo N := fun N => by
    induction N using induction_on_primes with
    | zero => exact fun h => absurd h (lt_irrefl 0)
    | one => exact fun _ K _ A B h => AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I K A B (h.mono fun w a => a (Nat.coprime_one_right _))
    | prime_mul p a hp ih => exact fun h => multiplicityOneCoprimeTo_prime_mul I hp (ih (Nat.pos_of_mul_pos_left h))
  exact fun K _ N h A B => H N h K A B
end AdmissibleClasses.T
