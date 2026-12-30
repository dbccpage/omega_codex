import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open MvPolynomial IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H ProPGrothendieck.CurveTowers.W.X
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {V : Subgroup X.F} {I : Type} {S : I → ValuationSubring X.E}
theorem fixed_derivation (ok : X.IsUnramifiedOrdinary) {a : X.E} (f : X.IsFixedBySubgroup₆ V a) : X.IsFixedBySubgroup₆ V (X.d a) := fun γ m => by rw [← ok.2.2.2.2.2.1, f γ m]
theorem mem_subfieldOfSubgroup_of_mem_logForms (ok : X.IsUnramifiedOrdinary) {U : Subgroup X.F} {m : X.E} (h : m ∈ LogFormsWithPolesInOrbits X V S U) : m ∈ subfieldOfSubgroup V := by
  obtain ⟨⟨f, ff, rfl⟩, -⟩ := h
  exact div_mem (show X.d f ∈ subfieldOfSubgroup V from fixed_derivation ok ff) (show f ∈ subfieldOfSubgroup V from ff)
theorem aeval_mem_subfieldOfSubgroup {n : ℕ} {z : Fin n → X.E} (h : ∀ i, z i ∈ subfieldOfSubgroup V) (P : MvPolynomial (Fin n) X.k) : aeval z P ∈ subfieldOfSubgroup V := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact l4_c V c
  | add a b u v => rw [map_add]; exact add_mem u v
  | mul_X a i u => rw [map_mul, aeval_X]; exact mul_mem u (h i)
theorem exists_semilinear_map_fixing_form_ratios (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (fin : (LogFormsWithPolesInOrbits X V S ⊤).Finite) {m₀ : X.E} (h₀ : m₀ ∈ LogFormsWithPolesInOrbits X V S ⊤) (n₀ : m₀ ≠ 0)
    (gen : ∀ a, X.IsFixedBySubgroup₆ V a → a ∈ adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'}) {σ : X.k ≃+* X.k} (si : GluingAutomorphismCondition X V S σ) :
    ∃ β, IsLevelMapOver X V σ β ∧ ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, β (m / m') = m / m' := by
  classical
  obtain ⟨n, m, -, hm⟩ := fin.fin_param
  have mL : ∀ i, m i ∈ LogFormsWithPolesInOrbits X V S ⊤ := fun i => hm ▸ ⟨i, rfl⟩
  obtain ⟨i₀, rfl⟩ : m₀ ∈ Set.range m := by rw [hm]; exact h₀
  have zK : ∀ i, m i / m i₀ ∈ subfieldOfSubgroup V := fun i => div_mem (mem_subfieldOfSubgroup_of_mem_logForms ok (mL i)) (mem_subfieldOfSubgroup_of_mem_logForms ok (mL i₀))
  have si' : ∀ (j e : ℕ) (H : MvPolynomial (Fin n) X.k), H.IsHomogeneous e → aeval m H = 0 → aeval m (map (σ ^ j).toRingHom H) = 0 := fun j => by
    induction j with
    | zero => exact fun e H _ z => by rw [pow_zero]; exact (congrArg _ (MvPolynomial.map_id H)).trans z
    | succ j ih =>
      intro e H hH z
      have := si n m _ e mL (hH.map (σ ^ j).toRingHom) (ih e H hH z)
      rw [MvPolynomial.map_map] at this
      rw [pow_succ']
      exact this
  have dh : ∀ (j : ℕ) P, aeval (fun i => m i / m i₀) P = 0 → aeval (fun i => m i / m i₀) (map (σ ^ j).toRingHom P) = 0 := fun j => aeval_ratios_map_eq_zero m i₀ n₀ _ (si' j)
  have bk : ∀ P, aeval (fun i => m i / m i₀) (map σ.toRingHom P) = 0 → aeval (fun i => m i / m i₀) P = 0 := fun P z => by
    obtain ⟨N, N0, hN⟩ := exists_pow_ringEquiv_fixes_finset hp ok.1 σ (P.support.image fun d => coeff d P)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero N0
    have := dh N _ z
    rw [MvPolynomial.map_map] at this
    convert this using 2
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_map]
    by_cases c : d ∈ P.support
    · exact (hN _ (Finset.mem_image_of_mem _ c)).symm
    · rw [notMem_support_iff.1 c, map_zero]
  let Φ : MvPolynomial (Fin n) X.k →+* X.E × X.E := (aeval fun i => m i / m i₀).toRingHom.prod ((aeval fun i => m i / m i₀).toRingHom.comp (map σ.toRingHom))
  have le : adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'} ≤ adjoin X.k (Set.range fun i => m i / m i₀) := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← hm] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [← div_div_div_cancel_right₀ n₀]
    exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))
  obtain ⟨β, b1, b2, b3⟩ := exists_fraction_field_map_of_ring_of_pairs Φ.range (subfieldOfSubgroup V) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨aeval_mem_subfieldOfSubgroup zK P, aeval_mem_subfieldOfSubgroup zK _, fun z => by
      have := dh 1 P z
      rw [pow_one] at this
      exact this, bk P⟩) (fun a ha => by
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff X.k _ _).1 (le (gen a ha))
    have e : ∀ P : MvPolynomial (Fin n) X.k, map σ.toRingHom (map σ.symm.toRingHom P) = P := fun P => by
      rw [MvPolynomial.map_map]
      convert MvPolynomial.map_id P
      ext c
      simp
    exact ⟨⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨map σ.symm.toRingHom r, rfl⟩, _, ⟨map σ.symm.toRingHom s, rfl⟩, by
      show _ = aeval _ (map σ.toRingHom (map σ.symm.toRingHom r)) / aeval _ (map σ.toRingHom (map σ.symm.toRingHom s))
      rw [e, e]⟩)
  refine ⟨β, ⟨b1, fun c => ?_, fun a b ha hb => b3 a ha b hb⟩, fun a ha b hb => ?_⟩
  · simpa [Φ] using b2 _ ⟨C c, rfl⟩ _ ⟨1, rfl⟩
  · rw [← hm] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [← div_div_div_cancel_right₀ n₀]
    simpa [Φ] using b2 _ ⟨MvPolynomial.X i, rfl⟩ _ ⟨MvPolynomial.X j, rfl⟩
end ProPGrothendieck.CurveTowers.W
