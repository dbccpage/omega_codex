import Gln.GaussianModel.FiniteCovers.GenericPrime.Arithmetic.Main
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.Main
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Main

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations Isolation Filter
open Complex (reLm)
variable {Z : Flow} {R : Rep Z}

theorem isTamed_of_zero (Λ : Local Z) (real : R.IsReal) (zero : (fun z => reLm (R.tr z)) = 0) : IsTamed R Λ := by
  have d : R.d = 0 := by simpa [Rep.tr, Rep.Θ, show (⟨1, one_mem _⟩ : R.H.toSubgroup) = 1 from rfl] using congrFun zero 1
  have : IsEmpty (Fin R.d) := d ▸ inferInstance
  have tr (a z) : Rep.tr { R with a } z = 0 := Matrix.trace_eq_zero_of_isEmpty (n := Fin R.d) _
  have rules : Rep.HasRules { R with a := 0 } Λ := fun φ n => (n (funext fun z => by simp [tr])).elim
  have n := rules.notIsolated rfl ⟨real.mem, by simp [tr]⟩
  have e (z) : R.tr z = 0 := tr R.a z
  exact ⟨isIntegral_of_den fun _ _ ε p => .of_forall fun r z _ => ⟨1, one_pos, by simp; positivity, by simpa [e] using isIntegral_zero⟩,
    by simp, by simpa only [Rep.NotIsolated, tr, e] using n, by simp⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] [Linear Z] (P : Plane L Z) (noDiffusion : HasNoDiffusionPart P.energy P.ι)
  (algebraic : R.IsAlgebraic P.ι) (cheap : R.a ≠ 0 → LegsAreBounded P)
include noDiffusion algebraic cheap

theorem exists_setting (ne : (fun z => reLm (R.tr z)) ≠ 0) : ∃ (X : Scene P) (M : _) (S : Setting Z) (E : Subfield ℝ) (_ : NumberField E), X.a = R.a ∧
    S.Λ = P.toLocal ∧ S.f = X.f ∧ S.strength = X.strength M ∧ (∀ z, S.f z = (R.tr z).re) ∧ S.Over E ∧ Descends S E := by
  have h := P.hasRules noDiffusion algebraic cheap
  obtain ⟨X, a, f⟩ := P.exists_scene noDiffusion algebraic cheap reLm ne
  obtain ⟨C, rules⟩ := X.rules.exists
  obtain ⟨E, _, field⟩ := h.exists_over reLm
  have M (n) : Entropy.Model X.G (Box X.D n) := Classical.arbitrary _
  replace rules := rules M
  rw [a, f] at rules
  exact ⟨X, M, { h.setting reLm with C, strength := X.strength M, rules }, E, ‹_›, a, rfl, f.symm, rfl, fun _ => rfl, field,
    descends X M E rfl f.symm rfl⟩

theorem _root_.FiniteCoverTheory.Plane.isTamed_of_integral (real : R.IsReal) (integral : ∀ᶠ p in cofinite, IsIntegral ℤ (R.tr (P.cls p))) :
    IsTamed R P.toLocal := by
  refine (em _).elim (isTamed_of_zero _ real) fun ne => ?_
  obtain ⟨X, M, S, E, _, -, e, -, -, f, field, descends⟩ := exists_setting P noDiffusion algebraic cheap ne
  obtain ⟨O, ⟨C, sparse⟩, le⟩ := field.firstJumpProperty_height.exists_ordinary
  let B := {p | ¬IsIntegral ℤ (R.tr (P.cls p))}
  refine e ▸ PrimeWeightArithmetic.Cleared.isTamed (O := O \ B) ⟨field, descends, ⟨⟨C + B.ncard, fun x => ?_⟩, le.imp fun _ h p m => h p m.1⟩, 1, one_pos, fun q m g v => ?_⟩ real f
  · have a : {p ∈ (O \ B)ᶜ | Real.log p ≤ x} = {p ∈ Oᶜ | Real.log p ≤ x} ∪ {p ∈ B | Real.log p ≤ x} := by ext; simp; tauto
    have b : ({p ∈ B | Real.log p ≤ x}.ncard : ℝ) ≤ B.ncard * Real.exp (x / 8) := by
      rcases Set.eq_empty_or_nonempty {p ∈ B | Real.log p ≤ x} with z | ⟨p, -, l⟩
      · rw [z, Set.ncard_empty, Nat.cast_zero]; positivity
      · exact (Nat.cast_le.2 (Set.ncard_le_ncard (Set.sep_subset ..) integral)).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [log_prime_pos p])))
    rw [a]
    exact (Nat.cast_le.2 (Set.ncard_union_le ..)).trans (by rw [Nat.cast_add]; linarith [sparse x])
  obtain ⟨-, y, c, rfl⟩ := S.mem_values.1 v
  obtain ⟨g, rfl⟩ := isConj_iff.1 (e ▸ c)
  have : (((R.tr (P.cls q)).re : ℝ) : ℂ) = R.tr (P.cls q) := Complex.ext rfl (real.im _).symm
  rw [den_dvd_iff, Nat.cast_one, one_mul, f, Poles.tr_conj (real.mem g)]
  have i : IsIntegral ℤ (R.tr (P.cls q)) := not_not.1 m.2
  rw [← this] at i
  exact (isIntegral_algHom_iff Complex.ofRealHom.toIntAlgHom Complex.ofReal_injective).1 i

end FiniteCoverTheory.Generic
