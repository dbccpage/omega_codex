import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.SimpleSystem
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Part02
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE DegreeCharacterDensity ArtinSchreierMonodromy SystemDescentConjugation GeometricEquivalenceCharacter SystemDescentIntertwiner
namespace SystemDescent
def FunctionStabilizerSubgroup {G E : Type} [Group G] {N : Subgroup G} [N.Normal] (χ : N → E) : Subgroup G where
  carrier := {σ | ∀ w, χ (MulAut.conjNormal σ w) = χ w}
  mul_mem' := fun {a b} ha hb w => by rw [map_mul, MulAut.mul_apply, ha, hb]
  one_mem' := fun w => by simp
  inv_mem' := fun {a} ha w => by rw [← ha, ← MulAut.mul_apply, ← map_mul]; simp
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem st_c (R : Sys C l S) {F : GK K} (hF : HasDegreeOnConstants C F 1) : F ^ R.c ∈ FunctionStabilizerSubgroup (chi h R) := fun w => by
  let φ : ConstantExtensionFixingSubgroup C R.c := ⟨F ^ R.c, (mem_constantExtensionGroup_iff_dvd h R.hc (hF.pow _)).2 (by simp)⟩
  show (R.ρ (φ * ⟨w, N_le h R.hc w.2⟩ * φ⁻¹)).val.trace = _
  rw [map_mul, map_mul, map_inv]; exact Matrix.trace_units_conj _ _
theorem core (hl : l ≠ C.p) (R : Sys C l S) (hR : R.Simple) {F : GK K} (hF : HasDegreeOnConstants C F 1) :
    ∃ T : Sys C l S, (∀ b, F ^ b ∈ FunctionStabilizerSubgroup (chi h R) → T.c ∣ b) ∧ T.Simple ∧ (R.Pure → T.Pure) ∧ chi h R = chi h T ∧ ∀ n, 1 ≤ n → R.c ∣ n → ∀ z ∈ RationalChartPoints C S n, T.ev n z = R.ev n z := by
  have ex : ∃ b, 0 < b ∧ F ^ b ∈ FunctionStabilizerSubgroup (chi h R) := ⟨_, R.hc, st_c h R hF⟩
  obtain ⟨h0, h1⟩ := Nat.find_spec ex
  have h2 : ∀ b, F ^ b ∈ FunctionStabilizerSubgroup (chi h R) → Nat.find ex ∣ b := fun b hb => by
    by_contra u
    refine Nat.find_min ex (Nat.mod_lt b h0) ⟨Nat.emod_pos_of_not_dvd u, ?_⟩
    rwa [← Nat.div_add_mod b (Nat.find ex), pow_add, pow_mul, Subgroup.mul_mem_cancel_left _ (pow_mem h1 _)] at hb
  obtain ⟨k, e⟩ := h2 _ (st_c h R hF)
  obtain ⟨T, a, b⟩ := down h hl R hR (by simpa using hF.pow (Nat.find ex)) e h1
  exact ⟨T, a ▸ h2, b⟩
theorem conj (T T' : Sys C l S) (e : T'.c = T.c) {σ : GK K} {b : ℕ} (hσ : HasDegreeOnConstants C σ b) (H : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, T'.ev n z = T.ev n (th C b z)) (w) :
    chi h T (MulAut.conjNormal σ w) = chi h T' w := by
  have := Continuous.ext_on (dense h T.hc) (f := fun g => (T.ρ (MulAut.conjNormal σ g)⁻¹).val.trace) (g := fun g => (T'.ρ (Subgroup.inclusion (gc_le e.dvd) g)⁻¹).val.trace)
    ((ct T).comp (continuous_conjNormal_galois σ _).inv).matrix_trace ((ct T').comp (Continuous.inv (continuous_inclusion (gc_le e.dvd)))).matrix_trace (by
      rintro g ⟨k, z, s, a, hz, hs, hg⟩
      dsimp only
      rw [Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_eq_sum_roots_charpoly, ← ev_eq h T' hz hs _ hg, ← ev_eq h T (frobeniusTwist_mem_rationalChartPoints_of_degree hσ hz) (liesOver_act_of_hasDegreeOnConstants hσ hs) _ (fr_conj σ _ _ hg),
        H _ (Nat.mul_pos T.hc a) z hz])
  have := congrFun this (⟨w, N_le h T.hc w.2⟩⁻¹)
  simp only [map_inv, inv_inv] at this
  exact this
end SystemDescent
open SystemDescent
theorem equidistributionDescent_holds : EquidistributionDescent := by
  intro l _ ka K _ _ _ C S R h hl hR
  have : Fact C.p.Prime := ⟨h.1⟩
  obtain ⟨F, hF⟩ := exF h
  obtain ⟨T, a, b, c, d, e⟩ := core h hl R hR hF
  refine ⟨T, b, c, a _ (st_c h R hF), (geoEq_iff_character_eq h _ _).2 d, e, fun i T' i0 i1 hc H G => ?_⟩
  refine absurd (Nat.le_of_dvd i0 (a i fun w => ?_)) (by omega)
  rw [d, conj h T T' hc (by simpa using hF.pow i) H, (geoEq_iff_character_eq h _ _).1 G]
end PadicSections.G.FunctionFieldLanglands
