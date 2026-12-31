import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.PrimeDegreeStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakTransferPrimeDegreeStep
open GeneralLinearForms GeneralLinearForms.WeakTransferTowers GeneralLinearForms.SatakeSystemBackground

theorem exN {k : Type} [Field k] [NumberField k] (X : Finset (Pl k)) (c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ N : ℕ, N ≠ 0 ∧ c ∣ (N : ℤ) ∧ d ∣ (N : ℤ) ∧ ∀ v ∈ X, (N : 𝓞 k) ∈ v.asIdeal := by
  refine ⟨c.natAbs * d.natAbs * ∏ v ∈ X, Ideal.absNorm v.asIdeal, ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero (by simpa using hc) (by simpa using hd)) (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  · rw [mul_assoc, Nat.cast_mul]
    exact Dvd.dvd.mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  · rw [mul_comm c.natAbs, mul_assoc, Nat.cast_mul]
    exact Dvd.dvd.mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  · intro v hv
    rw [← Finset.mul_prod_erase X _ hv, mul_left_comm, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem six {k : Type} [Field k] [NumberField k] : 6 * discr k ≠ 0 :=
  mul_ne_zero (by norm_num) (discr_ne_zero k)

theorem exS (q3 : NumberFieldPlaces.St_q3) (k : Type) [Field k] [NumberField k] (N : ℕ) (hN : N ≠ 0) :
    ∃ S : Finset (Pl k), ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨T, h, -⟩ := q3 k (N : 𝓞 k) (by exact_mod_cast hN)
  exact ⟨T, h⟩

theorem und {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (w : Pl E) :
    (N : 𝓞 F) ∈ (w.under (𝓞 F)).asIdeal ↔ (N : 𝓞 E) ∈ w.asIdeal := by
  rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, map_natCast]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → NumberFieldPlaces.St_up → St_hLI := by
  intro _ q3 _ fa fl F E _ _ _ _ _ _ hr hp
  constructor
  · intro f hf
    have fin := eventually_cofinite.1 hf
    obtain ⟨N, N0, h1, h2, h3⟩ := exN fin.toFinset _ _ (six (k := F)) (six (k := E))
    obtain ⟨S, hS⟩ := exS q3 F N N0
    obtain ⟨S', hS'⟩ := exS q3 E N N0
    have key : ∀ v ∉ S, ∃ a, Sat v f.φ a := by
      intro v hv
      by_contra hc
      exact hv ((hS v).2 (h3 v (fin.mem_toFinset.2 hc)))
    obtain ⟨Y, hY⟩ := fl F E N S S' hr hp N0 h1 h2 hS hS' f
      (fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0)
      (fun v hv => by simp only [dif_pos (key v hv)]; exact (key v hv).choose_spec)
    refine ⟨Y, ?_⟩
    have : ∀ᶠ w in cofinite, w ∉ S' := S'.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with w hw
    have hu : w.under (𝓞 F) ∉ S := fun h => hw ((hS' w).2 ((und N w).1 ((hS _).1 h)))
    refine ⟨_, ?_, hY w hw⟩
    simp only [dif_pos (key _ hu)]; exact (key _ hu).choose_spec
  · intro e he
    have fin := eventually_cofinite.1 he
    obtain ⟨N, N0, h1, h2, h3⟩ := exN fin.toFinset _ _ (six (k := F)) (six (k := E))
    obtain ⟨S, hS⟩ := exS q3 F N N0
    obtain ⟨S', hS'⟩ := exS q3 E N N0
    have key : ∀ w ∉ S', ∃ a, Sat w e.φ a := by
      intro v hv
      by_contra hc
      exact hv ((hS' v).2 (h3 v (fin.mem_toFinset.2 hc)))
    have par : Par e S' (fun v => if h : ∃ a, Sat v e.φ a then h.choose else 0) :=
      fun v hv => by simp only [dif_pos (key v hv)]; exact (key v hv).choose_spec
    obtain ⟨Y, hY⟩ := fa F E N S S' hr hp N0 h1 h2 hS hS' e _ par
    refine ⟨Y, (fun v => if h : ∃ a, Sat v e.φ a then h.choose else 0), ?_, ?_⟩
    · have : ∀ᶠ w in cofinite, w ∉ S' := S'.finite_toSet.compl_mem_cofinite
      filter_upwards [this] with w hw using par w hw
    · have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
      filter_upwards [this] with v hv using hY v hv

end GeneralLinearForms.Proofs₂.WeakTransferPrimeDegreeStep
