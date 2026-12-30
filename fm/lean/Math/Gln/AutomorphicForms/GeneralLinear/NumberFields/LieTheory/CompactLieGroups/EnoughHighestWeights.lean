import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Matrix Function Complex Module Filter Topology
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.EnoughHighestWeights
attribute [local instance 100] LieRing.ofAssociativeRing
variable {d r l : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {a : Fin l → RealWeightSpace r} {h : Fin l → RealCoordinateSpace₂ r} {e : Fin l → Mat d} {v : Fin d → ℂ}

theorem real_of {M : Mat d} (k : M.IsHermitian) (n : v ≠ 0) {s : ℂ} (q : s • v = M *ᵥ v) : M *ᵥ v = (s.re : ℂ) • v := by
  have p : star v ⬝ᵥ v ≠ 0 := dotProduct_star_self_eq_zero.not.2 n
  have : star (M *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ M *ᵥ v := by rw [star_mulVec, k.eq, dotProduct_mulVec]
  rw [← q, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' p] at this
  rw [← q, conj_eq_iff_re.1 this]

theorem high_of_peak (L : Ladder T a h e) {H c} (pos : ∀ i, 0 < a i H) (p : Peak (T H) c v) :
    ∃ μ, High T e μ v ∧ μ H = c ∧ ∀ Z, T Z *ᵥ v ≠ 0 → μ Z ≠ 0 := by
  have k (Z) : ∃ s : ℝ, T Z *ᵥ v = (s : ℂ) • v := by
    obtain ⟨s, q⟩ := Submodule.mem_span_singleton.1 (p.2.2 c (T Z *ᵥ v) le_rfl (by
      rw [mulVec_mulVec, ((L.1.2 H).2 Z).eq, ← mulVec_mulVec, p.2.1, mulVec_smul]))
    exact ⟨_, real_of (L.1.2 Z).1 p.1 q⟩
  choose s k using k
  have inj {x y : ℝ} (q : (x : ℂ) • v = (y : ℂ) • v) : x = y := ofReal_injective (smul_left_injective ℂ p.1 q)
  refine ⟨⟨⟨s, fun x y => inj ?_⟩, fun t x => inj ?_⟩, ⟨p.1, ?_, fun i => ?_⟩, inj ((k H).symm.trans p.2.1), fun Z n z => n ?_⟩
  · rw [← k, L.1.1.map_add, add_mulVec, k, k, ofReal_add, add_smul]
  · rw [← k, L.1.1.map_smul, smul_mulVec, k]; simp [mul_smul]
  · simp [sp, Submodule.mem_iInf, k]
  · have w : T H *ᵥ e i *ᵥ v = (c + a i H) • e i *ᵥ v := by
      rw [mulVec_mulVec, sub_eq_iff_eq_add.1 (L.2.1 i H), add_mulVec, ← mulVec_mulVec, p.2.1, mulVec_smul, smul_mulVec, add_smul, add_comm]
    obtain ⟨x, q⟩ := Submodule.mem_span_singleton.1 (p.2.2 _ _ (le_add_of_nonneg_right (pos i).le) w)
    have : T H *ᵥ e i *ᵥ v = c • e i *ᵥ v := by rw [← q, mulVec_smul, p.2.1, smul_comm]
    rw [this, add_smul, left_eq_add] at w
    exact (smul_eq_zero_iff_right (pos i).ne').1 w
  · rw [k, show s Z = 0 from z]; simp

theorem exists_near (t : Toral T) {H Z} (pos : ∀ i, 0 < a i H) (n : T Z ≠ 0) : ∃ H', (∀ i, 0 < a i H') ∧ (T H' * T Z).trace ≠ 0 := by
  by_cases q : (T H * T Z).trace = 0
  swap; · exact ⟨H, pos, q⟩
  have : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 0 < a i H + ε * a i Z :=
    eventually_all.2 fun i => (by fun_prop : Continuous fun ε : ℝ => a i H + ε * a i Z).continuousAt.eventually (lt_mem_nhds (by simpa using pos i))
  obtain ⟨ε, p, ne⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  refine ⟨H + ε • Z, by simpa using p, ?_⟩
  rw [t.1.map_add, t.1.map_smul, add_mul, trace_add, q, zero_add, smul_mul_assoc, trace_smul]
  refine smul_ne_zero ne fun z => n (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)
  rwa [(t.2 Z).1.eq]

theorem trace_ne (L : Ladder T a h e) {H i} (pos : 0 < a i H) (n : T (h i) ≠ 0) : (T H * T (h i)).trace ≠ 0 := by
  have q : e i * (e i)ᴴ - (e i)ᴴ * e i = T (h i) := (L.2.2 i i).trans (ite_eq_left rfl)
  have w : T H * e i - e i * T H = a i H • e i := L.2.1 i H
  rw [← q, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle _ _ (e i), ← trace_sub, ← sub_mul, w, smul_mul_assoc, trace_smul]
  refine smul_ne_zero pos.ne' fun z => n ?_
  rw [← q, trace_mul_conjTranspose_self_eq_zero_iff.1 z]; simp

end EnoughHighestWeights
open EnoughHighestWeights

theorem enough_highest_weights (h21 : St_top) (h22 : St_ext) : SatoTateAuxiliaryProperty := fun G _ r j H P => by
  obtain ⟨n, π, inj⟩ := exists_faithful G
  have L d ρ := (h21 G r j H P d ρ).1
  have ne {Z} (z : Z ≠ 0) : (HermitianGenerator π ∘ j) Z ≠ 0 := fun q => z (P.reg.1.1 (Hm_injective_of_injective π inj (by rw [map_zero, hermitianGenerator_zero]; exact q)))
  refine ⟨fun Z z => ?_, fun i => ?_⟩
  · obtain ⟨H', pos, t⟩ := exists_near (L n π).1 (fun i => (P.pos i).1) (ne z)
    obtain ⟨d, ρ, c, v, -, p, q⟩ := h22 G n π _ _ (P.reg.1.lie H' Z) t
    obtain ⟨μ, hi, -, k⟩ := high_of_peak (L d ρ) pos p
    exact ⟨d, ρ, μ, v, hi, k Z q⟩
  · obtain ⟨d, ρ, c, v, irr, p, q⟩ := h22 G n π _ _ (P.reg.1.lie H (P.h i))
      (trace_ne (L n π) (P.pos i).1 (ne fun z => (P.pos i).2.ne' (by rw [z, map_zero])))
    obtain ⟨μ, hi, rfl, k⟩ := high_of_peak (L d ρ) (fun i => (P.pos i).1) p
    exact ⟨d, ρ, μ, v, irr, hi, p, k _ q⟩

end GeneralLinearForms.Unique
