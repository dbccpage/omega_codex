import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.SphericalFunction.ScalarUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SphericalCompactInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.BandIdentityComparison

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem loc (hc : AdelicGLComponentProperties k n) (hb : AdeleComponentProperties k) {c : ℤ} {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (h : IsSphericalWhittakerOff c S a sh)
    (v : Pl k) (hv : v ∉ S) (t : (v.adicCompletion k)ˣ) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ g, sh (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) = e * sh g := by
  let H : Subgroup (v.adicCompletion k)ˣ :=
    { carrier := {t | ∃ e : ℂ, e ≠ 0 ∧ ∀ g, sh (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) = e * sh g}
      mul_mem' := by
        rintro s t ⟨e, he, h1⟩ ⟨f, hf, h2⟩
        exact ⟨f * e, mul_ne_zero hf he, fun g => by rw [partialScalar_mul₃, map_mul, ← mul_assoc, h2, h1, mul_assoc]⟩
      one_mem' := ⟨1, one_ne_zero, fun g => by rw [partialScalar_one₃, map_one, mul_one, one_mul]⟩
      inv_mem' := by
        rintro t ⟨e, he, h1⟩
        refine ⟨e⁻¹, inv_ne_zero he, fun g => ?_⟩
        have := h1 (g * finitePlaceEmbedding v (blockScalarDiagonal n t⁻¹))
        rw [mul_assoc, ← map_mul, ← partialScalar_mul₃, inv_mul_cancel, partialScalar_one₃, map_one, mul_one] at this
        rw [this, inv_mul_cancel_left₀ he] }
  have hK := (h.sat v hv).1.2.1
  have hU : ∀ u : (v.adicCompletion k)ˣ, Valued.v u.val = 1 → u ∈ H := fun u hu =>
    ⟨1, one_ne_zero, fun g => by rw [one_mul]; exact hK _ (scalar_mem_integralGL_of_valued_eq_one hc hb v u hu) g⟩
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have hP : ϖ ∈ H := by
    have h1 := (h.sat v hv).1.2.2 ϖ hϖ n le_rfl
    refine ⟨_, fun h0 => ?_, fun g => by rw [← hecke_cen v ϖ sh hK g]; exact h1 g⟩
    have h2 := h1 (finitePlaceEmbedding v (blockScalarDiagonal n ϖ))⁻¹
    rw [hecke_cen v ϖ sh hK, inv_mul_cancel, h.one, h0, zero_mul] at h2
    exact one_ne_zero h2
  have ht0 : Valued.v t.val ≠ 0 := (Valuation.ne_zero_iff _).2 t.ne_zero
  have hu : Valued.v ((t * ϖ ^ (WithZero.log (Valued.v t.val))).val) = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one,
      WithZero.exp_neg, WithZero.exp_log ht0, mul_inv_cancel₀ ht0]
  have : t = (t * ϖ ^ (WithZero.log (Valued.v t.val))) * (ϖ ^ (WithZero.log (Valued.v t.val)))⁻¹ := by
    rw [mul_inv_cancel_right]
  have hm : t ∈ H := by
    rw [this]; exact H.mul_mem (hU _ hu) (H.inv_mem (H.zpow_mem hP _))
  exact hm

theorem glob (hc : AdelicGLComponentProperties k n) (hb : AdeleComponentProperties k) {c : ℤ} {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (h : IsSphericalWhittakerOff c S a sh)
    (T : Finset (Pl k)) : ∀ x : G k n, (∀ v ∉ S, ∃ t, gv v x = blockScalarDiagonal n t) → (∀ v ∉ S, v ∉ T → gv v x ∈ KO v n) →
      ∃ e : ℂ, ∀ g, sh (g * x) = e * sh g := by
  induction T using Finset.induction_on with
  | empty => exact fun x _ h2 => ⟨1, fun g => by rw [one_mul]; exact spherical_mul_right_of_mem_integralGL hc hb h x g fun v hv => h2 v hv (by simp)⟩
  | insert u T _ ih =>
    intro x h1 h2
    by_cases hu : u ∈ S
    · refine ih x h1 fun v hv hvT => h2 v hv ?_
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hv (e ▸ hu), hvT⟩
    · obtain ⟨t, ht⟩ := h1 u hu
      obtain ⟨f, -, hf⟩ := loc hc hb h u hu t
      have hg : ∀ v, gv v (x * (finitePlaceEmbedding u (blockScalarDiagonal n t))⁻¹) = if v = u then 1 else gv v x := by
        intro v
        rw [map_mul, map_inv]
        split_ifs with hvu
        · subst hvu; rw [(hc.jF _ _).2.1, ht, mul_inv_cancel]
        · rw [(hc.jF u _).2.2 v hvu, inv_one, mul_one]
      obtain ⟨e, he⟩ := ih (x * (finitePlaceEmbedding u (blockScalarDiagonal n t))⁻¹) (fun v hv => by
          rw [hg]; split_ifs
          · exact ⟨1, (partialScalar_one₃ n).symm⟩
          · exact h1 v hv) (fun v hv hvT => by
          rw [hg]; split_ifs with hvu
          · exact one_mem _
          · exact h2 v hv (by rw [Finset.mem_insert, not_or]; exact ⟨hvu, hvT⟩))
      refine ⟨f * e, fun g => ?_⟩
      have := hf (g * (x * (finitePlaceEmbedding u (blockScalarDiagonal n t))⁻¹))
      rw [mul_assoc, inv_mul_cancel_right, he] at this
      rw [this, mul_assoc]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SymmetricFunctions.St_cos → SphericalWhittakerFactorisation → SphericalWhittakerInvariance := by
  intro hb hc _ _ k _ _ n c S a sh _ h
  refine ⟨fun κ g hκ => spherical_mul_right_of_mem_integralGL (hc k n) (hb k) h κ g hκ, fun z => ?_⟩
  have hfin := (hc k n).ae (blockScalarDiagonal n z)
  obtain ⟨e, he⟩ := glob (hc k n) (hb k) h (Filter.eventually_cofinite.1 hfin).toFinset (blockScalarDiagonal n z)
    (fun v _ => ⟨_, map_partialScalar₂ (pv v) n n z⟩) (fun v _ hv => by simpa using hv)
  exact ⟨e, fun g => by rw [scalar_mul_comm₄]; exact he g⟩

end GeneralLinearForms.Proofs₂.SphericalCompactInvariance
