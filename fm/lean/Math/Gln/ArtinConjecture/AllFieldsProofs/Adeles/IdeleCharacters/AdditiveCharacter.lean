import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.WellDefinedness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open ArtinSoluble.Z.K (psi idem)
open ArtinSoluble.Z.K.Ad (ev val integralFiniteAdeles₈ psi_spec)

namespace ArtinAllFieldsLemmas.AdelicAdditiveCharacter₂

variable {K : Type} [Field K] [NumberField K]

theorem idem_mul_mem_integralAdeles {w : ArtinSoluble.Z.K.Pl K} {z : ArtinSoluble.Z.K.Af K} (h : val w z ≤ 1) : idem {w} * z ∈ integralFiniteAdeles₈ K := fun v => by
  rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
  by_cases e : v = w
  · subst e
    simpa [ArtinSoluble.Z.K.Ad.val_eq] using h
  · simp [e]

theorem exists_small (w : ArtinSoluble.Z.K.Pl K) : ∃ m : K, m ≠ 0 ∧
    ∀ y : K, w.valuation K y ≤ w.valuation K m → psi K (idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) y) = 1 := by
  have hU : {z : ArtinSoluble.Z.K.Af K | psi K z = 1} ∈ 𝓝 (0 : ArtinSoluble.Z.K.Af K) :=
    ((psi_spec (k := K)).1.isClopen_fiber 1).2.mem_nhds (AddChar.map_zero_eq_one _)
  have h : ∀ᶠ a in 𝓝 (0 : ArtinSoluble.Z.K.Af K), ∀ s ∈ (integralFiniteAdeles₈ K : Set (ArtinSoluble.Z.K.Af K)), psi K (a * s) = 1 :=
    (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).eventually_forall_of_forall_eventually fun s _ =>
      (continuous_mul.tendsto' ((0 : ArtinSoluble.Z.K.Af K), s) 0 (zero_mul _)) hU
  obtain ⟨j, hj⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually h).exists
  have hm : ((j.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  refine ⟨(j.factorial : K), hm, fun y hy => ?_⟩
  have hz : val w (algebraMap K (ArtinSoluble.Z.K.Af K) (y / (j.factorial : K))) ≤ 1 := by
    rw [ArtinSoluble.Z.K.Ad.val_alg, map_div₀]
    exact div_le_one_of_le₀ hy zero_le
  have e : idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) y =
      (j.factorial : ArtinSoluble.Z.K.Af K) * (idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) (y / (j.factorial : K))) := by
    rw [mul_left_comm, ← map_natCast (algebraMap K (ArtinSoluble.Z.K.Af K)) j.factorial, ← map_mul, mul_div_cancel₀ _ hm]
  rw [e]
  exact hj _ (idem_mul_mem_integralAdeles hz)

theorem exists_lim (w : ArtinSoluble.Z.K.Pl K) (x : w.adicCompletion K) : ∃ c : ℂ,
    Tendsto (fun y : K => psi K (idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) y))
      ((𝓝 x).comap (algebraMap K (w.adicCompletion K))) (𝓝 c) := by
  obtain ⟨m, hm, h⟩ := exists_small w
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx_loc x hm
  refine ⟨psi K (idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) a), tendsto_nhds_of_eventually_eq ?_⟩
  have hV : ∀ᶠ z in 𝓝 x, Valued.v (x - z) ≤ w.valuation K m :=
    ((ArtinSoluble.Z.K.Ad.isClopen_v w hm).2.preimage (continuous_sub_left x)).mem_nhds (by simp)
  filter_upwards [hV.comap (algebraMap K (w.adicCompletion K))] with y hy
  have hd : w.valuation K (y - a) ≤ w.valuation K m := by
    rw [← ArtinSoluble.Z.K.Ad.v_alg, map_sub]
    have := Valuation.map_sub_le Valued.v ha hy
    rwa [sub_sub_sub_cancel_left] at this
  have e := h (y - a) hd
  rw [map_sub, mul_sub, AddChar.map_sub_eq_div] at e
  exact eq_of_div_eq_one e

end ArtinAllFieldsLemmas.AdelicAdditiveCharacter₂

theorem ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headPsi_holds : ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadPsi := by
  unfold ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadPsi
  intro K _ _
  refine ⟨⟨psi_spec.1, fun x => psi_spec.2 x⟩, fun w x => ?_⟩
  exact tendsto_nhds_limUnder (ArtinAllFieldsLemmas.AdelicAdditiveCharacter₂.exists_lim w x)
