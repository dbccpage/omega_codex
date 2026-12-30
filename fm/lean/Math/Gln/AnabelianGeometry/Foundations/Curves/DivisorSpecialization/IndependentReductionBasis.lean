import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.CommonCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReductionsAgree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_basis_linearIndependent_reductions {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (E : IntermediateField K Ω)
    (hrho1 : ∀ a ∈ E, ∀ ha : a ∈ s.w, (s.ρ ⟨a, ha⟩ : Ω) ∈ E) (W : Submodule Ω C.F)
    (hOvr : C.IsSpannedOverSubfield E W) :
    ∃ (n : ℕ) (φ : Fin n → C.F) (hφu : ∀ j, φ j ∈ u),
      (∀ j, φ j ∈ W) ∧ (∀ j, φ j ∈ C.FunctionSubfieldOver E) ∧
      LinearIndependent Ω (fun j => rd ⟨φ j, hφu j⟩) ∧ n = Module.finrank Ω W := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  by_cases hFD : FiniteDimensional Ω W
  swap
  · refine ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      linearIndependent_empty_type, ?_⟩
    show 0 = Module.finrank Ω W
    rw [Module.finrank_of_not_finite hFD]
  obtain ⟨bs, hbS, hbspan, hbli⟩ := exists_linearIndependent Ω ((W : Set C.F) ∩ C.FunctionSubfieldOver E)
  have hbW : Submodule.span Ω bs = W := hbspan.trans hOvr.symm
  have hbmem : ∀ v ∈ bs, v ∈ W ∧ v ∈ C.FunctionSubfieldOver E := fun v hv => hbS hv
  have hfinb : Finite bs := by
    have hli' : LinearIndependent Ω (fun v : bs => (⟨v, (hbmem v v.2).1⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hbli
    exact hli'.finite
  haveI : Fintype bs := Fintype.ofFinite bs
  set n := Fintype.card bs
  set eqv := Fintype.equivFin bs
  set w : Fin n → C.F := fun i => ((eqv.symm i : bs) : C.F) with hwdef
  have hwli : LinearIndependent Ω w := hbli.comp _ eqv.symm.injective
  have hwW : ∀ i, w i ∈ W := fun i => (hbmem _ (eqv.symm i).2).1
  have hwE : ∀ i, w i ∈ C.FunctionSubfieldOver E := fun i => (hbmem _ (eqv.symm i).2).2
  have hn : n = Module.finrank Ω W := by
    show n = Module.finrank Ω W
    rw [← hbW, ← Subtype.range_coe (s := bs), finrank_span_eq_card hbli]
  choose Nf Mf hNr hMr hMu hMi hwq using fun i => exists_div_finiteCombination_unit_denominator hp hU C hC s u rd rp hR E (hwE i)
  have hMf0 : ∀ i, Mf i ≠ 0 := fun i h0 => by
    have := hwq i; rw [h0, div_zero] at this
    exact hwli.ne_zero i this
  set M : C.F := ∏ i, Mf i with hMdef
  have hMu' : M ∈ u := prod_mem fun i _ => hMu i
  have hMi' : M⁻¹ ∈ u := by rw [hMdef, ← Finset.prod_inv_distrib]; exact prod_mem fun i _ => hMi i
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hMf0 i
  have hrepprod : ∀ t : Finset (Fin n), IsFiniteCombination C E ⊥ (∏ k ∈ t, Mf k) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa using isFiniteCombination_smul_single C E ⊥ (E.one_mem) (Subfield.one_mem (C.FunctionSubfieldOver ⊥))
    | insert k t hk ih =>
      rw [Finset.prod_insert hk]; exact isFiniteCombination_mul C E ⊥ (hMr k) ih
  have hyq : ∀ i, M * w i = Nf i * ∏ k ∈ Finset.univ.erase i, Mf k := by
    intro i
    rw [hMdef, ← Finset.mul_prod_erase Finset.univ Mf (Finset.mem_univ i), hwq i]
    field_simp [hMf0 i]
  have hyRep : ∀ i, IsFiniteCombination C E ⊥ (M * w i) := fun i => by
    rw [hyq i]; exact isFiniteCombination_mul C E ⊥ (hNr i) (hrepprod _)
  obtain ⟨m, e, A, he, heli, hA, hyA⟩ := exists_common_coordinates_linearIndependent C hC E (fun i => M * w i) hyRep
  have hek : ∀ α, e α ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun α => FL_mono₂ C bot_le (he α)
  set Ah : Fin n → Fin m → E := fun i α => ⟨A i α, hA i α⟩ with hAh
  have hcomb : ∀ c : Fin n → Ω, ∑ i, c i • (M * w i) = ∑ α, (∑ i, c i * A i α) • e α := by
    intro c
    simp_rw [hyA, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_smul]
  have hAli : LinearIndependent E Ah := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcol : ∀ α, ∑ i, (c i : Ω) * A i α = 0 := by
      intro α
      have := congrArg (fun v : Fin m → E => ((v α : E) : Ω)) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      push_cast at this
      exact this
    have h0 : ∑ i, (c i : Ω) • (M * w i) = 0 := by
      rw [hcomb]; exact Finset.sum_eq_zero fun α _ => by rw [hcol α, zero_smul]
    have h1 : M * ∑ i, (c i : Ω) • w i = 0 := by
      rw [Finset.mul_sum]; rw [← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm]
    have h2 : ∑ i, (c i : Ω) • w i = 0 := (mul_eq_zero.1 h1).resolve_left hM0
    intro i
    exact Subtype.ext ((Fintype.linearIndependent_iff.1 hwli) _ h2 i)
  set V : Submodule E (Fin m → E) := Submodule.span E (Set.range Ah)
  have hVr : Module.finrank E V = n := by
    rw [finrank_span_eq_card hAli, Fintype.card_fin]
  set s₂ := RestrictedSpecialization s E hrho1
  obtain ⟨d, r, hrspan, hrli, hrw, hrred⟩ := exists_integral_basis_linearIndependent_residue s₂ n V hVr
  have hd : d = n := by
    have := finrank_span_eq_card hrli
    rw [hrspan, hVr, Fintype.card_fin] at this
    exact this.symm
  have hrV : ∀ j, r j ∈ V := fun j => hrspan ▸ Submodule.subset_span ⟨j, rfl⟩
  choose cc hcc using fun j => (Submodule.mem_span_range_iff_exists_fun E).1 (hrV j)
  have hrw' : ∀ j α, ((r j α : E) : Ω) ∈ s.w := fun j α => hrw j α
  set φ : Fin d → C.F := fun j => ∑ i, ((cc j i : E) : Ω) • w i with hφdef
  set G : Fin d → C.F := fun j => ∑ α, ((r j α : E) : Ω) • e α with hGdef
  have hGφ : ∀ j, G j = M * φ j := by
    intro j
    have hentry : ∀ α, ((r j α : E) : Ω) = ∑ i, ((cc j i : E) : Ω) * A i α := by
      intro α
      rw [← hcc j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    simp only [hGdef, hφdef]
    simp_rw [hentry]
    rw [← hcomb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm]
  have hGu : ∀ j, G j ∈ u := fun j => sum_mem fun α _ => by
    rw [Algebra.smul_def]
    exact u.mul_mem _ _ (hR.2.2.1 _ (hrw' j α)).1 (hR.2.2.2.1 _ (hek α)).1
  have hφeq : ∀ j, φ j = M⁻¹ * G j := fun j => by rw [hGφ j, ← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
  have hφu : ∀ j, φ j ∈ u := fun j => by rw [hφeq j]; exact u.mul_mem _ _ hMi' (hGu j)
  refine ⟨d, φ, hφu, fun j => sum_mem fun i _ => W.smul_mem _ (hwW i), fun j => sum_mem fun i _ => ?_,
    ?_, hd.trans hn⟩
  · rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (cc j i).2, rfl⟩)) (hwE i)
  have hrdG : ∀ j, rd ⟨G j, hGu j⟩ = ∑ α, (s.ρ ⟨_, hrw' j α⟩ : Ω) • e α := by
    intro j
    have e1 : (⟨G j, hGu j⟩ : u) = ∑ α, (⟨algebraMap Ω C.F ((r j α : E) : Ω), (hR.2.2.1 _ (hrw' j α)).1⟩ : u) *
        ⟨e α, (hR.2.2.2.1 _ (hek α)).1⟩ := by
      apply Subtype.ext
      rw [show ((∑ α, (⟨algebraMap Ω C.F ((r j α : E) : Ω), (hR.2.2.1 _ (hrw' j α)).1⟩ : u) *
        ⟨e α, (hR.2.2.2.1 _ (hek α)).1⟩ : u) : C.F) = u.subtype (∑ α, (⟨algebraMap Ω C.F ((r j α : E) : Ω),
          (hR.2.2.1 _ (hrw' j α)).1⟩ : u) * ⟨e α, (hR.2.2.2.1 _ (hek α)).1⟩) from rfl, map_sum]
      show G j = _
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, Algebra.smul_def]; rfl
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, (hR.2.2.1 _ (hrw' j α)).2, (hR.2.2.2.1 _ (hek α)).2, Algebra.smul_def]
  have hMM : (⟨M⁻¹, hMi'⟩ : u) * ⟨M, hMu'⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hM0)
  have hg0 : rd ⟨M⁻¹, hMi'⟩ ≠ 0 := fun h0 => by
    have := congrArg rd hMM
    rw [map_mul, map_one, h0, zero_mul] at this
    exact zero_ne_one this
  have hrdφ : ∀ j, rd ⟨φ j, hφu j⟩ = rd ⟨M⁻¹, hMi'⟩ * ∑ α, (s.ρ ⟨_, hrw' j α⟩ : Ω) • e α := by
    intro j
    have : (⟨φ j, hφu j⟩ : u) = ⟨M⁻¹, hMi'⟩ * ⟨G j, hGu j⟩ := Subtype.ext (hφeq j)
    rw [this, map_mul, hrdG]
  have hvli : LinearIndependent Ω (fun j α => (s.ρ ⟨_, hrw' j α⟩ : Ω)) := by
    have h1 := linearIndependent_coe_of_linearIndependent E _ hrred
    have h2 : (fun j α => ((ResidueExtendedByZero s₂ (r j α) : E) : Ω)) =
        (fun j α => (s.ρ ⟨_, hrw' j α⟩ : Ω)) := by
      funext j α; exact coe_residueExtendedByZero_restricted s E hrho1 (r j α) (hrw' j α)
    rw [h2] at h1; exact h1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc2 : rd ⟨M⁻¹, hMi'⟩ * ∑ j, c j • ∑ α, (s.ρ ⟨_, hrw' j α⟩ : Ω) • e α = 0 := by
    rw [Finset.mul_sum, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrdφ j, mul_smul_comm]
  have hc' := (mul_eq_zero.1 hc2).resolve_left hg0
  simp_rw [Finset.smul_sum, smul_smul] at hc'
  rw [Finset.sum_comm] at hc'
  simp_rw [← Finset.sum_smul] at hc'
  have hcol := (Fintype.linearIndependent_iff.1 heli) _ hc'
  have hvec : ∑ j, c j • (fun α => (s.ρ ⟨_, hrw' j α⟩ : Ω)) = 0 := by
    funext α
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hcol α
  exact (Fintype.linearIndependent_iff.1 hvli) c hvec


end PadicSections.G.Mv
