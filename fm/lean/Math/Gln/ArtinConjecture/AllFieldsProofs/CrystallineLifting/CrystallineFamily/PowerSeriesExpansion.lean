import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
set_option linter.unusedSectionVars false
open IsLocalRing MvPowerSeries
variable {σ R : Type} [CommRing R]

def Expands (t : σ → R) : Prop := ∀ h : MvPowerSeries σ R, ∃ r, h - C r ∈ Ideal.span (Set.range fun i => X i - C (t i))

theorem expands_zero [Finite σ] : Expands (fun _ : σ => (0 : R)) := fun h => ⟨constantCoeff h, by
  simp only [map_zero, sub_zero]
  change _ ∈ Ultrapatching.VariablesIdeal₅ σ R
  rw [← Ultrapatching.ker_constantCoeff, RingHom.mem_ker]
  simp⟩

theorem ps_unique {A : Type} [CommRing A] (J : Ideal A) [IsHausdorff J A] {t : σ → R} (ht : Expands t)
    (φ ψ : MvPowerSeries σ R →+* A) (hC : ∀ r, φ (C r) = ψ (C r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (hJ : ∀ i, φ (X i - C (t i)) ∈ J) : φ = ψ := by
  have key : ∀ (n : ℕ) h, φ h - ψ h ∈ J ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      obtain ⟨r, hr⟩ := ht h
      have main : ∀ g ∈ Ideal.span (Set.range fun i => X i - C (t i)), φ g - ψ g ∈ J ^ (n + 1) ∧ φ g ∈ J := fun g hg => by
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨i, rfl⟩ := hg
          exact ⟨by simp [hX, hC], hJ i⟩
        | zero => simp
        | add a b _ _ ha hb => exact ⟨by convert add_mem ha.1 hb.1 using 1; rw [map_add, map_add]; ring, by rw [map_add]; exact add_mem ha.2 hb.2⟩
        | smul c g _ hg =>
          refine ⟨?_, by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hg.2⟩
          convert add_mem ((J ^ (n + 1)).mul_mem_left (ψ c) hg.1) (show (φ c - ψ c) * φ g ∈ J ^ (n + 1) from
            pow_succ J n ▸ Ideal.mul_mem_mul (ih c) hg.2) using 1
          rw [smul_eq_mul, map_mul, map_mul]; ring
      simpa [hC] using (main _ hr).1
  refine RingHom.ext fun h => sub_eq_zero.1 (IsHausdorff.haus (I := J) inferInstance _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact key n h

section
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Finite σ]

theorem C_mem_max {r : R} (h : r ∈ maximalIdeal R) : (C r : MvPowerSeries σ R) ∈ maximalIdeal _ := by
  intro hu
  exact h (by simpa using hu.map constantCoeff)

theorem X_mem_max (i : σ) : (X i : MvPowerSeries σ R) ∈ maximalIdeal _ := by
  intro hu
  simpa using hu.map constantCoeff

theorem mem_max_ps {h : MvPowerSeries σ R} : h ∈ maximalIdeal _ ↔ constantCoeff h ∈ maximalIdeal R :=
  ⟨fun hh hu => hh (MvPowerSeries.isUnit_iff_constantCoeff.2 hu), fun hh hu => hh (hu.map _)⟩

theorem expands {t : σ → R} (ht : ∀ i, t i ∈ maximalIdeal R) : Expands t := fun h => by
  have := ArtinSoluble.CA.isAdicComplete_mvPowerSeries (R := R) σ
  obtain ⟨s, hs⟩ := ArtinSoluble.CA.exists_eval (R := R) (maximalIdeal _) (fun i => (X i + C (t i) : MvPowerSeries σ R))
    fun i => add_mem (X_mem_max i) (C_mem_max (ht i))
  obtain ⟨u, hu⟩ := ArtinSoluble.CA.exists_eval (R := R) (maximalIdeal _) (fun i => (X i - C (t i) : MvPowerSeries σ R))
    fun i => sub_mem (X_mem_max i) (C_mem_max (ht i))
  have hc : ∀ (f : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) (r : R), f (C r) = C r := fun f r => f.commutes r
  have e : u.toRingHom.comp s.toRingHom = RingHom.id _ := by
    refine ps_unique (maximalIdeal _) expands_zero _ _ (fun r => by simp [hc]) (fun i => by simp [hs, hu, hc]) fun i => ?_
    simpa [hs, hu, hc] using X_mem_max (R := R) i
  obtain ⟨r, hr⟩ := expands_zero (s h)
  refine ⟨r, ?_⟩
  have h1 := Ideal.mem_map_of_mem u.toRingHom hr
  rw [Ideal.map_span, ← Set.range_comp] at h1
  have e' : u (s h) = h := RingHom.congr_fun e h
  simpa [Function.comp_def, hu, hc, e'] using h1

theorem ps_height [IsDomain R] {K : Type} [CommRing K] (y : MvPowerSeries σ R →+* K)
    {t : σ → R} (ht : ∀ i, t i ∈ maximalIdeal R) (hyt : ∀ i, y (X i) = y (C (t i))) :
    (Nat.card σ : ℕ∞) ≤ (RingHom.ker y).height := by
  classical
  have := ArtinSoluble.CA.isAdicComplete_mvPowerSeries (R := R) σ
  have : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  let _ := Fintype.ofFinite σ
  have hc : ∀ (f : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) (r : R), f (C r) = C r := fun f r => f.commutes r
  choose φ hφ using fun S : Finset σ => ArtinSoluble.CA.exists_eval (R := R) (maximalIdeal _)
    (fun i => if i ∈ S then C (t i) else (X i : MvPowerSeries σ R))
    fun i => by split_ifs; exacts [C_mem_max (ht i), X_mem_max i]
  have comp : ∀ S T : Finset σ, S ⊆ T → ∀ h, φ T (φ S h) = φ T h := fun S T hST => by
    refine fun h => RingHom.congr_fun (ps_unique (maximalIdeal _) expands_zero
      ((φ T).toRingHom.comp (φ S).toRingHom) (φ T).toRingHom (fun r => by simp [hc]) (fun i => ?_) fun i => ?_) h
    · by_cases hi : i ∈ S
      · simp [hφ, hi, hST hi, hc]
      · simp [hφ, hi]
    · by_cases hi : i ∈ S
      · simp [hφ, hi, hc, C_mem_max (ht i)]
      · simp only [map_zero, sub_zero, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, if_neg hi]
        split_ifs
        exacts [C_mem_max (ht i), X_mem_max i]
  have hP : ∀ S, (RingHom.ker (φ S).toRingHom).IsPrime := fun S => RingHom.ker_isPrime _
  have step : ∀ S : Finset σ, (S.card : ℕ∞) ≤ (RingHom.ker (φ S).toRingHom).height := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      have := hP S
      have := hP (insert a S)
      refine le_trans (add_le_add ih le_rfl) (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge (fun h hh => ?_) fun h => ?_))
      · rw [RingHom.mem_ker] at hh ⊢
        change φ S h = 0 at hh
        change φ _ h = 0
        rw [← comp S _ (Finset.subset_insert a S), hh, map_zero]
      · have h1 : (X a - C (t a) : MvPowerSeries σ R) ∈ RingHom.ker (φ S).toRingHom := h (by simp [hφ, hc])
        have h2 : (X a : MvPowerSeries σ R) = C (t a) := by simpa [hφ, hc, ha, sub_eq_zero] using h1
        classical
        simpa [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C] using congrArg (coeff (Finsupp.single a 1)) h2
  refine le_trans (by simpa [Nat.card_eq_fintype_card] using step Finset.univ) (Ideal.height_mono fun h hh => ?_)
  obtain ⟨r, hr⟩ := expands ht h
  have kill : ∀ f : MvPowerSeries σ R →+* MvPowerSeries σ R, (∀ i, f (X i - C (t i)) = 0) → f (h - C r) = 0 := fun f hf =>
    RingHom.mem_ker.1 ((Ideal.span_le.2 (Set.range_subset_iff.2 fun i => RingHom.mem_ker.2 (hf i))) hr)
  have hr0 : r = 0 := by
    have := kill (φ Finset.univ).toRingHom fun i => by simp [hφ, hc]
    have hh' : φ Finset.univ h = 0 := hh
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [map_sub, hh', zero_sub, neg_eq_zero] at this
    simpa using congrArg constantCoeff (show (C r : MvPowerSeries σ R) = 0 by simpa [hc] using this)
  have : y (h - C r) = 0 := RingHom.mem_ker.1 ((Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
    RingHom.mem_ker.2 (by rw [map_sub, hyt, sub_self]))) hr)
  rw [hr0, map_zero, sub_zero] at this
  exact RingHom.mem_ker.2 this
end

section
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] (E : ArtinSoluble.L.PField p)

set_option synthInstance.maxHeartbeats 400000 in
theorem isIntegrallyClosed_ints : IsIntegrallyClosed (IntegerSubring₂ E) := by
  have : ValuationRing (IntegerSubring₂ E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    simp only [DomainFamilyAlgebra.dvd_iff]; exact le_total _ _⟩
  infer_instance
end
end ArtinAllFieldsProofs.FiniteAlgebraDilation
