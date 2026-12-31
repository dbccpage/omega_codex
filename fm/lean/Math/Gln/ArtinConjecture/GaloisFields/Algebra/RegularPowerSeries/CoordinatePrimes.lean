import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.CommutativeRings.PowerSeriesNoetherian
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing
namespace ArtinGaloisProofs.F8A_setup

section Gen
variable {σ R : Type*} [CommRing R]

lemma mem_span_X_of_coeff (S : Finset σ) (p : MvPowerSeries σ R)
    (h : ∀ d : σ →₀ ℕ, (∀ v ∈ S, d v = 0) → coeff d p = 0) :
    p ∈ Ideal.span ((fun v => (X v : MvPowerSeries σ R)) '' (S : Set σ)) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    have : p = 0 := by ext d; simpa using h d (by simp)
    simp [this]
  | insert v S hv ih =>
    let p0 : MvPowerSeries σ R := fun d => if d v = 0 then coeff d p else 0
    have hp0 : ∀ d, coeff d p0 = if d v = 0 then coeff d p else 0 := fun d => rfl
    have h1 : p0 ∈ Ideal.span ((fun v => (X v : MvPowerSeries σ R)) '' (S : Set σ)) := by
      apply ih
      intro d hd
      rw [hp0]
      split_ifs with h0
      · exact h d (by
          intro w hw
          rw [Finset.mem_insert] at hw
          rcases hw with rfl | hw
          · exact h0
          · exact hd w hw)
      · rfl
    have h2 : (X v : MvPowerSeries σ R) ∣ p - p0 := by
      rw [X_dvd_iff]
      intro d hd
      simp [hp0, hd]
    obtain ⟨c, hc⟩ := h2
    have : p = p0 + X v * c := by rw [← hc]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.span_mono ?_ h1) (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
    · apply Set.image_mono
      intro x hx
      simp [hx]
    · exact ⟨v, by simp, rfl⟩

lemma sub_rename_killCompl_mem [Fintype σ] {τ : Type*} (e : τ ↪ σ) (p : MvPowerSeries σ R) :
    p - rename e (killCompl e p) ∈
      Ideal.span ((fun v => (X v : MvPowerSeries σ R)) '' {v | v ∉ Set.range e}) := by
  classical
  have := mem_span_X_of_coeff (Finset.univ.filter (fun v => v ∉ Set.range e))
    (p - rename e (killCompl e p)) (by
      intro d hd
      have hs : d ∈ Set.range (Finsupp.embDomain e) := by
        rw [Finsupp.mem_range_embDomain_iff]
        intro v hv
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hv) (hd v (by simpa using hne))
      obtain ⟨x, rfl⟩ := hs
      simp [coeff_embDomain_rename, coeff_killCompl])
  simpa using this

end Gen

section Nice
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def coordinatePrime (V : Finset σ) : Ideal (MvPowerSeries σ O) :=
  (maximalIdeal O).map (C : O →+* MvPowerSeries σ O) ⊔ Ideal.span ((fun v => X v) '' (V : Set σ))

instance mvPowerSeries_isDomain {τ R : Type*} [CommRing R] [IsDomain R] : IsDomain (MvPowerSeries τ R) :=
  NoZeroDivisors.to_isDomain _

def complEmbedding (V : Finset σ) : {v // v ∉ V} ↪ σ := Function.Embedding.subtype _

lemma ker_killCompl (V : Finset σ) :
    RingHom.ker (killCompl (R := O) (complEmbedding V)) = Ideal.span ((fun v => X v) '' (V : Set σ)) := by
  apply le_antisymm
  · intro x hx
    have h := sub_rename_killCompl_mem (complEmbedding V) x
    rw [RingHom.mem_ker] at hx
    have hx' : (killCompl (R := O) (complEmbedding V)) x = 0 := hx
    rw [hx', map_zero, sub_zero] at h
    convert h using 3
    ext v
    simp [complEmbedding]
  · rw [Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact killCompl_X_eq_zero (by simpa [complEmbedding] using hv)

lemma killCompl_C_ne (V : Finset σ) {r : O} (hr : r ≠ 0) :
    killCompl (R := O) (complEmbedding V) (C r) ≠ 0 := by
  rw [killCompl_C]
  intro h
  exact hr (by simpa using congrArg (constantCoeff) h)

lemma span_X_isPrime (V : Finset σ) :
    (Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ))).IsPrime := by
  rw [← ker_killCompl]
  exact RingHom.ker_isPrime _

lemma X_notMem_span (V : Finset σ) {v : σ} (hv : v ∉ V) :
    (X v : MvPowerSeries σ O) ∉ Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ)) := by
  rw [← ker_killCompl, RingHom.mem_ker]
  have : (X v : MvPowerSeries σ O) = X ((complEmbedding V) ⟨v, hv⟩) := rfl
  rw [this, killCompl_X]
  intro h
  simpa using congrArg (coeff (Finsupp.single (⟨v, hv⟩ : {v // v ∉ V}) 1)) h

lemma height_span_X (V : Finset σ) :
    ((V.card : ℕ) : ℕ∞) ≤ (Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ))).height := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    haveI := span_X_isPrime (O := O) S
    haveI := span_X_isPrime (O := O) (insert v S)
    have hlt : Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' (S : Set σ)) <
        Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' ((insert v S : Finset σ) : Set σ)) := by
      refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) fun h => ?_
      apply X_notMem_span (O := O) S hv
      rw [h]
      exact Ideal.subset_span ⟨v, by simp, rfl⟩
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Finset.card_insert_of_notMem hv]
    push_cast
    exact le_trans (add_le_add_left ih 1) (by simpa using this)
end Nice

section Nice2
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def residueKillVariables (V : Finset σ) : MvPowerSeries σ O →+* MvPowerSeries {v // v ∉ V} (ResidueField O) :=
  (MvPowerSeries.map (residue O)).comp (killCompl (R := O) (complEmbedding V)).toRingHom

lemma exists_unif : ∃ ϖ : O, ϖ ≠ 0 ∧ maximalIdeal O = Ideal.span {ϖ} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ⟨ϖ, hϖ.ne_zero, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ⟩

lemma ker_residueKillVariables (V : Finset σ) : RingHom.ker (residueKillVariables (O := O) V) = coordinatePrime V := by
  obtain ⟨ϖ, -, hm⟩ := exists_unif (O := O)
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    set z := killCompl (R := O) (complEmbedding V) x with hzdef
    have hz : ∀ d, coeff d z ∈ maximalIdeal O := by
      intro d
      have := congrArg (coeff d) hx
      rw [← residue_eq_zero_iff]
      simpa [residueKillVariables, hzdef, coeff_map] using this
    choose w hw using fun d => (Ideal.mem_span_singleton'.1 (hm ▸ hz d))
    let W : MvPowerSeries {v // v ∉ V} O := w
    have hzw : z = C ϖ * W := by
      ext d
      rw [coeff_C_mul, ← hw d, mul_comm]
      rfl
    have h1 := sub_rename_killCompl_mem (complEmbedding V) x
    have hx2 : x = (x - rename (complEmbedding V) z) + C ϖ * rename (complEmbedding V) W := by
      rw [hzw, map_mul, rename_C]
      ring
    rw [hx2]
    refine Ideal.add_mem _ (Ideal.mem_sup_right ?_)
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)))
    · convert h1 using 3
      ext v
      simp [complEmbedding]
    · rw [hm]
      exact Ideal.mem_span_singleton_self ϖ
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simp [residueKillVariables, residue_eq_zero_iff, hr]
    · rw [Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [residueKillVariables, killCompl_X_eq_zero (e := complEmbedding V) (t := v) (by simpa [complEmbedding] using hv)]

instance niceP_isPrime (V : Finset σ) : (coordinatePrime (O := O) V).IsPrime := by
  rw [← ker_residueKillVariables]
  exact RingHom.ker_isPrime _

lemma card_succ_le_height_coordinatePrime (V : Finset σ) : (((V.card + 1 : ℕ)) : ℕ∞) ≤ (coordinatePrime (O := O) V).height := by
  obtain ⟨ϖ, hϖ, hm⟩ := exists_unif (O := O)
  haveI := span_X_isPrime (O := O) V
  have hC : (C ϖ : MvPowerSeries σ O) ∈ coordinatePrime V :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (by rw [hm]; exact Ideal.mem_span_singleton_self ϖ))
  have hlt : Ideal.span ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ)) < coordinatePrime V := by
    refine lt_of_le_of_ne le_sup_right fun h => ?_
    rw [← h, ← ker_killCompl, RingHom.mem_ker] at hC
    exact killCompl_C_ne V hϖ hC
  have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  push_cast
  exact le_trans (add_le_add_left (height_span_X V) 1) this

lemma coordinatePrime_eq_span (V : Finset σ) {ϖ : O} (hm : maximalIdeal O = Ideal.span {ϖ}) :
    coordinatePrime (O := O) V = Ideal.span (insert (C ϖ) ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ))) := by
  rw [coordinatePrime, hm, Ideal.map_span, Set.image_singleton, ← Ideal.span_union, Set.insert_eq]

lemma spanFinrank_coordinatePrime_le (V : Finset σ) :
    (maximalIdeal (Localization.AtPrime (coordinatePrime (O := O) V))).spanFinrank ≤ V.card + 1 := by
  obtain ⟨ϖ, -, hm⟩ := exists_unif (O := O)
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  have hfin : (insert (C ϖ) ((fun v => (X v : MvPowerSeries σ O)) '' (V : Set σ))).Finite :=
    ((V.finite_toSet.image _).insert _)
  have key : ∀ (P : Ideal (MvPowerSeries σ O)) (S : Set (MvPowerSeries σ O)), P = Ideal.span S →
      S.Finite → (P.map (algebraMap _ (Localization.AtPrime (coordinatePrime (O := O) V)))).spanFinrank ≤ S.ncard := by
    intro P S hP hS
    rw [hP, Ideal.map_span]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hS.image _)).trans (Set.ncard_image_le hS)
  refine (key _ _ (coordinatePrime_eq_span V hm) hfin).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  have := Set.ncard_image_le (f := fun v => (X v : MvPowerSeries σ O)) V.finite_toSet
  rw [Set.ncard_coe_finset] at this
  omega

theorem isRegularLocalRing_coordinatePrime (V : Finset σ) :
    IsRegularLocalRing (Localization.AtPrime (coordinatePrime (O := O) V)) := by
  haveI : IsNoetherianRing (MvPowerSeries σ O) := MvPowerSeries.isNoetherianRing_of_finite
  haveI : IsNoetherianRing (Localization.AtPrime (coordinatePrime (O := O) V)) :=
    IsLocalization.isNoetherianRing (coordinatePrime (O := O) V).primeCompl _ inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (coordinatePrime (O := O) V)
    (Localization.AtPrime (coordinatePrime (O := O) V))]
  have h1 := spanFinrank_coordinatePrime_le (O := O) V
  have h2 := card_succ_le_height_coordinatePrime (O := O) V
  have h3 : ((((maximalIdeal (Localization.AtPrime (coordinatePrime (O := O) V))).spanFinrank : ℕ) : ℕ∞)) ≤
      (coordinatePrime (O := O) V).height := le_trans (by exact_mod_cast h1) h2
  exact_mod_cast h3
end Nice2
end ArtinGaloisProofs.F8A_setup
