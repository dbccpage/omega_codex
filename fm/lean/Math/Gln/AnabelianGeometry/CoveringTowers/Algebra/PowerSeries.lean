import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularLocal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.RegularLocal

open IsLocalRing MvPowerSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] (σ : Type*) [Fintype σ]

omit [Fintype σ] in
theorem mem_span_X_iff (s : Finset σ) (φ : MvPowerSeries σ R) :
    φ ∈ Ideal.span (X '' s) ↔ ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i = 0) → coeff m φ = 0 := by
  classical
  refine ⟨fun h m hm => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 h
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => X_dvd_iff.1 (Dvd.intro_left _ rfl) m (hm i hi)
  induction s using Finset.induction_on generalizing φ with
  | empty => simpa [MvPowerSeries.ext_iff] using h
  | insert i s _ ih =>
    obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPowerSeries σ R, ∀ m, coeff m ψ = if m i = 0 then coeff m φ else 0 :=
      ⟨fun m => if m i = 0 then coeff m φ else 0, fun _ => rfl⟩
    obtain ⟨c, hc⟩ : X i ∣ φ - ψ := X_dvd_iff.2 fun m hm => by simp [hψ, hm]
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert]
    refine ⟨c, ψ, ih ψ fun m hm => ?_, by linear_combination hc⟩
    rw [hψ, ite_eq_right_iff]
    exact fun hi => h m (by simpa [hi] using hm)

variable (R) in
theorem span_X_eq_ker_constantCoeff :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) = RingHom.ker constantCoeff := by
  ext φ
  rw [← Set.image_univ, ← Finset.coe_univ, mem_span_X_iff]
  refine ⟨fun h => h 0 (by simp), fun h m hm => ?_⟩
  obtain rfl : m = 0 := Finsupp.ext (by simpa using hm)
  exact h

variable (R) in
omit [Fintype σ] in
theorem isRegularFamily_X : IsRegularFamily (MvPowerSeries σ R) (X : σ → MvPowerSeries σ R) := by
  refine isRegularFamily_self_iff.2 fun s i hi φ h => ?_
  rw [mem_span_X_iff] at h ⊢
  intro m hm
  have := h (Finsupp.single i 1 + m) fun j hj => by simp [hm j hj, ne_of_mem_of_not_mem hj hi]
  rwa [X, coeff_add_monomial_mul, one_mul] at this

theorem isRegularSystem_mvPowerSeries [IsLocalRing R] [IsNoetherianRing R] {x : ι → R}
    (h : IsRegularSystem x) :
    IsRegularSystem (Sum.elim (fun i => C (x i)) X : ι ⊕ σ → MvPowerSeries σ R) :=
  .sumElim (f := constantCoeff) (by simpa using h) (fun a => ⟨C a, constantCoeff_C a⟩)
    (span_X_eq_ker_constantCoeff R σ) (isRegularFamily_X R σ)

variable (R) in
theorem mvPowerSeries [IsRegularLocalRing R] : IsRegularLocalRing (MvPowerSeries σ R) :=
  have ⟨_, _, h⟩ := exists_isRegularSystem R
  (isRegularSystem_mvPowerSeries σ h).isRegularLocalRing

theorem isRegularSystem_X (K : Type*) [Field K] : IsRegularSystem (X : σ → MvPowerSeries σ K) :=
  (isRegularFamily_X K σ).isRegularSystem <| (span_X_eq_ker_constantCoeff K σ).trans <|
    ker_eq_maximalIdeal _ fun a => ⟨C a, constantCoeff_C a⟩

theorem isRegularSystem_uniformizer [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
    (h : Irreducible ϖ) :
    IsRegularSystem fun i : Option σ => (i.elim (C ϖ) X : MvPowerSeries σ R) := by
  have : IsRegularSystem fun _ : Unit => ϖ :=
    ⟨by simp [h.maximalIdeal_eq], by simp [IsDiscreteValuationRing.ringKrullDim_eq_one]⟩
  convert (isRegularSystem_mvPowerSeries σ this).comp_equiv
    ((Equiv.optionEquivSumPUnit σ).trans (Equiv.sumComm _ _)) using 1
  funext i
  cases i <;> rfl

end MainClauses.AnabelianReciprocity.Tower.RegularLocal
