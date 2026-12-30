import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.PowerSeriesEvaluation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open IsLocalRing ArtinSoluble ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP

section
variable {p : ℕ} {O : Type} [CommRing O] [IsScal p O] (E : Scal O)

theorem prime_mem_maximalIdeal_coeffRing : (p : E.Λ) ∈ maximalIdeal E.Λ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (algebraMap O E.Λ (p : O)) := by rwa [map_natCast]
  have := isUnit_of_map_unit (algebraMap O E.Λ) _ hu'
  exact ((IsLocalRing.mem_maximalIdeal _).mp (IsScal.p_mem (p := p) (O := O))) this

omit [IsScal p O] in
theorem residueMap_algebraMap (R : ArtinLocalAlgebra E.κ) (x : E.Λ) : R.r (algebraMap E.Λ R.S x) = algebraMap E.Λ E.κ x := by
  rw [IsScalarTower.algebraMap_apply E.Λ E.κ R.S, R.r.commutes]; rfl

theorem bExistsChar [Fact p.Prime] (R : ArtinLocalAlgebra E.κ) (t : R.S) (ν : E.Λ) (hν : ν - 1 ∈ maximalIdeal E.Λ)
    (ht : R.r t = algebraMap E.Λ E.κ ν) :
    ∃ β : Multiplicative ℤ_[p] →* R.S, β (Multiplicative.ofAdd 1) = t ∧
      ∀ {T : Type} [TopologicalSpace T] (φ : T → Multiplicative ℤ_[p]), Continuous φ →
        IsCont E.Λ (fun c => β (φ c)) := by
  have hνu : IsUnit ν := by
    have := bIsUnit_add_mem isUnit_one hν
    rwa [add_sub_cancel] at this
  obtain ⟨w, hw⟩ := hνu
  set n : R.S := t * algebraMap E.Λ R.S ↑w⁻¹ - 1 with harderNarasimhan_def
  have hn0 : R.r n = 0 := by
    rw [harderNarasimhan_def, map_sub, map_mul, ht, residueMap_algebraMap, map_one, ← map_mul, ← hw, Units.mul_inv, map_one, sub_self]
  obtain ⟨N0, hN0⟩ := bNil_mem (isNilpotent_maximalIdeal_artinian R) ((residueMap_eq_zero_iff₂ R).mp hn0)
  have hn : n ^ (N0 + 2) = 0 := by rw [pow_add, hN0, zero_mul]
  let b' : PowerSeries E.Λ := PowerSeries.C (R := E.Λ) ν * (1 + PowerSeries.X)
  have hb' : b' - 1 ∈ maximalIdeal (PowerSeries E.Λ) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff (b' - 1) = ν - 1 := by simp [b']
    rw [this]
    exact (IsLocalRing.mem_maximalIdeal _).mp hν
  have hp : (p : PowerSeries E.Λ) ∈ maximalIdeal (PowerSeries E.Λ) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact (IsLocalRing.mem_maximalIdeal _).mp (prime_mem_maximalIdeal_coeffRing (p := p) E)
  have hfree : IsFreeFamily p (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p])) :=
    fun _ => ⟨ContinuousMonoidHom.id _, rfl, fun j hj => (hj (Subsingleton.elim _ _)).elim⟩
  obtain ⟨χ', hχ', -, h1⟩ := hfree.exists_char (maximalIdeal (PowerSeries E.Λ)) hp (fun _ => b') (fun _ => hb')
  refine ⟨((bEv n N0 hn).toMonoidHom.comp (Units.coeHom _)).comp χ', ?_, fun φ hφ => bIsCont_ev n N0 hn χ' hχ' φ hφ⟩
  show bEv n N0 hn (χ' (Multiplicative.ofAdd 1) : PowerSeries E.Λ) = t
  rw [h1 (), map_mul, bEv_C, map_add, map_one, bEv_X, harderNarasimhan_def, add_sub_cancel, ← hw]
  rw [mul_comm t, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

end

theorem bIsCont_mul {Λ T A : Type} [CommRing Λ] [TopologicalSpace T] [CommRing A] [Algebra Λ A]
    {f g : T → A} (hf : IsCont Λ f) (hg : IsCont Λ g) : IsCont Λ (fun c => f c * g c) := by
  unfold IsCont at hf hg ⊢
  obtain ⟨N₁, hN₁, m₁, k₁⟩ := hf
  obtain ⟨N₂, hN₂, m₂, k₂⟩ := hg
  have key : ∀ (m : ℕ) {P P' : Submodule Λ A} {x y : A}, x ∈ Ring.jacobson Λ ^ m • P → y ∈ P' →
      x * y ∈ Ring.jacobson Λ ^ m • (P * P') := by
    intro m P P' x y hx hy
    refine Submodule.smul_induction_on hx (fun r hr n hn => ?_) (fun a b ha hb => ?_)
    · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (Submodule.mul_mem_mul hn hy)
    · rw [add_mul]; exact Submodule.add_mem _ ha hb
  refine ⟨N₁ * N₂, hN₁.mul hN₂, fun c => Submodule.mul_mem_mul (m₁ c) (m₂ c), fun m c => ?_⟩
  filter_upwards [k₁ m c, k₂ m c] with c' h1 h2
  have e : f c' * g c' - f c * g c = (f c' - f c) * g c' + (g c' - g c) * f c := by ring
  rw [e]
  refine Submodule.add_mem _ (key m h1 (m₂ c')) ?_
  have := key m h2 (m₁ c)
  rwa [mul_comm N₂ N₁] at this

theorem bIsCont_chi {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] (E : Scal O) (R : ArtinLocalAlgebra E.κ)
    {G T : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [TopologicalSpace T]
    (χ : G →* Oˣ) (hχ : ∀ g, (χ g : O) - 1 ∈ maximalIdeal O) (φ : T → G) (hφ : Continuous φ) :
    IsCont E.Λ (fun c => algebraMap O R.S (χ (φ c) : O)) := by
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup (p := p)
  have hA := Iwasawa.AdicCont.of_sub_one_mem (p := p) (IsScal.p_mem (p := p) (O := O)) hχ
  have hsm : ∀ x : O, algebraMap O R.S x = algebraMap O E.Λ x • (1 : R.S) := by
    intro x; rw [IsScalarTower.algebraMap_apply O E.Λ R.S, Algebra.algebraMap_eq_smul_one]
  unfold IsCont
  refine ⟨Submodule.span E.Λ {1}, Submodule.fg_span_singleton 1, fun c => ?_, fun m c => ?_⟩
  · show algebraMap O R.S (χ (φ c) : O) ∈ _
    rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  · obtain ⟨U, hU⟩ := hA m
    have hopen : IsOpen {c' | φ c' * (φ c)⁻¹ ∈ (U : Set G)} :=
      U.isOpen.preimage (hφ.mul continuous_const)
    filter_upwards [hopen.mem_nhds (by simp)] with c' hc'
    have e : (χ (φ c') : O) - χ (φ c) = (χ (φ c) : O) * ((χ (φ c' * (φ c)⁻¹) : O) - 1) := by
      rw [map_mul, map_inv, Units.val_mul]
      linear_combination (-(χ (φ c') : O)) * Units.mul_inv (χ (φ c))
    have hm : (χ (φ c) : O) * ((χ (φ c' * (φ c)⁻¹) : O) - 1) ∈ maximalIdeal O ^ m :=
      Ideal.mul_mem_left _ _ (hU _ hc')
    have hm' : algebraMap O E.Λ ((χ (φ c) : O) * ((χ (φ c' * (φ c)⁻¹) : O) - 1)) ∈ maximalIdeal E.Λ ^ m := by
      have h1 := Ideal.mem_map_of_mem (algebraMap O E.Λ) hm
      rw [Ideal.map_pow] at h1
      refine Ideal.pow_right_mono ?_ m h1
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact map_nonunit (algebraMap O E.Λ) x hx
    show algebraMap O R.S (χ (φ c') : O) - algebraMap O R.S (χ (φ c) : O) ∈ _
    rw [← map_sub, e, hsm, ringJacobson_eq_maximalIdeal]
    exact Submodule.smul_mem_smul hm' (Submodule.mem_span_singleton_self 1)

end ArtinAllFieldsProofs.KuranishiAtP
