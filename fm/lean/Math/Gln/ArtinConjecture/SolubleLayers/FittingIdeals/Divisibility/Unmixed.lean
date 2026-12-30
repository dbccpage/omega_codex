import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Krull
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {R S A G H : Type} [CommRing R] [CommRing S] [CommRing A] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] {p : ℕ}

variable (R) in
def Unmixed : Prop :=
  ∀ q : Ideal R, q.IsPrime → ∀ z : R, z ≠ 0 → (∀ a ∈ q, a * z = 0) → ringKrullDim (R ⧸ q) = ringKrullDim R

theorem Unmixed.of_isDomain [IsDomain R] : Unmixed R := by
  intro q _ z hz h
  obtain rfl : q = ⊥ := eq_bot_iff.2 fun a ha => (mul_eq_zero.1 (h a ha)).resolve_right hz
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)

theorem Unmixed.of_free [Algebra R S] [Module.Finite R S] [Module.Free R S] [Nontrivial A] (e : A ≃+* S)
    (h : Unmixed R) : Unmixed A ∧ ringKrullDim A = ringKrullDim R := by
  let _ : Algebra R A := (e.symm.toRingHom.comp (algebraMap R S)).toAlgebra
  let e' : S ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Module.Finite R A := .equiv e'.toLinearEquiv
  have : Module.Free R A := .of_equiv e'.toLinearEquiv
  have hi : (algebraMap R A).IsIntegral := Algebra.IsIntegral.isIntegral
  have hd := CA.ringKrullDim_eq_of_isIntegral _ hi (FaithfulSMul.algebraMap_injective R A)
  refine ⟨fun q _ z hz hq => ?_, hd⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hz
  rw [hd, CA.ringKrullDim_eq_of_isIntegral _ (hi.quotient (I := q)) Ideal.quotientMap_injective]
  refine h _ inferInstance _ hφ fun a ha => ?_
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, hq _ ha, map_zero]

theorem Unmixed.weierstrass [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (h : Unmixed R) (Φ : S ≃+* PowerSeries R) {θ : S} (hθ : (Φ θ).map (residue R) ≠ 0) {q : Ideal S}
    [q.IsPrime] (hq : θ ∈ q) (hk : Kills θ q) : ringKrullDim S = ringKrullDim (S ⧸ q) + 1 := by
  obtain ⟨f, v, hf⟩ := PowerSeries.exists_isWeierstrassFactorization hθ
  have := hf.isDistinguishedAt.monic.free_quotient
  have := hf.isDistinguishedAt.monic.finite_quotient
  obtain ⟨z, hz, hk⟩ := hk
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at hz
  have : Nontrivial (S ⧸ Ideal.span {θ}) := ⟨_, _, hz⟩
  have hle : Ideal.span {θ} ≤ q := (Ideal.span_singleton_le_iff_mem _).2 hq
  obtain ⟨h1, h2⟩ := h.of_free ((Ideal.quotientEquiv (Ideal.span {θ}) (Ideal.span {Φ θ}) Φ
    (by simp [Ideal.map_span])).trans hf.algEquivQuotient.symm.toRingEquiv)
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle),
    h1 _ (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])) _ hz, h2,
    ringKrullDim_eq_of_ringEquiv Φ]
  · simpa using CA.ringKrullDim_mvPowerSeries (R := R) Unit
  · intro a ha
    obtain ⟨a, ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (hk a ha')

theorem of_sub_one_mem [IsFiniteZpModule p G] [PComplete p A] [IsLocalRing A] (g : G) :
    of A g - 1 ∈ maximalIdeal (Iwasawa A G) := fun h => by simpa using h.map (aug A G)

variable [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

variable (p ι) in
theorem dense_basis : Dense (Subgroup.closure (Set.range fun i : ι =>
    Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ_[p])) : Set (Multiplicative (ι → ℤ_[p]))) := by
  have h : DenseRange fun n : ι → ℕ => Multiplicative.ofAdd fun i => (n i : ℤ_[p]) :=
    DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p)
  refine Dense.mono ?_ h
  rintro _ ⟨n, rfl⟩
  have : (fun i => (n i : ℤ_[p])) = ∑ i, n i • (Pi.single i 1 : ι → ℤ_[p]) := by
    ext i; simp [Pi.single_apply]
  simp only [this, ofAdd_sum, ofAdd_nsmul]
  exact prod_mem fun i _ => pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

theorem exists_split [IsFiniteZpModule p G] (π : G →ₜ* Multiplicative (ι → ℤ_[p])) (g : ι → G)
    (hg : ∀ i, π (g i) = .ofAdd (Pi.single i 1)) :
    ∃ (N : Subgroup G) (_ : IsFiniteZpModule p N) (e : G ≃ₜ* N × Multiplicative (ι → ℤ_[p])),
      (∀ x, (e x).2 = π x) ∧ ∀ x, x ∈ N ↔ π x = 1 := by
  have hfree : IsFreeFamily p g := fun i =>
    ⟨⟨⟨⟨fun x => .ofAdd ((π x).toAdd i), by simp⟩, by simp⟩,
      continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp π.continuous))⟩,
      show Multiplicative.ofAdd ((π (g i)).toAdd i) = _ by simp [hg],
      fun j hj => show Multiplicative.ofAdd ((π (g j)).toAdd i) = _ by simp [hg, hj]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Multiplicative (ι → ℤ_[p]) →ₜ* G, ∀ i, σ (.ofAdd (Pi.single i 1)) = g i := by
    obtain ⟨N, _, e, -, he⟩ := hfree.exists_equiv
    exact ⟨(e.symm : N × Multiplicative (ι → ℤ_[p]) →ₜ* G).comp (.inr _ _), fun i => e.symm_apply_eq.2 (he i).symm⟩
  have hπσ : ∀ x, π (σ x) = x := congrFun <| Continuous.ext_on (dense_basis p ι) (π.comp σ).continuous
    continuous_id (MonoidHom.eqOn_closure (f := (π.comp σ).toMonoidHom) (g := .id _) (by
      rintro _ ⟨i, rfl⟩; exact (congrArg π (hσ i)).trans (hg i)))
  refine ⟨π.toMonoidHom.ker, IsFiniteZpModule.subgroup _ (isClosed_eq π.continuous continuous_const),
    { toFun x := (⟨x / σ (π x), by simp [hπσ]⟩, π x)
      invFun x := x.1.1 * σ x.2
      left_inv x := by simp
      right_inv x := by
        have : π x.1.1 = 1 := x.1.2
        simp [this, hπσ]
        rfl
      map_mul' x y := Prod.ext (Subtype.ext (show x * y / σ (π (x * y)) = x / σ (π x) * (y / σ (π y)) by
        simp [mul_div_mul_comm])) (map_mul π x y)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl, fun _ => Iff.rfl⟩

variable [IsNoetherianRing A] [IsLocalRing A] [PComplete p A] [IsDomain A] [IsFiniteZpModule p G]

variable (A) in
theorem unmixed_iwasawa {n : ℕ} (e : G ≃ₜ* CommGroup.torsion G × Multiplicative (Fin n → ℤ_[p])) :
    Unmixed (Iwasawa A G) ∧ ringKrullDim (Iwasawa A G) = ringKrullDim A + n := by
  have : IsFiniteZpModule p (CommGroup.torsion G) := .subgroup _ inferInstance
  let e' : G ≃ₜ* Multiplicative (Fin n → ℤ_[p]) × CommGroup.torsion G :=
    e.trans ⟨MulEquiv.prodComm, continuous_swap, continuous_swap⟩
  have h := (Unmixed.of_isDomain (R := Iwasawa A (Multiplicative (Fin n → ℤ_[p])))).of_free
    (((pushEquiv A e').trans (prodEquiv A _ _)).toRingEquiv.trans
      (AlgEquiv.ofBijective _ toGroupRing_bijective).toRingEquiv)
  rwa [ringKrullDim_eq_of_ringEquiv (coords A (.refl (Multiplicative (Fin n → ℤ_[p])))).toRingEquiv,
    CA.ringKrullDim_mvPowerSeries, Fintype.card_fin] at h

theorem exists_primitive_form (π : G →ₜ* Multiplicative ℤ_[p]) (h : ∃ g, π g ≠ 1) :
    ∃ (π' : G →ₜ* Multiplicative (Unit → ℤ_[p])) (g : G), π' g = .ofAdd 1 ∧ ∀ x, π' x = 1 ↔ π x = 1 := by
  have hc : Continuous fun x => (π x).toAdd := continuous_toAdd.comp π.continuous
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have hg' : ∀ x, ‖(π x).toAdd‖ ≤ ‖(π g).toAdd‖ := fun x => hg (Set.mem_univ x)
  have h0 : (π g).toAdd ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := h
    exact hx (norm_le_zero_iff.1 ((hg' x).trans (by rw [h0, norm_zero])))
  have hn : ∀ x, ‖(((π x).toAdd : ℤ_[p]) : ℚ_[p]) / ((π g).toAdd : ℤ_[p])‖ ≤ 1 := fun x => by
    rw [norm_div]; exact div_le_one_of_le₀ (hg' x) (norm_nonneg _)
  obtain ⟨f, hf, hf'⟩ : ∃ f : G → ℤ_[p], Continuous f ∧ ∀ x, f x * (π g).toAdd = (π x).toAdd :=
    ⟨fun x => ⟨_, hn x⟩, ((continuous_subtype_val.comp hc).div_const _).subtype_mk hn,
      fun x => Subtype.ext (div_mul_cancel₀ _ (PadicInt.coe_ne_zero.2 h0))⟩
  have key : ∀ x a, Multiplicative.ofAdd (fun _ : Unit => f x) = .ofAdd (fun _ => a) ↔
      (π x).toAdd = a * (π g).toAdd := fun x a => by
    rw [← hf' x, mul_left_inj' h0]; simp [funext_iff]
  exact ⟨⟨MonoidHom.mk' (fun x => .ofAdd fun _ => f x) fun x y => (key _ (f x + f y)).2 (by
    simp [add_mul, hf']), continuous_ofAdd.comp (continuous_pi fun _ => hf)⟩, g, (key g 1).2 (by simp),
    fun x => (key x 0).trans (by simp)⟩

variable [IsAdicComplete (maximalIdeal A) A]
include p

theorem dim_of_kills {θ : Iwasawa A G} (hθ : IsPrimitive θ) {q : Ideal (Iwasawa A G)} [q.IsPrime]
    (hq : θ ∈ q) (hk : Kills θ q) : ringKrullDim (Iwasawa A G) = ringKrullDim (Iwasawa A G ⧸ q) + 1 := by
  have : PComplete p (ResidueField A) := .of_isNilpotent ⟨1, by
    rw [pow_one, ← map_natCast (residue A)]
    exact (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A)⟩
  obtain ⟨π₀, h0⟩ := (isPrimitive_iff_exists (p := p)).1 hθ
  rw [← push_mapCoeff, Ne, ← RingHom.mem_ker, ker_push (p := p)] at h0
  obtain ⟨π, g, hg, hπ⟩ := exists_primitive_form π₀ (by
    by_contra! h
    simp only [h, Set.setOf_true, ← ker_aug (p := p), RingHom.mem_ker, aug_mapCoeff] at h0
    exact h0 ((residue_eq_zero_iff _).2 fun hu =>
      le_maximalIdeal_of_isPrime q hq ((isUnit_iff (p := p) θ).2 hu)))
  simp only [← hπ] at h0
  rw [← ker_push (p := p), RingHom.mem_ker, push_mapCoeff] at h0
  obtain ⟨N, _, e, he, -⟩ := exists_split π (fun _ => g) fun _ => hg
  obtain ⟨n, e', -⟩ := IsFiniteZpModule.exists_equiv (p := p) N
  let Ψ := (pushEquiv A e).trans (prodEquiv A N (Multiplicative (Unit → ℤ_[p])))
  have hΨ : (push A π).toRingHom = (mapCoeff _ (aug A N).toRingHom).comp Ψ.toRingEquiv.toRingHom :=
    ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
      (fun x => by simpa using of_sub_one_mem (A := A) (π x))
      (fun a => by simp [Iwasawa.algebraMap_apply (R := A) (A := Iwasawa A N)]) fun x => by simp [Ψ, he]
  refine (unmixed_iwasawa A e').1.weierstrass
    (Ψ.toRingEquiv.trans (coords (Iwasawa A N) (.refl (Multiplicative (Unit → ℤ_[p])))).toRingEquiv)
    (fun h => h0 ?_) hq hk
  rw [show push A π θ = mapCoeff _ (aug A N).toRingHom (Ψ θ) from congr($hΨ θ), mapCoeff_mapCoeff]
  apply (coords (ResidueField A) (.refl (Multiplicative (Unit → ℤ_[p])))).injective
  rw [coords_mapCoeff, map_zero]
  refine MvPowerSeries.ext fun i => (residue_eq_zero_iff _).2 fun hu => ?_
  exact (residue_eq_zero_iff _).1 (congrArg (MvPowerSeries.coeff i) h) ((isUnit_iff (p := p) _).2 hu)

end ArtinSoluble.R.Divides
