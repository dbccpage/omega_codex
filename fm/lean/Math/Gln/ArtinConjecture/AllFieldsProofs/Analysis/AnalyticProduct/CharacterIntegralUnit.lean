import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.CentralActionLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFieldsProofs.DistributionProduct.ProdKap
open ArtinAllFields ArtinAllFields.EF.Op

section
variable {X Q R W : Type} [TopologicalSpace X] [CompactSpace X] [CommRing R] [AddCommGroup W] [Module R W] [Fintype Q]

theorem integ_eq_sum {μ : Set X → R} (d : Kron.IsDist .univ μ) {π : X → Q} (l : IsLocallyConstant π) (g : Q → W) :
    Cx.integ μ (g ∘ π) = ∑ q, μ (π ⁻¹' {q}) • g q := by
  rw [Cx.integ, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image g) ?_, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ.image g) (by simp)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have e : (g ∘ π) ⁻¹' {w} = ⋃ q ∈ Finset.univ.filter (fun q => g q = w), π ⁻¹' {q} := by ext; simp
    rw [e, d.biUnion (U := fun q => π ⁻¹' {q}) (fun q _ => ⟨((l.isClopen_fiber q).1).isCompact, (l.isClopen_fiber q).2, Set.subset_univ _⟩)
      (fun a _ b _ ne => (Set.disjoint_singleton.2 ne).preimage π), Finset.sum_smul]
    exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]
  · intro w hw
    by_contra n
    refine hw ?_
    show μ ((g ∘ π) ⁻¹' {w}) • w = 0
    rw [show (g ∘ π) ⁻¹' {w} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨π x, Finset.mem_univ _, hx⟩))]
    simp [d.empty]

end

theorem isUnit_adic {X B : Type} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [CommRing B] {I : Ideal B} [IsAdicComplete I B]
    {κ : Set X → B} (h : IsUnitDist κ) (χ : X →* B) (smooth : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ χ)) : IsUnit (adic I κ χ) := by
  obtain ⟨κ', d', inv⟩ := h.inv
  have c : IsCont I χ := ⟨HasCompactSupport.of_compactSpace _, smooth⟩
  suffices e : Ideal.Quotient.mk (I ^ 1) (adic I κ χ * adic I κ' χ) = 1 by
    rw [← map_one (Ideal.Quotient.mk (I ^ 1)), Ideal.Quotient.eq, pow_one] at e
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
    rw [mul_one, sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left this
  rw [map_mul, mk_adic h.dist c, mk_adic d' c]
  let φ : X →* B ⧸ I ^ 1 := (Ideal.Quotient.mk (I ^ 1)).toMonoidHom.comp χ
  have op : IsOpen (φ.ker : Set X) := (smooth 1).isOpen_fiber 1
  have : DiscreteTopology (X ⧸ φ.ker) := QuotientGroup.discreteTopology op
  have : Finite (X ⧸ φ.ker) := φ.ker.quotient_finite_of_isOpen op
  let _ := Fintype.ofFinite (X ⧸ φ.ker)
  let π : X →* X ⧸ φ.ker := QuotientGroup.mk' _
  have l : IsLocallyConstant π := (IsLocallyConstant.iff_continuous _).2 continuous_quotient_mk'
  let ψ : X ⧸ φ.ker →* B ⧸ I ^ 1 := QuotientGroup.lift φ.ker φ le_rfl
  have f : Ideal.Quotient.mk (I ^ 1) ∘ χ = ψ ∘ π := funext fun x => rfl
  rw [f, integ_eq_sum h.dist l, integ_eq_sum d' l, Finset.sum_mul_sum]
  have conv (u : X ⧸ φ.ker) : ∑ a, κ (π ⁻¹' {a}) * κ' (π ⁻¹' {a⁻¹ * u}) = if u = 1 then 1 else 0 := by
    have := inv (π ⁻¹' {u}) (l.isClopen_fiber u)
    have g : (fun z : X => κ' ((z * ·) ⁻¹' (π ⁻¹' {u}))) = (fun a => κ' (π ⁻¹' {a⁻¹ * u})) ∘ π := funext fun z => congrArg κ' (by
      ext x; simp [eq_inv_mul_iff_mul_eq, map_mul])
    rw [g, integ_eq_sum h.dist l] at this
    simp only [smul_eq_mul] at this
    rw [this]
    simp [Set.indicator_apply, eq_comm]
  calc ∑ a, ∑ b, κ (π ⁻¹' {a}) • ψ a * κ' (π ⁻¹' {b}) • ψ b = ∑ a, ∑ u, (κ (π ⁻¹' {a}) * κ' (π ⁻¹' {a⁻¹ * u})) • ψ u := by
        refine Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
        rw [smul_mul_smul_comm, ← map_mul ψ, Equiv.coe_mulLeft, inv_mul_cancel_left]
    _ = ∑ u, (∑ a, κ (π ⁻¹' {a}) * κ' (π ⁻¹' {a⁻¹ * u})) • ψ u := by
        rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = 1 := by simp [conv]

section
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)

def cycHom (k : ℤ) (n : ℕ) : (Z2 p)ˣ →* Z2 p where
  toFun z := ArtinAllFields.EF.An.cycPow k (ofUnramifiedQuadraticIntegers F (z⁻¹ : (Z2 p)ˣ) ^ n)
  map_one' := ArtinAllFields.EF.An.ClassicalWeights.inc_inj (by rw [ArtinAllFields.EF.An.ClassicalWeights.inc_cycPow (by rw [norm_pow, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_pow])]; simp)
  map_mul' a b := ArtinAllFields.EF.An.ClassicalWeights.inc_inj (by
    have h (z : (Z2 p)ˣ) : ‖ofUnramifiedQuadraticIntegers F z ^ n‖ = 1 := by rw [norm_pow, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_pow]
    rw [map_mul inc, ArtinAllFields.EF.An.ClassicalWeights.inc_cycPow (h _), ArtinAllFields.EF.An.ClassicalWeights.inc_cycPow (h _), ArtinAllFields.EF.An.ClassicalWeights.inc_cycPow (h _), mul_inv, Units.val_mul, map_mul, mul_pow, mul_zpow, map_mul])

theorem continuous_cycHom (k : ℤ) (n : ℕ) : Continuous fun z => inc (cycHom F k n z) := by
  have h (z : (Z2 p)ˣ) : ‖ofUnramifiedQuadraticIntegers F z ^ n‖ = 1 := by rw [norm_pow, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_pow]
  have o : Continuous (ofUnramifiedQuadraticIntegers F) := continuous_induced_rng.2 continuous_subtype_val
  refine Continuous.congr ?_ fun z => ((ArtinAllFields.EF.An.ClassicalWeights.inc_cycPow (h z⁻¹) k).trans (ArtinAllFields.EF.An.ClassicalWeights.Nm_eq_prod_embIn _)).symm
  refine continuous_finsetProd _ fun σ _ => ?_
  have c : Continuous (embIn ℂ_[p] σ) := (AddMonoidHomClass.isometry_of_norm _ fun x => FarTwistSite.norm_embIn _ x).continuous
  exact c.comp (((o.comp Units.continuous_coe_inv).pow n).zpow₀ k fun z => .inl (norm_ne_zero_iff.1 ((h z⁻¹).trans_ne one_ne_zero)))

def exps (w : Fin N → ℤ) (i : Fin N) : ℤ := w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0

theorem reference_cen {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) (z : (Z2 p)ˣ) :
    ArtinAllFields.EF.An.ref Λ w (cen N F z) = algebraMap _ Λ (∏ i : Fin N, cycHom F (exps w i) (i + 1) z) := by
  rw [ArtinAllFields.EF.An.ref, if_pos (ArtinAllFields.EF.An.Circ.centralElement_mem_iwahori F z)]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg (ArtinAllFields.EF.An.cycPow _) ?_)
  rw [← map_inv, GroupRingFactorisation.coe_cen, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

def referenceCentreHom (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) : (Z2 p)ˣ →* Λ where
  toFun z := ArtinAllFields.EF.An.ref Λ w (cen N F z)
  map_one' := by rw [reference_cen]; simp
  map_mul' a b := by rw [reference_cen, reference_cen, reference_cen, ← map_mul, ← Finset.prod_mul_distrib]; simp only [map_mul]

theorem referenceCentreHom_apply (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) (z) : referenceCentreHom F Λ w z = ArtinAllFields.EF.An.ref Λ w (cen N F z) := rfl

open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem smooth_referenceCentreHom {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (w : Fin N → ℤ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Λ ^ e) ∘ referenceCentreHom F Λ w) := by
  have c : Continuous (inc ∘ fun z => ∏ i : Fin N, cycHom F (exps w i) (i + 1) z) := by
    simpa only [Function.comp_def, map_prod] using continuous_finsetProd _ fun i _ => continuous_cycHom F (exps w i) (i + 1)
  have := ((ArtinAllFields.EF.An.ClassicalWeights.cont_of inc (fun a b h => CoefficientExtension₂.dvd_iff.2 (by simpa only [CoefficientExtension₂.norm_inc] using h)) c (HasCompactSupport.of_compactSpace _)).map
    (J := IsLocalRing.maximalIdeal Λ) (algebraMap _ Λ) (map_nonunit _)).smooth e
  simpa only [Function.comp_def, referenceCentreHom_apply, reference_cen] using this

end

end ArtinAllFieldsProofs.DistributionProduct.ProdKap
