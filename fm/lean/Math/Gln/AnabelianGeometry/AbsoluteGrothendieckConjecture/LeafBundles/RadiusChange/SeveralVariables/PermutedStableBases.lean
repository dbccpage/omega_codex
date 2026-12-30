import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.PermutedData

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

theorem derivation_eq_sub_div {K : Type*} [Field K] (δ : K →+ K) (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y)
    (x B : K) (hB : B ≠ 0) : δ x = (δ (x * B) - x * δ B) / B := by
  rw [eq_div_iff hB, hδ]; ring

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i) [Fact (∀ i, 0 < ρ i)]
  [Fact (∀ i, 0 < τ i)] {n m : ℕ}

local notation "Φ" => tateRenameEquiv (C' := C') σ ρ τ h
local notation "Ψ" => gaussFieldRenameEquiv (C' := C') σ ρ τ h

def valuationRingRenameHom : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ) →+* AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g τ) :=
  ((Ψ : tateGaussField C' g ρ ≃+* tateGaussField C' g τ).toRingHom.comp (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)).subtype).codRestrict _
    (fun x => by
      change ‖Ψ (x : tateGaussField C' g ρ)‖ ≤ 1
      rw [gaussFieldRenameEquiv_norm]
      exact x.2)

theorem valuationRingRenameHom_val (x : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) :
    ((valuationRingRenameHom σ ρ τ h x : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g τ)) : tateGaussField C' g τ) = Ψ (x : tateGaussField C' g ρ) := rfl

theorem charpoly_coeff_eq_map_tateGaussField (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) (k : ℕ) :
    (((A.map (valuationRingRenameHom σ ρ τ h)).charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g τ)) : tateGaussField C' g τ) =
      Ψ ((A.charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) : tateGaussField C' g ρ) := by
  rw [Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

variable (Z : gaussPointOperatorData (C' := C') ρ n m)

theorem renameData_eK : (renameData σ ρ τ h Z).eK = Z.eK.map Ψ := by
  ext i j
  simp only [gaussPointOperatorData.eK, Matrix.map_apply]
  rw [gaussFieldRenameEquiv_alg]
  rfl

theorem tr_δ (x : tateGaussField C' g ρ) : (renameData σ ρ τ h Z).δ (Ψ x) = Ψ (Z.δ x) := by
  set Zt := renameData σ ρ τ h Z
  have key : ∀ c : polyradiusTateAlgebra C' g ρ, Zt.δ (Ψ (algebraMap _ _ c)) = Ψ (Z.δ (algebraMap _ _ c)) := by
    intro c
    rw [gaussFieldRenameEquiv_alg]
    change gaussFieldDerivation Zt.D Zt.D_leib _ = Ψ (gaussFieldDerivation Z.D Z.D_leib _)
    rw [gaussFieldDerivation_alg, gaussFieldDerivation_alg, renameData_D, gaussFieldRenameEquiv_alg]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  have hB : algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hB' : Ψ (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b) ≠ 0 := by
    rwa [map_ne_zero]
  have hxB : algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a / algebraMap _ _ b * algebraMap _ _ b =
      algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) a := div_mul_cancel₀ _ hB
  have l1 : ∀ x y, Zt.δ (x * y) = Zt.δ x * y + x * Zt.δ y := fun x y => gaussFieldDerivation_mul _ _ x y
  have l2 : ∀ x y, Z.δ (x * y) = Z.δ x * y + x * Z.δ y := fun x y => gaussFieldDerivation_mul _ _ x y
  rw [derivation_eq_sub_div Zt.δ l1 _ _ hB', derivation_eq_sub_div Z.δ l2 _ _ hB, ← map_mul, hxB, key, key]
  simp only [map_div₀, map_sub, map_mul]

theorem tr_ιU (j : Fin n) :
    (renameData σ ρ τ h Z).ι ((renameData σ ρ τ h Z).U ((renameData σ ρ τ h Z).col j)) =
      fun l => Ψ (Z.ι (Z.U (Z.col j)) l) := by
  have : (renameData σ ρ τ h Z).col j = fun l => Φ (Z.col j l) := rfl
  rw [this]
  change (renameData σ ρ τ h Z).ι (renameOperator σ ρ τ h Z.U (fun l => Φ (Z.col j l))) = _
  rw [renameOperator_comp]
  funext l
  change algebraMap _ _ (Φ (Z.U (Z.col j) l)) = Ψ (algebraMap _ _ (Z.U (Z.col j) l))
  rw [gaussFieldRenameEquiv_alg]

theorem map_mulVec_tateGaussField (M : Matrix (Fin n) (Fin n) (tateGaussField C' g ρ)) (v : Fin n → tateGaussField C' g ρ) :
    (M.map Ψ).mulVec (fun l => Ψ (v l)) = fun l => Ψ (M.mulVec v l) := by
  funext l
  exact (RingHom.map_mulVec (Ψ : tateGaussField C' g ρ →+* tateGaussField C' g τ) M v l).symm

theorem renameData_Ut (v : Fin n → tateGaussField C' g ρ) :
    (renameData σ ρ τ h Z).GaussFieldExtendedOperator (fun l => Ψ (v l)) = fun l => Ψ (Z.GaussFieldExtendedOperator v l) := by
  change (renameData σ ρ τ h Z).eK.mulVec (fun i => (renameData σ ρ τ h Z).δ (Ψ (v i))) +
      ∑ j, Ψ (v j) • (renameData σ ρ τ h Z).ι ((renameData σ ρ τ h Z).U
        ((renameData σ ρ τ h Z).col j)) =
    fun l => Ψ ((Z.eK.mulVec (fun i => Z.δ (v i)) + ∑ j, v j • Z.ι (Z.U (Z.col j))) l)
  simp only [renameData_eK, tr_δ, tr_ιU, map_mulVec_tateGaussField]
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul]

theorem map_mem_renameData_V_iff (v : Fin n → tateGaussField C' g ρ) :
    (fun l => Ψ (v l)) ∈ (renameData σ ρ τ h Z).V ↔ v ∈ Z.V := by
  rw [gaussPointOperatorData.mem_V, gaussPointOperatorData.mem_V, renameData_eK, map_mulVec_tateGaussField]
  constructor
  · intro hv
    funext l
    exact (Ψ).injective (congrFun hv l)
  · intro hv
    rw [hv]

theorem map_sum_smul_tateGaussField (c : Fin m → tateGaussField C' g ρ) (b : Fin m → (Fin n → tateGaussField C' g ρ)) :
    (fun l => Ψ ((∑ i, c i • b i) l)) = ∑ i, Ψ (c i) • (fun l => Ψ (b i l)) := by
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]

theorem tr_stable {b : Fin m → (Fin n → tateGaussField C' g ρ)}
    {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))} (hst : Z.IsStable b A) :
    (renameData σ ρ τ h Z).IsStable (fun j l => Ψ (b j l)) (A.map (valuationRingRenameHom σ ρ τ h)) := by
  obtain ⟨hli, hsp, hU⟩ := hst
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have h1 : ∑ i, (Ψ).symm (c i) • b i = 0 := by
      funext l
      apply (Ψ).injective
      have := congrFun (map_sum_smul_tateGaussField σ ρ τ h (fun i => (Ψ).symm (c i)) b) l
      simp only [RingEquiv.apply_symm_apply] at this
      rw [this, hc]
      simp
    have := hli _ h1 i
    rw [← (Ψ).apply_symm_apply (c i), this, map_zero]
  · ext w
    have hw : w = fun l => Ψ ((fun l => (Ψ).symm (w l)) l) := by funext l; simp
    rw [hw, map_mem_renameData_V_iff, ← hsp, Submodule.mem_span_range_iff_exists_fun,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun i => (Ψ).symm (c i), ?_⟩
      funext l
      apply (Ψ).injective
      have := congrFun (map_sum_smul_tateGaussField σ ρ τ h (fun i => (Ψ).symm (c i)) b) l
      simp only [RingEquiv.apply_symm_apply] at this
      rw [this, hc]
    · rintro ⟨c, hc⟩
      refine ⟨fun i => Ψ (c i), ?_⟩
      rw [← map_sum_smul_tateGaussField, hc]
  · intro j
    rw [renameData_Ut, hU j, map_sum_smul_tateGaussField]
    rfl

theorem norm_sub_charpoly_coeff_rename (q : polyradiusTateAlgebra C' g ρ) (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) (k : ℕ) :
    ‖algebraMap (polyradiusTateAlgebra C' g τ) (tateGaussField C' g τ) (Φ q) -
        (((A.map (valuationRingRenameHom σ ρ τ h)).charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g τ)) : tateGaussField C' g τ)‖ =
      ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) q -
        ((A.charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)) : tateGaussField C' g ρ)‖ := by
  rw [charpoly_coeff_eq_map_tateGaussField, ← gaussFieldRenameEquiv_alg, ← map_sub, gaussFieldRenameEquiv_norm]

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
