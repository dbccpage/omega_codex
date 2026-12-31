import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra (RatFunc K) Ω]

def dnC (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K)
    (h : ∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) :
    (Ω ≃ₐ[RatFunc K] Ω) →* (Ω ≃ₐ[RatFunc K] Ω) where
  toFun g := AlgEquiv.ofRingEquiv (f := (S.symm.trans g.toRingEquiv).trans S) fun f => by
    obtain ⟨f, rfl⟩ := τ.surjective f
    show S (g (S.symm _)) = _
    rw [← h, S.symm_apply_apply, AlgEquiv.commutes]
  map_one' := AlgEquiv.ext fun z => S.apply_symm_apply z
  map_mul' a b := AlgEquiv.ext fun z => by
    show S (a (b (S.symm z))) = S (a (S.symm (S (b (S.symm z)))))
    rw [S.symm_apply_apply]

theorem dn_C (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K)
    (h : ∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) (g : Ω ≃ₐ[RatFunc K] Ω) (z : Ω) :
    dnC S τ h g z = S (g (S.symm z)) := rfl

variable [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem continuous_semilinear_conjugation (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K)
    (h : ∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) : Continuous (dnC S τ h) := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis (RatFunc K) E
  have hb : ∀ i, (MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) (S.symm ((b i : E) : Ω)) :
      Set (Ω ≃ₐ[RatFunc K] Ω)) ∈ nhds (1 : Ω ≃ₐ[RatFunc K] Ω) := fun i =>
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.iInter_mem.2 hb) fun σ hσ => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hσ' : ∀ i, dnC S τ h σ ((b i : E) : Ω) = ((b i : E) : Ω) := fun i => by
    have h1 : σ (S.symm ((b i : E) : Ω)) = S.symm ((b i : E) : Ω) := Set.mem_iInter.1 hσ i
    rw [dn_C, h1, S.apply_symm_apply]
  have h := b.ext (f₁ := (dnC S τ h σ).toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap)
    fun i => hσ' i
  exact LinearMap.congr_fun h ⟨x, hx⟩

variable [IsAlgClosed K]
theorem dn_cst (z : Ω) (hz : IsAlgebraic K z) : ∃ c : K, algebraMap K Ω c = z :=
  minpoly.mem_range_of_degree_eq_one K z (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hz.isIntegral))

theorem dn_geo (g : Ω ≃ₐ[RatFunc K] Ω) : g ∈ Geo K Ω := fun z hz => by
  obtain ⟨c, rfl⟩ := dn_cst z hz
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, AlgEquiv.commutes]

variable (K Ω) in
def dnE : (Ω ≃ₐ[RatFunc K] Ω) →* Geo K Ω := (MonoidHom.id _).codRestrict _ dn_geo

theorem coverDescent_extensionContinuous : Continuous (dnE K Ω) := continuous_id.subtype_mk _

theorem dn_out (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K)
    (h : ∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) (σ : K ≃+* K)
    (hK : ∀ c : K, S (algebraMap K Ω c) = algebraMap K Ω (σ c)) (ht : τ RatFunc.X = RatFunc.X)
    {m : ℕ} (y : Fin m → K) (hy : ∀ c : Fin m, σ (y c) = y c) (g : Ω ≃ₐ[RatFunc K] Ω) (hg : Out K y g) :
    Out K y (dnC S τ h g) := by
  obtain ⟨O, a, ⟨h1, h2, h3⟩, h4, -, h5⟩ := hg
  obtain ⟨a, rfl⟩ := dn_cst a h1
  have hO : ∀ z : Ω, z ∈ O.comap (S.symm : Ω →+* Ω) ↔ S.symm z ∈ O := fun _ => Iff.rfl
  refine ⟨O.comap (S.symm : Ω →+* Ω), algebraMap K Ω (σ a), ⟨isAlgebraic_algebraMap _, fun c => ?_, ?_⟩,
    fun c hc => h4 c ?_, dn_geo _, fun z => ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    rw [hO, ← hK, S.symm_apply_apply]
    exact h2 c
  · rw [← ht, ← h, ← hK, ← map_sub, ValuationSubring.mem_nonunits_iff_or, hO, ← map_inv₀, S.symm_apply_apply,
      S.map_eq_zero_iff, ← ValuationSubring.mem_nonunits_iff_or]
    exact h3
  · apply S.injective
    rw [hK, hK, hy, hc]
  · rw [hO, hO, dn_C, S.symm_apply_apply]
    exact h5 _

theorem dn_adm (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K)
    (h : ∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) (σ : K ≃+* K)
    (hK : ∀ c : K, S (algebraMap K Ω c) = algebraMap K Ω (σ c)) (ht : τ RatFunc.X = RatFunc.X)
    {m : ℕ} (y : Fin m → K) (hy : ∀ c : Fin m, σ (y c) = y c) (V : Subgroup (Geo K Ω)) (hV : Adm K y V) :
    Adm K y (V.comap ((dnE K Ω).comp ((dnC S τ h).comp (Geo K Ω).subtype))) :=
  ⟨hV.1.comap _, hV.2.1.preimage (coverDescent_extensionContinuous.comp ((continuous_semilinear_conjugation S τ h).comp continuous_subtype_val)),
    fun δ hδ => hV.2.2 _ (dn_out S τ h σ hK ht y hy δ hδ)⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
