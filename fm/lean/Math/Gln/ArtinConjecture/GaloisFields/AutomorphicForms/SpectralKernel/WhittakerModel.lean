import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep
variable {x : LocalCorrespondence.LF} {n : ℕ}

def piRep (σ : LocalCorrespondence.Irr x n) (ι : Type) : Representation ℂ (x.G n) (ι → σ.V) where
  toFun g := LinearMap.pi fun i => σ.π g ∘ₗ LinearMap.proj i
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [map_mul]

theorem piRep_apply (σ : LocalCorrespondence.Irr x n) {ι : Type} (g : x.G n) (v : ι → σ.V) (i : ι) :
    piRep σ ι g v i = σ.π g (v i) := rfl

theorem piRep_smooth (σ : LocalCorrespondence.Irr x n) (ι : Type) [Finite ι] : SymplecticTransfer.Smooth (piRep σ ι) := fun v => by
  have : {g | piRep σ ι g v = v} = ⋂ i, {g | σ.π g (v i) = v i} := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, piRep_apply]
  rw [this]
  exact isOpen_iInter_of_finite fun i => σ.smooth (v i)

theorem cont_inv' {ψ : AddChar x.K Circle} (hc : Continuous ψ) : Continuous (ψ⁻¹ : AddChar x.K Circle) :=
  (hc.comp continuous_neg).congr fun _ => (AddChar.inv_apply _ _).symm

theorem mem_whittakerModel_of_equivariant₂ (σ : LocalCorrespondence.Irr x n) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) (hg : σ.Generic)
    {ι : Type} [Fintype ι] (a : ι → σ.V) (f : x.G n → ℂ)
    (hA : ∀ c : x.G n →₀ ℂ, (∀ i, Finsupp.linearCombination ℂ (fun g => σ.π g (a i)) c = 0) →
      Finsupp.linearCombination ℂ f c = 0)
    (hE : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ g,
      f (u * g) = ((ψ⁻¹ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : Circle) : ℂ) * f g) :
    f ∈ σ.Wh ψ⁻¹ := by
  let PP := piRep σ ι
  let L : (x.G n →₀ ℂ) →ₗ[ℂ] (ι → σ.V) := Finsupp.linearCombination ℂ fun g => PP g a
  let f' : (x.G n →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ f
  have hLi : ∀ c i, L c i = Finsupp.linearCombination ℂ (fun g => σ.π g (a i)) c := fun c i => by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, piRep_apply, PP]
  have hker : LinearMap.ker L ≤ LinearMap.ker f' := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    exact hA c fun i => by rw [← hLi, hc]; rfl
  let N := LinearMap.range L
  have hT : ∀ g c, PP g (L c) = L (Finsupp.mapDomain (g * ·) c) := fun g c => by
    simp only [L, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    have e : (⇑(PP g) ∘ fun h => PP h a) = (fun h => PP h a) ∘ fun h => g * h :=
      funext fun h => by simp [Function.comp, map_mul, Module.End.mul_apply]
    rw [e]
  have hN : ∀ g, ∀ v ∈ N, PP g v ∈ N := fun g v hv => by
    obtain ⟨c, rfl⟩ := hv
    exact ⟨_, (hT g c).symm⟩
  let πN : Representation ℂ (x.G n) N :=
    { toFun := fun g => (PP g).restrict (hN g)
      map_one' := by ext v; simp
      map_mul' := fun g h => by ext v; simp [map_mul] }
  have πN_apply : ∀ g (v : N), ((πN g v : N) : ι → σ.V) = PP g v := fun g v => rfl
  let ℓ : N →ₗ[ℂ] ℂ := (LinearMap.ker L).liftQ f' hker ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hℓ : ∀ c, ℓ ⟨L c, LinearMap.mem_range_self L c⟩ = f' c := fun c => by
    have e : L.quotKerEquivRange.symm ⟨L c, LinearMap.mem_range_self L c⟩ = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]
  have sN : SymplecticTransfer.Smooth πN := fun v => by
    have : {g | πN g v = v} = {g | PP g v = v} := by
      ext g; simp only [Set.mem_ofPred_eq, Subtype.ext_iff, πN_apply]
    rw [this]; exact piRep_smooth σ ι v.1
  have hc' := cont_inv' hc
  have h1' : (ψ⁻¹ : AddChar x.K Circle) ≠ 1 := inv_ne_one.2 h1
  have hWl : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL (F := x.F) (v := x.v) πN ψ⁻¹ ℓ := by
    intro u hu v
    obtain ⟨c, hcv⟩ := v.2
    have ev : v = ⟨L c, LinearMap.mem_range_self L c⟩ := Subtype.ext hcv.symm
    have e2 : πN u v = ⟨L (Finsupp.mapDomain (u * ·) c), LinearMap.mem_range_self L _⟩ :=
      Subtype.ext (by rw [πN_apply, ev, hT])
    rw [e2, ev, hℓ, hℓ]
    have hb : u.val.BlockTriangular id := fun i j hij => by
      rw [hu i j hij.le, Matrix.one_apply_ne (fun e => by rw [e] at hij; exact lt_irrefl _ hij)]
    have hd : ∀ i, u.val i i = 1 := fun i => by rw [hu i i le_rfl, Matrix.one_apply_eq]
    show Finsupp.linearCombination ℂ f (Finsupp.mapDomain (u * ·) c) = _ * Finsupp.linearCombination ℂ f c
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Function.comp, smul_eq_mul, hE u hb hd g, ArtinGaloisProofs.WhittakerFunctionalUniqueness.superdiagonalSum_eq_double_sum]
    ring
  obtain ⟨Λ, hΛ, hΛe⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_isWhittakerFunctionalGL_extension (F := x.F) (v := x.v) hc' sN (piRep_smooth σ ι) N.subtype
    (Submodule.injective_subtype N) (fun g v => rfl) hWl
  obtain ⟨W0, ⟨Λ0, a0, hΛ0, rfl⟩, hW0⟩ := hg ψ⁻¹ hc' h1'
  have Λ0ne : Λ0 ≠ 0 := fun e => hW0 (funext fun g => by simp [e])
  have wl0 : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL (F := x.F) (v := x.v) σ.π ψ⁻¹ Λ0 := ArtinGaloisProofs.WhittakerFunctionalUniqueness.whittaker_condition_of_isWhittakerFunctional σ hΛ0
  have wli : ∀ i, LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL (F := x.F) (v := x.v) σ.π ψ⁻¹ (Λ ∘ₗ LinearMap.single ℂ (fun _ => σ.V) i) :=
    fun i u hu b => by
      have : (LinearMap.single ℂ (fun _ => σ.V) i) (σ.π u b) = PP u (LinearMap.single ℂ (fun _ => σ.V) i b) := by
        funext j
        simp only [LinearMap.coe_single, piRep_apply, PP]
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      simp only [LinearMap.comp_apply]
      rw [this, hΛ u hu]
  choose α hα using fun i => LocalHarmonicAnalysis.MirabolicRankinSelberg.whittaker_functional_unique (F := x.F) (v := x.v) hc' h1' (ArtinGaloisProofs.JacquetAdmissibility.smooth' σ)
    (ArtinGaloisProofs.JacquetAdmissibility.irred' σ) wl0 (wli i) Λ0ne
  refine ⟨Λ0, ∑ i, α i • a i, hΛ0, funext fun g => ?_⟩
  have e1 : f g = f' (Finsupp.single g 1) := by simp [f']
  have e2 : f' (Finsupp.single g 1) = Λ (PP g a) := by
    rw [← hℓ, ← hΛe]; simp [L]
  rw [e1, e2, ← Finset.univ_sum_single (PP g a), map_sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := LinearMap.congr_fun (hα i) (σ.π g (a i))
  simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.smul_apply, smul_eq_mul] at this
  rw [piRep_apply, this, smul_eq_mul]

end ArtinGaloisProofs.SpectralMeasureLocalStep
