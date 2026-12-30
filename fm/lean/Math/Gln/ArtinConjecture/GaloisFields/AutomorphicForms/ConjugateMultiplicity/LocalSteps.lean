import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.MultiplicityConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.ConjugateExtension
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.GaloisConjugates
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.conjMult
open LocalCorrespondence (lf WD)

section mult
variable {x y : LocalCorrespondence.LF}

theorem mult_tr (c : LocalCorrespondence.Ext x y) {n : ℕ} (V : WD x n) (V' : WD y n) (hr : WD.IsRes c V V')
    (μ₁ : x.W →* ℂˣ) (μ₂ : y.W →* ℂˣ) (hμ : ∀ g₀ h, c.Im g₀ h → μ₂ g₀ = μ₁ h)
    (h1 : ∀ g₀, ∃ h, c.Im g₀ h) (h2 : ∀ h, ∃ g₀, c.Im g₀ h) :
    ArtinGalois.Par.mult V μ₁ = ArtinGalois.Par.mult V' μ₂ := by
  obtain ⟨X, -, hX⟩ := hr
  unfold ArtinGalois.Par.mult
  let E : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinearMap X.val.mulVecLin (X⁻¹ : GL (Fin n) ℂ).val.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec])
  set E₁ := (⨅ w, LinearMap.ker (V.ρ w - (μ₁ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ))
  set E₂ := (⨅ w, LinearMap.ker (V'.ρ w - (μ₂ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ))
  have hE : E₂ = E₁.map (E : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
    have k1 : ∀ z, z ∈ E₁ ↔ ∀ h, V.ρ h *ᵥ z = (μ₁ h : ℂ) • z := fun z => by
      simp only [E₁, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    have k2 : ∀ z, z ∈ E₂ ↔ ∀ h, V'.ρ h *ᵥ z = (μ₂ h : ℂ) • z := fun z => by
      simp only [E₂, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    have hXi : (X⁻¹ : GL (Fin n) ℂ).val * X.val = 1 := by simp
    have hXi' : X.val * (X⁻¹ : GL (Fin n) ℂ).val = 1 := by simp
    ext z
    rw [Submodule.mem_map]
    constructor
    · intro hz
      refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ z, (k1 _).2 fun h => ?_, ?_⟩
      · obtain ⟨g₀, hg⟩ := h2 h
        have e1 : V.ρ h = (X⁻¹ : GL (Fin n) ℂ).val * (V'.ρ g₀ * X.val) := by
          rw [hX g₀ h hg, ← Matrix.mul_assoc, hXi, Matrix.one_mul]
        rw [e1, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hXi', Matrix.mul_one,
          ← Matrix.mulVec_mulVec, (k2 z).1 hz g₀, Matrix.mulVec_smul, hμ g₀ h hg]
      · show X.val *ᵥ ((X⁻¹ : GL (Fin n) ℂ).val *ᵥ z) = z
        rw [Matrix.mulVec_mulVec, hXi', Matrix.one_mulVec]
    · rintro ⟨y, hy, rfl⟩
      refine (k2 _).2 fun g₀ => ?_
      obtain ⟨h, hg⟩ := h1 g₀
      show V'.ρ g₀ *ᵥ (X.val *ᵥ y) = (μ₂ g₀ : ℂ) • (X.val *ᵥ y)
      rw [Matrix.mulVec_mulVec, hX g₀ h hg, ← Matrix.mulVec_mulVec, (k1 y).1 hy h, Matrix.mulVec_smul, hμ g₀ h hg]
  rw [hE, LinearEquiv.finrank_map_eq]
end mult

section ext
variable {F K K' : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field K'] [NumberField K']
  [Algebra F K] [Algebra F K']

omit [Algebra F K'] in
theorem mkC {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'} (e : LocalCorrespondence.Ext (lf v) (lf w)) (e' : LocalCorrespondence.Ext (lf v) (lf w'))
    (he : e.Over) (hsub : ∀ y : K, ∃ y' : K', ArtinGaloisProofs.e_conj.sig e y = ArtinGaloisProofs.e_conj.sig e' y') :
    ∃ c : LocalCorrespondence.Ext (lf w) (lf w'), ∀ z, c.b z = e'.b (e.b.symm z) := by
  have hK : ∀ z : (lf w).K, ∃ t : (lf w').K,
      algebraMap (lf w').K (lf w').Kb t = e'.b (e.b.symm (algebraMap (lf w).K (lf w).Kb z)) := by
    intro z
    have h2 : Submodule.span (lf v).K (Set.range (ArtinGaloisProofs.e_conj.sig e)) ≤
        Submodule.span (lf v).K (Set.range (ArtinGaloisProofs.e_conj.sig e')) := by
      apply Submodule.span_le.2
      rintro _ ⟨y, rfl⟩
      obtain ⟨y', hy⟩ := hsub y
      exact Submodule.subset_span ⟨y', hy.symm⟩
    obtain ⟨t, ht⟩ := ArtinGaloisProofs.e_conj.in_L e' _ (h2 (ArtinGaloisProofs.e_conj.span_mem e he z))
    exact ⟨t, by rw [← ht, RingEquiv.apply_symm_apply]⟩
  let γ : (lf w).Kb ≃+* (lf w').Kb := e.b.symm.trans e'.b
  choose f hf using hK
  have inj := (algebraMap (lf w').K (lf w').Kb).injective
  have hf' : ∀ z, algebraMap (lf w').K (lf w').Kb (f z) = γ (algebraMap (lf w).K (lf w).Kb z) := hf
  let fr : (lf w).K →+* (lf w').K :=
    { toFun := f
      map_one' := inj (by rw [hf', map_one, map_one, map_one])
      map_mul' := fun a b => inj (by rw [map_mul, hf', hf', hf', map_mul, map_mul])
      map_zero' := inj (by rw [hf', map_zero, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [map_add, hf', hf', hf', map_add, map_add]) }
  have hfe : ∀ a, fr (e.f a) = e'.f a := fun a => inj (by
    show algebraMap _ _ (f (e.f a)) = _
    rw [hf', ← e.comm, ← e'.comm]
    show e'.b (e.b.symm (e.b _)) = _
    rw [RingEquiv.symm_apply_apply])
  have hcont : Continuous fr := by
    let _ : Module (lf v).K (lf w).K := Module.compHom (lf w).K e.f
    let _ : Module (lf v).K (lf w').K := Module.compHom (lf w').K e'.f
    have _ : ContinuousSMul (lf v).K (lf w).K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
    have _ : ContinuousSMul (lf v).K (lf w').K := ⟨(e'.cont.comp continuous_fst).mul continuous_snd⟩
    have _ : Module.Finite (lf v).K (lf w).K := ArtinGaloisProofs.e_conj.fd e he
    let lm : (lf w).K →ₗ[(lf v).K] (lf w').K :=
      { toFun := fr
        map_add' := fr.map_add
        map_smul' := fun a z => by
          show fr (e.f a * z) = e'.f a * fr z
          rw [map_mul, hfe] }
    exact LinearMap.continuous_of_finiteDimensional lm
  exact ⟨⟨fr, hcont, γ, fun a => (hf' a).symm⟩, fun _ => rfl⟩

omit [Algebra F K] [Algebra F K'] in
theorem c_over [Algebra K K'] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (hsig : ∀ a : K, ArtinGaloisProofs.e_conj.sig e a = ArtinGaloisProofs.e_conj.sig e' (algebraMap K K' a))
    (c : LocalCorrespondence.Ext (lf w) (lf w')) (hc : ∀ z, c.b z = e'.b (e.b.symm z)) : c.Over := by
  intro a
  apply (algebraMap (lf w').K (lf w').Kb).injective
  rw [← c.comm, hc]
  have h1 := hsig a
  unfold ArtinGaloisProofs.e_conj.sig at h1
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h1
  rw [h1, RingEquiv.apply_symm_apply]

omit [Algebra F K] [Algebra F K'] in
theorem norm_f_lt {x y : LocalCorrespondence.LF} (c : LocalCorrespondence.Ext x y) (a : x.K) (ha : ‖a‖ < 1) : ‖c.f a‖ < 1 := by
  by_contra hb
  push Not at hb
  have t1 : Filter.Tendsto (fun k : ℕ => a ^ k) Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha
  have t2 : Filter.Tendsto (fun k : ℕ => c.f (a ^ k)) Filter.atTop (nhds (c.f 0)) := (c.cont.tendsto 0).comp t1
  rw [map_zero] at t2
  have t3 := t2.norm
  rw [norm_zero] at t3
  have : ∀ k : ℕ, 1 ≤ ‖c.f (a ^ k)‖ := fun k => by rw [map_pow, norm_pow]; exact one_le_pow₀ hb
  have := ge_of_tendsto' t3 this
  linarith

omit [Algebra F K] [Algebra F K'] in
theorem under_eq [Algebra K K'] {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'} (c : LocalCorrespondence.Ext (lf w) (lf w')) (hc : c.Over) :
    w'.under (𝓞 K) = w := by
  have hle : w.asIdeal ≤ (w'.under (𝓞 K)).asIdeal := by
    intro a ha
    rw [ArtinGaloisProofs.BaseChangeFibres.mem_under w' a (algebraMap (𝓞 K) (𝓞 K') a) rfl]
    have h1 : ‖algebraMap K (lf w).K (a : K)‖ < 1 := (NumberField.FinitePlace.norm_lt_one_iff_mem (K := K) w a).2 ha
    have h2 := norm_f_lt c _ h1
    rw [hc] at h2
    exact (NumberField.FinitePlace.norm_lt_one_iff_mem (K := K') w' (algebraMap (𝓞 K) (𝓞 K') a)).1 h2
  have := w.isMaximal
  exact HeightOneSpectrum.ext (this.eq_of_le (w'.under (𝓞 K)).isPrime.ne_top hle).symm
end ext
end ArtinGaloisProofs.conjMult
