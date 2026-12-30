import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.FundamentalDomainIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Adm (Z : Setup K N) (c : ℝ) (f : Z.Z → ℂ) : Prop :=
  (∀ a, ContinuousOn (fun y => f (y, a)) Z.cone) ∧ (∀ g z, f (Z.vertexAction₂ g z) = f z) ∧ (∀ z, Z.Short c z → f z = 0)

def chX (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (φ : X.Z → ℂ) : ℂ :=
  ∑ σ ∈ ch.support, ((ch σ * X.orient o σ : ℤ) : ℂ) * ∫ y in SlabIntegralUnfolding.A X σ, φ (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))

theorem integrableOn_mul_detProduct_cpow (X : Setup K N) {g : X.H → ℂ} (hg : ContinuousOn g X.cone) {d : ℕ} (hd : 0 < d) (σ : Fin d → X.Z)
    (hs : ∀ i, (σ i).1 ∈ X.cone) : IntegrableOn (fun y => g y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) (SlabIntegralUnfolding.A X σ) := by
  obtain ⟨C, hC, hC', hA⟩ := SlabIntegralUnfolding.A_cover X hd σ hs
  have hc : ContinuousOn (fun y => g y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) C := by
    refine (hg.mono hC').mul (ContinuousOn.cpow_const
      (Complex.continuous_ofReal.comp (z6quo.continuous_dete₂ X)).continuousOn fun y hy => ?_)
    exact Or.inl (by simpa using z6quo.coneDeterminant_pos_of_mem X (hC' hy))
  exact (hc.integrableOn_compact hC).mono_set hA

theorem chainFunctional_add_mul (X : Setup K N) {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ}
    (hF : X.IsFund o c ch) {φ₁ φ₂ : X.Z → ℂ} (h₁ : ∀ a, ContinuousOn (fun y => φ₁ (y, a)) X.cone)
    (h₂ : ∀ a, ContinuousOn (fun y => φ₂ (y, a)) X.cone) (a : ℂ) :
    chX X o ch (fun z => φ₁ z + a * φ₂ z) = chX X o ch φ₁ + a * chX X o ch φ₂ := by
  unfold chX
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hc := SlabIntegralUnfolding.card_pos X
  have i1 := integrableOn_mul_detProduct_cpow X (h₁ (X.tag σ)) hc σ (hF.1 σ hσ).1
  have i2 := integrableOn_mul_detProduct_cpow X (h₂ (X.tag σ)) hc σ (hF.1 σ hσ).1
  have e : (fun y => (φ₁ (y, X.tag σ) + a * φ₂ (y, X.tag σ)) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) =
      fun y => φ₁ (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) + a * (φ₂ (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) := by
    funext y; ring
  rw [e, integral_add i1 (i2.const_mul a), integral_const_mul]
  ring

variable (X Y : Setup K N)

def fsum (f : (mix X Y).Z → ℂ) (z : X.Z) : ℂ := ∑ x ∈ fib X Y z.2, f (z.1, x)

variable {X Y} (hVU : Y.U ≤ X.U)
include hVU

theorem adet_out_eq_of_mem_fibre {A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U} (hx : x ∈ fib X Y A) : Setup.adet x.out = Setup.adet A.out := by
  have hu : A.out⁻¹ * x.out ∈ X.U := (levelProjection_eq_iff hVU x A).1 ((mem_fib hVU A x).1 hx)
  have hxo : x.out = A.out * (A.out⁻¹ * x.out) := by group
  rw [hxo, z6quo.adelicDet_mul₄, z6quo.adet_eq_one_of_mem X hu, mul_one]

theorem m_fib (y : X.H) {A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U} (hx : x ∈ fib X Y A) :
    (mix X Y).m (y, x) = X.m (y, A) := by
  show X.detProduct₂ y * Setup.adet x.out = X.detProduct₂ y * Setup.adet A.out
  rw [adet_out_eq_of_mem_fibre hVU hx]

theorem m_rho (z : (mix X Y).Z) : (mix X Y).m z = X.m (rho X Y z) :=
  m_fib hVU z.1 ((mem_fib hVU _ _).2 rfl)

theorem short_fib (hS : X.Std) {c : ℝ} {z : X.Z} (h : X.Short c z) {x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U} (hx : x ∈ fib X Y z.2) :
    (mix X Y).Short c (z.1, x) := by
  obtain ⟨v, hv, hlat, hlen⟩ := h
  have hu : z.2.out⁻¹ * x.out ∈ X.U := (levelProjection_eq_iff hVU x z.2).1 ((mem_fib hVU z.2 x).1 hx)
  have hxo : x.out = z.2.out * (z.2.out⁻¹ * x.out) := by group
  refine ⟨v, hv, ?_, ?_⟩
  · show Setup.InLat x.out v
    rw [hxo]; exact CapProductCycle.inLat_mul X hS hu hlat
  · unfold Setup.scaleFreeLength at hlen ⊢
    rw [m_fib hVU z.1 hx]
    exact hlen

theorem adm_fibre_sum (hS : X.Std) {c : ℝ} {f : (mix X Y).Z → ℂ} (hf : Adm (mix X Y) c f) : Adm X c (fsum X Y f) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun a => ?_, fun g z => ?_, fun z hz => ?_⟩
  · show ContinuousOn (fun y => ∑ x ∈ fib X Y a, f (y, x)) X.cone
    exact continuousOn_finset_sum _ fun x _ => h1 x
  · show ∑ x ∈ fib X Y (iK K N g • z.2), f (X.act g z.1, x) = _
    rw [sum_fib_smul hVU]
    exact Finset.sum_congr rfl fun x _ => h2 g (z.1, x)
  · exact Finset.sum_eq_zero fun x hx => h3 _ (short_fib hVU hS hz hx)

theorem isFundamentalDomain_preimage_rho {DX : Set X.Z} (hDX : X.IsStrictFundamentalDomain DX) : (mix X Y).IsStrictFundamentalDomain (rho X Y ⁻¹' DX) := by
  refine ⟨(rho_meas X Y) hDX.1, fun z hz => ?_, fun z hz => ?_⟩
  · have := hDX.2.1 (rho X Y z) hz
    exact this
  obtain ⟨g, hg, hu⟩ := hDX.2.2 (rho X Y z) hz
  have e : ∀ g' : GL (Fin N) K, ((mix X Y).act g' z.1, iK K N g' • z.2) ∈ rho X Y ⁻¹' DX ↔
      (X.act g' (rho X Y z).1, iK K N g' • (rho X Y z).2) ∈ DX := fun g' => by
    simp only [Set.mem_preimage, rho, levelProjection_smul hVU]; rfl
  exact ⟨g, (e g).2 hg, fun g' hg' => hu g' ((e g').1 hg')⟩

theorem slab_preimage_rho (DX : Set X.Z) : (mix X Y).slab (rho X Y ⁻¹' DX) = rho X Y ⁻¹' X.slab DX := by
  ext z
  simp only [Setup.slab, Set.mem_setOf_eq, Set.mem_preimage, m_rho hVU z]

end ArtinGaloisProofs.z4pull
