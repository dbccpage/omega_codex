import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.ScalarLieDerivative
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped Classical
namespace ArtinGaloisProofs.twNorm

variable {n : ℕ}

theorem lie_scal {𝕜 : Type} [RCLike 𝕜] {F : Type} [Field F] [NumberField F] {w : InfinitePlace F}
    (e : w.Completion ≃+* 𝕜) {ψ : RamanujanSelberg.G F n → ℂ} (c : (RamanujanSelberg.Ad F)ˣ →* ℂ)
    (hc : ∀ z g, ψ (RamanujanSelberg.blockScalarDiagonal n z * g) = c z * ψ g) (g : RamanujanSelberg.G F n) (x : 𝕜) :
    RamanujanSelberg.lie (MonoidHom.id (GL (Fin n) 𝕜)) (x • (1 : Matrix (Fin n) (Fin n) 𝕜)) (fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) 1 =
      RamanujanSelberg.lie (RamanujanSelberg.infinitePlaceEmbedding w e) (single 0 0 x) (CyclicBaseChange.CentralCharacterForm.psi c) 1 * ψ g := by
  rw [CyclicBaseChange.CentralCharacterForm.lie_exp]
  have : (fun t : ℝ => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e (1 * (Matrix.isUnit_exp ((t : 𝕜) • (x • (1 : Matrix (Fin n) (Fin n) 𝕜)))).unit))) =
      fun t : ℝ => CyclicBaseChange.CentralCharacterForm.psi c (RamanujanSelberg.infinitePlaceEmbedding w e (RamanujanSelberg.blockScalarDiagonal 1 (CyclicBaseChange.CentralCharacterForm.eu ((t : 𝕜) * x)))) * ψ g := by
    funext t
    have h1 : (Matrix.isUnit_exp ((t : 𝕜) • (x • (1 : Matrix (Fin n) (Fin n) 𝕜)))).unit = AutomorphicRepresentationsGL.matrixExpGL (x • 1) t := rfl
    rw [one_mul, h1, exp_smul_one_eq_scalar, CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, ← CyclicBaseChange.CentralCharacterForm.scalarGL_comm₃, hc]
    rfl
  show deriv (fun t : ℝ => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e (1 * (Matrix.isUnit_exp ((t : 𝕜) • (x • (1 : Matrix (Fin n) (Fin n) 𝕜)))).unit))) 0 = _
  rw [this, deriv_mul_const_field']

theorem sum_eq_derivative_centralCharacter {𝕜 : Type} [RCLike 𝕜] {F : Type} [Field F] [NumberField F] (hn : 0 < n) {w : InfinitePlace F}
    (e : w.Completion ≃+* 𝕜) {ψ : RamanujanSelberg.G F n → ℂ} {l : Multiset ℂ} (hI : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) ψ l) (hne : ψ ≠ 0)
    (c : (RamanujanSelberg.Ad F)ˣ →* ℂ) (hc : ∀ z g, ψ (RamanujanSelberg.blockScalarDiagonal n z * g) = c z * ψ g) :
    l.sum = RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w e) 0 0 (CyclicBaseChange.CentralCharacterForm.psi c) 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hs : AutomorphicRepresentationsGL.SmoothG fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h) := RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt hI.2.1 g
  have ht := trace_dE' hn (RamanujanSelberg.infinitePlaceEmbedding w e) hI g
  have e2 : ∑ b, RamanujanSelberg.elementaryLieDerivative (MonoidHom.id (GL (Fin n) 𝕜)) b b (fun h => ψ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) 1 =
      RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w e) 0 0 (CyclicBaseChange.CentralCharacterForm.psi c) 1 * ψ g := by
    simp only [RamanujanSelberg.elementaryLieDerivative]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_single' hs, sum_single' hs,
      lie_scal e c hc, lie_scal e c hc]
    ring
  rw [e2] at ht
  exact (mul_right_cancel₀ hg ht).symm

theorem inf_psi {F : Type} [Field F] [NumberField F] {h : RamanujanSelberg.Form F} (hs : ArtinGalois.Aut.Sph h.φ) {c : (RamanujanSelberg.Ad F)ˣ →* ℂ}
    (hc : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ h c) {ψ : RamanujanSelberg.G F h.n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan h.φ) (hne : ψ ≠ 0) {τ : F →+* ℂ}
    {l : Multiset ℂ} (hI : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l) : RamanujanSelberg.HasInfinitesimalCharacter τ (CyclicBaseChange.CentralCharacterForm.psi c) {l.sum} := by
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 h.cusp.ne
  have G := ArtinGaloisProofs.F8B_cen.good_of_mem h.cusp hs h0 hψ
  have hcc : ∀ z, ArtinGaloisProofs.F8B_cen.cc h.φ g0 z = c z := fun z => by
    have a := ArtinGaloisProofs.F8B_cen.cc_spec h.cusp h0 z g0
    rw [hc.cen] at a
    exact (mul_right_cancel₀ h0 a).symm
  have cen : ∀ z g, ψ (RamanujanSelberg.blockScalarDiagonal h.n z * g) = c z * ψ g := fun z g => by rw [G.cen, hcc]
  have hcu := ((ArtinGaloisProofs.F8B_cen.cen_main h.cusp hs hψ hne).1).1
  let hf : RamanujanSelberg.Form F := ⟨h.n, h.pos, ψ, hcu⟩
  have hC : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ hf c := ⟨hc.cont, cen, hc.nrm⟩
  refine ⟨fun e => ?_, fun e c1 c2 => ?_⟩
  · have hA : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) hf.φ l := hI.1 e
    have := CyclicBaseChange.CentralCharacterForm.infAt_psi hC hA
    rwa [← sum_eq_derivative_centralCharacter h.pos e hA hne c cen] at this
  · have hA : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) hf.φ l := hI.2 e c1 c2
    have := CyclicBaseChange.CentralCharacterForm.infAt_psi hC hA
    rwa [← sum_eq_derivative_centralCharacter h.pos e hA hne c cen] at this

theorem placeZ_eq {F : Type} [Field F] [NumberField F] {w : InfinitePlace F} {c c' : (RamanujanSelberg.Ad F)ˣ →* ℂ} {D D' : ℂ}
    {Z Z' : ℝ → (RamanujanSelberg.Ad F)ˣ} (h : CyclicBaseChange.CentralCharacterForm.PlaceZ w c D Z) (h' : CyclicBaseChange.CentralCharacterForm.PlaceZ w c' D' Z') : Z = Z' := by
  funext t
  refine Units.ext (Prod.ext (funext fun w' => ?_) ((h.snd t).trans (h'.snd t).symm))
  by_cases hw : w' = w
  · subst hw
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w').injective ((h.self t).trans (h'.self t).symm)
  · exact (h.ne t w' hw).trans (h'.ne t w' hw).symm

theorem der_sum {F : Type} [Field F] [NumberField F] {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} {s : (F →+* ℂ) → ℂ}
    (hs : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ (CyclicBaseChange.CentralCharacterForm.psi c) {s τ}) :
    ∃ Z : InfinitePlace F → ℝ → (RamanujanSelberg.Ad F)ˣ,
      (∀ w, CyclicBaseChange.CentralCharacterForm.PlaceZ w c (∑ τ with InfinitePlace.mk τ = w, s τ) (Z w)) ∧
      HasDerivAt (fun t => c (∏ w, Z w t)) (∑ τ, s τ) 0 := by
  choose Z hZ using CyclicBaseChange.CentralCharacterForm.place hs
  refine ⟨Z, hZ, ?_⟩
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun w t => c (Z w t)) (x := (0 : ℝ))
    (f' := fun w => ∑ τ with InfinitePlace.mk τ = w, s τ) fun w _ => (hZ w).der
  simp only [(hZ _).zero, map_one, Finset.prod_const_one, one_smul] at hd
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk s]
  simpa only [map_prod] using hd

theorem re_der_zero {c : ℝ → ℂ} {D : ℂ} (hd : HasDerivAt c D 0) (h0 : c 0 = 1) (h1 : ∀ t, ‖c t‖ = 1) :
    D.re = 0 := by
  have hr : HasDerivAt (fun t => (c t).re) D.re 0 := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    exact this
  have hmax : IsLocalMax (fun t => (c t).re) 0 := Filter.Eventually.of_forall fun t => by
    simp only [h0, Complex.one_re]
    exact (Complex.re_le_norm (c t)).trans (h1 t).le
  exact hmax.hasDerivAt_eq_zero hr

end ArtinGaloisProofs.twNorm
