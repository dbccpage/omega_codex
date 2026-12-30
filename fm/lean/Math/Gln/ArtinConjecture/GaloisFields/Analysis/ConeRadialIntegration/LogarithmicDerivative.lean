import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.CupProductOnCone
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ConeRadialIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev J (X : Setup K N) : Type := Unit ⊕ (Fin X.q' ⊕ Fin X.q)

theorem hermitianMatrix_add₂ (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; push_cast; ring

theorem hermitianMatrix_smul (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

def dlogLinearMap (y : X.H) : X.H →ₗ[ℝ] ℂ where
  toFun := X.dlog y
  map_add' v w := by
    simp only [Setup.dlog, Pi.add_apply, hermitianMatrix_add₂, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Setup.dlog, Pi.smul_apply, hermitianMatrix_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply,
      Finset.smul_sum]
    rfl

theorem dlogLinearMap_apply (y v : X.H) : dlogLinearMap X y v = X.dlog y v := rfl

def dotProductBilinear : (X.δ → ℂ) →ₗ[ℝ] (X.δ → ℂ) →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v => u ⬝ᵥ v) (fun u u' v => add_dotProduct u u' v)
    (fun c u v => smul_dotProduct c u v) (fun u v v' => dotProduct_add u v v')
    (fun c u v => dotProduct_smul c u v)

def RadialProductMultilinear (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : J X => X.H) ℂ :=
  (LinearMap.mul' ℝ ℂ).compMultilinearMap
    ((MultilinearMap.ofSubsingleton ℝ X.H ℂ () (dlogLinearMap X y)).domCoprod
      ((TensorProduct.lift (dotProductBilinear X)).compMultilinearMap
        (β.toContinuousMultilinearMap.toMultilinearMap.domCoprod η.toContinuousMultilinearMap.toMultilinearMap)))

def RadialProductAlternating (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.H [⋀^J X]→ₗ[ℝ] ℂ := (RadialProductMultilinear X y β η).alternatization

theorem radialProductAlternating_apply (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (u : J X → X.H) : RadialProductAlternating X y β η u = ∑ τ : Equiv.Perm (J X), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      (X.dlog y (u (τ (.inl ()))) * (β (fun i => u (τ (.inr (.inl i)))) ⬝ᵥ η (fun i => u (τ (.inr (.inr i)))))) := by
  simp only [RadialProductAlternating, MultilinearMap.alternatization_apply, RadialProductMultilinear, MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    LinearMap.mul'_apply, MultilinearMap.ofSubsingleton_apply_apply, dlogLinearMap_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem top_eq (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.top y β η = ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * RadialProductAlternating X y β η (fun j => X.e (X.b₀ j)) := by
  rw [radialProductAlternating_apply, Setup.top]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring


def eqJ : X.H ≃ₗ[ℝ] (J X → ℝ) where
  toFun y j := y (X.b₀ j).1 (X.b₀ j).2.1 (X.b₀ j).2.2
  invFun z σ a b := z (X.b₀.symm (σ, a, b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by funext σ a b; simp
  right_inv z := by funext j; simp

def bH : Module.Basis (J X) ℝ X.H := Module.Basis.ofEquivFun (eqJ X)

theorem coneBasis_apply (j : J X) : bH X j = X.e (X.b₀ j) := by
  rw [bH, Module.Basis.coe_ofEquivFun]
  funext σ a b
  simp only [eqJ, LinearEquiv.coe_symm_mk', Setup.e, Pi.single_apply]
  by_cases h : (σ, a, b) = X.b₀ j
  · rw [if_pos h, if_pos (by rw [h]; simp)]
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [← h']; simp)]

theorem bH_repr_eq_entry (y : X.H) (j : J X) : (bH X).repr y j = y (X.b₀ j).1 (X.b₀ j).2.1 (X.b₀ j).2.2 := by
  rw [bH, Module.Basis.ofEquivFun_repr_apply]; rfl

theorem radialProductAlternating_eq_det_mul (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (u : J X → X.H) : RadialProductAlternating X y β η u = ((bH X).det u : ℂ) * RadialProductAlternating X y β η (bH X) := by
  have hre := (Complex.reLm.compAlternatingMap (RadialProductAlternating X y β η)).eq_smul_basis_det (bH X)
  have him := (Complex.imLm.compAlternatingMap (RadialProductAlternating X y β η)).eq_smul_basis_det (bH X)
  have h1 := congrArg (fun f => f u) hre
  have h2 := congrArg (fun f => f u) him
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
    Complex.reLm_coe, Complex.imLm_coe] at h1 h2
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rw [h1]; ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rw [h2]; ring

theorem alternating_add_smul_first_to_rest {M R : Type*} [AddCommGroup M] [CommRing R] [Module R M] {Nn : Type*} [AddCommGroup Nn]
    [Module R Nn] {κ : Type*} [Fintype κ] (f : M [⋀^(Unit ⊕ κ)]→ₗ[R] Nn) (a : M) (v : κ → M) (c : κ → R) :
    f (Sum.elim (fun _ => a) (fun k => v k + c k • a)) = f (Sum.elim (fun _ => a) v) := by
  have key : ∀ s : Finset κ, f (Sum.elim (fun _ => a) (fun k => v k + if k ∈ s then c k • a else 0)) =
      f (Sum.elim (fun _ => a) v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hu : Sum.elim (fun _ => a) (fun k' => v k' + if k' ∈ insert k s then c k' • a else 0) =
          Function.update (Sum.elim (fun _ => a) (fun k' => v k' + if k' ∈ s then c k' • a else 0)) (Sum.inr k : Unit ⊕ κ)
            ((v k + 0) + c k • a) := by
        funext j; rcases j with j | j
        · simp
        · by_cases hj : j = k
          · subst hj; simp [hk]
          · simp [hj]
      rw [hu, f.map_update_add, f.map_update_smul]
      have hz : f (Function.update (Sum.elim (fun _ => a) (fun k' => v k' + if k' ∈ s then c k' • a else 0))
          (Sum.inr k : Unit ⊕ κ) a) = 0 := by
        apply f.map_eq_zero_of_eq _ (i := .inl ()) (j := .inr k) _ (by simp)
        simp
      rw [hz, smul_zero, add_zero, ← ih]
      congr 1
      funext j; rcases j with j | j
      · simp
      · by_cases hj : j = k
        · subst hj; simp [hk]
        · simp [Function.update_of_ne (show (Sum.inr j : Unit ⊕ κ) ≠ .inr k by simpa using hj)]
  have := key Finset.univ
  simpa using this

theorem alternating_add_sum_rest_to_first {M R : Type*} [AddCommGroup M] [CommRing R] [Module R M] {Nn : Type*} [AddCommGroup Nn]
    [Module R Nn] {κ : Type*} [Fintype κ] (f : M [⋀^(Unit ⊕ κ)]→ₗ[R] Nn) (a : M) (v : κ → M) (c : κ → R) :
    f (Sum.elim (fun _ => a + ∑ k, c k • v k) v) = f (Sum.elim (fun _ => a) v) := by
  have key : ∀ s : Finset κ, f (Sum.elim (fun _ => a + ∑ k ∈ s, c k • v k) v) = f (Sum.elim (fun _ => a) v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hu : Sum.elim (fun _ => a + ∑ k' ∈ insert k s, c k' • v k') v =
          Function.update (Sum.elim (fun _ => a + ∑ k' ∈ s, c k' • v k') v) (Sum.inl () : Unit ⊕ κ)
            ((a + ∑ k' ∈ s, c k' • v k') + c k • v k) := by
        funext j; rcases j with j | j
        · simp [Finset.sum_insert hk]; abel
        · simp
      rw [hu, f.map_update_add, f.map_update_smul]
      have hz : f (Function.update (Sum.elim (fun _ => a + ∑ k' ∈ s, c k' • v k') v) (Sum.inl () : Unit ⊕ κ) (v k)) = 0 := by
        apply f.map_eq_zero_of_eq _ (i := .inl ()) (j := .inr k) _ (by simp)
        simp
      rw [hz, smul_zero, add_zero, ← ih]
      congr 1
      funext j; rcases j with j | j <;> simp
  simpa using key Finset.univ


theorem radialProductAlternating_basic_self (y : X.H) (β : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (η : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (hβ : ∀ v i, v i = y → β v = 0) (hη : ∀ v i, v i = y → η v = 0) (v : Fin X.q' ⊕ Fin X.q → X.H) :
    RadialProductAlternating X y β η (Sum.elim (fun _ => y) v) = X.dlog y y * ∑ τ : Equiv.Perm (Fin X.q' ⊕ Fin X.q),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (β (fun i => v (τ (.inl i))) ⬝ᵥ η (fun i => v (τ (.inr i)))) := by
  rw [radialProductAlternating_apply, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective (fun τ => Equiv.Perm.sumCongr (Equiv.refl Unit) τ)
  · intro τ τ' h
    ext k
    have := congrArg (fun f : Equiv.Perm (J X) => f (.inr k)) h
    simpa using this
  · intro τ hτ
    have hne : τ (.inl ()) ≠ .inl () := by
      intro h0
      apply hτ
      have hmaps : Set.MapsTo τ (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨u, rfl⟩
        exact ⟨(), by rw [h0]⟩
      obtain ⟨⟨σa, σb⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
      refine ⟨σb, ?_⟩
      rw [← hσ]
      have : σa = Equiv.refl Unit := Subsingleton.elim _ _
      subst this
      rfl
    set j := τ.symm (.inl ()) with hj
    have hjτ : τ j = .inl () := by simp [hj]
    rcases j with j | j | j
    · exact absurd (by simpa using hjτ) hne
    · have : β (fun i => Sum.elim (fun _ => y) v (τ (.inr (.inl i)))) = 0 := hβ _ j (by simp [hjτ])
      rw [this, zero_dotProduct, mul_zero, mul_zero]
    · have : η (fun i => Sum.elim (fun _ => y) v (τ (.inr (.inr i)))) = 0 := hη _ j (by simp [hjτ])
      rw [this, dotProduct_zero, mul_zero, mul_zero]
  · intro τ
    simp only [Equiv.Perm.sumCongr_apply, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Equiv.refl_apply]
    ring

theorem cone_smul {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) : r • x ∈ X.cone := by
  intro σ
  have : hm ((r • x) σ) = r • hm (x σ) := by
    rw [Pi.smul_apply, hermitianMatrix_smul]; rfl
  rw [this]
  exact (hx σ).smul hr

theorem dlog_self {x : X.H} (hx : x ∈ X.cone) : X.dlog x x = (Fintype.card X.Φ * N : ℕ) := by
  simp only [Setup.dlog]
  have : ∀ σ : X.Φ, ((hm (x σ))⁻¹ * hm (x σ)).trace = N := by
    intro σ
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hx σ).isUnit), Matrix.trace_one]
    simp
  rw [Finset.sum_congr rfl fun σ _ => this σ]
  simp

end ArtinGaloisProofs.ConeRadialIntegral
