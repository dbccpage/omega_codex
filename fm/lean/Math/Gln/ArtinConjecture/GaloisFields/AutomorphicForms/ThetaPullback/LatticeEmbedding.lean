import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.LatticeCosets
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem prod_norm_emb (x : K) : ∏ τ : K →+* ℂ, ‖τ x‖ = |Algebra.norm ℚ x| := by
  have h := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f x‖)
      (fun φ => ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]

theorem norm_lb (x : 𝓞 K) (hx : x ≠ 0) : ∃ σ : X.Φ, 1 ≤ ‖σ.1 (algebraMap (𝓞 K) K x)‖ := by
  by_contra hc
  simp only [not_exists, not_le] at hc
  have hall : ∀ τ : K →+* ℂ, ‖τ (algebraMap (𝓞 K) K x)‖ < 1 := by
    intro τ
    by_cases h : τ ∈ X.Φ
    · exact hc ⟨τ, h⟩
    · have := hc ⟨_, conj_mem X τ h⟩
      simpa using this
  have hx' : (algebraMap (𝓞 K) K x) ≠ 0 := by
    simpa using hx
  have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ (algebraMap (𝓞 K) K x)| := by
    rw [show algebraMap (𝓞 K) K x = (x : K) from rfl, ← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs,
      Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
  rw [← prod_norm_emb, ← Finset.prod_const_one] at h1
  refine absurd h1 (not_le.mpr ?_)
  exact Finset.prod_lt_prod_of_nonempty₀ (fun τ _ => norm_pos_iff.mpr (τ.injective.ne hx' |>.trans_eq (map_zero τ) |> fun h => by simpa using h))
    (fun τ _ => hall τ) Finset.univ_nonempty

theorem lat_small (D : ℕ) (hD : 0 < D) (y : X.ι → ℂ) (hy : y ∈ lat X D) (hs : ‖y‖ < 1) : y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  have hz : z = 0 := by
    refine Matrix.ext fun a b => ?_
    by_contra hne
    obtain ⟨σ, hσ⟩ := norm_lb X (z a b) (by simpa using hne)
    have h1 : ‖(scaledIntegralEmbeddingLattice X D z) (σ, a, b)‖ < 1 := (norm_le_pi_norm _ _).trans_lt hs
    have h2 : ‖(scaledIntegralEmbeddingLattice X D z) (σ, a, b)‖ = D * ‖σ.1 (algebraMap (𝓞 K) K (z a b))‖ := by
      simp [scaledIntegralEmbeddingLattice]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith [norm_nonneg (σ.1 (algebraMap (𝓞 K) K (z a b)))]
  rw [hz]
  simp

theorem lat_discrete (D : ℕ) (hD : 0 < D) : DiscreteTopology (lat X D) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have e : ({0} : Set (lat X D)) = Subtype.val ⁻¹' Metric.ball 0 1 := by
    ext ⟨y, hy⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      have : y = 0 := congrArg Subtype.val h
      simp [this]
    · intro h
      exact Subtype.ext (lat_small X D hD y hy h)
  rw [e]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

theorem sum_dite_phi (f : X.Φ → ℂ) :
    ∑ τ : K →+* ℂ, (if h : τ ∈ X.Φ then f ⟨τ, h⟩ else 0) = ∑ σ : X.Φ, f σ := by
  rw [← Finset.sum_subset (Finset.subset_univ X.Φ) (fun σ _ h => dif_neg h), ← Finset.sum_coe_sort X.Φ]
  exact Finset.sum_congr rfl fun σ _ => dif_pos σ.2

def cj : (K →+* ℂ) ≃ (K →+* ℂ) where
  toFun τ := (starRingEnd ℂ).comp τ
  invFun τ := (starRingEnd ℂ).comp τ
  left_inv τ := by ext; simp
  right_inv τ := by ext; simp

theorem dedekind_independence_cmType (c : X.Φ → ℂ) (h : ∀ x : K, (∑ σ : X.Φ, c σ * σ.1 x).re = 0) (σ : X.Φ) : c σ = 0 := by
  set e : (K →+* ℂ) → ℂ := fun τ => if h : τ ∈ X.Φ then c ⟨τ, h⟩ else 0
  have hS : ∀ x, ∑ σ : X.Φ, c σ * σ.1 x = ∑ τ, e τ * τ x := by
    intro x
    rw [← sum_dite_phi]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ X.Φ <;> simp [e, hτ]
  have hconj : ∀ x, star (∑ τ, e τ * τ x) = ∑ τ, star (e (cj τ)) * τ x := by
    intro x
    rw [star_sum]
    rw [← Equiv.sum_comp cj]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [star_mul']
    simp [cj]
  have hz : ∀ x, ∑ τ, (e τ + star (e (cj τ))) * τ x = 0 := by
    intro x
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← hconj, ← hS]
    have := Complex.add_conj (∑ σ : X.Φ, c σ * σ.1 x)
    rw [h x] at this
    simpa using this
  have hli : LinearIndependent ℂ (fun τ : K →+* ℂ => (τ : K → ℂ)) :=
    (linearIndependent_monoidHom K ℂ).comp (fun τ : K →+* ℂ => (τ : K →* ℂ))
      (fun a b hab => RingHom.ext fun x => DFunLike.congr_fun hab x)
  have h0 := Fintype.linearIndependent_iff.mp hli (fun τ => e τ + star (e (cj τ)))
    (funext fun x => by simpa [Finset.sum_apply] using hz x) σ.1
  have hn : cj σ.1 ∉ X.Φ := (X.typ σ.1).mp σ.2
  have he1 : e σ.1 = c σ := dif_pos σ.2
  have he2 : e (cj σ.1) = 0 := dif_neg hn
  rw [he1, he2, star_zero, add_zero] at h0
  exact h0

def reForm (c : X.Φ → ℂ) : K →ₗ[ℚ] ℝ where
  toFun x := (∑ σ : X.Φ, c σ * σ.1 x).re
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' q x := by
    have e : ∀ σ : X.Φ, c σ * σ.1 ((q : K) * x) = ((q : ℝ) : ℂ) * (c σ * σ.1 x) := fun σ => by
      rw [map_mul, map_ratCast, Complex.ofReal_ratCast]; ring
    simp only [Rat.smul_def, RingHom.id_apply]
    simp only [e, ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem dedekind_re_sum_embedding_eq_zero_of_integers (c : X.Φ → ℂ) (h : ∀ x : 𝓞 K, (∑ σ : X.Φ, c σ * σ.1 (algebraMap (𝓞 K) K x)).re = 0) (x : K) :
    (∑ σ : X.Φ, c σ * σ.1 x).re = 0 := by
  have hb : reForm X c = 0 := (integralBasis K).ext fun i => by
    rw [integralBasis_apply]
    exact h _
  exact LinearMap.congr_fun hb x

theorem lat_span (D : ℕ) (hD : 0 < D) : Submodule.span ℝ (lat X D : Set (X.ι → ℂ)) = ⊤ := by
  by_contra hs
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hs)
  set α : X.ι → ℝ := fun i => f (Pi.single i 1)
  set β : X.ι → ℝ := fun i => f (Pi.single i I)
  have hdec : ∀ y : X.ι → ℂ, f y = ∑ i, (α i * (y i).re + β i * (y i).im) := by
    intro y
    have hy : y = ∑ i, ((y i).re • (Pi.single i 1 : X.ι → ℂ) + (y i).im • (Pi.single i I : X.ι → ℂ)) := by
      ext j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.real_smul, mul_one]
      exact (Complex.re_add_im (y j)).symm
    conv_lhs => rw [hy]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hc : ∀ (a b : Fin N) (σ : X.Φ), (α (σ, a, b) : ℂ) - (β (σ, a, b) : ℂ) * I = 0 := by
    intro a b
    refine dedekind_independence_cmType X _ (dedekind_re_sum_embedding_eq_zero_of_integers X _ fun x => ?_)
    set z : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of fun a' b' => if a' = a ∧ b' = b then x else 0
    have hy : f (scaledIntegralEmbeddingLattice X D z) = 0 := hfk (Submodule.subset_span ⟨z, rfl⟩)
    rw [hdec] at hy
    simp only [Fintype.sum_prod_type] at hy
    have hy2 : ∑ σ : X.Φ, (α (σ, a, b) * ((D : ℂ) * σ.1 (algebraMap (𝓞 K) K x)).re +
        β (σ, a, b) * ((D : ℂ) * σ.1 (algebraMap (𝓞 K) K x)).im) = 0 := by
      rw [← hy]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [scaledIntegralEmbeddingLattice, z]
      · intro b' _ hb'; simp [scaledIntegralEmbeddingLattice, z, hb']
      · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [scaledIntegralEmbeddingLattice, z, ha']
      · simp
    have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have e : ∀ w : ℂ, ((D : ℂ) * w).re = D * w.re ∧ ((D : ℂ) * w).im = D * w.im := fun w => by
      constructor <;> simp
    simp only [e] at hy2
    have : (D : ℝ) * (∑ σ : X.Φ, ((α (σ, a, b) : ℂ) - (β (σ, a, b) : ℂ) * I) * σ.1 (algebraMap (𝓞 K) K x)).re = 0 := by
      rw [← hy2, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    exact (mul_eq_zero.mp this).resolve_left hDn
  apply hf0
  refine LinearMap.ext fun y => ?_
  rw [hdec, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i => ?_
  intro _
  obtain ⟨σ, a, b⟩ := i
  have h1 := hc a b σ
  have hα : α (σ, a, b) = 0 := by simpa using congrArg Complex.re h1
  have hβ : β (σ, a, b) = 0 := by simpa using congrArg Complex.im h1
  rw [hα, hβ]; ring

theorem scaledIntegralEmbeddingIsLattice_holds : ScaledIntegralEmbeddingIsLattice := by
  intro K _ _ N X D hD
  have := lat_discrete X D hD
  exact ⟨inferInstance, ⟨lat_span X D hD⟩⟩

end ArtinGaloisProofs.z6pull
