import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.A6Core8
open ArtinGalois.BalanceStatements ContinuousLinearMap
set_option linter.unusedSectionVars false

variable {d : ℕ} {I : Type} [Fintype I]

abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev H (d : ℕ) (I : Type) := EuclideanSpace ℂ (Fin d × I)

@[simp] theorem tens_apply (k : E d) (v : I → ℂ) (x : Fin d × I) : tens k v x = k x.1 * v x.2 := rfl

theorem inner_tens (k k' : E d) (v v' : I → ℂ) :
    ⟪tens k v, tens k' v'⟫_ℂ = ⟪k, k'⟫_ℂ * ∑ t, v' t * conj (v t) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tens_apply, Fintype.sum_prod_type, Finset.sum_mul,
    map_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

def iota (t : I) : E d →ₗᵢ[ℂ] H d I where
  toFun k := tens k (Pi.single t 1)
  map_add' a b := by ext x; simp [add_mul]
  map_smul' a b := by ext x; simp [mul_assoc]
  norm_map' k := by
    show ‖tens k (Pi.single t 1)‖ = ‖k‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_tens, norm_eq_sqrt_re_inner (𝕜 := ℂ) k]
    simp [Pi.single_apply]

theorem iota_apply (t : I) (k : E d) : iota t k = tens k (Pi.single t 1) := rfl

theorem tens_sum (k : E d) (v : I → ℂ) : tens k v = ∑ t, v t • iota t k := by
  ext x
  simp [WithLp.ofLp_sum, iota_apply, Pi.single_apply, mul_comm]

def entryOperator (p : H d I →L[ℂ] H d I) (t t' : I) : E d →L[ℂ] E d :=
  adjoint (iota t).toContinuousLinearMap ∘L p ∘L (iota t').toContinuousLinearMap

theorem inner_entryOperator (p : H d I →L[ℂ] H d I) (t t' : I) (k : E d) :
    ⟪k, entryOperator p t t' k⟫_ℂ = ⟪iota t k, p (iota t' k)⟫_ℂ := by
  simp [entryOperator, adjoint_inner_right]

theorem norm_entryOperator_le_one (S : Submodule ℂ (H d I)) (t t' : I) : ‖entryOperator S.starProjection t t'‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun k => ?_
  calc ‖entryOperator S.starProjection t t' k‖ ≤ 1 * ‖S.starProjection (iota t' k)‖ :=
        le_of_opNorm_le (adjoint (iota t).toContinuousLinearMap) (by simpa using (iota t).norm_toContinuousLinearMap_le) _
    _ ≤ 1 * ‖k‖ := by
        simpa using S.norm_starProjection_apply_le (iota t' k)

theorem ent_symm (S : Submodule ℂ (H d I)) (t t' : I) (k : E d) :
    ⟪iota t' k, S.starProjection (iota t k)⟫_ℂ = conj ⟪iota t k, S.starProjection (iota t' k)⟫_ℂ := by
  rw [inner_conj_symm]
  exact (S.inner_starProjection_left_eq_right (iota t' k) (iota t k)).symm

theorem norm_ent_le (S : Submodule ℂ (H d I)) (t t' : I) (k : E d) :
    ‖⟪iota t k, S.starProjection (iota t' k)⟫_ℂ‖ ≤
      (‖S.starProjection (iota t k)‖ ^ 2 + ‖S.starProjection (iota t' k)‖ ^ 2) / 2 := by
  have e : ⟪iota t k, S.starProjection (iota t' k)⟫_ℂ =
      ⟪S.starProjection (iota t k), S.starProjection (iota t' k)⟫_ℂ := by
    rw [S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem _)]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖S.starProjection (iota t k)‖ - ‖S.starProjection (iota t' k)‖)]

theorem norm_ent_le_one (S : Submodule ℂ (H d I)) (t t' : I) {k : E d} (hk : ‖k‖ = 1) :
    ‖⟪iota t k, S.starProjection (iota t' k)⟫_ℂ‖ ≤ 1 := by
  refine (norm_ent_le S t t' k).trans ?_
  have h : ∀ s, ‖S.starProjection (iota s k)‖ ^ 2 ≤ 1 := fun s => by
    have h' := S.norm_starProjection_apply_le (iota s k)
    rw [LinearIsometry.norm_map, hk] at h'
    nlinarith [norm_nonneg (S.starProjection (iota s k))]
  linarith [h t, h t']

theorem ent_fix (S : Submodule ℂ (H d I)) (t : I) {k : E d} (hk : ‖k‖ = 1) (v : I → ℂ)
    (h : tens k v ∈ S) : ∑ t', ⟪iota t k, S.starProjection (iota t' k)⟫_ℂ * v t' = v t := by
  have e : ⟪iota t k, S.starProjection (tens k v)⟫_ℂ = v t := by
    rw [S.starProjection_eq_self_iff.2 h, iota_apply, inner_tens, inner_self_eq_norm_sq_to_K, hk]
    simp [Pi.single_apply]
  refine Eq.trans ?_ e
  rw [tens_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [map_smul, inner_smul_right]
  ring

def tensorIdIsometry (U : E d ≃ₗᵢ[ℂ] E d) : H d I →ₗᵢ[ℂ] H d I where
  toFun x := WithLp.toLp 2 fun a => U (WithLp.toLp 2 fun b => x (b, a.2)) a.1
  map_add' x y := by
    ext a
    simp only [PiLp.add_apply]
    rw [← Pi.add_def, WithLp.toLp_add, map_add, PiLp.add_apply]
  map_smul' c x := by
    ext a
    simp only [PiLp.smul_apply, RingHom.id_apply]
    rw [← Pi.smul_def, WithLp.toLp_smul, map_smul, PiLp.smul_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun b => x (b, t)))
    simp only [EuclideanSpace.norm_sq_eq] at h
    exact h

def ext1 (U : E d ≃ₗᵢ[ℂ] E d) : H d I ≃ₗᵢ[ℂ] H d I := (tensorIdIsometry U).toLinearIsometryEquiv rfl

theorem ext1_tens (U : E d ≃ₗᵢ[ℂ] E d) (k : E d) (v : I → ℂ) : ext1 U (tens k v) = tens (U k) v := by
  show tensorIdIsometry U (tens k v) = _
  ext a
  show U (WithLp.toLp 2 fun b => k b * v a.2) a.1 = U k a.1 * v a.2
  have e : (WithLp.toLp 2 fun b => k b * v a.2 : E d) = v a.2 • k := by
    ext b; simp [mul_comm]
  rw [e, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

def spn {G : Type} (k : G → E d) (W : Submodule ℂ (I → G → ℂ)) : Submodule ℂ (H d I) :=
  Submodule.span ℂ {y | ∃ x', ∃ w ∈ W, y = tens (k x') fun s => w s x'}

theorem ent_conj {G : Type} [Group G] (k : G → E d) (W : Submodule ℂ (I → G → ℂ))
    (hW : ∀ w ∈ W, ∀ t, IsClass (w t)) (a x : G) (U : E d ≃ₗᵢ[ℂ] E d)
    (hU : ∀ x, U (k x) = k (a * x * a⁻¹)) (t t' : I) :
    ⟪iota t (k (a * x * a⁻¹)), (spn k W).starProjection (iota t' (k (a * x * a⁻¹)))⟫_ℂ =
      ⟪iota t (k x), (spn k W).starProjection (iota t' (k x))⟫_ℂ := by
  have hmap : (spn k W).map (((ext1 U : H d I ≃ₗᵢ[ℂ] H d I).toLinearEquiv : H d I ≃ₗ[ℂ] H d I) : H d I →ₗ[ℂ] H d I) = spn k W := by
    rw [spn, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x', w, hw, rfl⟩, rfl⟩
      refine ⟨a * x' * a⁻¹, w, hw, ?_⟩
      show ext1 U (tens (k x') _) = _
      rw [ext1_tens, hU]
      congr 1
      funext s
      exact (hW w hw s a x').symm
    · rintro ⟨x', w, hw, rfl⟩
      refine ⟨tens (k (a⁻¹ * x' * a)) fun s => w s (a⁻¹ * x' * a), ⟨_, w, hw, rfl⟩, ?_⟩
      show ext1 U (tens _ _) = _
      rw [ext1_tens, hU]
      congr 1
      · group
      · funext s
        have := hW w hw s a (a⁻¹ * x' * a)
        rw [← this]
        group
  have e : ∀ s : I, iota s (k (a * x * a⁻¹)) = ext1 (I := I) U (iota s (k x)) := fun s => by
    rw [iota_apply, iota_apply, ext1_tens, hU]
  have h := Submodule.starProjection_map_apply (ext1 (I := I) U) (spn k W) (ext1 (I := I) U (iota t' (k x)))
  simp only [hmap, LinearIsometryEquiv.symm_apply_apply] at h
  rw [e, e, h, LinearIsometryEquiv.inner_map_map]

def pr (s : I) : H d I →L[ℂ] H d I := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun a => if a.2 = s then x a else 0
    map_add' := fun x y => by ext a; simp; split_ifs <;> simp
    map_smul' := fun c x => by ext a; simp }

def lam (l : I → ℝ) : H d I →L[ℂ] H d I := ∑ s, (l s : ℂ) • pr s

theorem lam_apply (l : I → ℝ) (x : H d I) (a : Fin d × I) : lam l x a = l a.2 * x a := by
  simp [lam, pr, WithLp.ofLp_sum]

theorem lam_tens (l : I → ℝ) (k : E d) (v : I → ℂ) : lam l (tens k v) = tens k fun s => l s * v s := by
  ext a
  rw [lam_apply, tens_apply, tens_apply]
  ring

theorem lam_inj {l : I → ℝ} (hl : ∀ s, l s ≠ 0) : Function.Injective (lam (d := d) l) := by
  intro x y h
  ext a
  have h' := congrArg (fun z : H d I => z a) h
  simp only [lam_apply] at h'
  exact mul_left_cancel₀ (by exact_mod_cast hl a.2) h'

def scale₃ {G : Type} (l : I → ℝ) : (I → G → ℂ) →ₗ[ℂ] (I → G → ℂ) where
  toFun w t := (l t : ℂ) • w t
  map_add' a b := by funext t; simp
  map_smul' c a := by funext t g; simp; ring

theorem spn_map_scl {G : Type} (k : G → E d) (W : Submodule ℂ (I → G → ℂ)) (l : I → ℝ) :
    spn k (W.map (scale₃ l)) = (spn k W).map ((lam (d := d) l : H d I →L[ℂ] H d I) : H d I →ₗ[ℂ] H d I) := by
  rw [spn, spn, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x', _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨x', w, hw, rfl⟩, by simp [lam_tens, scale₃]⟩
  · rintro ⟨_, ⟨x', w, hw, rfl⟩, rfl⟩
    exact ⟨x', _, ⟨w, hw, rfl⟩, by simp [lam_tens, scale₃]⟩

theorem proj_eq {F H' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
    (L : F →L[ℂ] H') (hL : Function.Injective L) :
    IsUnit (adjoint L ∘L L) ∧
      (LinearMap.range (L : F →ₗ[ℂ] H')).starProjection = L ∘L Ring.inverse (adjoint L ∘L L) ∘L adjoint L := by
  have hu : IsUnit (adjoint L ∘L L) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
    have hi : Function.Injective (adjoint L ∘L L : F →L[ℂ] F) := by
      intro a b h
      refine hL (sub_eq_zero.1 ?_)
      rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right]
      have : adjoint L (L (a - b)) = 0 := by
        simp only [map_sub]; exact sub_eq_zero.2 h
      rw [this, inner_zero_right]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := ((adjoint L ∘L L : F →L[ℂ] F) : F →ₗ[ℂ] F))).1 hi⟩
  refine ⟨hu, ?_⟩
  ext u
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  have h := congrArg (fun f : F →L[ℂ] F => f (adjoint L u)) (Ring.mul_inverse_cancel _ hu)
  simp at h
  show ⟪u - L (Ring.inverse (adjoint L ∘L L) (adjoint L u)), L v⟫_ℂ = 0
  rw [← adjoint_inner_left, map_sub, h, sub_self, inner_zero_left]

theorem continuous_range {X F H' : Type} [TopologicalSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
    (L : X → F →L[ℂ] H') (hc : Continuous L) (hi : ∀ x, Function.Injective (L x)) :
    Continuous fun x => (LinearMap.range (L x : F →ₗ[ℂ] H')).starProjection := by
  simp only [fun x => (proj_eq (L x) (hi x)).2]
  have hA : Continuous fun x => adjoint (L x) := adjoint.continuous.comp hc
  refine hc.clm_comp (Continuous.clm_comp ?_ hA)
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨u, hu⟩ := (proj_eq (L x) (hi x)).1
  have h := NormedRing.inverse_continuousAt u
  rw [hu] at h
  exact ContinuousAt.comp (g := Ring.inverse) (f := fun x => adjoint (L x) ∘L L x) h (hA.clm_comp hc).continuousAt

theorem continuous_proj (S : Submodule ℂ (H d I)) :
    Continuous fun x : I → ℝ =>
      (S.map ((lam (d := d) fun s => Real.exp (x s) : H d I →L[ℂ] H d I) : H d I →ₗ[ℂ] H d I)).starProjection := by
  obtain ⟨r, J, hJ, hr⟩ : ∃ (r : ℕ) (J : E r →L[ℂ] H d I), Function.Injective J ∧
      LinearMap.range (J : E r →ₗ[ℂ] H d I) = S := by
    let b := stdOrthonormalBasis ℂ S
    refine ⟨_, LinearMap.toContinuousLinearMap (S.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap),
      Subtype.val_injective.comp b.repr.symm.injective, ?_⟩
    show LinearMap.range (S.subtype ∘ₗ _) = S
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let L : (I → ℝ) → (E r →L[ℂ] H d I) := fun x => lam (fun s => Real.exp (x s)) ∘L J
  have hc : Continuous L := by
    refine Continuous.clm_comp ?_ continuous_const
    simp only [lam]
    fun_prop
  have hi : ∀ x, Function.Injective (L x) := fun x =>
    (lam_inj fun s => (Real.exp_pos _).ne').comp hJ
  have e : ∀ x, LinearMap.range (L x : E r →ₗ[ℂ] H d I) =
      S.map ((lam (d := d) fun s => Real.exp (x s) : H d I →L[ℂ] H d I) : H d I →ₗ[ℂ] H d I) := fun x => by
    show LinearMap.range (_ ∘ₗ (J : E r →ₗ[ℂ] H d I)) = _
    rw [LinearMap.range_comp, hr]
  have h := continuous_range L hc hi
  simp only [e] at h
  exact h

end ArtinGaloisProofs.A6Core8
