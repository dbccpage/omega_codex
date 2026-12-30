import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.StabilizerAction
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanCone
open ArtinGalois.Z ArtinGalois.OpenConeFanExistence

theorem isOpen_posDef_hermitianMatrix (N : ℕ) : IsOpen {x : Fin N → Fin N → ℝ | (hm x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hS : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have hF : Continuous (fun p : (Fin N → Fin N → ℝ) × (Fin N → ℂ) => (star p.2 ⬝ᵥ (hm p.1 *ᵥ p.2)).re) :=
    Complex.continuous_re.comp ((continuous_snd.star).dotProduct
      ((continuous_hm₂.comp continuous_fst).matrix_mulVec continuous_snd))
  have hpos : ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < (star v ⬝ᵥ (hm x0 *ᵥ v)).re := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv; exact zero_ne_one hv
    have := (posDef_iff_dotProduct_mulVec.mp hx0).2 hv0
    exact (Complex.lt_def.mp this).1
  have hev : ∀ᶠ x in nhds x0, ∀ v ∈ Metric.sphere (0 : Fin N → ℂ) 1, 0 < (star v ⬝ᵥ (hm x *ᵥ v)).re :=
    hS.eventually_forall_of_forall_eventually fun v hv =>
      (hF.tendsto (x0, v)).eventually (lt_mem_nhds (hpos v hv))
  filter_upwards [hev] with x hx
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hermitianMatrix x, fun v hv => ?_⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set r : ℝ := ‖v‖ with hr
  have hu : ((r⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have h1 := hx _ hu
  have hv' : star v ⬝ᵥ (hm x *ᵥ v) =
      ((r ^ 2 : ℝ) : ℂ) * (star (((r⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (hm x *ᵥ (((r⁻¹ : ℝ) : ℂ) • v))) := by
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : r ^ 2 * r⁻¹ * r⁻¹ = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_mul]
  rw [Complex.lt_def]
  refine ⟨?_, ?_⟩
  · rw [hv', Complex.re_ofReal_mul]
    simp only [Complex.zero_re]
    exact mul_pos (by positivity) h1
  · have := (isHermitian_hermitianMatrix x).im_star_dotProduct_mulVec_self v
    simp only [Complex.zero_im]
    exact this.symm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem cone_open : IsOpen X.cone := by
  have : X.cone = ⋂ σ, (fun x : X.H => x σ) ⁻¹' {y | (hm y).PosDef} := by
    ext x; simp [Setup.cone]
  rw [this]
  exact isOpen_iInter_of_finite fun σ => (isOpen_posDef_hermitianMatrix N).preimage (continuous_apply σ)

theorem gm_isUnit (g : GL (Fin N) K) (σ : X.Φ) : IsUnit (gm X g σ) :=
  (Units.isUnit g).map (σ.1.mapMatrix)

theorem act_cone (g : GL (Fin N) K) (x : X.H) (hx : x ∈ X.cone) : X.act g x ∈ X.cone := by
  intro σ
  rw [hermitianMatrix_act_eq]
  exact (hx σ).mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (gm_isUnit X g σ))

theorem phi_nonempty : ∃ σ : K →+* ℂ, σ ∈ X.Φ := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩
  by_cases h : σ ∈ X.Φ
  · exact ⟨σ, h⟩
  · refine ⟨(starRingEnd ℂ).comp σ, ?_⟩
    have e : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by
      ext a; simp
    rw [X.typ, e]; exact h

theorem cone_convex : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  show (hm ((a • x + b • y) σ)).PosDef
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_add_distrib, hermitianMatrix_smul_ofReal, hermitianMatrix_smul_ofReal]
  rcases hb.lt_or_eq with hb' | hb'
  · exact Matrix.PosDef.posSemidef_add ((hx σ).posSemidef.smul (Complex.zero_le_real.mpr ha))
      ((hy σ).smul (Complex.zero_lt_real.mpr hb'))
  · have ha1 : a = 1 := by linarith
    subst ha1; rw [← hb']; simpa using hx σ

theorem cone_smul (x : X.H) (hx : x ∈ X.cone) (t : ℝ) (ht : 0 < t) : t • x ∈ X.cone := by
  intro σ
  show (hm ((t • x) σ)).PosDef
  rw [Pi.smul_apply, hermitianMatrix_smul_ofReal]
  exact (hx σ).smul (Complex.zero_lt_real.mpr ht)

theorem isClosed_posSemidef_hermitianMatrix : IsClosed {x : X.H | ∀ σ, (hm (x σ)).PosSemidef} := by
  have : {x : X.H | ∀ σ, (hm (x σ)).PosSemidef} =
      ⋂ σ, ⋂ v : Fin N → ℂ, {x : X.H | 0 ≤ star v ⬝ᵥ (hm (x σ) *ᵥ v)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec]
    exact ⟨fun h σ v => (h σ).2 v, fun h σ => ⟨isHermitian_hermitianMatrix _, h σ⟩⟩
  rw [this]
  refine isClosed_iInter fun σ => isClosed_iInter fun v => isClosed_le continuous_const ?_
  exact continuous_const.dotProduct ((continuous_hm₂.comp (continuous_apply σ)).matrix_mulVec continuous_const)

theorem cone_openConeOfTuple : IsOpenPointedConvexCone X.cone := by
  refine ⟨cone_open X, cone_convex X, ?_, ?_, cone_smul X, ?_⟩
  · refine ⟨fun _ => un 1, fun σ => ?_⟩
    show (hm (un 1)).PosDef
    rw [hermitianMatrix_hermitianCoords_of_isHermitian _ isHermitian_one]; exact PosDef.one
  · intro h
    obtain ⟨σ, hσ⟩ := phi_nonempty X
    have h0 := (posDef_iff_dotProduct_mulVec.mp (h ⟨σ, hσ⟩)).2
      (x := Pi.single ⟨0, X.pos⟩ 1) (by simp)
    simp [hermitianMatrix_zero] at h0
  · intro x hx hnx
    have hc : closure X.cone ⊆ {x : X.H | ∀ σ, (hm (x σ)).PosSemidef} :=
      closure_minimal (fun y hy σ => (hy σ).posSemidef) (isClosed_posSemidef_hermitianMatrix X)
    have h1 := hc hx
    have h2 := hc hnx
    funext σ a b
    have e : hm (x σ) = 0 := by
      have le1 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ hm (x σ) := (h1 σ).nonneg
      have le2 : hm (x σ) ≤ 0 := by
        rw [Matrix.le_iff, zero_sub, ← hm_neg]; exact h2 σ
      exact le_antisymm le2 le1
    have := congrArg un e
    rw [hermitianCoords_hermitianMatrix] at this
    rw [this]; simp [un]

theorem act_raysProper (hP : StabRaysProper) (hS : X.Std) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    RaysProper (stabilizerActionHom X q) X.cone := by
  refine ⟨fun γ x hx => act_cone X γ.1 x hx, fun C hC hCc => ?_⟩
  have hf := hP K N X hS q C hC hCc
  refine (hf.preimage (Subtype.val_injective.injOn)).subset ?_
  rintro ⟨g, hg⟩ ⟨x, hx, y, hy, t, ht, e⟩
  exact ⟨(mem_stab X q g).mp hg, x, hx, y, hy, t, ht, e⟩

end ArtinGaloisProofs.OrderedFanCone
