import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex Topology
open scoped Classical ComplexOrder
open ArtinGalois.Z
noncomputable section
namespace ArtinGaloisProofs.StabilizerFiniteness
variable {N : ℕ}

theorem hermitianMatrix_apply (x : Fin N → Fin N → ℝ) (a b : Fin N) :
    hm x a b = ((x a b + x b a) / 2 : ℝ) + I * ((x a b - x b a) / 2 : ℝ) := rfl

theorem hm_isHermitian (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [hermitianMatrix_apply]
  apply Complex.ext <;> simp <;> ring

theorem realCoords_hermitianMatrix_eq (x : Fin N → Fin N → ℝ) : un (hm x) = x := by
  funext a b
  simp [un, hermitianMatrix_apply]
  ring

theorem hermitianMatrix_realCoords_eq {m : Matrix (Fin N) (Fin N) ℂ} (h : m.IsHermitian) : hm (un m) = m := by
  ext a b
  have e := h.apply a b
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  apply Complex.ext <;> simp [hermitianMatrix_apply, un] <;> linarith

theorem hm_continuous₂ : Continuous (hm : (Fin N → Fin N → ℝ) → _) := by
  refine continuous_matrix fun a b => ?_
  simp only [hermitianMatrix_apply]
  fun_prop

theorem isOpen_setOf_posDef_of_isHermitian {A : Type} [TopologicalSpace A] (f : A → Matrix (Fin N) (Fin N) ℂ) (hf : Continuous f)
    (hh : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  rw [isOpen_iff_eventually]
  intro A₀ hA
  have hc : Continuous fun p : A × (Fin N → ℂ) => (star p.2 ⬝ᵥ (f p.1) *ᵥ p.2).re :=
    Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd)
      ((hf.comp continuous_fst).matrix_mulVec continuous_snd))
  have hK : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := A₀)
    (P := fun A x => 0 < (star x ⬝ᵥ (f A) *ᵥ x).re) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact (hc.tendsto (A₀, x)).eventually (lt_mem_nhds (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx0)).1)
  filter_upwards [h1] with A hA'
  refine PosDef.of_dotProduct_mulVec_pos (hh A) fun x hx => ?_
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := hA' (((‖x‖ : ℂ)⁻¹) • x) (by simp [norm_smul, hr])
  have e : star (((‖x‖ : ℂ)⁻¹) • x) ⬝ᵥ (f A) *ᵥ (((‖x‖ : ℂ)⁻¹) • x) =
      (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (f A) *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  rw [e, Complex.re_ofReal_mul] at h2
  exact Complex.pos_iff.2 ⟨(pos_iff_pos_of_mul_pos h2).1 (by positivity),
    by simpa using ((hh A).im_star_dotProduct_mulVec_self x).symm⟩

theorem lower {C : Set (Fin N → Fin N → ℝ)} (hC : IsCompact C) (hp : ∀ x ∈ C, (hm x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ∀ v : Fin N → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ hm x *ᵥ v).re := by
  have hc : Continuous fun p : (Fin N → Fin N → ℝ) × (Fin N → ℂ) => (star p.2 ⬝ᵥ hm p.1 *ᵥ p.2).re :=
    Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd)
      ((hm_continuous₂.comp continuous_fst).matrix_mulVec continuous_snd))
  obtain ⟨c, c0, hcb⟩ := (hC.prod (isCompact_sphere (0 : Fin N → ℂ) 1)).exists_forall_le' hc.continuousOn
    (a := 0) fun p hp' => by
      have hv : p.2 ≠ 0 := fun e => by simpa [e] using hp'.2
      exact (Complex.pos_iff.1 ((hp _ hp'.1).dotProduct_mulVec_pos hv)).1
  refine ⟨c, c0, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h2 := hcb (x, ((‖v‖ : ℂ)⁻¹) • v) ⟨hx, by simp [norm_smul, hr]⟩
  have e : star (((‖v‖ : ℂ)⁻¹) • v) ⬝ᵥ hm x *ᵥ (((‖v‖ : ℂ)⁻¹) • v) =
      (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ hm x *ᵥ v) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [smul_eq_mul, ← mul_assoc]
    left
    field_simp
  simp only [e, Complex.re_ofReal_mul] at h2
  have hq : 0 < ‖v‖ ^ 2 := by positivity
  rw [← le_div_iff₀ hq, div_eq_inv_mul]
  exact h2

theorem diag_entry (G M : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    (G * M * Gᴴ) i i = star (star (G i)) ⬝ᵥ M *ᵥ star (G i) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, star_star, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable {K : Type} [Field K] [NumberField K] (X : Setup K N)

theorem hermitianMatrix_act_eq₂ (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ :=
  hermitianMatrix_realCoords_eq (isHermitian_mul_mul_conjTranspose _ (hm_isHermitian _))

theorem act_one (x : X.H) : X.act 1 x = x := by
  funext σ
  simp [Setup.act, realCoords_hermitianMatrix_eq]

theorem act_mul (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  show un _ = un (_ * hm (X.act h x σ) * _)
  rw [hermitianMatrix_act_eq₂, Units.val_mul, Matrix.map_mul, conjTranspose_mul]
  simp only [mul_assoc]

theorem act_cone (g : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) : X.act g x ∈ X.cone := fun σ => by
  rw [hermitianMatrix_act_eq₂]
  refine (hx σ).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit ?_)
  exact g.isUnit.map σ.1.mapMatrix

theorem act_cone_iff (g : GL (Fin N) K) {x : X.H} : X.act g x ∈ X.cone ↔ x ∈ X.cone := by
  refine ⟨fun h => ?_, act_cone X g⟩
  simpa [← act_mul, act_one] using act_cone X g⁻¹ h

theorem act_cont (g : GL (Fin N) K) : Continuous (X.act g) := by
  refine continuous_pi fun σ => ?_
  have h : Continuous fun x : X.H => g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ :=
    (continuous_const.matrix_mul (hm_continuous₂.comp (continuous_apply σ))).matrix_mul continuous_const
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h' := h.matrix_elem a b
  exact (Complex.continuous_re.comp h').add (Complex.continuous_im.comp h')

theorem cone_open : IsOpen X.cone := by
  have e : X.cone = ⋂ σ : X.Φ, {x | (hm (x σ)).PosDef} := by ext; simp [Setup.cone]
  rw [e]
  exact isOpen_iInter_of_finite fun σ => isOpen_setOf_posDef_of_isHermitian _ (hm_continuous₂.comp (continuous_apply σ)) fun x => hm_isHermitian _

theorem entry_bound {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ B : ℝ, ∀ g : GL (Fin N) K, (∃ x ∈ C, X.act g x ∈ C) → ∀ φ : K →+* ℂ, ∀ i j, ‖φ (g.val i j)‖ ≤ B := by
  have hs (σ : X.Φ) : ∃ B : ℝ, ∀ g : GL (Fin N) K, (∃ x ∈ C, X.act g x ∈ C) → ∀ i j, ‖σ.1 (g.val i j)‖ ≤ B := by
    obtain ⟨c, c0, hc⟩ := lower (hC.image (continuous_apply σ)) (by rintro _ ⟨x, hx, rfl⟩; exact hCc hx σ)
    have ht : Continuous fun x : X.H => fun i => (hm (x σ) i i).re :=
      continuous_pi fun i => Complex.continuous_re.comp ((hm_continuous₂.comp (continuous_apply σ)).matrix_elem i i)
    obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn ht.continuousOn
    refine ⟨Real.sqrt (T / c), ?_⟩
    rintro g ⟨x, hx, hgx⟩ i j
    have h1 := hc _ ⟨x, hx, rfl⟩ (star ((g.val.map σ.1) i))
    rw [← diag_entry, ← hermitianMatrix_act_eq₂] at h1
    have h2 := (le_abs_self _).trans ((norm_le_pi_norm (fun i => (hm (X.act g x σ) i i).re) i).trans (hT _ hgx))
    refine le_trans ?_ (Real.le_sqrt_of_sq_le ((le_div_iff₀' c0).2 (h1.trans h2)))
    simpa using norm_le_pi_norm (star ((g.val.map σ.1) i)) j
  choose B hB using hs
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨M, fun g hg φ i j => ?_⟩
  by_cases hφ : φ ∈ X.Φ
  · exact (hB ⟨φ, hφ⟩ g hg i j).trans (hM ⟨_, rfl⟩)
  · have hc : (starRingEnd ℂ).comp φ ∈ X.Φ := not_not.1 fun h => hφ ((X.typ φ).2 h)
    simpa using (hB ⟨_, hc⟩ g hg i j).trans (hM ⟨_, rfl⟩)

theorem stab_finite {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) :
    {g : GL (Fin N) K | a⁻¹ * iK K N g * a ∈ X.U ∧ ∃ x ∈ C, X.act g x ∈ C}.Finite := by
  obtain ⟨B, hB⟩ := entry_bound X hC hCc
  have hC0 : IsCompact ((fun u : FiniteAdelicGeneralLinear₂ K N => a * u * a⁻¹) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N))) :=
    X.cptU.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hi (i j : Fin N) : {y : K | (∃ g : GL (Fin N) K, g.val i j = y ∧
      a⁻¹ * iK K N g * a ∈ X.U ∧ ∃ x ∈ C, X.act g x ∈ C)}.Finite := by
    have hE : IsCompact ((fun u : FiniteAdelicGeneralLinear₂ K N => u.val i j) '' ((fun u : FiniteAdelicGeneralLinear₂ K N => a * u * a⁻¹) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N)))) :=
      hC0.image (Units.continuous_val.matrix_elem i j)
    obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hE
    choose b hb using fun v => hE.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.ev_cont v).continuousOn
    obtain ⟨b', hb'⟩ := (T.finite_toSet.image b).bddAbove
    refine (SymplecticTransfer.finite_bdd T (max B b')).subset ?_
    rintro y ⟨g, rfl, hgU, hgC⟩
    have hm' : algebraMap K (FiniteAdeles₈ K) (g.val i j) ∈
        (fun u : FiniteAdelicGeneralLinear₂ K N => u.val i j) '' ((fun u : FiniteAdelicGeneralLinear₂ K N => a * u * a⁻¹) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N))) :=
      ⟨iK K N g, ⟨_, hgU, by group⟩, rfl⟩
    refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [← InfinitePlace.norm_embedding_eq]
      exact (hB g hgC _ i j).trans (le_max_left _ _)
    · rw [← AutomorphicRepresentationsGL.ev_alg]
      exact (hb v _ hm').trans ((hb' ⟨v, hv, rfl⟩).trans (le_max_right _ _))
    · rw [← AutomorphicRepresentationsGL.ev_alg]
      exact hT hm' v hv
  refine Set.Finite.of_finite_image (f := fun g : GL (Fin N) K => g.val) ?_ Units.val_injective.injOn
  refine (Set.Finite.pi' fun i => Set.Finite.pi' fun j => hi i j).subset ?_
  rintro _ ⟨g, hg, rfl⟩ i j
  exact ⟨g, rfl, hg⟩

end ArtinGaloisProofs.StabilizerFiniteness
