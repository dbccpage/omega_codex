import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.ConeFan
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex Topology
open scoped Classical ComplexOrder
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
noncomputable section
namespace ArtinGaloisProofs.StabilizerProperOnRays
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hermitianMatrix_smul_complex (t : ℝ) (x : Fin N → Fin N → ℝ) : hm (t • x) = (t : ℂ) • hm x := by
  ext a b
  simp [hermitianMatrix_apply]
  ring

theorem act_smul (g : GL (Fin N) K) (t : ℝ) (x : X.H) : X.act g (t • x) = t • X.act g x := by
  funext σ
  rw [← realCoords_hermitianMatrix_eq (X.act g (t • x) σ), ← realCoords_hermitianMatrix_eq ((t • X.act g x) σ)]
  congr 1
  rw [hermitianMatrix_act_eq₂, Pi.smul_apply, hermitianMatrix_smul_complex, Pi.smul_apply, hermitianMatrix_smul_complex, hermitianMatrix_act_eq₂, Matrix.mul_smul, Matrix.smul_mul]

def Low (C : Set X.H) (g : GL (Fin N) K) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ X.act g x = t • y

theorem bound {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) :
    ∃ B : ℝ, ∀ g : GL (Fin N) K, Low X C g → ∀ φ : K →+* ℂ, ∀ i j, ‖φ (g.val i j)‖ ≤ B := by
  have hs (σ : X.Φ) : ∃ B : ℝ, ∀ g : GL (Fin N) K, Low X C g → ∀ i j, ‖σ.1 (g.val i j)‖ ≤ B := by
    obtain ⟨c, c0, hc⟩ := lower (hC.image (continuous_apply σ)) (by rintro _ ⟨x, hx, rfl⟩; exact hCc hx σ)
    have ht : Continuous fun x : X.H => fun i => (hm (x σ) i i).re :=
      continuous_pi fun i => Complex.continuous_re.comp ((hm_continuous₂.comp (continuous_apply σ)).matrix_elem i i)
    obtain ⟨T, hT⟩ := hC.exists_bound_of_continuousOn ht.continuousOn
    refine ⟨Real.sqrt (T / c), ?_⟩
    rintro g ⟨x, hx, y, hy, t, ht0, ht1, hgx⟩ i j
    have h1 := hc _ ⟨x, hx, rfl⟩ (star ((g.val.map σ.1) i))
    rw [← diag_entry, ← hermitianMatrix_act_eq₂, hgx, Pi.smul_apply, hermitianMatrix_smul_complex] at h1
    have h2 : (hm (y σ) i i).re ≤ T :=
      (le_abs_self _).trans ((norm_le_pi_norm (fun i => (hm (y σ) i i).re) i).trans (hT _ hy))
    have h3 : 0 ≤ T := (norm_nonneg _).trans (hT _ hy)
    have h4 : (((t : ℂ) • hm (y σ)) i i).re ≤ T := by
      have e : (((t : ℂ) • hm (y σ)) i i).re = t * (hm (y σ) i i).re := by simp
      rw [e]
      nlinarith
    refine le_trans ?_ (Real.le_sqrt_of_sq_le ((le_div_iff₀' c0).2 (h1.trans h4)))
    simpa using norm_le_pi_norm (star ((g.val.map σ.1) i)) j
  choose B hB using hs
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨M, fun g hg φ i j => ?_⟩
  by_cases hφ : φ ∈ X.Φ
  · exact (hB ⟨φ, hφ⟩ g hg i j).trans (hM ⟨_, rfl⟩)
  · have hc : (starRingEnd ℂ).comp φ ∈ X.Φ := not_not.1 fun h => hφ ((X.typ φ).2 h)
    simpa using (hB ⟨_, hc⟩ g hg i j).trans (hM ⟨_, rfl⟩)

theorem low_finite {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) :
    {g : GL (Fin N) K | a⁻¹ * iK K N g * a ∈ X.U ∧ Low X C g}.Finite := by
  obtain ⟨B, hB⟩ := bound X hC hCc
  have hC0 : IsCompact ((fun u : FiniteAdelicGeneralLinear₂ K N => a * u * a⁻¹) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N))) :=
    X.cptU.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hi (i j : Fin N) : {y : K | (∃ g : GL (Fin N) K, g.val i j = y ∧
      a⁻¹ * iK K N g * a ∈ X.U ∧ Low X C g)}.Finite := by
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

theorem rays_finite {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    {g : GL (Fin N) K | iK K N g • q = q ∧ ∃ x ∈ C, ∃ y ∈ C, ∃ t : ℝ, 0 < t ∧ X.act g x = t • y}.Finite := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ((low_finite X hC hCc a).union ((low_finite X hC hCc a).image fun g => g⁻¹)).subset ?_
  rintro g ⟨hq, x, hx, y, hy, t, ht0, he⟩
  have hU : a⁻¹ * iK K N g * a ∈ X.U := by
    have h := X.U.inv_mem (QuotientGroup.eq.1 hq)
    simpa [smul_eq_mul, mul_assoc] using h
  rcases le_total t 1 with h | h
  · exact Or.inl ⟨hU, x, hx, y, hy, t, ht0, h, he⟩
  · refine Or.inr ⟨g⁻¹, ⟨?_, y, hy, x, hx, t⁻¹, inv_pos.2 ht0, inv_le_one_of_one_le₀ h, ?_⟩, inv_inv g⟩
    · have e : a⁻¹ * iK K N g⁻¹ * a = (a⁻¹ * iK K N g * a)⁻¹ := by rw [map_inv]; group
      rw [e]
      exact X.U.inv_mem hU
    · have h1 : y = t⁻¹ • X.act g x := by rw [he, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rw [h1, act_smul, ← act_mul, inv_mul_cancel, act_one]

end ArtinGaloisProofs.StabilizerProperOnRays

theorem ArtinGalois.OpenConeFanExistence.stabRaysProper_holds : ArtinGalois.OpenConeFanExistence.StabRaysProper := by
  unfold ArtinGalois.OpenConeFanExistence.StabRaysProper
  intro K _ _ N X _ q C hCc hC
  exact ArtinGaloisProofs.StabilizerProperOnRays.rays_finite X hC hCc q
