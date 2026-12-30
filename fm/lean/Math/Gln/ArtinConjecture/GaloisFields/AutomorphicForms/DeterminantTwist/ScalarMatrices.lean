import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.AugmentationClosed
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open scoped ArtinGalois.ArchimedeanStandardDatum
variable {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ}

abbrev scale₃ {N : ℕ} (z : ℂˣ) : GL (Fin N) ℂ := Matrix.GeneralLinearGroup.scalar (Fin N) z

theorem scalar_val₂ {N : ℕ} (z : ℂˣ) : (scale₃ z : GL (Fin N) ℂ).val = (z : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext a b
  by_cases h : a = b <;> simp [Matrix.GeneralLinearGroup.scalar, h, Matrix.one_apply, Matrix.diagonal]

theorem map_scalar_eq {N : ℕ} {R : Type} [CommRing R] (f : R →+* ℂ) (z : Rˣ) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin N) z) =
      scale₃ (Units.map (f : R →* ℂ) z) := by
  ext a b
  by_cases h : a = b <;>
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map, h, Matrix.one_apply, Matrix.diagonal]

theorem thGL_scalar {N : ℕ} (z : ℂˣ) : inverseTransposeHom₄ (scale₃ z : GL (Fin N) ℂ) = scale₃ z⁻¹ := by
  have h : (scale₃ z : GL (Fin N) ℂ)⁻¹ = scale₃ z⁻¹ := (map_inv (Matrix.GeneralLinearGroup.scalar (Fin N)) z).symm
  refine Units.ext ?_
  show ((scale₃ z : GL (Fin N) ℂ)⁻¹).valᵀ = _
  rw [h, scalar_val₂, Matrix.transpose_smul, Matrix.transpose_one]

theorem prod_zpow_eq_zpow_sum₁₈ {ι : Type} (t : ℂ) (ht : t ≠ 0) (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, t ^ a i = t ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht]

theorem highestWeight_scl_eq_zpow_smul_one {N d : ℕ} {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (t : ℂˣ) :
    ξ (scale₃ t) = ((t : ℂ) ^ (∑ j, a j)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨-, ⟨-, hI⟩, v, hv, hb⟩ := h
  set b : GL (Fin N) ℂ := scale₃ t with hbdef
  set c : ℂ := (t : ℂ) ^ (∑ j, a j) with hc
  have bv : b.val = (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := scalar_val₂ t
  have hbt : b.val.BlockTriangular id := fun i j hij => by
    have : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    simp [bv, Matrix.one_apply, this]
  have h1 : ξ b *ᵥ v = c • v := by
    rw [hb b hbt]
    congr 1
    rw [hc, ← prod_zpow_eq_zpow_sum₁₈ _ t.ne_zero]
    exact Finset.prod_congr rfl fun i _ => by simp [bv]
  have cen : ∀ g : GL (Fin N) ℂ, b * g = g * b := fun g => Units.ext (by simp [bv])
  let W : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (ξ b - c • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin
  have memW : ∀ w, w ∈ W ↔ ξ b *ᵥ w = c • w := fun w => by
    simp [W, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
  have hinv : ∀ g, ∀ w ∈ W, ξ g *ᵥ w ∈ W := fun g w hw => by
    rw [memW] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← map_mul, cen, map_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  rcases hI W hinv with e | e
  · exact absurd ((Submodule.mem_bot ℂ).1 (e ▸ (memW v).2 h1)) hv
  · ext i k
    have := (memW (Pi.single k 1)).1 (e ▸ Submodule.mem_top)
    have h2 := congrFun this i
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h2

theorem approx (y : InfinitePlace D.K → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : D.K, ∀ τ : D.K →+* ℂ, ‖τ x - (y (InfinitePlace.mk τ) : ℂ)‖ < ε := by
  choose q hq using fun v => exists_rat_near (y v) (half_pos hε)
  obtain ⟨x, hx⟩ := (InfinitePlace.denseRange_algebraMap_pi D.K).exists_dist_lt
    (fun v : InfinitePlace D.K => WithAbs.toAbs v.1 ((q v : ℚ) : D.K)) (half_pos hε)
  refine ⟨x, fun τ => ?_⟩
  set v := InfinitePlace.mk τ with hv
  have h1 : ‖τ x - (q v : ℂ)‖ < ε / 2 := by
    have h2 := (dist_pi_lt_iff (half_pos hε)).1 hx v
    rw [dist_comm, dist_eq_norm] at h2
    have e : ‖τ x - (q v : ℂ)‖ = v.1 (x - (q v : D.K)) := by
      rw [← map_ratCast τ (q v), ← map_sub]; rfl
    rw [e]
    exact h2
  have h2 : ‖(q v : ℂ) - (y v : ℂ)‖ < ε / 2 := by
    rw [show (q v : ℂ) - (y v : ℂ) = (((q v : ℝ) - y v : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm]
    exact hq v
  calc ‖τ x - (y v : ℂ)‖ = ‖(τ x - (q v : ℂ)) + ((q v : ℂ) - (y v : ℂ))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem approx_closure (y : InfinitePlace D.K → ℝ) :
    (fun τ : D.K →+* ℂ => (y (InfinitePlace.mk τ) : ℂ)) ∈ closure (Set.range fun x : D.K => fun τ : D.K →+* ℂ => τ x) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx⟩ := approx y ε hε
  refine ⟨_, ⟨x, rfl⟩, (dist_pi_lt_iff hε).2 fun τ => ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hx τ

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {wt : (D.K →+* ℂ) → Fin D.N → ℤ}

def cc (j : DworkFamily.St.Qb →+* ℂ) (u : (D.K →+* ℂ) → ℂ) : ComplexLieAlgebraCoordinates D := fun τ => (if Phi D j τ then u τ else (u τ)⁻¹) • 1

theorem psi_cont (P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ) (m : ℕ) (y : (D.K →+* ℂ) → ℂ) (hne : ∀ τ, y τ ≠ 0) :
    ContinuousAt (fun u => ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m (cc j u)) y := by
  have hc : ContinuousAt (fun u : (D.K →+* ℂ) → ℂ => cc j u) y := by
    refine continuousAt_pi.2 fun τ => ?_
    show ContinuousAt (fun u : (D.K →+* ℂ) → ℂ => (if Phi D j τ then u τ else (u τ)⁻¹) • (1 : Matrix (Fin D.N) (Fin D.N) ℂ)) y
    by_cases hp : Phi D j τ
    · simp only [hp, if_true]; exact (continuousAt_apply τ _).smul continuousAt_const
    · simp only [hp, if_false]; exact ((continuousAt_apply τ _).inv₀ (hne τ)).smul continuousAt_const
  have h1 : ContinuousAt (fun w : ComplexLieAlgebraCoordinates D => MvPolynomial.eval (fun z => w z.1 z.2.1 z.2.2) P) (cc j y) :=
    (P.continuous_eval.comp (continuous_pi fun z => (continuous_apply z.1).matrix_elem z.2.1 z.2.2)).continuousAt
  have h2 : ContinuousAt (fun w : ComplexLieAlgebraCoordinates D => ∏ τ, (w τ).det ^ m) (cc j y) :=
    (continuous_finsetProd _ fun τ _ => ((continuous_apply τ).matrix_det).pow m).continuousAt
  have h3 : (∏ τ, (cc j y τ).det ^ m) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ?_
    simp only [cc, Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ ?_
    split_ifs
    exacts [hne τ, inv_ne_zero (hne τ)]
  exact (h1.div h2 h3).comp (f := fun u => cc j u) hc

def WeightScalarValue (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (u : (D.K →+* ℂ) → ℂ) : ℂ :=
  ∏ i : AutomorphicRepresentationsGL.CP D.K, u (AutomorphicRepresentationsGL.coE i) ^ (∑ k, wt (AutomorphicRepresentationsGL.coE i) k) *
    u (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) ^ (∑ k, wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) k)

theorem sig_scal (hwt : ArtinGalois.RCt.IsWt wt σ) (x : D.Kˣ) (v : V) :
    σ (Matrix.GeneralLinearGroup.scalar (Fin D.N) x) v = WeightScalarValue wt (fun τ => τ (x : D.K)) • v := by
  obtain ⟨l, e, ha, h⟩ := hwt
  apply e.injective
  funext p
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_eq_single p]
  · congr 1
    rw [ArtinGalois.RCt.WeightWithModels.ent, WeightScalarValue, ← ha]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_scalar_eq, highestWeight_scl_eq_zpow_smul_one (l.hw i), map_scalar_eq, highestWeight_scl_eq_zpow_smul_one (l.hw' i)]
    simp [Matrix.one_apply, ComplexEmbedding.conjugate]
  · intro q _ hq
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    rw [ArtinGalois.RCt.WeightWithModels.ent, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [map_scalar_eq, highestWeight_scl_eq_zpow_smul_one (l.hw i), map_scalar_eq, highestWeight_scl_eq_zpow_smul_one (l.hw' i)]
    rcases em ((p i).1 = (q i).1) with h1 | h1
    · have h2 : (p i).2 ≠ (q i).2 := fun h2 => hi (Prod.ext h1.symm h2.symm)
      simp [Matrix.one_apply, h2]
    · simp [Matrix.one_apply, h1]
  · simp

theorem rho_scal (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (y : InfinitePlace D.K → ℝ) (hy : ∀ w, 0 < y w) (v : V)
    (ℓ : Module.Dual ℂ V) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ)
    (hk : ∀ τ, (k τ).val = (if Phi D j τ then (y (InfinitePlace.mk τ) : ℂ) else (y (InfinitePlace.mk τ) : ℂ)⁻¹) •
      (1 : Matrix (Fin D.N) (Fin D.N) ℂ)) :
    ℓ (ρi k v) = WeightScalarValue wt (fun τ => (y (InfinitePlace.mk τ) : ℂ)) * ℓ v := by
  obtain ⟨P, m, hP⟩ := ArtinGaloisProofs.DeRhamAugmentation₂.isArchimedeanExtension_psi D j hE v ℓ
  let F : ((D.K →+* ℂ) → ℂ) → ℂ := fun u => ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m (cc j u)
  let G : ((D.K →+* ℂ) → ℂ) → ℂ := fun u => WeightScalarValue wt u * ℓ v
  set y' : (D.K →+* ℂ) → ℂ := fun τ => (y (InfinitePlace.mk τ) : ℂ) with hy'
  have hne : ∀ τ, y' τ ≠ 0 := fun τ => Complex.ofReal_ne_zero.2 (hy _).ne'
  have hF : ContinuousAt F y' := psi_cont P m y' hne
  have hG : ContinuousAt G y' := by
    refine ContinuousAt.mul ?_ continuousAt_const
    show ContinuousAt (fun u : (D.K →+* ℂ) → ℂ => ∏ i : AutomorphicRepresentationsGL.CP D.K, u (AutomorphicRepresentationsGL.coE i) ^ (∑ k, wt (AutomorphicRepresentationsGL.coE i) k) *
      u (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) ^ (∑ k, wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) k)) y'
    exact tendsto_finsetProd _ fun i _ => ((continuousAt_apply _ _).zpow₀ _ (Or.inl (hne _))).mul
      ((continuousAt_apply _ _).zpow₀ _ (Or.inl (hne _)))
  have hmem := approx_closure (D := D) y
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hmem
  have hev : ∀ᶠ u in 𝓝[Set.range fun x : D.K => fun τ : D.K →+* ℂ => τ x] y', F u = G u := by
    obtain ⟨τ0⟩ : Nonempty (D.K →+* ℂ) := inferInstance
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuousAt_apply τ0 y').eventually_ne (hne τ0))] with u hu hu0
    obtain ⟨x, rfl⟩ := hu
    have hx : x ≠ 0 := fun h => hu0 (by simp [h])
    have h1 := sig_scal hwt (Units.mk0 x hx) v
    rw [hE.1] at h1
    have h2 := congrArg ℓ h1
    rw [hP, map_smul, smul_eq_mul] at h2
    refine Eq.trans ?_ h2
    show ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m _ = ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m _
    congr 1
    funext τ
    simp only [cc]
    split_ifs with hp
    · rw [map_scalar_eq, scalar_val₂]; rfl
    · rw [map_scalar_eq, thGL_scalar, scalar_val₂]; simp
  have hlim := tendsto_nhds_unique ((hF.mono_left nhdsWithin_le_nhds).congr' hev) (hG.mono_left nhdsWithin_le_nhds)
  rw [hP]
  refine Eq.trans ?_ hlim
  show ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m _ = ArtinGaloisProofs.DeRhamAugmentation₂.Psi D P m _
  congr 1
  funext τ
  exact hk τ

end ArtinGaloisProofs.DeterminantTwistForms
end
