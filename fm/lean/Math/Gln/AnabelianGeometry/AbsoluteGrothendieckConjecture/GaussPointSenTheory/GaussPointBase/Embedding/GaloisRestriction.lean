import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Embedding.IsometricEmbedding

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Type} [NontriviallyNormedField H]
variable (Cl : CompletedAlgClosure p H) (iK : completedMaxUnramified p →+* H)

theorem padicAlgClEmbedding_injective : Function.Injective (padicAlgClEmbedding Cl iK) := (padicAlgClEmbedding Cl iK).injective

theorem padicAlgClEmbedding_root_minpoly (a : PadicAlgCl p) :
    (minpoly ℚ_[p] a).eval₂ ((padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p)))
      (padicAlgClEmbedding Cl iK a) = 0 := by
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

theorem galois_smul_fixes_padic_image (σ : Cl.F.G) :
    (MulSemiringAction.toRingHom Cl.F.G Cl.F.Cp σ).comp
      ((padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p))) =
      (padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p)) := by
  ext c
  show σ • padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) c) = _
  rw [RingHom.comp_apply, padicAlgClEmbedding_alg]
  exact Cl.fixH σ _

theorem smul_padicAlgClEmbedding_mem_range (σ : Cl.F.G) (a : PadicAlgCl p) :
    σ • padicAlgClEmbedding Cl iK a ∈ (padicAlgClEmbedding Cl iK).range := by
  set P := (minpoly ℚ_[p] a).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ_[p] _).injective).2
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))
  refine (IsAlgClosed.splits P).mem_range_of_isRoot hP0 ?_
  rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
  have h := congrArg (MulSemiringAction.toRingHom Cl.F.G Cl.F.Cp σ) (padicAlgClEmbedding_root_minpoly Cl iK a)
  rw [Polynomial.hom_eval₂, galois_smul_fixes_padic_image, map_zero] at h
  exact h

def padicAlgClAction (σ : Cl.F.G) (a : PadicAlgCl p) : PadicAlgCl p :=
  Classical.choose (RingHom.mem_range.1 (smul_padicAlgClEmbedding_mem_range Cl iK σ a))

theorem padicAlgClEmbedding_padicAlgClAction (σ : Cl.F.G) (a : PadicAlgCl p) :
    padicAlgClEmbedding Cl iK (padicAlgClAction Cl iK σ a) = σ • padicAlgClEmbedding Cl iK a :=
  Classical.choose_spec (RingHom.mem_range.1 (smul_padicAlgClEmbedding_mem_range Cl iK σ a))

theorem padicAlgClAction_mul (σ τ : Cl.F.G) (a : PadicAlgCl p) :
    padicAlgClAction Cl iK (σ * τ) a = padicAlgClAction Cl iK σ (padicAlgClAction Cl iK τ a) :=
  padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction, padicAlgClEmbedding_padicAlgClAction, padicAlgClEmbedding_padicAlgClAction, mul_smul])

theorem padicAlgClAction_one (a : PadicAlgCl p) : padicAlgClAction Cl iK 1 a = a :=
  padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction, one_smul])

def padicAlgClActionAlgHom (σ : Cl.F.G) : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p where
  toFun := padicAlgClAction Cl iK σ
  map_one' := padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction, map_one, smul_one])
  map_mul' x y := padicAlgClEmbedding_injective Cl iK (by
    rw [padicAlgClEmbedding_padicAlgClAction, map_mul, smul_mul', map_mul, padicAlgClEmbedding_padicAlgClAction, padicAlgClEmbedding_padicAlgClAction])
  map_zero' := padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction, map_zero, smul_zero])
  map_add' x y := padicAlgClEmbedding_injective Cl iK (by
    rw [padicAlgClEmbedding_padicAlgClAction, map_add, smul_add, map_add, padicAlgClEmbedding_padicAlgClAction, padicAlgClEmbedding_padicAlgClAction])
  commutes' q := padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClEmbedding_padicAlgClAction, padicAlgClEmbedding_alg]; exact Cl.fixH σ _)

theorem padicAlgClActionAlgHom_apply (σ : Cl.F.G) (a : PadicAlgCl p) :
    padicAlgClActionAlgHom Cl iK σ a = padicAlgClAction Cl iK σ a := rfl

def padicAlgClActionEquiv (σ : Cl.F.G) : padicAbsGaloisGroup p :=
  AlgEquiv.ofAlgHom (padicAlgClActionAlgHom Cl iK σ) (padicAlgClActionAlgHom Cl iK σ⁻¹)
    (AlgHom.ext fun a => by
      show padicAlgClAction Cl iK σ (padicAlgClAction Cl iK σ⁻¹ a) = a
      rw [← padicAlgClAction_mul, mul_inv_cancel, padicAlgClAction_one])
    (AlgHom.ext fun a => by
      show padicAlgClAction Cl iK σ⁻¹ (padicAlgClAction Cl iK σ a) = a
      rw [← padicAlgClAction_mul, inv_mul_cancel, padicAlgClAction_one])

theorem padicAlgClActionEquiv_apply (σ : Cl.F.G) (a : PadicAlgCl p) :
    padicAlgClActionEquiv Cl iK σ a = padicAlgClAction Cl iK σ a := rfl

theorem padicAlgClActionEquiv_mem (σ : Cl.F.G) : padicAlgClActionEquiv Cl iK σ ∈ padicInertiaSubgroup p := by
  rintro ⟨x, hx⟩
  show padicAlgClAction Cl iK σ x = x
  refine padicAlgClEmbedding_injective Cl iK ?_
  rw [padicAlgClEmbedding_padicAlgClAction]
  have h := padicAlgClEmbedding_K0 Cl iK ⟨x, hx⟩
  simp only at h
  rw [h]
  exact Cl.fixH σ _

def galoisRestrictionHom : Cl.F.G →* padicInertiaSubgroup p where
  toFun σ := ⟨padicAlgClActionEquiv Cl iK σ, padicAlgClActionEquiv_mem Cl iK σ⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun a => padicAlgClAction_one Cl iK a)
  map_mul' σ τ := Subtype.ext (AlgEquiv.ext fun a => padicAlgClAction_mul Cl iK σ τ a)

theorem galoisRestrictionHom_apply (σ : Cl.F.G) (a : PadicAlgCl p) :
    ((galoisRestrictionHom Cl iK σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) a = padicAlgClAction Cl iK σ a := rfl

theorem isAlgebraic_padicAlgClEmbedding (a : PadicAlgCl p) : IsAlgebraic Cl.iH.fieldRange (padicAlgClEmbedding Cl iK a) := by
  let j : ℚ_[p] →+* Cl.iH.fieldRange := Cl.iH.rangeRestrictField.comp (iK.comp padicToCompletedUnramified)
  refine ⟨(minpoly ℚ_[p] a).map j, (Polynomial.map_ne_zero_iff j.injective).2
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)), ?_⟩
  have hc : (algebraMap Cl.iH.fieldRange Cl.F.Cp).comp j =
      (padicAlgClEmbedding Cl iK).comp (algebraMap ℚ_[p] (PadicAlgCl p)) := by
    ext c
    show Cl.iH (iK (padicToCompletedUnramified c)) = padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) c)
    rw [padicAlgClEmbedding_alg]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  exact padicAlgClEmbedding_root_minpoly Cl iK a

theorem b_smul_cont (σ : Cl.F.G) : Continuous fun x : Cl.F.Cp => σ • x :=
  (AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom Cl.F.Cp σ)
    (Cl.isom σ)).continuous

theorem galoisRestrictionHom_cont : Continuous (galoisRestrictionHom Cl iK) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, tendsto_subtype_rng]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) s).1 hs
  let b := Module.finBasis ℚ_[p] E
  have hU : (⋂ i, {σ : Cl.F.G | σ • padicAlgClEmbedding Cl iK (b i : PadicAlgCl p) =
      padicAlgClEmbedding Cl iK (b i : PadicAlgCl p)}) ∈ 𝓝 (1 : Cl.F.G) :=
    (isOpen_iInter_of_finite fun i => Cl.open_fix _ (isAlgebraic_padicAlgClEmbedding Cl iK _)).mem_nhds
      (Set.mem_iInter.2 fun i => one_smul _ _)
  refine Filter.mem_map.2 ?_
  filter_upwards [hU] with σ hσ
  apply hEs
  rintro ⟨y, hy⟩
  have hb : ∀ i, padicAlgClActionAlgHom Cl iK σ (E.val (b i)) = E.val (b i) := fun i =>
    padicAlgClEmbedding_injective Cl iK (by rw [padicAlgClActionAlgHom_apply, padicAlgClEmbedding_padicAlgClAction]; exact Set.mem_iInter.1 hσ i)
  have hyE : E.val ⟨y, hy⟩ =
      ∑ i, algebraMap ℚ_[p] (PadicAlgCl p) (b.repr ⟨y, hy⟩ i) * E.val (b i) := by
    conv_lhs => rw [← b.sum_repr ⟨y, hy⟩]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  show padicAlgClActionAlgHom Cl iK σ (E.val ⟨y, hy⟩) = E.val ⟨y, hy⟩
  rw [hyE, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, AlgHom.commutes, hb i]

variable {iK}

theorem b_equiv (hiK : ∀ x, ‖iK x‖ = ‖x‖) (σ : Cl.F.G) (x : ℂ_[p]) :
    σ • padicComplexEmbedding Cl hiK x = padicComplexEmbedding Cl hiK (galoisRestrictionHom Cl iK σ • x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((b_smul_cont Cl σ).comp (padicComplexEmbedding_cont Cl hiK))
      ((padicComplexEmbedding_cont Cl hiK).comp (galoisExtendCompletion_continuous _))
  | ih a =>
    rw [padicComplexEmbedding_coe, padicAbsGalois_subgroup_smul_def, padicAbsGalois_smul_coe, padicComplexEmbedding_coe, galoisRestrictionHom_apply,
      padicAlgClEmbedding_padicAlgClAction]

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
