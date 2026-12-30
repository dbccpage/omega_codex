import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem onePunctureCurves_NB_of_FA : BasePointsGroupTheoretic → CompleteFibreNoFiniteOrbit := by
  intro fa p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ j π V hp hC hpro hj hi hπ ho hk hu hV g a b hs ⟨k, hk', C⟩ x hx U
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have := hC.2.2.2.1
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  obtain ⟨r, ι, h1, h2, h3⟩ := fa p K Ω F D hp hC
  let B : Subgroup (Ω ≃ₐ[F] Ω) := ⟨⟨⟨{s | ∀ y, s y ∈ V ↔ y ∈ V}, fun hs ht y => (hs _).trans (ht y)⟩, fun _ => Iff.rfl⟩, fun {s} hs y => by
    simpa using (hs (s⁻¹ y)).symm⟩
  have P := h3 V B hV fun _ => Iff.rfl
  have hq : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  let Z : SurfaceActionWeightCriterion.Ac Y := { E := E, j := j, κ := κ, pr := r.comp π, con := ⟨hj, hi, P.cr.comp hπ⟩, inn := fun e q => ⟨hκ e q, by rw [MonoidHom.comp_apply, hq, map_one]⟩ }
  have lo : Z.Lo (B.comap π) := by
    refine ⟨P.cl.preimage hπ, hk.ge.trans (π.ker_le_comap B), Subgroup.isOpen_of_mem_nhds _ (g := 1) ((P.nb _ univ_mem).mono ?_), fun e he h => ?_⟩
    · rintro _ ⟨s, -, hs, rfl⟩
      obtain ⟨e, rfl⟩ := ho s
      exact ⟨e, hs, rfl⟩
    · obtain ⟨W, hW, w⟩ := P.bi _ he h
      obtain ⟨d, h4, h5⟩ := hu W hW _ w
      obtain ⟨q, h6⟩ : e * d⁻¹ ∈ j.range := hk.le (by simp [MonoidHom.mem_ker, h4])
      refine ⟨q, MulEquiv.ext fun y => hi ((hκ e y).trans ?_)⟩
      rw [eq_mul_of_mul_inv_eq h6.symm, mul_assoc (j q), h5]
      simp [mul_assoc]
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  let c : algebraicClosure K Ω ≃ₐ[ℚ_[p]] Qb p := { ι with commutes' := h1 }
  have : FiniteDimensional ℚ_[p] (k.restrictScalars ℚ_[p]) := Module.Finite.trans (R := ℚ_[p]) K k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : FaithfulSMul k (algebraicClosure K Ω) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : Module.IsTorsionFree k (algebraicClosure K Ω) := FaithfulSMul.to_isTorsionFree _ _
  have : IsAlgClosure k (algebraicClosure K Ω) := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  let k' := (k.restrictScalars ℚ_[p]).map c.toAlgHom
  have cf := weightCriterion_cu_holds p Y Z _ lo k' (equivMap _ _).toLinearEquiv.finiteDimensional
    (weightCriterion_cb_holds p Y.Q k _ k' (Qb p) ((ι.toRingHom.comp (algebraMap k _)).codRestrict k' fun a => ⟨a, a.2, rfl⟩) ι _ _ (fun _ => rfl) (by
      rintro σ σ' d h ⟨e, he, h4, h5⟩
      refine ⟨e, he, fun y => ?_, (conj_iff_eq_action (Z := Z)).2 h5⟩
      have := h2 (π e) y ⟨_, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 y.2).algHom ((π e).restrictScalars K).toAlgHom)⟩ rfl
      exact congrArg Subtype.val (ι.injective ((h y).trans ((congrFun h4 _).trans this.symm)))) C)
  by_contra H
  push Not at H
  exact (weightCriterion_cw_holds p Y Z _ lo cf).2.1 x hx ⟨U, fun e he h => (H e h he).imp fun q h => by rwa [← hκ, Subgroup.mem_map_iff_mem hi] at h⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
