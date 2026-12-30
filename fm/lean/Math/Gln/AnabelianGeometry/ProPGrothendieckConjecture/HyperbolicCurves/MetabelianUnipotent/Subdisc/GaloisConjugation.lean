import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.CompactPairGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Topology
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group E] [TopologicalSpace E]
  {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h} {κ : E →* MulAut Q}
omit [T2Space Q] in
theorem bd_near [TotallyDisconnectedSpace Q] [CompactSpace E] (cκ : Continuous fun z : E × Q => κ z.1 z.2) {C : Set E} (c : IsClosed C) (n : ∀ g ∈ C, κ g ≠ 1) :
    ∃ N : OpenSubgroup Q, ∀ g, (∀ u, u⁻¹ * κ g u ∈ N) → g ∉ C := by
  obtain ⟨N, h⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (c.isCompact) (fun N : OpenSubgroup Q => ⋂ u, {g | u⁻¹ * κ g u ∈ N})
    (fun N => isClosed_iInter fun u => N.isClosed.preimage (continuous_const.mul (cκ.comp (Continuous.prodMk_left u))))
    (Set.eq_empty_of_forall_notMem fun g ⟨a, b⟩ => n g a (MulEquiv.ext fun u => by_contra fun o => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {u⁻¹ * κ g u}ᶜ) isOpen_compl_singleton fun z => o (inv_mul_eq_one.1 z.symm).symm
      exact hN (Set.mem_iInter.1 (Set.mem_iInter.1 b N.toOpenSubgroup) u) rfl))
    fun N N' => ⟨N ⊓ N', Set.iInter_mono fun _ _ a => a.1, Set.iInter_mono fun _ _ a => a.2⟩
  exact ⟨N, fun g a b => h.le ⟨b, Set.mem_iInter.2 a⟩⟩
variable (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e)
include H en
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem bd_h {ζ : CharacterSpace₂ p O} (n : ζ.1 (x i) - 1 ≠ 0) : isCohomologyCoordinateSystem x ζ (symplecticCoordinateMap i e (ζ.1 ∘ x - 1)) (fun k => kc O x i ζ.1 (e k)) ((ζ.1 (x i) - 1) ^ 2) := by
  refine ⟨H.ch, H.U.m, pow_ne_zero _ n, fun j => H.U.k ζ.2.1 _ _, fun j => (congrArg _ (funext (H.U.v ζ.2.1 i (e j)))).trans (coordMap_kv_eq_single en j), fun {c} z => ⟨fun o => ⟨c (x i) / (ζ.1 (x i) - 1), ?_⟩, fun ⟨a, o⟩ => ?_⟩⟩
  · exact fun u hu => H.U.ex z ((cocycleSubmodule ζ).smul_mem _ (character_sub_one_isCocycle ζ)) (congrFun (eq_smul_of_sy_eq_zero_of_coordMap_eq_zero (d := ζ.1 ∘ x - 1) (w := c ∘ x) en n (H.U.z z) o)) hu
  · have f : LinearMap.funLeft ℂ_[p] ℂ_[p] x c = a • (ζ.1 ∘ x - 1) := funext fun k => o _ (H.U.m k)
    rw [cochainCoordinateMap, LinearMap.comp_apply, f, coordMap_smul_self_eq_zero]
omit [IsTopologicalGroup Q] in
theorem bd_rho [IsTopologicalGroup E] (cκ : Continuous fun z : E × Q => κ z.1 z.2) (tv : ∀ g, IsTrivialOnHoms p O (κ g) ∧ quotientsConvergeUniformly p O (κ g)) {ζ : CharacterSpace₂ p O} (n : ζ.1 (x i) - 1 ≠ 0) : ∃ ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p],
    (∀ g, my O x i e (κ g) ζ.1 = (ζ.1 (x i) - 1) ^ 2 • ρ g) ∧ Continuous ρ ∧ (∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1)) ∧
      ∀ g, (∃ c : ℂ_[p], ρ g = c • 1) ↔ ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → CharacterCochainCondition O ζ.1 (c ∘ κ g - a • c) := by
  have G := bd_h H en n
  have m : ∀ g, κ g ∈ characterStabilizer₇ ζ := fun g => ⟨(tv g).1.1, character_comp_eq_of_tv H (tv g).1 ζ⟩
  obtain ⟨ρ, a, b, c⟩ := exists_continuous_rep_on_cohomology cκ G ⊤ fun g _ => ⟨m g, (tv g).2⟩
  refine ⟨ρ.comp Subgroup.topEquiv.symm.toMonoidHom, fun g => ?_, b.comp (continuous_id.subtype_mk _), fun g => c _, fun g => ?_⟩
  · rw [MonoidHom.comp_apply, a, normalisedAutomorphismMatrix, smul_inv_smul₀ G.ne, my, (m g).2]; rfl
  · rw [← mem_scalarActingAutomorphisms_iff G (m g), MonoidHom.comp_apply, a]
    exact (and_iff_right (m g)).symm
omit [IsTopologicalGroup Q] in
theorem bd_st {F : Type} [Field F] {π : AnalyticFunctionAlgebra₂ p O →+* F} (d0 : π (⟨_, H.W (x i)⟩ - 1) ≠ 0) {s : padicAbsGaloisGroup p} {k n : MulAut Q} (kc : Continuous k) (tn : IsTrivialOnHoms p O n) (tn' : IsTrivialOnHoms p O (k * n * k⁻¹)) {σ : F ≃+* F} {m : GL (Fin r) F}
    (km : (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ (π φ) = π φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (k u) = s • ψ.1 u) → φ'.1 ψ' = s • φ.1 ψ) ∧
      ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), m.1 = a.map π ∧ ∀ ψ j l, (a j l).1 ψ = my O x i e k ψ.1 j l) {a a' : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)}
    (ha : ∀ ψ, a.map (·.1 ψ) = my O x i e n ψ.1) (ha' : ∀ ψ, a'.map (·.1 ψ) = my O x i e (k * n * k⁻¹) ψ.1) : ∃ c : F, m.1 * (a.map π).map σ * m⁻¹.1 = c • a'.map π := by
  have ch := H.ch
  let w : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, H.W u⟩
  have ms : ∀ (f : AnalyticFunctionAlgebra₂ p O) (b : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)), (f • b).map π = π f • b.map π := fun f b => by ext; simp
  obtain ⟨k1, M, eM, hM⟩ := km
  choose τ t1 t2 using k1
  have K : ((w (x i) - 1) ^ 2) • (M * a.map τ) = ((w (k (x i)) - 1) ^ 2) • (a' * M) := matrix_ext_of_map_apply fun ψ => by
    let ξ : CharacterSpace₂ p O := ⟨fun u => galoisExtendCompletion s⁻¹ (ψ.1 (k u)), dp_z0 (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch kc ψ.2.1)), fun u o => (congrArg _ (ψ.2.2 _ (mt (ch k kc u).1 o))).trans (map_zero _)⟩
    have e1 : (fun u => galoisExtendCompletion s (ξ.1 u)) = ψ.1 ∘ k := funext fun u => smul_inv_smul s (ψ.1 (k u))
    have e2 : (a.map τ).map (·.1 ψ) = my O x i e n (ψ.1 ∘ k) := by
      ext i j
      rw [← e1, actionMatrix_ringHom_comp_character H.U ch tn.1 ξ.2.1 (galoisExtendCompletion_continuous _), ← ha]
      exact t2 _ ξ ψ fun u => (congrFun e1 u).symm
    have e3 : M.map (·.1 ψ) = my O x i e k ψ.1 := by ext i j; exact hM ψ i j
    have e4 := actionMatrix_mul_eq_smul_actionMatrix H.U en ch tn'.1 kc (dp_sym kc) ψ.2.1
    rw [character_comp_eq_of_tv H tn', show ψ.1 _ = _ from congrFun (character_comp_eq_of_tv H tn' ψ) _, inv_mul_cancel_right] at e4
    rw [matrix_map_eval_smul, matrix_map_eval_smul, matrix_map_eval_mul, matrix_map_eval_mul, e2, e3, ha', e4, actionMatrix_mul_eq_smul_actionMatrix H.U en ch kc tn.1 (dp_sym tn.1) ψ.2.1, smul_comm]
    rfl
  have K' := congrArg (·.map π) K
  simp only [ms, Matrix.map_mul, map_pow, ← eM] at K'
  refine ⟨(π (w (x i) - 1) ^ 2)⁻¹ * π (w (k (x i)) - 1) ^ 2, ?_⟩
  rw [show (a.map π).map σ = (a.map τ).map π by ext i j; exact t1 _, mul_smul, eq_inv_smul_iff₀ (pow_ne_zero _ d0), ← smul_mul_assoc, K', smul_mul_assoc, Units.mul_inv_cancel_right]
end ProPGrothendieck.HyperbolicCurves
