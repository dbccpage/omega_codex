import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.CoordinateSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part05

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Topology commutatorElement
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem succ_le_and_fo_ne_zero_of_rk_surface (S : NodalCurveWithGroup p Y.Q Y.g) (hs : Y.IsSurfaceSystemOf ⊤ x) (tg : A.IsProPGroupOfCurve₂) (cs : ∀ V, ¬ A.IsCuspPlace V) {n : ℕ} (rk : A.HasRank₂ ⊤ (n + 1)) : n + 1 ≤ h ∧ ∀ l, A.HasCommonWeightOneKernel l → ∃ i, l (x i) ≠ 0 := by
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  have U : ∀ {c c' : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c' → c ∘ x = c' ∘ x → c = c' := fun z z' o => funext fun a => (((systemsCocyclesSecondHomology_holds p _ ⊤).2 _ _ hs).2.2.1 _ _ _ _ z z' rfl).2 o trivial
  choose c c1 c2 _ using fun w => ((characterDiscOfFreeGroup_holds p Y S ⊤ h x hs ch).2.2 1 w duality_isCocycle_aux).2 (by simp [sy])
  have ln : ∀ (a : ℂ_[p]) v w, A.bz 1 (c (a • v + w)) = a • A.bz 1 (c v) + A.bz 1 (c w) := fun a v w => by
    rw [U (c1 _) (d1_lin a (c1 v) (c1 w)) (by rw [c2, Pi.add_comp, Pi.smul_comp, c2, c2])]
    exact funext (formValue_smul_add A a (c1 v) (c1 w))
  have b0 : A.bz 1 (c 0) = 0 := by simpa using ln 1 0 0
  obtain ⟨β, b⟩ : ∃ β : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] A.P → ℂ_[p], ∀ w, β w = A.bz 1 (c w) :=
    ⟨⟨⟨fun w => A.bz 1 (c w), fun v w => by simpa only [one_smul] using ln 1 v w⟩, fun a v => by simpa only [b0, add_zero, RingHom.id_apply] using ln a v 0⟩, fun _ => rfl⟩
  replace b : ∀ {l}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → β (l ∘ x) = A.bz 1 l := fun z => by rw [b, U (c1 _) z (c2 _)]
  obtain ⟨m, m1, m2⟩ := rk
  refine ⟨?_, fun l fo => not_forall.1 fun o => m2.ne_zero 0 ?_⟩
  · have k := Submodule.finrank_mono (show A.KernelCocycleValues ⊤ x 1 ≤ LinearMap.ker β from Submodule.span_le.2 (by
      rintro _ ⟨d, z, rfl, o⟩
      exact (b z).trans o))
    have cq : Module.finrank ℂ_[p] (A.KernelCocycleValues ⊤ x 1) = h := kernelValuesFinrank_holds p Y S ⊤ h x hs ch X A tg cs ⟨1, duality_isCocycle_aux, fun _ m => (m trivial).elim⟩ ⟨0, fun _ _ => one_pow _⟩
    have g := (finrank_span_eq_card m2).symm.trans_le (Submodule.finrank_mono (t := LinearMap.range β) (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨m j ∘ x, b (m1 j)⟩)))
    have := β.finrank_range_add_finrank_ker
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at this g
    omega
  obtain ⟨_, _, E, L, G, -, -, he, hl, un⟩ := exists_weight_basis_of_homs A tg
  obtain ⟨a, ha, -⟩ := un _ (m1 0)
  have z : ∀ j u, L j u = 0 := fun j u => ((fo.2 u).1 (congrFun (U fo.1.1 duality_isCocycle_aux (funext o)) u)).2 _ (hl j).1 (hl j).1.1
  change A.bz 1 (m 0) = 0
  rw [← b (m1 0), show m 0 ∘ x = ∑ j, a.1 j • E j ∘ x from funext fun k => by simp [ha _ trivial, z], map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, b (he j).1.1, (he j).2, smul_zero]
variable (H : analyticCocycleFamilyData p ⊤ x i) (en : EnumeratesComplementOfPair₂ i e)
include H en
theorem exists_rep_scalar_iff_bo {ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (n : ζ.1 (x i) ≠ 1) : ∃ ρ : trivialOnHomsSubgroup₃ p H.ch →* Matrix (Fin r) (Fin r) ℂ_[p], (∀ g, my ⊤ x i e g.1 ζ.1 = (ζ.1 (x i) - 1) ^ 2 • ρ g) ∧
    ∀ g, (∃ c : ℂ_[p], ρ g = c • 1) ↔ ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → CharacterCochainCondition ⊤ ζ.1 (c ∘ g.1 - a • c) := by
  have G := bd_h H en (sub_ne_zero.2 n)
  have m : ∀ g : trivialOnHomsSubgroup₃ p H.ch, g.1 ∈ characterStabilizer₇ ζ := fun g => ⟨g.2.1, character_comp_eq_of_tv H g.2 ζ⟩
  refine ⟨⟨⟨fun g => normalisedAutomorphismMatrix _ _ _ _ g.1, cocycle_rep_one G⟩, fun a b => cocycle_rep_mul G (m a) (m b)⟩, fun g => ?_, fun g => (and_iff_right (m g)).symm.trans (mem_scalarActingAutomorphisms_iff G (m g))⟩
  rw [MonoidHom.coe_mk, OneHom.coe_mk, normalisedAutomorphismMatrix, smul_inv_smul₀ G.ne, my, (m g).2]; rfl
theorem exists_openSubgroup_near_one_ne_zero {ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (y : ζ.1 (x i) ≠ 1) (n : ℕ) : ∃ N : OpenSubgroup Y.Q, ∀ g, IsTrivialOnHoms p ⊤ g → (∀ u, u⁻¹ * g u ∈ N) → b1_D (n + 1) (my ⊤ x i e g ζ.1) ≠ 0 := by
  have c : ∀ k j, Continuous fun v : Ix h → Y.Q => kc ⊤ x i ζ.1 k (x j * v j) := fun k j => (continuousOn_univ.1 (H.U.k ζ.2.1 i k).2.1).comp (continuous_const.mul (continuous_apply j))
  obtain ⟨Φ, f, q⟩ : ∃ Φ : (Ix h → Y.Q) → Matrix (Fin r) (Fin r) ℂ_[p], Continuous Φ ∧ ∀ g, IsTrivialOnHoms p ⊤ g → my ⊤ x i e g ζ.1 = Φ fun j => (x j)⁻¹ * g.symm (x j) :=
    ⟨fun v j k => symplecticIndexSign (e j) * ((ζ.1 (x i) - 1) * kc ⊤ x i ζ.1 (e k) (x (e j).swap * v (e j).swap) - kc ⊤ x i ζ.1 (e k) (x i * v i) * (ζ.1 (x (e j).swap) - 1)),
      continuous_matrix fun j k => continuous_const.mul ((continuous_const.mul (c (e k) (e j).swap)).sub ((c (e k) i).mul continuous_const)),
      fun g t => Matrix.ext fun j k => by simp only [my_apply, signedCocycleCoordinates, character_comp_eq_of_tv H t, mul_inv_cancel_left, Function.comp_apply]⟩
  have o : {v | b1_D (n + 1) (Φ v) ≠ 0} ∈ 𝓝 1 := (isOpen_ne_fun (f := fun v => b1_D (n + 1) (Φ v)) ((b1_con (n + 1)).comp f) continuous_const).mem_nhds (by
      have := b1_one (r := r) n (pow_ne_zero 2 (sub_ne_zero.2 y))
      rwa [← actionMatrix_one_eq_smul_one H.U en ζ.2.1, q 1 (trivialOnHomsSubgroup₃ p H.ch).one_mem, show (fun j => (x j)⁻¹ * (1 : MulAut Y.Q).symm (x j)) = 1 from funext fun j => inv_mul_cancel _] at this)
  rw [nhds_pi, mem_pi] at o
  obtain ⟨I, -, t, t1, t2⟩ := o
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (iInter_mem.2 t1))
  refine ⟨N.toOpenSubgroup, fun g v w => ?_⟩
  rw [q g v]
  refine t2 (a := fun j => (x j)⁻¹ * g.symm (x j)) fun j _ => Set.mem_iInter.1 (interior_subset (hN ?_)) j
  have := inv_mem (w (g.symm (x j)))
  rwa [mul_inv_rev, inv_inv, g.apply_symm_apply] at this
theorem sd_of_scalar_off_thin_set [IsDomain (subdiscRing A ⊤)] (d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1) (o : Fin r) (h2 : 2 ≤ h) {g} (t : IsTrivialOnHoms p ⊤ g)
    (k : A.HoldsGenericallyOnSubdisc fun ψ => ψ.1 (x i) ≠ 1 → ∀ j l, my ⊤ x i e g ψ.1 j l = (1 : Matrix _ _ ℂ_[p]) j l * my ⊤ x i e g ψ.1 o o) : A.ActsByScalarsOnSubdisc g := by
  obtain ⟨δ, dL, ⟨ξ, d1, d2⟩, k⟩ := k
  obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H t
  have ha' : ∀ ψ j l, (a j l).1 ψ = my ⊤ x i e g ψ.1 j l := fun ψ j l => congrFun (congrFun (ha ψ) j) l
  have q0 := toSubdiscFractionField_eq A ⊤
  have sc : ∀ j l, toSubdiscFractionField A ⊤ (a j l - (1 : Matrix _ _ ℂ_[p]) j l • a o o) = 0 := fun j l =>
    (mul_eq_zero.1 ((map_mul _ ⟨δ, dL⟩ _).symm.trans ((q0 _).2 (analytic_eq_zero_of_eq_zero_off_wall H q0 d0 (Subtype.prop _) fun ψ d y => by
      change δ ψ * ((a j l).1 ψ - _ * (a o o).1 ψ) = 0
      rw [mul_eq_zero, or_iff_not_imp_left, ha', ha']
      exact fun z => sub_eq_zero.2 (k ψ d z y j l))))).resolve_left fun z => d2 ((q0 _).1 z ξ d1)
  have := Fin.nontrivial_iff_two_le.2 h2
  refine scalar_on_cohomology_across_wall H q0 d0 (by rintro (j | j) <;> obtain ⟨k, c⟩ := exists_ne j <;> exact ⟨.inl k, by simp [c]⟩) t fun ψ dψ y => ?_
  obtain ⟨τ, b1, b2⟩ := exists_rep_scalar_iff_bo H en y
  refine (b2 ⟨g, t⟩).1 ⟨((ψ.1 (x i) - 1) ^ 2)⁻¹ * (a o o).1 ψ, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (pow_ne_zero _ (sub_ne_zero.2 y)), ← b1, ← ha]
  ext j l
  exact (sub_eq_zero.1 ((q0 _).1 (sc j l) ψ dψ)).trans (mul_comm _ _)
theorem sd_near_one_of_group_commutators_scalar [IsDomain (subdiscRing A ⊤)] (d0 : ∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1) (o : Fin r) (h2 : 2 ≤ h) {D : Set (MulAut Y.Q)} (t : ∀ g ∈ D, IsTrivialOnHoms p ⊤ g) (so : A.HoldsGenericallyOnSubdisc (MatricesSpanTop ⊤ x i e D))
    (sd : ∀ g ∈ D, ∀ k ∈ D, A.ActsByScalarsOnSubdisc ⁅g, k⁆) : ∃ N : OpenSubgroup Y.Q, ∀ g ∈ D, (∀ u, u⁻¹ * g u ∈ N) → A.ActsByScalarsOnSubdisc g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero o.pos.ne'
  obtain ⟨ξ, dξ, x0⟩ := id d0
  obtain ⟨N, hN⟩ := exists_openSubgroup_near_one_ne_zero H en x0 n
  obtain ⟨δ, dL, d1, so⟩ := so
  refine ⟨N, fun g m c => ?_⟩
  lift g to trivialOnHomsSubgroup₃ p H.ch using t g m
  have s : A.ActsByScalarsOnSubdisc (g ^ (n + 1)).1 := sd_of_scalar_off_thin_set H en d0 o h2 (g ^ (n + 1)).2 ⟨δ, dL, d1, fun ψ d z y j l => by
    obtain ⟨τ, b1, b2⟩ := exists_rep_scalar_iff_bo H en y
    obtain ⟨c, q⟩ := pow_scalar_of_commutators_scalar τ (D := Subtype.val ⁻¹' D) (g := g) (top_unique ((so ψ d z).2.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨k, m, rfl⟩
      exact Set.mem_of_eq_of_mem (b1 ⟨k, t k m⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, t k m⟩, m, rfl⟩)))))) fun k w => (b2 _).2 (sd _ m _ w ψ d)
    rw [b1, q]; simp [mul_comm, mul_left_comm, mul_assoc]⟩
  obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H g.2
  have ev : ∀ ψ, (b1_D (n + 1) a).1 ψ = b1_D (n + 1) (my ⊤ x i e g ψ.1) := fun ψ => ha ψ ▸ b1_map (n + 1) ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom) a
  refine sd_of_scalar_off_thin_set H en d0 o h2 g.2 ⟨_, (b1_D (n + 1) a).2, ⟨ξ, dξ, (ev ξ).trans_ne (hN _ g.2 c)⟩, fun ψ d z y j l => ?_⟩
  obtain ⟨τ, b1, b2⟩ := exists_rep_scalar_iff_bo H en y
  obtain ⟨c, q⟩ := (b2 _).2 (s ψ d)
  exact b1_sc (n + 1) (by rw [b1, smul_pow, ← map_pow, q, smul_smul]) ((ev ψ).symm.trans_ne z) j l o
end ProPGrothendieck.HyperbolicCurves
