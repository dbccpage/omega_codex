import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.FreeGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.TensorPowerOverDeterminant

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology FreeAbelianGroup Module Multiplicative Matrix
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}
theorem exists_generator_isUnit_foxDerivative_relation {G : Type} [Group G] [TopologicalSpace G] [Pf G] (S : CuspidalExtension.ProPSurfaceGroup p h k G) (n : 2 ≤ 2 * h + k) {D} (hD : tmF D) : ∃ a b, a ≠ b ∧ (∃ l : G →ₜ* Multiplicative ℤ_[p], l (freeGroupToMarkedGroup S (.of a)) = ofAdd 1) ∧
    ∀ (A : Type) [Ring A] (φ : FreeGroup _ →* A), IsUnit (φ (.of a) - 1) → IsUnit (lift φ (D (tmR h k) b)) := by
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  have u := CuspidalExtension.surfaceUniversalProperty_holds p _ _ G S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1
  rcases h with _ | h
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨l, ⟨-, -, a⟩, -⟩ := u 1 1 (Fin.cons (ofAdd 1) (Fin.cons (ofAdd 1)⁻¹ fun _ => 1)) (by simp [CuspidalExtension.rel])
    exact ⟨.inr (.inr 0), .inr (.inr 1), by simp, ⟨l, by simpa [freeGroupToMarkedGroup] using a 0⟩, fun A _ φ _ => (isUnit_foxDerivative_surfaceRelation φ hD).2 1⟩
  · obtain ⟨l, ⟨a, -⟩, -⟩ := u (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])
    exact ⟨.inl 0, .inr (.inl 0), by simp, ⟨l, by simpa [freeGroupToMarkedGroup] using a 0⟩, fun A _ φ => ((isUnit_foxDerivative_surfaceRelation φ hD).1 0).1⟩
theorem exists_two_generators_isUnit_fox_derivative {K : Type} [Field K] {D} (hD : tmF D) (φ : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) →* K) (r : φ (tmR h k) = 1) (n : φ ≠ 1) :
    ∃ a b, a ≠ b ∧ IsUnit (φ (.of a) - 1) ∧ IsUnit (lift φ (D (tmR h k) b)) := by
  obtain ⟨a, u⟩ : ∃ a, IsUnit (φ (.of a) - 1) := by_contra fun o => n (FreeGroup.ext_hom _ _ fun a => sub_eq_zero.1 (by_contra fun e => o ⟨a, Ne.isUnit e⟩))
  rcases a with i | i | i
  · exact ⟨_, _, by simp, u, ((isUnit_foxDerivative_surfaceRelation φ hD).1 i).1 u⟩
  · exact ⟨_, _, by simp, u, ((isUnit_foxDerivative_surfaceRelation φ hD).1 i).2 u⟩
  by_contra o
  have := twistedCocycle_eq_fox_sum hD (isTwistedCocycle_sub_one φ) (tmR h k)
  rw [r, sub_self, Finset.sum_eq_single (.inr (.inr i)) (fun j _ e => smul_eq_zero_of_left (by_contra fun q => o ⟨_, j, e.symm, u, Ne.isUnit q⟩) _) (by simp)] at this
  exact (((isUnit_foxDerivative_surfaceRelation φ hD).2 i).mul u).ne_zero this.symm
theorem cocycleBasis_of_representationsFromValues (sf : OpenSubgroupIsSurfaceGroup₂) (k3 : K3) (re : RepresentationsFromValues) : TM := by
  intro p _ g n X O p2
  have := CuspidalExtension.profinite_openSubgroup O
  obtain ⟨h, k, ⟨S⟩, -, hk⟩ := sf p g n X O p2
  obtain ⟨D, hD⟩ := exists_fox_derivative (I := Fin h ⊕ Fin h ⊕ Fin k)
  obtain ⟨a, b, ne, ⟨l, hl⟩, un⟩ := exists_generator_isUnit_foxDerivative_relation S (by omega) hD
  have P := freeGroup_map_one_relator_presentation S
  classical
  refine ⟨freeGroupToMarkedGroup S (.of a), (freeGroupToMarkedGroup S _).2, ⟨fun y => if o : y ∈ O then toAdd (l ⟨y, o⟩) else 0, ⟨?_, fun y o => dif_neg o, fun x o y o' => ?_⟩, (dif_pos (freeGroupToMarkedGroup S _).2).trans (congrArg toAdd hl)⟩, fun u hu => ?_⟩
  · refine continuousOn_univ.1 (Set.union_compl_self (O : Set X.F) ▸ ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr fun y o => dif_neg o) O.isClosed O.isOpen.isClosed_compl)
    exact continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp l.continuous).congr fun y => by refine Eq.symm ?_; exact dif_pos y.2)
  · replace o : x ∈ O := o
    replace o' : y ∈ O := o'
    simp only [dif_pos o, dif_pos o', dif_pos (mul_mem o o')]
    exact congrArg toAdd (map_mul l ⟨x, o⟩ ⟨y, o'⟩)
  let v' : O →* O := ⟨⟨fun y => ⟨KernelConj X.M u y, (hu y).2 y.2⟩, Subtype.ext (map_one _)⟩, fun x y => Subtype.ext (map_mul _ _ _)⟩
  have vc : Continuous v' := (CuspidalExtension.continuous_kernelConj_apply X.M continuous_const continuous_subtype_val).subtype_mk _
  obtain ⟨κ, U, w, μ, h1, h2⟩ := foxDerivativeLimit_key P hD v'
  have C := fun B i1 i2 m ρ r hv a b => @existsUnique_coordinates_mod_boundary p _ h k g n X O k3 re p2 S D hD (KernelConj X.M u) v' (fun _ => rfl) vc κ U w μ h1 h2 B i1 i2 m ρ r hv a b
  generalize hs : (fun z => ∑ i, D (w z i) i - μ z - 1) = s
  simp only [congrFun hs] at C
  obtain ⟨R, hR⟩ := exists_dual_extending_weak_limit (p := p) (U := U) (E := X.F → ℂ_[p]) fun z => ⟨⟨fun f => lift (fun t => f (freeGroupToMarkedGroup S t)) (s z), fun _ _ => lift_add_apply _ _ _⟩, fun c _ => (map_freeAbelianGroup_lift (AddMonoidHom.mulLeft c) _ _).symm⟩
  refine ⟨R, fun f c m o => ?_, fun B _ _ m ρ r ua hv => ?_, fun ψ f v A lc n1 e on => ?_⟩
  · obtain ⟨t, ht⟩ := exists_tendsto_lift_dual_of_Am U (freeGroupToMarkedGroup S) s m .id
    rw [hR f t ht]
    exact le_of_tendsto' ht.norm fun z => freeAbelianGroup_hom_mem_of_of_mem (tmB c ((norm_nonneg _).trans (o 1 (one_mem O)))) _ (fun t => by rw [lift_apply_of]; exact o _ (freeGroupToMarkedGroup S t).2) (s z)
  · obtain ⟨N, c, J, c1, c2, c3⟩ := C B _ _ m ρ r hv a b ne ua (un _ ((monoidHomOfRh r).comp (freeGroupToMarkedGroup S)) ua)
    exact ⟨_, ⟨N, c, J, c1, rfl, fun d q => c3 d (continuous_dual_of_isAdmissibleFunction k3 p2 q.1) q.2⟩, fun l => hR _ _ (c2 l)⟩
  let ι := algebraMap ℂ_[p] (Matrix (Fin 1) (Fin 1) ℂ_[p])
  let ψ' : O →* ℂ_[p] := ψ
  have e1 : ∀ y : O, f y = ψ' y := fun y => (e y).1
  have r : IsAdmissibleRepresentation₂ O (ι ∘ f) := ⟨(k3 p g n X O p2 ℂ_[p] ℂ_[p] _ 0 0).1 _ (.inl (by simp only [Function.comp_apply, e1]; exact lc.comp ι)), (congrArg ι ((e1 1).trans (map_one _))).trans (map_one ι),
    fun x o y o' => by
      have := e1 (⟨x, o⟩ * ⟨y, o'⟩)
      rw [map_mul, ← e1, ← e1] at this
      exact (congrArg ι this).trans (map_mul ι _ _)⟩
  obtain ⟨a, b, ne, ua, ub⟩ := exists_two_generators_isUnit_fox_derivative hD (ψ'.comp (freeGroupToMarkedGroup S)) (by simp [P.2.1]) fun o => n1 (MonoidHom.ext (congrFun (P.1.equalizer lc.continuous continuous_const (funext (DFunLike.congr_fun o)))))
  obtain ⟨N, c, J, c1, c2, c3⟩ := C ℂ_[p] _ _ 1 _ r (fun y o => congrArg ι (by rw [← (e ⟨y, o⟩).2.2, (e _).1, (e _).2.1, ← (e _).1])) a b ne
    (by simpa [e1] using ua.map ι) (by have := ub.map ι; rw [map_freeAbelianGroup_lift] at this; simpa only [Function.comp_def, e1, MonoidHom.comp_apply] using this)
  have mvf : ∀ y x, mv (ι ∘ f) y x = f y • x := fun y x => by simp [ι, Algebra.algebraMap_eq_smul_one]
  have c4 : Tendsto (fun z => lift (fun t => f (freeGroupToMarkedGroup S t)) (s z)) U (𝓝 J.trace) := by simpa [ι, Algebra.algebraMap_eq_smul_one] using c2 .id
  rw [hR f _ c4]
  let z : Fin N → ContinuousTwistedCocycles ψ := fun j => ⟨fun y => c j y 0, Submodule.subset_span ⟨continuous_dual_of_isAdmissibleFunction k3 p2 (c1 j).1.1 (.proj 0), fun x y => by
    have := congrFun ((c1 j).1.2 x x.2 y y.2) 0
    rwa [mvf, (e x).1] at this⟩⟩
  let Φ := Fintype.linearCombination ℂ_[p] fun j => ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ (z j)
  have br : ∀ (d' : ContinuousTwistedCocycles ψ) (d : X.F → Fin 1 → ℂ_[p]) x, (∀ y : O.toSubgroup, d y 0 = d'.1 y) → (Bd O (mv (ι ∘ f)) (d - ∑ j, x j • c j) ↔ Φ x = Submodule.Quotient.mk d') := fun d' d x q => by
    rw [show Φ x = Submodule.Quotient.mk (∑ j, x j • z j) by
      rw [Fintype.linearCombination_apply, ← Submodule.mkQ_apply, map_sum]; rfl, eq_comm, Submodule.Quotient.eq]
    have k : ∀ y : O.toSubgroup, (d' - ∑ j, x j • z j).1 y = (d - ∑ j, x j • c j) y 0 := fun y => by simp [z, q, Finset.sum_apply]
    refine Iff.trans ⟨fun ⟨t, o⟩ => ⟨t 0, funext fun y => ?_⟩, fun ⟨t, o⟩ => ⟨fun _ => t, fun y s => funext (Fin.forall_fin_one.2 ?_)⟩⟩ (Submodule.mem_span_singleton (x := (d' - ∑ j, x j • z j).1)).symm
    · rw [k, o y y.2, mvf, (e y).1]
      simp [mul_sub, mul_comm]
    · rw [← k ⟨y, s⟩, ← o, mvf, (e ⟨y, s⟩).1]
      simp [mul_sub, mul_comm]
  have bi : Function.Bijective Φ := (Function.bijective_iff_existsUnique _).2 (((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ_surjective.forall.2 fun d' => by
    obtain ⟨q1, q2⟩ := continuous_and_cocycle_of_mem_twistedCocycles d'.2
    refine (existsUnique_congr fun x => br d' (fun y _ => if o : y ∈ O then d'.1 ⟨y, o⟩ else 0) x fun y => dif_pos y.2).1 (c3 _ (fun l => ?_) fun x o y o' => funext fun _ => ?_)
    · exact l.continuous_on_pi.comp (continuous_pi fun _ => q1.congr fun y => by refine Eq.symm ?_; exact dif_pos y.2)
    · rw [mvf, (e ⟨x, o⟩).1]
      simp only [Pi.add_apply, Pi.smul_apply, dif_pos o, dif_pos o', dif_pos (mul_mem o o')]
      exact q2 ⟨x, o⟩ ⟨y, o'⟩)
  have cm : A ∘ₗ Φ = Φ ∘ₗ toLin' J := (Pi.basisFun ℂ_[p] _).ext fun i => by
    obtain ⟨c', q1, q2⟩ := on (z i)
    have := (br c' _ _ fun y => by rw [q1]; exact congrArg (c i · 0) (e y).2.2.symm).1 (c1 i).2
    rw [← q2] at this
    have t : Φ (J.col i) = _ := this
    simpa [Φ, Fintype.linearCombination_apply_single] using t.symm
  rw [← trace_toLin'_eq, ← LinearMap.trace_conj' _ (LinearEquiv.ofBijective Φ bi)]
  refine congrArg _ (LinearMap.ext (bi.2.forall.2 fun x => ?_))
  rw [LinearEquiv.conj_apply_apply, show (LinearEquiv.ofBijective Φ bi).symm (Φ x) = x from (LinearEquiv.ofBijective Φ bi).symm_apply_apply x]
  exact (LinearMap.congr_fun cm x).symm
end ProPGrothendieck.IR.J2
