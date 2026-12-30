import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.VariationSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
  [T2Space Ph] [TotallyDisconnectedSpace Ph]

theorem eq_top_of_forall_zmod_hom_trivial (hP : ProP p Ph) (K : Subgroup Ph) (hK : IsClosed (K : Set Ph))
    (h : ∀ t : Ph →* Multiplicative (ZMod p), IsLocallyConstant t → (∀ k ∈ K, t k = 1) → t = 1) :
    K = ⊤ := by
  rw [eq_top_iff]
  intro y _
  by_contra hy
  obtain ⟨m, ⟨hm1, hm2⟩, ⟨x, hx⟩, hmK⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hP K hK hy
  let t : Ph →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun z => Multiplicative.ofAdd (m z)) (fun a b => by rw [hm2, ofAdd_add])
  have ht : IsLocallyConstant t := hm1.comp Multiplicative.ofAdd
  have h1 := h t ht (fun k hk => by
    show Multiplicative.ofAdd (m k) = 1
    rw [hmK k hk]; rfl)
  have h2 : t x = 1 := by rw [h1]; rfl
  exact hx (Multiplicative.ofAdd.injective h2)

omit [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] in
theorem continuous_commutatorProduct {X : Type} [TopologicalSpace X] {g : ℕ} (f : X → Fin g × Fin 2 → Ph)
    (hf : ∀ i, Continuous (fun x => f x i)) : Continuous (fun x => w21_x (f x)) := by
  unfold w21_x
  apply continuous_list_prod
  intro i _
  exact (((hf _).mul (hf _)).mul (hf _).inv).mul (hf _).inv

end

theorem liftChangeFillsCommutator_holds : LiftChangeFillsCommutator p := by
  intro Ph _ _ _ _ _ _ g v R hP hRn hRc hv w hw
  obtain ⟨C, hC⟩ : ∃ C : Subgroup Ph, C = (⁅R, R⁆ : Subgroup Ph).topologicalClosure := ⟨_, rfl⟩
  have : R.Normal := hRn
  have hCn : C.Normal := hC ▸ Subgroup.is_normal_topologicalClosure _
  have hCc : IsClosed (C : Set Ph) := hC ▸ Subgroup.isClosed_topologicalClosure _
  rw [← hC]
  obtain ⟨mk, hmk⟩ : ∃ mk : Ph →* Ph ⧸ C, mk = QuotientGroup.mk' C := ⟨_, rfl⟩
  have hmkc : Continuous mk := hmk ▸ QuotientGroup.continuous_mk
  have hmks : Function.Surjective mk := hmk ▸ QuotientGroup.mk'_surjective C
  have hmk1 : ∀ x, mk x = 1 ↔ x ∈ C := fun x => by rw [hmk]; exact QuotientGroup.eq_one_iff x
  obtain ⟨A, hA⟩ : ∃ A : Subgroup (Ph ⧸ C), A = R.map mk := ⟨_, rfl⟩
  have hAm : ∀ r ∈ R, mk r ∈ A := fun r hr => hA ▸ Subgroup.mem_map_of_mem mk hr
  have hAe : ∀ y ∈ A, ∃ r ∈ R, mk r = y := fun y hy => Subgroup.mem_map.1 (hA ▸ hy)
  have hAn : A.Normal := hA ▸ hRn.map mk hmks
  have hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    obtain ⟨r, hr, rfl⟩ := hAe x hx
    obtain ⟨r', hr', rfl⟩ := hAe y hy
    have h1 : ⁅r, r'⁆ ∈ C :=
      hC ▸ Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hr hr')
    have h2 : mk ⁅r, r'⁆ = 1 := (hmk1 _).2 h1
    rw [map_commutatorElement] at h2
    exact commutatorElement_eq_one_iff_mul_comm.1 h2
  obtain ⟨I, hIA, h1, h2, h3⟩ := exists_variationSubgroup A hAn hAc g (fun i => mk (v i))
  have hxm : ∀ r : Fin g × Fin 2 → Ph,
      mk (w21_x (fun i => r i * v i)) = w21_x (fun i => mk (r i) * mk (v i)) := by
    intro r
    rw [map_commutatorProduct]
    simp only [map_mul]
  have hIset : (I : Set (Ph ⧸ C)) =
      (fun r : Fin g × Fin 2 → Ph => mk (w21_x (fun i => r i * v i)) * (mk (w21_x v))⁻¹) ''
        (Set.pi Set.univ (fun _ => (R : Set Ph))) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m, hm, e⟩ := h2 y hy
      choose r hr hrm using fun i => hAe (m i) (hm i)
      refine ⟨r, fun i _ => hr i, ?_⟩
      show mk (w21_x (fun i => r i * v i)) * (mk (w21_x v))⁻¹ = y
      rw [hxm, map_commutatorProduct]
      simp only [hrm]
      rw [e, mul_inv_cancel_right]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨y, hy, e⟩ := h1 (fun i => mk (r i)) (fun i => hAm _ (hr i trivial))
      show mk (w21_x (fun i => r i * v i)) * (mk (w21_x v))⁻¹ ∈ I
      rw [hxm, map_commutatorProduct, e, mul_inv_cancel_right]
      exact hy
  have hIc : IsClosed (I : Set (Ph ⧸ C)) := by
    rw [hIset]
    refine (IsCompact.image (isCompact_univ_pi fun _ => hRc.isCompact) ?_).isClosed
    exact (hmkc.comp (continuous_commutatorProduct _ fun i => (continuous_apply i).mul continuous_const)).mul
      continuous_const
  let K0 : Subgroup Ph :=
    { carrier := {h | ∀ u ∈ A, ⁅u, mk h⁆ ∈ I}
      mul_mem' := by
        intro h k hh hk u hu
        have e : ⁅u, mk (h * k)⁆ = ⁅u, mk k⁆ * ⁅mk k * u * (mk k)⁻¹, mk h⁆ := by
          rw [map_mul]; simp only [commutatorElement_def]; group
        rw [e]
        exact I.mul_mem (hk u hu) (hh _ (hAn.conj_mem _ hu _))
      one_mem' := by
        intro u _
        rw [map_one, commutatorElement_one_right]
        exact I.one_mem
      inv_mem' := by
        intro h hh u hu
        have e : ⁅u, mk h⁻¹⁆ = ⁅(mk h)⁻¹ * u * (mk h)⁻¹⁻¹, mk h⁆⁻¹ := by
          rw [map_inv]; simp only [commutatorElement_def]; group
        rw [e]
        exact I.inv_mem (hh _ (hAn.conj_mem _ hu _)) }
  have hK0c : IsClosed (K0 : Set Ph) := by
    have : (K0 : Set Ph) = ⋂ u ∈ A, (fun h => u * mk h * u⁻¹ * (mk h)⁻¹) ⁻¹' (I : Set (Ph ⧸ C)) := by
      ext h
      simp only [Set.mem_iInter, Set.mem_preimage]
      rfl
    rw [this]
    refine isClosed_biInter fun u _ => hIc.preimage ?_
    exact ((continuous_const.mul hmkc).mul continuous_const).mul hmkc.inv
  have hK0 : K0 = ⊤ := by
    apply eq_top_of_forall_zmod_hom_trivial p hP K0 hK0c
    intro t ht htK
    apply hv t ht
    have key : ∀ i : Fin g, t (v (i, 0)) = 1 ∧ t (v (i, 1)) = 1 := by
      intro i
      obtain ⟨P, hPu⟩ := h3 i
      obtain ⟨P0, rfl⟩ := hmks P
      have k1 : P0 * (v (i, 0) * v (i, 1) * (v (i, 0))⁻¹) * P0⁻¹ ∈ K0 := by
        intro u hu
        simp only [map_mul, map_inv]
        exact (hPu u hu).1
      have k2 : P0 * (⁅v (i, 0), v (i, 1)⁆ * (v (i, 0))⁻¹) * P0⁻¹ ∈ K0 := by
        intro u hu
        simp only [map_mul, map_inv, map_commutatorElement]
        exact (hPu u hu).2
      have t1 := htK _ k1
      have t2 := htK _ k2
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_mul, map_mul, map_inv,
        mul_inv_cancel_comm] at t1
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_mul, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _), one_mul, map_inv, inv_eq_one] at t2
      exact ⟨t2, t1⟩
    rintro ⟨i, j⟩
    fin_cases j
    · exact (key i).1
    · exact (key i).2
  have hle : (⁅R, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure ≤ I.comap mk := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.commutator_le]
      intro r hr h _
      show mk ⁅r, h⁆ ∈ I
      rw [map_commutatorElement]
      have hh : h ∈ K0 := hK0 ▸ Subgroup.mem_top h
      exact hh (mk r) (hAm r hr)
    · exact hIc.preimage hmkc
  obtain ⟨m, hm, e⟩ := h2 (mk w) (hle hw)
  choose r hr hrm using fun i => hAe (m i) (hm i)
  refine ⟨r, hr, ?_⟩
  rw [← hmk1, map_mul, map_inv, map_mul, hxm, map_commutatorProduct]
  simp only [hrm]
  rw [e, mul_inv_cancel]

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
