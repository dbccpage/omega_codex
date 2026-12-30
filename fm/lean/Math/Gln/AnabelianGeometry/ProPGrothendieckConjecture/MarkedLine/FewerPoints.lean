import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.QuotientMarkedLine

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem prod_ofFn_eq_mul_first_three {G : Type} [Group G] {m : ℕ} (ξ : Fin (m + 3) → G) (h : ∀ i : Fin m, ξ i.succ.succ.succ = 1) : (List.ofFn ξ).prod = ξ 0 * ξ 1 * ξ 2 := by
  simp [List.ofFn_succ, h, mul_assoc]
theorem fillingAllButThreeMarks_of_marksGenerate : PW → MarksGenerate → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → FillingAllButThreeMarks := by
  intro pw gn ru ti p _ Q _ _ _ _ _ _ n x mk pp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' mk.1
  obtain ⟨dn, lf⟩ := gn p Q _ x mk pp
  obtain ⟨r, ⟨rc, rx⟩, -⟩ := lf Q pp (Fin.cons (x 0) (Fin.cons (x 1) (Fin.cons (x 0 * x 1)⁻¹ 1))) (by rw [prod_ofFn_eq_mul_first_three _ fun _ => rfl]; exact mul_inv_cancel _)
  have r3 : ∀ i : Fin m, r (x i.succ.succ.succ) = 1 := fun i => congrFun rx _
  have R : ∀ {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (t : Q →* H), Continuous t → (∀ i : Fin m, t (x i.succ.succ.succ) = 1) → ∀ y, t (r y) = t y := fun t c h y => by
    refine (dn.ge.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_eq (c.comp rc) c)) : _ ≤ (t.comp r).eqLocus t) trivial
    rintro _ ⟨i, rfl⟩
    refine Fin.cases (congrArg t (congrFun rx _)) (Fin.cases (congrArg t (congrFun rx _)) (Fin.cases ((congrArg t (congrFun rx _)).trans ?_) fun i => (congrArg t (r3 i)).trans (t.map_one.trans (h i).symm))) i
    have := congrArg t mk.2.1
    rw [map_list_prod, List.map_ofFn, prod_ofFn_eq_mul_first_three _ h, map_one] at this
    exact (map_inv t _).trans (inv_eq_of_mul_eq_one_right ((map_mul t _ _).symm ▸ this))
  have K : ∀ N : Subgroup Q, N.Normal → IsClosed (N : Set Q) → (∀ i : Fin m, x i.succ.succ.succ ∈ N) → r.ker ≤ N := fun N _ _ h y o => by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← R _ QuotientGroup.continuous_mk fun i => (QuotientGroup.eq_one_iff _).2 (h i), o, map_one]
  have : CompactSpace r.range := isCompact_iff_compactSpace.1 (isCompact_range rc)
  let q := r.rangeRestrict
  have qc : Continuous q := rc.subtype_mk _
  have qs : Function.Surjective q := r.rangeRestrict_surjective
  have qk : ∀ y, q y = 1 ↔ r y = 1 := fun y => Subtype.ext_iff
  have pq : ∀ U : OpenSubgroup r.range, ∃ e, U.toSubgroup.index = p ^ e := fun U => (pp (U.comap q qc)).imp fun e h => (U.toSubgroup.index_comap_of_surjective qs).symm.trans h
  have P3 : ∀ (i : Fin m) t w, IsPadicPower₅ p (x i.succ.succ.succ) t w → r w = 1 := fun i t w ⟨e, a, b, c⟩ => by
    obtain ⟨f, -, h, -⟩ := pw p Q pp
    exact ((h 1 t _).1 ⟨r.comp e, rc.comp a, by simp [b, r3], by simp [c]⟩).trans ((h 1 t 1).1 ⟨1, continuous_const, rfl, rfl⟩).symm
  refine ⟨mk.1, r.range, _, _, inferInstance, this, inferInstance, inferInstance, fun i => q (x (i.castLE mk.1)), q, ⟨le_rfl, ?_, fun P _ _ hP ξ h => ?_⟩, pq, qs, fun k κ _ _ _ _ _ => ⟨fun A => ?_, fun ζ a T => ?_⟩⟩
  · have := congrArg q mk.2.1
    rw [map_list_prod, List.map_ofFn, prod_ofFn_eq_mul_first_three _ fun i => (qk _).2 (r3 i), map_one] at this
    exact (prod_ofFn_eq_mul_first_three (m := 0) _ nofun).trans this
  · obtain ⟨t, ⟨t1, t2⟩, u⟩ := mk.2.2 P hP (Fin.cons (ξ 0) (Fin.cons (ξ 1) (Fin.cons (ξ 2) 1))) ((prod_ofFn_eq_mul_first_three _ fun _ => rfl).trans ((prod_ofFn_eq_mul_first_three (m := 0) _ nofun).symm.trans h))
    let _ : TopologicalSpace P := ⊥
    have : DiscreteTopology P := ⟨rfl⟩
    have e := R t t1.continuous fun i => congrFun t2 _
    refine ⟨t.comp r.range.subtype, ⟨t1.comp_continuous continuous_subtype_val, funext fun i => (e _).trans ?_⟩, fun s ⟨s1, s2⟩ => MonoidHom.ext (qs.forall.2 fun y => ?_)⟩
    · fin_cases i <;> exact congrFun t2 _
    · refine (DFunLike.congr_fun (u (s.comp q) ⟨s1.comp_continuous qc, funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))⟩) y).trans (e y).symm
      exacts [congrFun s2 0, congrFun s2 1, congrFun s2 2, (congrArg s ((qk _).2 (r3 i))).trans s.map_one]
  · have e : ∀ e y, q (A.ρ e (r y)) = q (A.ρ e y) := fun e => R (q.comp (A.ρ e).toMonoidHom) (qc.comp (A.st e).1) fun i => (qk _).2 (by
      obtain ⟨u, h⟩ := (A.st e).2
      simpa [mul_assoc, inv_mul_eq_one] using P3 i _ _ (h _))
    let ρ : A.E →* Monoid.End r.range := ⟨⟨fun e => (q.comp (A.ρ e).toMonoidHom).comp r.range.subtype, MonoidHom.ext (qs.forall.2 fun y => (e 1 y).trans (by rw [map_one]; rfl))⟩,
      fun a b => MonoidHom.ext fun y => (congrArg (fun c : MulAut Q => q (c y)) (A.ρ.map_mul a b)).trans (e a _).symm⟩
    let ρ' : A.E →* MulAut r.range := .mk' (fun e => { ρ e with invFun := ρ e⁻¹, left_inv := fun y => (DFunLike.congr_fun (ρ.map_mul _ _) y).symm.trans (by simp), right_inv := fun y => (DFunLike.congr_fun (ρ.map_mul _ _) y).symm.trans (by simp) })
      fun a b => MulEquiv.ext fun y => DFunLike.congr_fun (ρ.map_mul a b) y
    have e' : ∀ f y, ρ' f (q y) = q (A.ρ f y) := e
    refine ⟨⟨_, A.π, ρ', A.πc, A.πs, qc.comp (A.ρc.comp (continuous_id.prodMap continuous_subtype_val)), fun f => ⟨(qc.comp (A.st f).1).comp continuous_subtype_val, ?_⟩,
      fun f o => (A.inn f o).elim fun u h => ⟨q u, qs.forall.2 fun y => by simp [e', h]⟩⟩, fun f => ⟨f, rfl, funext (e f)⟩⟩
    obtain ⟨u, h⟩ := (A.st f).2
    refine ⟨fun i => q (u (i.castLE mk.1)), fun i => ?_⟩
    obtain ⟨g, a, b, c⟩ := h (i.castLE mk.1)
    exact ⟨q.comp g, qc.comp a, congrArg q b, by simp [c, e']⟩
  have n : ∀ i ∉ Set.range (Fin.castLE mk.1), ∃ j : Fin m, i = j.succ.succ.succ :=
    Fin.cases (fun h => (h ⟨0, rfl⟩).elim) (Fin.cases (fun h => (h ⟨1, rfl⟩).elim) (Fin.cases (fun h => (h ⟨2, rfl⟩).elim) fun j _ => ⟨j, rfl⟩))
  refine exists_quotient_marked_line T qc qs (Fin.castLE_injective _) (le_antisymm (ker_comp_le_maxProPUnramifiedKernel T fun N a b c y o => K N a b (fun i => c _ ?_) ((qk y).1 o)) (maxProPUnramifiedKernel_le_ker_comp T ru ti pp qc fun i h t w o => ?_))
  · rintro ⟨j, h⟩
    have := congrArg Fin.val h
    simp at this; omega
  · obtain ⟨j, rfl⟩ := n i h
    exact (qk w).2 (P3 j t w o)
end ProPGrothendieck.MarkedLine
