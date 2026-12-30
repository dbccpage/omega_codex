import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

section
variable {Q P : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]

private theorem cabling_pentagon_ev_eq {m : ProfiniteInt₃} {f : F2} (h : IsGrothendieckTeichmullerPair m f) (A B C : Q)
    (h1 : A * B * A = B * A * B) (h2 : B * C * B = C * B * C) (h3 : A * C = C * A) :
    ev (A ^ 2) (B ^ 2 * (C * B ^ 2 * C⁻¹)) f * ev (B * A ^ 2 * B⁻¹ * B ^ 2) (C ^ 2) f =
      ev (B ^ 2) (C ^ 2) f * ev (A ^ 2 * (B * A ^ 2 * B⁻¹)) (C * B ^ 2 * C⁻¹ * C ^ 2) f *
        ev (A ^ 2) (B ^ 2) f := by
  have hr : ∀ r ∈ artinBraidRelations 3, FreeGroup.lift ![A, B, C] r = 1 := by
    rintro r ⟨i, j, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] <;>
      fin_cases i <;> fin_cases j <;> first | (exfalso; revert e; decide) | skip
    · exact h1
    · exact h2
    · exact h3
  let u : Hat (Br 3) →ₜ* Q := Hat.lift (PresentedGroup.toGroup hr)
  have hu : ∀ i, u (sg i) = ![A, B, C] i := fun i => by
    simp only [u, sg, Hat.lift_of, PresentedGroup.toGroup.of]
  have := congrArg u h.five
  simp only [map_mul, ev_map, x12, x23, pureBraidGenerator34, x13, x24, map_pow, map_inv, hu] at this
  exact this

private theorem pentagonRelation_of_graph_subgroup {m : ProfiniteInt₃} {f : F2} (h : IsGrothendieckTeichmullerPair m f) (A B C : Q)
    (h1 : A * B * A = B * A * B) (h2 : B * C * B = C * B * C) (h3 : A * C = C * A)
    (S : Subgroup (Q × P)) (c : IsClosed (S : Set (Q × P)))
    (g : ∀ x y : Q × P, x ∈ S → y ∈ S → x.1 = y.1 → x.2 = y.2) (v s t : P)
    (hst : s * t * s = t * s * t)
    (hv : (A ^ 2, v) ∈ S) (hs : (B, s) ∈ S) (ht : (C, t) ∈ S) : PentagonRelation (ph P f) v s t := by
  have s2 := S.pow_mem hs 2
  have t2 := S.pow_mem ht 2
  have a := S.mul_mem (S.mul_mem hs hv) (S.inv_mem hs)
  have b := S.mul_mem (S.mul_mem ht s2) (S.inv_mem ht)
  have l := S.mul_mem (ev_mem S c hv (S.mul_mem s2 b) f) (ev_mem S c (S.mul_mem a s2) t2 f)
  have r := S.mul_mem (S.mul_mem (ev_mem S c s2 t2 f)
    (ev_mem S c (S.mul_mem hv a) (S.mul_mem b t2) f)) (ev_mem S c hv s2 f)
  have e := g _ _ l r (by
    simp only [ev_prod, Prod.fst_mul, Prod.pow_fst, Prod.fst_inv]
    exact cabling_pentagon_ev_eq h A B C h1 h2 h3)
  simp only [ev_prod, Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at e
  have e1 : s ^ 2 * (t * s ^ 2 * t⁻¹) = s * t ^ 2 * s := by
    calc s ^ 2 * (t * s ^ 2 * t⁻¹) = s * (s * t * s) * s * t⁻¹ := by simp only [pow_two, mul_assoc]
      _ = s * t * (s * t * s) * t⁻¹ := by rw [hst]; nth_rewrite 2 [← hst]; simp only [mul_assoc]
      _ = s * t ^ 2 * s := by rw [hst]; simp only [pow_two]; group
  have e2 : s * v * s⁻¹ * s ^ 2 = s * v * s := by simp only [pow_two]; group
  have e3 : v * (s * v * s⁻¹) = v * s * v * s * (s ^ 2)⁻¹ := by simp only [pow_two]; group
  have e4 : t * s ^ 2 * t⁻¹ * t ^ 2 = t * s ^ 2 * t := by simp only [pow_two]; group
  rw [e1, e2, e3, e4] at e
  exact e
end

section
variable {K : Type} [Group K]

private def wreathPermFour (p : Equiv.Perm (Fin 4)) (h : Fin 4 → K) : Equiv.Perm (Fin 4 × K) :=
  Equiv.prodShear p fun j => Equiv.mulLeft (h j)

private theorem wreathPermFour_apply (p : Equiv.Perm (Fin 4)) (h : Fin 4 → K) (j : Fin 4) (g : K) :
    wreathPermFour p h (j, g) = (p j, h j * g) := rfl

private theorem wreathPermFour_mul (p q : Equiv.Perm (Fin 4)) (h k : Fin 4 → K) :
    wreathPermFour p h * wreathPermFour q k = wreathPermFour (p * q) fun j => h (q j) * k j := by
  refine Equiv.ext fun ⟨j, g⟩ => ?_
  simp only [Equiv.Perm.mul_apply, wreathPermFour_apply, mul_assoc]

private def cablingSubgroup : Subgroup (Equiv.Perm (Fin 4 × K) × K) where
  carrier := {x | ∀ g, x.1 (0, g) = (0, x.2 * g)}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by
    simp only [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply, hb g, ha _, mul_assoc]
  inv_mem' := fun {a} ha g => by
    simp only [Prod.fst_inv, Prod.snd_inv, Equiv.Perm.inv_eq_iff_eq, ha _, mul_inv_cancel_left]

private theorem pentagonRelation_of_isGT_discrete [Finite K] [TopologicalSpace K] [DiscreteTopology K] {m : ProfiniteInt₃} {f : F2}
    (h : IsGrothendieckTeichmullerPair m f) (v s t : K) (b : B3 v s t) : PentagonRelation (ph K f) v s t := by
  obtain ⟨b1, b2, b3⟩ := b
  let : TopologicalSpace (Equiv.Perm (Fin 4 × K)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 4 × K)) := ⟨rfl⟩
  have b4 : t * v * t⁻¹ = v := b2.symm.mul_inv_cancel
  have b5 : s * t * s * (s * t)⁻¹ = t := by rw [b3]; group
  have b6 : t * s * t * (t * s)⁻¹ = s := by rw [← b3]; group
  refine pentagonRelation_of_graph_subgroup h (wreathPermFour (Equiv.swap 0 1) ![1, v, s, s])
    (wreathPermFour (Equiv.swap 1 2) ![s, 1, s * v * s⁻¹, t])
    (wreathPermFour (Equiv.swap 2 3) ![t, t, 1, t * s * v * s⁻¹ * t⁻¹]) ?_ ?_ ?_ cablingSubgroup (isClosed_discrete _)
    ?_ v s t b3 ?_ (fun _ => rfl) (fun _ => rfl)
  · simp only [wreathPermFour_mul]
    congr 1
    · decide
    funext j
    fin_cases j
    · show s * 1 * 1 = 1 * 1 * s
      simp
    · show 1 * s * v = s * v * s⁻¹ * s * 1
      simp
    · show v * (s * v * s⁻¹) * s = s * v * (s * v * s⁻¹)
      calc _ = v * s * v * s * s⁻¹ := by group
        _ = _ := by rw [b1]; group
    · exact b3
  · simp only [wreathPermFour_mul]
    congr 1
    · decide
    funext j
    fin_cases j
    · exact b3
    · show t * 1 * 1 = 1 * 1 * t
      simp
    · show 1 * t * (s * v * s⁻¹) = t * s * v * s⁻¹ * t⁻¹ * t * 1
      group
    · show s * v * s⁻¹ * (t * s * v * s⁻¹ * t⁻¹) * t =
        t * (s * v * s⁻¹) * (t * s * v * s⁻¹ * t⁻¹)
      have a : s * v * s⁻¹ = s * t * v * (s * t)⁻¹ := by
        conv_lhs => rw [← b4]
        group
      have e : s * v * s⁻¹ * t * (s * v * s⁻¹) * t = t * (s * v * s⁻¹) * t * (s * v * s⁻¹) := by
        rw [a]
        generalize s * t = w at b5
        subst b5
        calc _ = w * (v * s * v * s) * w⁻¹ := by group
          _ = _ := by rw [b1]; group
      calc _ = s * v * s⁻¹ * t * (s * v * s⁻¹) * t * t⁻¹ := by group
        _ = _ := by rw [e]; group
  · simp only [wreathPermFour_mul]
    congr 1
    · decide
    funext j
    fin_cases j
    · show 1 * t = t * 1
      simp
    · exact b2
    · show s * 1 = 1 * s
      simp
    · show s * (t * s * v * s⁻¹ * t⁻¹) = t * s * v * s⁻¹ * t⁻¹ * s
      calc _ = s * t * s * v * s⁻¹ * t⁻¹ := by group
        _ = t * s * (t * v * t⁻¹) * s⁻¹ * t⁻¹ * (t * s * t * (t * s)⁻¹) := by rw [b3]; group
        _ = _ := by rw [b4, b6]
  · intro x y hx hy e
    have := (hx 1).symm.trans (e ▸ hy 1)
    simpa using this
  · intro g
    show (wreathPermFour _ _ ^ 2) _ = _
    rw [pow_two, wreathPermFour_mul, wreathPermFour_apply]
    show ((0 : Fin 4), v * 1 * g) = (0, v * g)
    rw [mul_one]
end

theorem cabling_holds : Cab := by
  intro m f h P _ _ _ _ _ v s t b
  refine sep fun K _ _ _ _ u => ?_
  have b' : B3 (u v) (u s) (u t) :=
    ⟨by simpa using congrArg u b.1, b.2.1.map u, by simpa using congrArg u b.2.2⟩
  have := pentagonRelation_of_isGT_discrete h _ _ _ b'
  simp only [PentagonRelation, ph] at this
  simp only [ph, map_mul, ev_map, map_pow, map_inv]
  exact this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
