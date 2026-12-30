import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ClosedProPSubgroups.KernelGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ProcyclicSubgroups.ProcyclicCriterion

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology Multiplicative
open scoped Pointwise

theorem n0_line {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (O : OpenSubgroup Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (cl : Continuous l) (c g : Q) (hc : ∀ V : OpenNormalSubgroup Q, ∃ k, c ^ p ^ k ∈ V)
    (m : ℕ) (pm : ∀ x : Q, x ^ m ∈ O.toSubgroup) (h0 : l ⟨(MulAut.conj g⁻¹ c) ^ m, pm _⟩ ≠ 1) (y : O.toSubgroup)
    (hy : g * y.1 * g⁻¹ ∈ (Subgroup.zpowers c).topologicalClosure) (e : l y = 1) : y = 1 := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf Q := {}
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : ProPGrothendieck.MeasureValuedCocycles.Pf O.toSubgroup := {}
  obtain ⟨f, hf⟩ := ProPGrothendieck.RestrictedRamification.E.exists_continuous_padic_power_hom c hc
  have hr : (Subgroup.zpowers c).topologicalClosure ≤ f.toMonoidHom.range :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨_, hf⟩) (isCompact_range f.continuous_toFun).isClosed
  obtain ⟨s, hs⟩ := hr hy
  replace hs : f s = g * y.1 * g⁻¹ := hs
  let F : Multiplicative ℤ_[p] →ₜ* O.toSubgroup :=
    { toFun := fun t => ⟨(MulAut.conj g⁻¹ (f t)) ^ m, pm _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change (MulAut.conj g⁻¹ (f (a * b))) ^ m = (MulAut.conj g⁻¹ (f a)) ^ m * (MulAut.conj g⁻¹ (f b)) ^ m
        rw [map_mul, map_mul, Commute.mul_pow]
        exact ((Commute.all a b).map f).map (MulAut.conj g⁻¹))
      continuous_toFun := Continuous.subtype_mk (((IsTopologicalGroup.continuous_conj g⁻¹).comp f.continuous_toFun).pow m) _ }
  have lin := ProPGrothendieck.RestrictedRamification.F.padicInt_hom_apply_ofAdd l cl F s.toAdd
  have F1 : F (ofAdd 1) = ⟨(MulAut.conj g⁻¹ c) ^ m, pm _⟩ := Subtype.ext (by
    change (MulAut.conj g⁻¹ (f (ofAdd 1))) ^ m = _
    rw [hf])
  have Fs : F s = y ^ m := Subtype.ext (by
    change (MulAut.conj g⁻¹ (f s)) ^ m = y.1 ^ m
    rw [hs, MulAut.conj_apply]
    congr 1
    group)
  rw [ofAdd_toAdd, Fs, map_pow, e, one_pow, F1, eq_comm, ofAdd_eq_one, mul_eq_zero] at lin
  have s0 : s = 1 := toAdd.injective (lin.resolve_left fun z => h0 (toAdd.injective z))
  rw [s0, map_one] at hs
  exact Subtype.ext (conj_eq_one_iff.1 hs.symm)

theorem n0_holds : N0 := by
  intro p _ Y k c N
  classical
  have sep : ∀ i, ∃ (U : OpenSubgroup Y.Q) (l : U.toSubgroup →* Multiplicative ℤ_[p]), Continuous l ∧ (c i ≠ 1 → ∃ hc : c i ∈ U.toSubgroup, l ⟨c i, hc⟩ ≠ 1) := fun i => by
    by_cases h : c i = 1
    · exact ⟨⊤, 1, continuous_const, fun a => absurd h a⟩
    · obtain ⟨U, l, hc, cl, ne⟩ := n0_sep Y h
      exact ⟨U, l, cl, fun _ => ⟨hc, ne⟩⟩
  choose U μ cμ hμ using sep
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (U := (N : Set Y.Q) ∩ ⋂ i, (U i : Set Y.Q))
    (N.isOpen.inter (isOpen_iInter_of_finite fun i => (U i).isOpen)) ⟨N.one_mem, Set.mem_iInter.2 fun i => (U i).one_mem⟩
  have OU : ∀ i x, x ∈ O.toSubgroup → x ∈ (U i).toSubgroup := fun i x hx => Set.mem_iInter.1 (hO hx).2 i
  have nO := O.isNormal'
  have : Finite (Y.Q ⧸ O.toSubgroup) := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.card (Y.Q ⧸ O.toSubgroup) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ Nat.card_pos.ne'
  have pm : ∀ x : Y.Q, x ^ m ∈ O.toSubgroup := fun x => (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow, hm]; exact pow_card_eq_one')
  have pp : ∀ (x : Y.Q) (V : OpenNormalSubgroup Y.Q), ∃ k, x ^ p ^ k ∈ V := fun x V => by
    obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
    have := V.isNormal'
    exact ⟨e, (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow, ← he]; exact pow_card_eq_one')⟩
  let z : {j : Fin k × (Y.Q ⧸ O.toSubgroup) // c j.1 ≠ 1} → O.toSubgroup := fun j => ⟨(MulAut.conj j.1.2.out⁻¹ (c j.1.1)) ^ m, pm _⟩
  have ex : ∀ j, ∃ v ∈ {v : {j : Fin k × (Y.Q ⧸ O.toSubgroup) // c j.1 ≠ 1} → ℤ_[p] | ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ j, v j = (l (z j)).toAdd}, v j ≠ 0 := fun j => by
    obtain ⟨hc, ne⟩ := hμ j.1.1 j.2
    let l : O.toSubgroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun y => μ j.1.1 ⟨j.1.2.out * y.1 * j.1.2.out⁻¹, OU _ _ (nO.conj_mem _ y.2 _)⟩) fun a b => by
      rw [← map_mul]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc]))
    refine ⟨fun j' => (l (z j')).toAdd, ⟨l, (cμ _).comp (Continuous.subtype_mk (by fun_prop) _), fun _ => rfl⟩, ?_⟩
    have e : l (z j) = (μ j.1.1 ⟨c j.1.1, hc⟩) ^ m := by
      rw [← map_pow]
      change μ j.1.1 ⟨j.1.2.out * (z j).1 * j.1.2.out⁻¹, OU _ _ (nO.conj_mem _ (z j).2 _)⟩ = μ j.1.1 (⟨c j.1.1, hc⟩ ^ m)
      refine congrArg _ (Subtype.ext ?_)
      change j.1.2.out * (MulAut.conj j.1.2.out⁻¹ (c j.1.1)) ^ m * j.1.2.out⁻¹ = c j.1.1 ^ m
      rw [← map_pow, MulAut.conj_apply]
      group
    change (l (z j)).toAdd ≠ 0
    rw [e, toAdd_pow, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 m0) fun o => ne (toAdd.injective o)
  obtain ⟨v, ⟨l, cl, hv⟩, nz⟩ := exists_mem_forall_ne_zero_of_add_closed (S := {v : {j : Fin k × (Y.Q ⧸ O.toSubgroup) // c j.1 ≠ 1} → ℤ_[p] | ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ j, v j = (l (z j)).toAdd})
    ⟨0, 1, continuous_const, fun _ => rfl⟩ (by
    rintro _ ⟨l, cl, hl⟩ _ ⟨l', cl', hl'⟩
    exact ⟨l * l', cl.mul cl', fun j => by simp [hl, hl']⟩) ex
  refine ⟨O.toOpenSubgroup, fun x hx => (hO hx).1, l, cl, fun i g y hy e => ?_⟩
  by_cases h : c i = 1
  · have hb : (⊥ : Subgroup Y.Q).topologicalClosure ≤ ⊥ := Subgroup.topologicalClosure_minimal _ le_rfl (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
    rw [h, Subgroup.zpowers_one_eq_bot] at hy
    exact Subtype.ext (conj_eq_one_iff.1 (Subgroup.mem_bot.1 (hb hy)))
  · have hq : ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g ∈ O.toSubgroup := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Y.Q ⧸ O.toSubgroup))
    let q : O.toSubgroup := ⟨((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g, hq⟩
    have h1 := n0_line O.toOpenSubgroup l cl (c i) (g : Y.Q ⧸ O.toSubgroup).out (pp _) m pm
      (fun o => nz ⟨(i, (g : Y.Q ⧸ O.toSubgroup)), h⟩ (by rw [hv]; exact toAdd_eq_zero.2 o)) (q * y * q⁻¹) (by
        have h2 : (g : Y.Q ⧸ O.toSubgroup).out * (q * y * q⁻¹ : O.toSubgroup).1 * ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ = g * y.1 * g⁻¹ := by
          change (g : Y.Q ⧸ O.toSubgroup).out * ((((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g) * y.1 * (((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ * g)⁻¹) * ((g : Y.Q ⧸ O.toSubgroup).out)⁻¹ = g * y.1 * g⁻¹
          group
        rw [h2]
        exact hy) (by rw [map_mul, map_mul, map_inv, e, mul_one, mul_inv_cancel])
    exact conj_eq_one_iff.1 h1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
