import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]

theorem RankTwoCentralizer.ev_x (a b : P) : ev a b fx = a := by
  simp [ev, fx, Hat.lift_of]

theorem RankTwoCentralizer.ev_y (a b : P) : ev a b fy = b := by
  simp [ev, fy, Hat.lift_of]

theorem RankTwoCentralizer.ext2 (h : P1.All) (f g : F2 →ₜ* P) (h0 : f fx = g fx) (h1 : f fy = g fy) :
    f = g := by
  refine (h.ext _ P).1 f g fun x => ?_
  have : f.toMonoidHom.comp Hat.of = g.toMonoidHom.comp Hat.of := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  exact DFunLike.congr_fun this x

theorem RankTwoCentralizer.profinitePower_one_right (g : P) : zp g 1 = 1 := map_one (Hat.lift (zpowersHom P g))

theorem RankTwoCentralizer.one_profinitePower (h : P1.All) (m : ProfiniteInt₃) : zp (1 : P) m = 1 := by
  have := (h.zp P P 1).2.2.2.2.2.1 1 m (Commute.refl _)
  simpa using this

theorem RankTwoCentralizer.conj_eq (h : P1.All) (m : ProfiniteInt₃) (hm : P1.IsTwoMulAddOneUnit m) (c g : P)
    (e : c * lp g m * c⁻¹ = lp g m) : c * g * c⁻¹ = g := by
  apply (h.uni P m hm).1.1
  show lp _ m = lp _ m
  rw [← e]
  simp only [lp, (h.zp P P g).2.2.2.1]
  group
end

theorem RankTwoCentralizer.der (h : P1.All) (d : F2 →ₜ* ProfiniteInt₃) (f : F2)
    (hf : f ∈ (commutator F2).topologicalClosure) : d f = 1 := by
  have : (commutator F2).topologicalClosure ≤ d.toMonoidHom.ker := by
    apply Subgroup.topologicalClosure_minimal
    · refine Subgroup.commutator_le.2 fun a _ b _ => ?_
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact h.zh.1 _ _
    · exact isClosed_eq d.continuous continuous_const
  exact this hf

theorem RankTwoCentralizer.un (h : P1.All) (m : ProfiniteInt₃) (f : F2) (hg : IsGrothendieckTeichmullerPair m f) : P1.IsTwoMulAddOneUnit m := by
  have e : (ev (zi 1) 1 : F2 →ₜ* ProfiniteInt₃).comp (act m f) =
      (Hat.lift (zpowersHom ProfiniteInt₃ (lp (zi 1) m))).comp (ev (zi 1) 1) := by
    apply RankTwoCentralizer.ext2 h
    · show ev (zi 1) 1 (ev _ _ fx) = zp _ (ev (zi 1) 1 fx)
      rw [RankTwoCentralizer.ev_x, ((h.zp F2 ProfiniteInt₃ fx).2.2.1 _ m).2, RankTwoCentralizer.ev_x, (h.zp ProfiniteInt₃ ProfiniteInt₃ _).1, zpow_one]
    · show ev (zi 1) 1 (ev _ _ fy) = zp _ (ev (zi 1) 1 fy)
      rw [RankTwoCentralizer.ev_y, map_mul, map_mul, map_inv, ((h.zp F2 ProfiniteInt₃ fy).2.2.1 _ m).2, RankTwoCentralizer.ev_y,
        RankTwoCentralizer.profinitePower_one_right]
      simp [lp, RankTwoCentralizer.one_profinitePower h]
  obtain ⟨w, hw⟩ := hg.bij.2 fx
  have e2 : ev (zi 1) 1 (act m f w) = zp (lp (zi 1) m) (ev (zi 1) 1 w) := DFunLike.congr_fun e w
  refine ⟨ev (zi 1) 1 w, ?_⟩
  rw [(h.zp ProfiniteInt₃ ProfiniteInt₃ _).2.2.2.2.2.2.2.2.1, h.zh.2.1, ← e2, hw, RankTwoCentralizer.ev_x]

theorem RankTwoCentralizer.cen (h : P1.All) (hf : FreenessUniversalProperty₂) (hx : BasisElementCentraliserFacts) (i : Fin 2) (c : F2)
    (e : c * ![fx, fy] i * c⁻¹ = ![fx, fy] i) : ∃ n, zp (![fx, fy] i) n = c := by
  have e1 : fr ![fx, fy] = ContinuousMonoidHom.id F2 :=
    RankTwoCentralizer.ext2 h _ _ (RankTwoCentralizer.ev_x fx fy) (RankTwoCentralizer.ev_y fx fy)
  have fre : Free ![fx, fy] := by
    unfold Free; rw [e1]; exact fun _ _ t => t
  have hc : c ∈ cl (Set.range ![fx, fy]) := by
    rw [← SetLike.mem_coe, ← (hf F2 F2 _ ![fx, fy]).1, e1]
    exact ⟨c, rfl⟩
  have := (hx F2 _ _ fre c hc).1 i 1 one_pos (by
    rw [pow_one, e]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  rwa [← SetLike.mem_coe, ← (h.zp F2 F2 _).2.2.2.2.2.2.2.1] at this

theorem pairDeterminedByOuterClass_of_abelianisation (h : P1.All) (hf : FreenessUniversalProperty₂) (ha : AbelianisationByDegrees) (hx : BasisElementCentraliserFacts) : PairDeterminedByOuterClass := by
  intro m f hg
  have hm := RankTwoCentralizer.un h m f hg
  refine ⟨hm, fun m' f' c hg' e => ?_⟩
  have ex := e fx
  have ey := e fy
  simp only [act, RankTwoCentralizer.ev_x, RankTwoCentralizer.ev_y] at ex ey
  have cm := h.zh.1
  have mm : m = m' := by
    have t := congrArg (ev (zi 1) 1 : F2 →ₜ* ProfiniteInt₃) ex
    rw [map_mul, map_mul, map_inv, ((h.zp F2 ProfiniteInt₃ fx).2.2.1 _ m).2, ((h.zp F2 ProfiniteInt₃ fx).2.2.1 _ m').2,
      RankTwoCentralizer.ev_x, cm (ev _ _ c), mul_inv_cancel_right] at t
    simp only [lp, h.zh.2.2.1, mul_left_inj] at t
    have : (m * m'⁻¹) ^ 2 = 1 := by
      rw [Commute.mul_pow (cm _ _), inv_pow, pow_two, pow_two, t, mul_inv_cancel]
    exact mul_inv_eq_one.1 (h.zh.2.2.2.2.1 _ 2 two_pos this)
  subst mm
  refine ⟨rfl, ?_⟩
  obtain ⟨n, hn⟩ := RankTwoCentralizer.cen h hf hx 0 c (RankTwoCentralizer.conj_eq h m hm c fx ex.symm)
  obtain ⟨k, hk⟩ := RankTwoCentralizer.cen h hf hx 1 (f' * c * f⁻¹) (RankTwoCentralizer.conj_eq h m hm _ fy (by
    calc _ = f' * (c * (f⁻¹ * lp fy m * f) * c⁻¹) * f'⁻¹ := by group
      _ = _ := by rw [← ey]; group))
  change zp fx n = c at hn
  change zp fy k = _ at hk
  subst hn
  have t1 := congrArg (ev (zi 1) 1 : F2 →ₜ* ProfiniteInt₃) hk
  have t2 := congrArg (ev 1 (zi 1) : F2 →ₜ* ProfiniteInt₃) hk
  rw [map_mul, map_mul, map_inv, ((h.zp F2 ProfiniteInt₃ fx).2.2.1 _ n).1, ((h.zp F2 ProfiniteInt₃ fy).2.2.1 _ k).1,
    RankTwoCentralizer.ev_x, RankTwoCentralizer.ev_y, RankTwoCentralizer.der h _ f hg.der, RankTwoCentralizer.der h _ f' hg'.der,
    RankTwoCentralizer.one_profinitePower h, h.zh.2.2.1, one_mul, inv_one, mul_one] at t1 t2
  rw [← t1, t2, RankTwoCentralizer.profinitePower_one_right, RankTwoCentralizer.profinitePower_one_right, mul_one] at hk
  exact (mul_inv_eq_one.1 hk.symm).symm

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
