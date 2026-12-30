import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly

theorem as_hopf : ProfiniteFGHopfian := by
  intro F _ _ _ _ _ _ T f hT hf hs
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F)
    (isOpen_compl_singleton (x := w)) (Set.mem_compl_singleton_iff.2 (Ne.symm hw1))
  have hfin : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hdis : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  let Y : Type := {ψ : F →* F ⧸ N.toSubgroup // Continuous ψ}
  have hY : Finite Y := by
    refine Finite.of_injective (fun (ψ : Y) (t : T) => ψ.1 t) fun ψ ψ' h => Subtype.ext ?_
    have h1 : Subgroup.closure (T : Set F) ≤ ψ.1.eqLocus ψ'.1 := by
      rw [Subgroup.closure_le]
      intro t ht
      exact congrFun h ⟨t, ht⟩
    have h2 := Subgroup.topologicalClosure_minimal _ h1 (isClosed_eq ψ.2 ψ'.2)
    rw [hT] at h2
    exact MonoidHom.ext fun y => h2 (Subgroup.mem_top y)
  let c : Y → Y := fun ψ => ⟨ψ.1.comp f, ψ.2.comp hf⟩
  have hc : Function.Injective c := fun ψ ψ' h => Subtype.ext (MonoidHom.ext fun y => by
    obtain ⟨z, rfl⟩ := hs y
    exact DFunLike.congr_fun (congrArg Subtype.val h) z)
  obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hc ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have h3 : ψ.1 (f w) = QuotientGroup.mk' N.toSubgroup w := DFunLike.congr_fun (congrArg Subtype.val hψ) w
  rw [hw, map_one] at h3
  exact hN ((QuotientGroup.eq_one_iff w).1 h3.symm) rfl

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorsAssembly
