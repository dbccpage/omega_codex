import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem rank_order_holds  :
    BraidGroupFact1 := by
  intro I m e a
  have hi : Function.Injective fun i => lx (a.1 i) := by
    intro i j h
    have h' := toLex.injective h
    exact a.2 (Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))
  have hex : ∃ e' : I ≃ Fin m, IsRk a e' := by
    letI : LinearOrder I := LinearOrder.lift' _ hi
    letI : Fintype I := Fintype.ofEquiv _ e.symm
    have hc : Fintype.card I = m := by rw [Fintype.card_congr e, Fintype.card_fin]
    exact ⟨(monoEquivOfFin I hc).symm.toEquiv, fun i j => (monoEquivOfFin I hc).symm.lt_iff_lt⟩
  have h1 : IsRk a (rk e a) := Classical.epsilon_spec hex
  refine ⟨h1, fun e' h => ?_⟩
  have hm : StrictMono fun i => e' ((rk e a).symm i) := by
    intro x y l
    refine (h _ _).2 ((h1 _ _).1 ?_)
    simpa using l
  have hc : (Finset.univ : Finset (Fin m)).card = m := by simp
  have h2 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) hm
  have h3 := Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) (strictMono_id (α := Fin m))
  refine Equiv.ext fun x => ?_
  simpa using congrFun (h2.trans h3.symm) (rk e a x)

end PadicSections.GrothendieckTeichmullerTheory.T
