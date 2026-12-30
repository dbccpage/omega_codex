import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.BasePointFree

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def NetLinearMap (y g : F) : (Fin 3 → k) →ₗ[k] F where
  toFun s := algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g
  map_add' a b := by simp only [Pi.add_apply, map_add]; ring
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring

theorem netLinearMap_apply (y g : F) (s : Fin 3 → k) : NetLinearMap y g s =
    algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g := rfl

def ValuationBall (V : HPlace k F) (r : V.1.ValueGroup) : Submodule k F where
  carrier := {a | V.1.valuation a ≤ r}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => (V.1.valuation.map_add a b).trans (max_le ha hb)
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans ha

theorem le_netMember_apply_iff_valuation_le {y g : F} {F0 : HDiv k F} {x : HPlace k F} {t : F} (ht : IsUnif x t) (j : ℤ)
    {r : Fin 3 → k} {D : HDiv k F} (hr : IsNetMember y g F0 r D) :
    j ≤ D x ↔ x.1.valuation (NetLinearMap y g r) ≤ x.1.valuation t ^ (j - F0 x) := by
  rw [netLinearMap_apply, hr x t ht, valuation_unif_zpow_le_iff₂ ht]
  simp only [Finsupp.coe_sub, Pi.sub_apply]
  omega

theorem tangentMemberUnique_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    TangentMemberUnique k F p := by
  intro y g Z B0 W H hG x s s' hs hs'
  have hk : IsAlgClosed k := H.2.1
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ H.1 x
  let K1 := (ValuationBall x (x.1.valuation t ^ (1 - (B0 + W) x))).comap (NetLinearMap (k := k) y g)
  let K2 := (ValuationBall x (x.1.valuation t ^ (2 - (B0 + W) x))).comap (NetLinearMap (k := k) y g)
  have h21 : K2 < K1 := by
    refine lt_of_le_of_ne (fun r hr => ?_) ?_
    · exact le_trans (show x.1.valuation (NetLinearMap y g r) ≤ _ from hr) ((valuation_unif_zpow_le_iff₂ ht (m := 2 - (B0 + W) x) (n := 1 - (B0 + W) x)).2 (by omega))
    · obtain ⟨r, D, hr, hD⟩ := hG.2.2.2.2.2.2 x
      intro he
      have h1 : r ∈ K1 := (le_netMember_apply_iff_valuation_le ht 1 hr).1 (by omega)
      rw [← he] at h1
      have := (le_netMember_apply_iff_valuation_le ht 2 hr).2 h1
      omega
  have h1t : K1 < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    obtain ⟨r, D, -, hr, hD⟩ := netBasePointFree_holds k F p y g Z B0 W H hG x
    intro he
    have h1 : r ∈ K1 := by rw [he]; exact Submodule.mem_top
    have := (le_netMember_apply_iff_valuation_le ht 1 hr).2 h1
    omega
  have f2 := Submodule.finrank_lt_finrank_of_lt h21
  have f1 := Submodule.finrank_lt_finrank_of_lt h1t
  rw [finrank_top, Module.finrank_fin_fun] at f1
  obtain ⟨D, hD, hD2⟩ := hs.2
  obtain ⟨D', hD', hD2'⟩ := hs'.2
  have m : s ∈ K2 := (le_netMember_apply_iff_valuation_le ht 2 hD).1 hD2
  have m' : s' ∈ K2 := (le_netMember_apply_iff_valuation_le ht 2 hD').1 hD2'
  have hne : (⟨s', m'⟩ : K2) ≠ 0 := fun h => hs'.1 (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank k K2 := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩
  have e1 : Module.finrank k K2 = 1 := by omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 e1 ⟨s, m⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end G
end PadicSections
