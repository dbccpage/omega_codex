import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusOnPlaces

noncomputable section

namespace PadicSections
namespace G

open B

theorem eigenelement_annihilated_of_finite_of_bound (hFin : UnramifiedCharsFinite₂) (hEig : UnramifiedEigencharBound) (hCj : FrobeniusConjHomeomorph) :
    EigenelementCharAnnihilated := by
  intro k L A _ _ _ _ _ l S hb hC Q ph hF H hHo hst
  obtain ⟨e, he⟩ := hEig k L A l S hb hC Q ph hF H hHo hst
  refine ⟨e, fun x hx ch hcho hur => ?_⟩
  obtain ⟨c, hc⟩ := hCj k L A l S hb Q ph hF
  have hG : IsGalois L (twT k L A l S) := (galois_towerGroup_isProL k L A l S hb).1
  have hmemH : ∀ g ∈ H, c g ∈ H := by
    intro g hg
    apply mem_open_subgroup_of_fixes_fixedField₂ hG H hHo
    intro y hy
    rw [hc g y]
    have hy' : ph.symm y ∈ IntermediateField.fixedField H := by
      rw [hst, RingEquiv.apply_symm_apply]; exact hy
    rw [(IntermediateField.mem_fixedField_iff H _).1 hy' g hg, RingEquiv.apply_symm_apply]
  let cH : H →* H :=
    { toFun := fun g => ⟨c g, hmemH g g.2⟩
      map_one' := Subtype.ext (map_one c)
      map_mul' := fun a b => Subtype.ext (map_mul c (a : towerGaloisGroup₂ k L A l S) b) }
  have hcHc : Continuous cH :=
    Continuous.subtype_mk (c.continuous.comp continuous_subtype_val) _
  have hpl := frobenius_symm_maps_constants hb.1 Q ph hF
  have hcx : cH x = x ^ Q := Subtype.ext (by
    rw [Subgroup.coe_pow]
    exact ptCuspE_conj_unique ph x _ _ (hc x) hx)
  have : Finite (unramifiedCharSubgroup₂ H (l ^ (e + 1))) := (hFin k L A l S hb hC H hHo (e + 1)).to_subtype
  let T : unramifiedCharSubgroup₂ H (l ^ (e + 1)) →* unramifiedCharSubgroup₂ H (l ^ (e + 1)) :=
    { toFun := fun a => ⟨a.1.comp cH, by
        refine ⟨?_, fun W g hg => ?_⟩
        · show IsOpen (cH ⁻¹' (a.1.ker : Set H))
          exact a.2.1.preimage hcHc
        · exact a.2.2 (frobeniusImagePlace ph hpl W) (cH g)
            (mem_twStab_frobeniusImagePlace ph hpl W g (c g) (hc g) hg)⟩
      map_one' := Subtype.ext (by ext g; rfl)
      map_mul' := fun a b => Subtype.ext (by ext g; rfl) }
  let ev : unramifiedCharSubgroup₂ H (l ^ (e + 1)) →* Multiplicative (ZMod (l ^ (e + 1))) :=
    { toFun := fun a => a.1 x
      map_one' := rfl
      map_mul' := fun a b => rfl }
  have hev : ∀ a, ev (T a) = ev a ^ Q := by
    intro a
    show a.1 (cH x) = a.1 x ^ Q
    rw [hcx, map_pow]
  have hcard : Nat.card {a // T a = a ^ Q} ∣ l ^ e := by
    have E : {a // T a = a ^ Q} ≃
        {ch : H →* Multiplicative (ZMod (l ^ (e + 1))) // IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch ∧
          ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) →
            ch g' = ch g ^ Q} :=
      { toFun := fun a => ⟨a.1.1, a.1.2.1, a.1.2.2, fun g g' hgg' => by
          have hg' : cH g = g' := Subtype.ext (ptCuspE_conj_unique ph g _ _ (hc g) hgg')
          have h1 := congrArg (fun b : unramifiedCharSubgroup₂ H (l ^ (e + 1)) => b.1 g) a.2
          rw [← hg']
          exact h1⟩
        invFun := fun b => ⟨⟨b.1, b.2.1, b.2.2.1⟩, Subtype.ext (MonoidHom.ext fun g =>
          b.2.2.2 g (cH g) (hc g))⟩
        left_inv := fun a => rfl
        right_inv := fun b => rfl }
    rw [Nat.card_congr E]
    exact he (e + 1)
  exact map_pow_eq_one_of_card_eigen_dvd T ev Q (l ^ e) hev hcard ⟨ch, hcho, hur⟩

end G
end PadicSections

end
