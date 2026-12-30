import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ContinuityStatements

noncomputable section

namespace PadicSections
namespace G

theorem autActsAsFrobeniusPowerOnRoots_holds : AutActsAsFrobeniusPowerOnRoots := by
  classical
  intro p L _ hp hch σ m hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := hch
  haveI : ExpChar L p := ExpChar.prime hp
  let F : Subfield L := RingHom.eqLocusField (iterateFrobenius L p m) (RingHom.id L)
  have memF : ∀ y : L, y ∈ F ↔ y ^ (p ^ m) = y := fun y => Iff.rfl
  have hne := FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := L) (n := m) (p := p) (by omega)
    hp.one_lt
  haveI : Finite F := by
    have hfin : (F : Set L).Finite := by
      apply ((Polynomial.X ^ p ^ m - Polynomial.X : Polynomial L).roots.toFinset.finite_toSet).subset
      intro y hy
      have hy' : y ^ (p ^ m) = y := (memF y).1 hy
      simp [Polynomial.mem_roots hne, hy']
    exact hfin.to_subtype
  have hσF : ∀ y : L, y ∈ F → σ y ∈ F := by
    intro y hy
    rw [memF] at hy ⊢
    rw [← map_pow, hy]
  haveI : CharP F p := (F.subtype.charP_iff_charP p).2 inferInstance
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  let φ : F →+* F :=
    { toFun := fun y => ⟨σ y, hσF y y.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let φa : F →ₐ[ZMod p] F :=
    { φ with
      commutes' := fun r => by
        have : φ.comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := Subsingleton.elim _ _
        exact RingHom.congr_fun this r }
  haveI : Fintype F := Fintype.ofFinite F
  obtain ⟨⟨n, hnlt⟩, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).2 φa
  refine ⟨n, fun y hy => ?_⟩
  have h1 := congrArg (fun f : F →ₐ[ZMod p] F => ((f ⟨y, (memF y).2 hy⟩ : F) : L)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at h1
  calc σ y = ((φa ⟨y, (memF y).2 hy⟩ : F) : L) := rfl
    _ = _ := h1.symm
    _ = y ^ p ^ n := by simp

end G
end PadicSections

end
