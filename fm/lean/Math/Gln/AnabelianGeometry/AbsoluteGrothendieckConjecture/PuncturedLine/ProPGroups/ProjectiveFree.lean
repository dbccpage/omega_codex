import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem locallyConstant_hom_ext_generators₃ {m : ℕ} (x : Fin m → F) (hG : Gens p x) (P : Type) [Group P] [Finite P] (hP : IsPGroup p P)
    (t1 t2 : F →* P) (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (he : ∀ i, t1 (x i) = t2 (x i)) :
    t1 = t2 := by
  let w : F →* P × P := t1.prod t2
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  have hQ2 : IsPGroup p (P × P) := IsPGroup.of_card (n := k + k) (by rw [Nat.card_prod, pow_add, hk])
  let E : Subgroup F := t1.eqLocus t2
  have hxE : ∀ i, x i ∈ E := he
  let K : Subgroup F := t1.ker ⊓ t2.ker
  have hK : IsOpen (K : Set F) := by
    rw [Subgroup.coe_inf]
    exact (h1.isOpen_fiber 1).inter (h2.isOpen_fiber 1)
  have hE : E.map w.rangeRestrict = ⊤ := by
    by_contra hne
    obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p w.range (hQ2.to_subgroup _) _ hne
    apply hχ1
    have hlc : IsLocallyConstant (χ.comp w.rangeRestrict) := isLocallyConstant_of_open_le_ker _ K hK fun y hy => by
      have : w.rangeRestrict y = 1 :=
        Subtype.ext (Prod.ext ((MonoidHom.mem_ker).1 hy.1) ((MonoidHom.mem_ker).1 hy.2))
      rw [MonoidHom.comp_apply, this, map_one]
    have h0 := hG (χ.comp w.rangeRestrict) hlc fun i => hχ _ ⟨x i, hxE i, rfl⟩
    ext y
    obtain ⟨z, rfl⟩ := w.rangeRestrict_surjective y
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h0 z)
  ext y
  have hy : w.rangeRestrict y ∈ E.map w.rangeRestrict := hE ▸ Subgroup.mem_top _
  obtain ⟨e, he', hew⟩ := hy
  have h3 : w e = w y := congrArg Subtype.val hew
  have e1 : t1 e = t1 y := congrArg Prod.fst h3
  have e2 : t2 e = t2 y := congrArg Prod.snd h3
  rw [← e1, ← e2]
  exact he'

end
end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
