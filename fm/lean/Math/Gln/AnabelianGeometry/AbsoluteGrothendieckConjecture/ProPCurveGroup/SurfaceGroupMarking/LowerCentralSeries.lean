import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.CommutatorsLowerCentralSeries

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P]

def mk_phi (j : ℕ) {n : ℕ} (y : Fin n → P) : (Fin n → mk_L P j) →* Subgroup.center (P ⧸ mk_L P (j + 2)) :=
  ∏ c, (commutatorLeftCentralHom j (y c)).comp (Pi.evalMonoidHom (fun _ => mk_L P j) c)

theorem mk_phi_eq (j : ℕ) {n : ℕ} (y : Fin n → P) (g : Fin n → mk_L P j) :
    ((mk_phi j y g : Subgroup.center (P ⧸ mk_L P (j + 2))) : P ⧸ mk_L P (j + 2)) =
      ((List.ofFn fun c => (⁅(g c : P), y c⁆ : P)).prod : P ⧸ mk_L P (j + 2)) := by
  rw [mk_phi, MonoidHom.finsetProd_apply, ← List.prod_ofFn]
  have e1 := mk_map_prod (Subgroup.center (P ⧸ mk_L P (j + 2))).subtype
    (fun c => ((commutatorLeftCentralHom j (y c)).comp (Pi.evalMonoidHom (fun _ => mk_L P j) c)) g)
  have e2 := mk_map_prod (QuotientGroup.mk' (mk_L P (j + 2))) (fun c => ⁅(g c : P), y c⁆)
  exact e1.trans e2.symm

theorem mk_phi_single (j : ℕ) {n : ℕ} (y : Fin n → P) (c : Fin n) (a : mk_L P j) :
    mk_phi j y (Pi.mulSingle c a) = commutatorLeftCentralHom j (y c) a := by
  classical
  rw [mk_phi, MonoidHom.finsetProd_apply, Finset.prod_eq_single c]
  · rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same]
  · intro c' _ hne
    rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_of_ne hne, map_one]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem mk_step {n : ℕ} (y : Fin n → P) (hy : Subgroup.closure (Set.range y) ⊔ mk_L P 1 = ⊤) (j : ℕ) {w : P}
    (hw : w ∈ mk_L P (j + 1)) : ∃ g : Fin n → P, (∀ c, g c ∈ mk_L P j) ∧
      ((List.ofFn fun c => (⁅g c, y c⁆ : P)).prod : P ⧸ mk_L P (j + 2)) = (w : P ⧸ mk_L P (j + 2)) := by
  let R'' := (mk_phi j y).range
  let R : Subgroup P := (R''.map (Subgroup.center _).subtype).comap (QuotientGroup.mk' (mk_L P (j + 2)))
  have key : ⁅mk_L P j, ⊤⁆ ≤ R := by
    rw [Subgroup.commutator_le]
    intro a ha h _
    let T : Subgroup P := R''.comap (commutatorRightCentralHom j ha)
    have hT : Subgroup.closure (Set.range y) ⊔ mk_L P 1 ≤ T := by
      refine sup_le ?_ ?_
      · rw [Subgroup.closure_le]
        rintro _ ⟨c, rfl⟩
        exact ⟨Pi.mulSingle c ⟨a, ha⟩, by rw [mk_phi_single]; rfl⟩
      · intro h hh
        show commutatorRightCentralHom j ha h ∈ R''
        have : commutatorRightCentralHom j ha h = 1 :=
          Subtype.ext ((QuotientGroup.eq_one_iff _).2 (mk_kill ha hh))
        rw [this]
        exact R''.one_mem
    have hh : h ∈ T := hT (hy ▸ Subgroup.mem_top h)
    obtain ⟨g, hg⟩ := hh
    exact ⟨mk_phi j y g, ⟨g, rfl⟩, by rw [hg]; rfl⟩
  obtain ⟨q, ⟨g, rfl⟩, hq⟩ := key hw
  refine ⟨fun c => (g c : P), fun c => (g c).2, ?_⟩
  rw [← mk_phi_eq]
  exact hq

end
end AbsoluteGrothendieck.CurveSurfaceGroup
