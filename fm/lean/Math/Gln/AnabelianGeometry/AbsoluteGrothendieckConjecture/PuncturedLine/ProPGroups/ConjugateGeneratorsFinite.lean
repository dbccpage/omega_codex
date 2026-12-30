import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.LowerCentralSeries

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open scoped commutatorElement

section
variable {P : Type} [Group P]

theorem exists_lowerCentralCommutatorProdHom_eq {n : ℕ} (y : Fin n → P) (hy : Subgroup.closure (Set.range y) = ⊤) (j : ℕ) {w : P}
    (hw : w ∈ gpL P (j + 1)) : ∃ g : Fin n → gpL P j,
      ((lowerCentralCommutatorProdHom j y g : Subgroup.center (P ⧸ gpL P (j + 2))) : P ⧸ gpL P (j + 2)) = (w : P ⧸ gpL P (j + 2)) := by
  let R' : Subgroup (P ⧸ gpL P (j + 2)) := (lowerCentralCommutatorProdHom j y).range.map (Subgroup.center _).subtype
  let R : Subgroup P := R'.comap (QuotientGroup.mk' (gpL P (j + 2)))
  have key : ⁅gpL P j, ⊤⁆ ≤ R := by
    rw [Subgroup.commutator_le]
    intro a ha h _
    let T : Subgroup P :=
      { carrier := {h | ((⁅a, h⁆ : P) : P ⧸ gpL P (j + 2)) ∈ R'}
        one_mem' := by
          show ((⁅a, (1 : P)⁆ : P) : P ⧸ gpL P (j + 2)) ∈ R'
          rw [commutatorElement_one_right]
          exact R'.one_mem
        mul_mem' := fun {u v} hu hv => by
          show ((⁅a, u * v⁆ : P) : P ⧸ gpL P (j + 2)) ∈ R'
          rw [mk_commutator_mul_right ha]
          exact R'.mul_mem hu hv
        inv_mem' := fun {u} hu => by
          show ((⁅a, u⁻¹⁆ : P) : P ⧸ gpL P (j + 2)) ∈ R'
          rw [mk_commutator_inv_right ha]
          exact R'.inv_mem hu }
    have hT : Subgroup.closure (Set.range y) ≤ T := by
      rw [Subgroup.closure_le]
      rintro _ ⟨c, rfl⟩
      exact ⟨lowerCentralCommutatorProdHom j y (Pi.mulSingle c ⟨a, ha⟩), ⟨_, rfl⟩, by rw [lowerCentralCommutatorProdHom_mulSingle]; rfl⟩
    exact hT (hy ▸ Subgroup.mem_top h)
  obtain ⟨q, ⟨g, rfl⟩, hq⟩ := key hw
  exact ⟨g, hq⟩

theorem exists_prod_conj_eq_one [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {n : ℕ} (y : Fin n → P)
    (hy : Subgroup.closure (Set.range y) = ⊤) (h : (List.ofFn y).prod ∈ commutator P) :
    ∃ u : Fin n → P, (List.ofFn fun c => u c * y c * (u c)⁻¹).prod = 1 := by
  have claim : ∀ j, ∃ u : Fin n → P, (List.ofFn fun c => u c * y c * (u c)⁻¹).prod ∈ gpL P (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, ?_⟩
      have e : (fun c => (1 : Fin n → P) c * y c * ((1 : Fin n → P) c)⁻¹) = y := by
        funext c
        simp
      rw [e]
      exact h
    | succ j ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨g, hg⟩ := exists_lowerCentralCommutatorProdHom_eq y hy j (inv_mem hu)
      refine ⟨fun c => u c * g c, ?_⟩
      show (List.ofFn fun c => (u c * (g c : P)) * y c * (u c * (g c : P))⁻¹).prod ∈ gpL P (j + 2)
      rw [← QuotientGroup.eq_one_iff]
      have hm : ∀ x : Fin n → P, ((List.ofFn x).prod : P ⧸ gpL P (j + 2)) =
          (List.ofFn fun i => (x i : P ⧸ gpL P (j + 2))).prod := fun x =>
        map_prod_ofFn (QuotientGroup.mk' (gpL P (j + 2))) x
      have e2 : ∀ c, (((u c * (g c : P)) * y c * (u c * (g c : P))⁻¹ : P) : P ⧸ gpL P (j + 2)) =
          ((⁅(g c : P), y c⁆ : P) : P ⧸ gpL P (j + 2)) * ((u c * y c * (u c)⁻¹ : P) : P ⧸ gpL P (j + 2)) := by
        intro c
        have e1 : (u c * (g c : P)) * y c * (u c * (g c : P))⁻¹ =
            (u c * ⁅(g c : P), y c⁆ * (u c)⁻¹) * (u c * y c * (u c)⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e1, QuotientGroup.mk_mul (N := gpL P (j + 2)) (a := u c * ⁅(g c : P), y c⁆ * (u c)⁻¹)]
        congr 1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          Subgroup.mem_center_iff.1 (mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ (g c).2 (y c))) (u c : P ⧸ gpL P (j + 2)),
          mul_inv_cancel_right]
      rw [hm]
      simp only [e2]
      rw [prod_mul_of_mem_center _ _ (fun c => mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ (g c).2 (y c))), ← hm, ← hm, ← commutatorMap_eq_prod_commutator, hg,
        QuotientGroup.mk_inv, inv_mul_cancel]
  obtain ⟨j, hj⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hP.isNilpotent
  obtain ⟨u, hu⟩ := claim j
  refine ⟨u, ?_⟩
  have h2 : (List.ofFn fun c => u c * y c * (u c)⁻¹).prod ∈ (⊤ : Subgroup P).lowerCentralSeries j :=
    (⊤ : Subgroup P).lowerCentralSeries_antitone (Nat.le_succ j) hu
  rw [hj] at h2
  exact Subgroup.mem_bot.1 h2

end
end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
