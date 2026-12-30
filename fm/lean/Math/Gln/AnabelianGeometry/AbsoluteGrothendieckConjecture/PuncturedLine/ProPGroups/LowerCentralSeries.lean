import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.MarkedSystems
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open scoped commutatorElement

instance center_commGroup (G : Type) [Group G] : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }

section
variable {P : Type} [Group P]

abbrev gpL (P : Type) [Group P] (j : ℕ) : Subgroup P := (⊤ : Subgroup P).lowerCentralSeries j

theorem prod_mul_of_mem_center {G : Type} [Group G] : ∀ {n : ℕ} (a b : Fin n → G), (∀ c, a c ∈ Subgroup.center G) →
    (List.ofFn fun c => a c * b c).prod = (List.ofFn a).prod * (List.ofFn b).prod
  | 0, _, _, _ => by simp
  | n + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_cons,
      prod_mul_of_mem_center (fun c => a c.succ) (fun c => b c.succ) (fun c => h _)]
    have hc : (List.ofFn fun c : Fin n => a c.succ).prod ∈ Subgroup.center G :=
      Subgroup.list_prod_mem _ fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        exact h _
    simp only [mul_assoc]
    rw [← mul_assoc (b 0), Subgroup.mem_center_iff.1 hc (b 0), mul_assoc]

theorem mk_mem_center_lowerCentral {j : ℕ} {z : P} (hz : z ∈ gpL P (j + 1)) :
    (z : P ⧸ gpL P (j + 2)) ∈ Subgroup.center (P ⧸ gpL P (j + 2)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have : (q * z)⁻¹ * (z * q) = ⁅z⁻¹, q⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [this]
  exact Subgroup.commutator_mem_commutator (inv_mem hz) (Subgroup.mem_top _)

theorem commutator_mem_lowerCentral_succ {j : ℕ} {a : P} (ha : a ∈ gpL P j) (h : P) : ⁅a, h⁆ ∈ gpL P (j + 1) :=
  Subgroup.commutator_mem_commutator ha (Subgroup.mem_top h)

theorem mk_commutator_mul_left {j : ℕ} {g g' : P} (hg' : g' ∈ gpL P j) (y : P) :
    ((⁅g * g', y⁆ : P) : P ⧸ gpL P (j + 2)) = ((⁅g, y⁆ : P) : P ⧸ gpL P (j + 2)) * ((⁅g', y⁆ : P) : P ⧸ gpL P (j + 2)) := by
  have e : ⁅g * g', y⁆ = g * ⁅g', y⁆ * g⁻¹ * ⁅g, y⁆ := by simp only [commutatorElement_def]; group
  have c1 := Subgroup.mem_center_iff.1 (mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ hg' y))
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [c1 (g : P ⧸ gpL P (j + 2)), mul_inv_cancel_right]
  exact (c1 _).symm

theorem mk_commutator_mul_right {j : ℕ} {a : P} (ha : a ∈ gpL P j) (h h' : P) :
    ((⁅a, h * h'⁆ : P) : P ⧸ gpL P (j + 2)) = ((⁅a, h⁆ : P) : P ⧸ gpL P (j + 2)) * ((⁅a, h'⁆ : P) : P ⧸ gpL P (j + 2)) := by
  have e : ⁅a, h * h'⁆ = ⁅a, h⁆ * (h * ⁅a, h'⁆ * h⁻¹) := by simp only [commutatorElement_def]; group
  have c1 := Subgroup.mem_center_iff.1 (mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ ha h'))
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [c1 (h : P ⧸ gpL P (j + 2)), mul_inv_cancel_right]

theorem mk_commutator_inv_right {j : ℕ} {a : P} (ha : a ∈ gpL P j) (h : P) :
    ((⁅a, h⁻¹⁆ : P) : P ⧸ gpL P (j + 2)) = ((⁅a, h⁆ : P) : P ⧸ gpL P (j + 2))⁻¹ := by
  have e : ⁅a, h⁻¹⁆ = h⁻¹ * ⁅a, h⁆⁻¹ * h := by simp only [commutatorElement_def]; group
  have c1 := Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ (mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ ha h)))
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [c1 ((h : P ⧸ gpL P (j + 2))⁻¹), inv_mul_cancel_right]

def lowerCentralCommutatorHom (j : ℕ) (y : P) : gpL P j →* Subgroup.center (P ⧸ gpL P (j + 2)) where
  toFun a := ⟨((⁅(a : P), y⁆ : P) : P ⧸ gpL P (j + 2)), mk_mem_center_lowerCentral (commutator_mem_lowerCentral_succ a.2 y)⟩
  map_one' := by
    apply Subtype.ext
    show (((⁅(1 : P), y⁆ : P)) : P ⧸ gpL P (j + 2)) = 1
    rw [commutatorElement_one_left]
    rfl
  map_mul' a b := Subtype.ext (mk_commutator_mul_left b.2 y)

def lowerCentralCommutatorProdHom (j : ℕ) {n : ℕ} (y : Fin n → P) : (Fin n → gpL P j) →* Subgroup.center (P ⧸ gpL P (j + 2)) :=
  ∏ c, (lowerCentralCommutatorHom j (y c)).comp (Pi.evalMonoidHom (fun _ => gpL P j) c)

theorem commutatorMap_eq_prod_commutator (j : ℕ) {n : ℕ} (y : Fin n → P) (g : Fin n → gpL P j) :
    ((lowerCentralCommutatorProdHom j y g : Subgroup.center (P ⧸ gpL P (j + 2))) : P ⧸ gpL P (j + 2)) =
      ((List.ofFn fun c => (⁅(g c : P), y c⁆ : P)).prod : P ⧸ gpL P (j + 2)) := by
  rw [lowerCentralCommutatorProdHom, MonoidHom.finsetProd_apply, ← List.prod_ofFn]
  have e1 := map_prod_ofFn (Subgroup.center (P ⧸ gpL P (j + 2))).subtype
    (fun c => ((lowerCentralCommutatorHom j (y c)).comp (Pi.evalMonoidHom (fun _ => gpL P j) c)) g)
  have e2 := map_prod_ofFn (QuotientGroup.mk' (gpL P (j + 2))) (fun c => ⁅(g c : P), y c⁆)
  exact e1.trans e2.symm

theorem lowerCentralCommutatorProdHom_mulSingle (j : ℕ) {n : ℕ} (y : Fin n → P) (c : Fin n) (a : gpL P j) :
    lowerCentralCommutatorProdHom j y (Pi.mulSingle c a) = lowerCentralCommutatorHom j (y c) a := by
  classical
  rw [lowerCentralCommutatorProdHom, MonoidHom.finsetProd_apply, Finset.prod_eq_single c]
  · rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same]
  · intro c' _ hne
    rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_of_ne hne, map_one]
  · intro h
    exact absurd (Finset.mem_univ c) h

end
end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
