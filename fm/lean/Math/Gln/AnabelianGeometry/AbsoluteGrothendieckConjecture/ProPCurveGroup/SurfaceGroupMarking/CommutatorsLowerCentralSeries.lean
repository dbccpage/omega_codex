import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

instance mk_cenComm (G : Type) [Group G] : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }

abbrev mk_L (P : Type) [Group P] (j : ℕ) : Subgroup P := (⊤ : Subgroup P).lowerCentralSeries j

section
variable {P : Type} [Group P]

theorem mk_map_prod {G Q : Type} [Monoid G] [Monoid Q] (T : G →* Q) {n : ℕ} (x : Fin n → G) :
    T (List.ofFn x).prod = (List.ofFn fun i => T (x i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem mk_prod_last {G : Type} [Monoid G] {m : ℕ} (x : Fin (m + 1) → G) :
    (List.ofFn x).prod = (List.ofFn fun i => x i.castSucc).prod * x (Fin.last m) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem mk_prod_central {G : Type} [Group G] : ∀ {n : ℕ} (a b : Fin n → G), (∀ c, a c ∈ Subgroup.center G) →
    (List.ofFn fun c => a c * b c).prod = (List.ofFn a).prod * (List.ofFn b).prod
  | 0, _, _, _ => by simp
  | n + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_cons,
      mk_prod_central (fun c => a c.succ) (fun c => b c.succ) (fun c => h _)]
    have hc : (List.ofFn fun c : Fin n => a c.succ).prod ∈ Subgroup.center G :=
      Subgroup.list_prod_mem _ fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        exact h _
    simp only [mul_assoc]
    rw [← mul_assoc (b 0), Subgroup.mem_center_iff.1 hc (b 0), mul_assoc]

theorem mk_cen {j : ℕ} {z : P} (hz : z ∈ mk_L P (j + 1)) :
    (z : P ⧸ mk_L P (j + 2)) ∈ Subgroup.center (P ⧸ mk_L P (j + 2)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have : (q * z)⁻¹ * (z * q) = ⁅z⁻¹, q⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [this]
  exact Subgroup.commutator_mem_commutator (inv_mem hz) (Subgroup.mem_top _)

theorem commutator_mem_lowerCentralSeries_succ {j : ℕ} {a : P} (ha : a ∈ mk_L P j) (h : P) : ⁅a, h⁆ ∈ mk_L P (j + 1) :=
  Subgroup.commutator_mem_commutator ha (Subgroup.mem_top h)

theorem mk_mul_left {j : ℕ} {g g' : P} (hg' : g' ∈ mk_L P j) (y : P) :
    ((⁅g * g', y⁆ : P) : P ⧸ mk_L P (j + 2)) = ((⁅g, y⁆ : P) : P ⧸ mk_L P (j + 2)) * ((⁅g', y⁆ : P) : P ⧸ mk_L P (j + 2)) := by
  have e : ⁅g * g', y⁆ = g * ⁅g', y⁆ * g⁻¹ * ⁅g, y⁆ := by simp only [commutatorElement_def]; group
  have c1 := Subgroup.mem_center_iff.1 (mk_cen (commutator_mem_lowerCentralSeries_succ hg' y))
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [c1 (g : P ⧸ mk_L P (j + 2)), mul_inv_cancel_right]
  exact (c1 _).symm

theorem mk_mul_right {j : ℕ} {a : P} (ha : a ∈ mk_L P j) (h h' : P) :
    ((⁅a, h * h'⁆ : P) : P ⧸ mk_L P (j + 2)) = ((⁅a, h⁆ : P) : P ⧸ mk_L P (j + 2)) * ((⁅a, h'⁆ : P) : P ⧸ mk_L P (j + 2)) := by
  have e : ⁅a, h * h'⁆ = ⁅a, h⁆ * (h * ⁅a, h'⁆ * h⁻¹) := by simp only [commutatorElement_def]; group
  have c1 := Subgroup.mem_center_iff.1 (mk_cen (commutator_mem_lowerCentralSeries_succ ha h'))
  rw [e]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [c1 (h : P ⧸ mk_L P (j + 2)), mul_inv_cancel_right]

def commutatorRightCentralHom (j : ℕ) {a : P} (ha : a ∈ mk_L P j) : P →* Subgroup.center (P ⧸ mk_L P (j + 2)) where
  toFun h := ⟨((⁅a, h⁆ : P) : P ⧸ mk_L P (j + 2)), mk_cen (commutator_mem_lowerCentralSeries_succ ha h)⟩
  map_one' := by
    apply Subtype.ext
    show (((⁅a, (1 : P)⁆ : P)) : P ⧸ mk_L P (j + 2)) = 1
    rw [commutatorElement_one_right]
    rfl
  map_mul' u v := Subtype.ext (mk_mul_right ha u v)

def commutatorLeftCentralHom (j : ℕ) (y : P) : mk_L P j →* Subgroup.center (P ⧸ mk_L P (j + 2)) where
  toFun a := ⟨((⁅(a : P), y⁆ : P) : P ⧸ mk_L P (j + 2)), mk_cen (commutator_mem_lowerCentralSeries_succ a.2 y)⟩
  map_one' := by
    apply Subtype.ext
    show (((⁅(1 : P), y⁆ : P)) : P ⧸ mk_L P (j + 2)) = 1
    rw [commutatorElement_one_left]
    rfl
  map_mul' a b := Subtype.ext (mk_mul_left b.2 y)

theorem mk_kill {j : ℕ} {a h : P} (ha : a ∈ mk_L P j) (hh : h ∈ mk_L P 1) : ⁅a, h⁆ ∈ mk_L P (j + 2) := by
  have hh' : h ∈ commutator P := by rw [← Subgroup.top_lowerCentralSeries_one]; exact hh
  have := Abelianization.commutator_subset_ker (commutatorRightCentralHom j ha) hh'
  rw [MonoidHom.mem_ker] at this
  exact (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val this)

theorem mk_right_mod {j : ℕ} {a h h' : P} (ha : a ∈ mk_L P j) (hh : h⁻¹ * h' ∈ mk_L P 1) :
    ((⁅a, h'⁆ : P) : P ⧸ mk_L P (j + 2)) = ((⁅a, h⁆ : P) : P ⧸ mk_L P (j + 2)) := by
  have e : h' = h * (h⁻¹ * h') := by group
  rw [e, mk_mul_right ha, (QuotientGroup.eq_one_iff _).2 (mk_kill ha hh), mul_one]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
