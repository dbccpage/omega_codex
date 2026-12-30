import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.FixedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} {G : Chevalley C n}
open Word RamanujanBound Variety Tower.Model
namespace ConeData
variable {w : List C.Node} {k K : Type} [Field k] [Field K] [Algebra k K] (F : G.ConeData w k) (e : ℕ → Bool) {j : ℕ}

theorem deg_γ (j a) : F.deg ((G.tower w k).γ j a) = (if j < F.len then F.q else 1 : ℤ) • F.tower.γ j a := by
  have one : F.deg ((Pi.single j 1, 0) : Degree ι) = (if j < F.len then F.q else 1 : ℤ) • (Pi.single j 1, 0) :=
    Prod.ext (funext fun i => by obtain rfl | ne := eq_or_ne i j <;> simp [Twist.deg, -ite_smul, *]) (by simp [Twist.deg, -ite_smul])
  fin_cases a
  · exact one
  refine (map_add ..).trans (.trans (congrArg₂ _ one ?_) (smul_add ..).symm)
  change _ = _ • ite _ _ _
  split_ifs with l
  · refine Prod.ext (funext fun i => ?_) (natCast_zsmul ..).symm
    obtain p | p := lt_or_ge i j
    exacts [by simp [Twist.deg, p.trans l], by simp [Twist.deg, (G.tower w k).slope_eq_zero p]]
  · exact (one_smul ..).symm

theorem weight_deg (d g) : F.tower.weight e d (F.deg g) = F.q • (G.tower w k).weight e d g := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    refine .trans (congrArg (F.tower.weight e d) ?_) (ih _)
    simp only [AddMonoidHom.mk'_apply, map_sub, map_zsmul, deg_γ, smul_smul, mul_comm (g.1 d)]; rfl

theorem weight_chartDeg (l : j < w.length) : letI x := F.ξ (F.tower.weight e w.length (chartDeg e F.tower.γ j)); x ≠ 0 ∧ (x < 0 ↔ IsFree w e j) := by
  have := congr(F.ξ $(F.weight_deg e w.length (chartDeg e (G.tower w k).γ j)))
  rw [G.weight_chartDeg w k e l, chartDeg, deg_γ, map_zsmul, map_zsmul, map_nsmul, map_neg, nsmul_eq_mul, smul_eq_mul] at this
  have q : (0 : ℤ) < F.q := mod_cast Nat.pos_of_ne_zero F.q_ne_zero
  rw [IsFree, exists_prop_of_true l, chartDeg]
  generalize path w e (j + 1) • w[j].aff = a, F.ξ (F.tower.weight e w.length _) = x at this ⊢
  by_cases p : a.Pos
  · have : 0 < x := by have h := F.contracts.root p; split_ifs at this <;> nlinarith
    simp [p]; omega
  · have h : F.ξ (-(a.root.wt, a.level)) < 0 := by simpa [-map_neg] using F.contracts.root (AffRoot.neg_pos.2 p)
    have : x < 0 := by rw [map_neg] at h; split_ifs at this <;> nlinarith
    simp [p]; omega

theorem isolates : F.tower.Isolates w.length F.ξ := fun e j l z => (F.weight_chartDeg e l).1 (by rw [F.tower.weight_chartDeg l]; split_ifs <;> simp [z])

def weight : F.cone.B.G × ℤ →+ ℤ := subWeight F.tower w.length e F.ξ

theorem weight_map (g : Fin w.length → ℤ) (x : ℤ) : F.weight e (F.map.deg g, x) = F.q * F.ξ ((G.tower w k).weight e w.length (extend _ _ g)) + x := by
  rw [← nsmul_eq_mul, ← map_nsmul, ← weight_deg]
  refine congrArg (fun g => F.ξ (F.tower.weight e w.length g) + x) (Prod.ext (funext fun j => ?_) (smul_zero _).symm)
  change dite .. = _ * dite ..
  by_cases l : j < w.length
  exacts [by rw [dite_eq_left l, dite_eq_left l]; rfl, by simp [l]]

theorem weight_eq_zero {g} {f : F.model.A} (h : f ∈ F.scaling.part g) (no : f ∉ (F.model.face e ∅).ideal) : F.weight e g = 0 := by
  rw [face_empty, Coords.mem_pt _ (F.scaling.part_le g h :)] at no
  obtain ⟨g, rfl, a, p, q⟩ := F.model.exists_fine _ h (RingHom.ker (F.model.coords (chart e (0 : ℕ → k))).eval).toAddSubmonoid no
  exact (subWeight_plain F.ξ g).trans (by rw [F.tower.weight_eq_zero e (F.model.le a.2) p q, map_zero])

theorem abs_weight_lam : |F.weight e (F.cone.lam, 0)| ≤ F.cone.spread * F.cone.unit := by
  obtain ⟨b, x, pos, le, f, h, no⟩ := F.cone.free (F.model.face e ∅)
  have := F.weight_eq_zero e h no
  rw [show (b • F.cone.lam, x) = b • (F.cone.lam, 0) + (F.map.deg 0, x) by simp, map_add, weight_map, map_nsmul] at this
  simp only [map_zero, mul_zero, zero_add, nsmul_eq_mul] at this
  rw [eq_neg_of_add_eq_zero_right this, abs_neg, abs_mul, Nat.abs_cast] at le
  exact le_of_mul_le_mul_left le (mod_cast pos)

theorem gal_surjective [IsAlgClosed K] : Function.Surjective (F.gal : Gal K → _) := fun m => by
  let σ := RingEquiv.ofBijective (F.frob : K →+* K) ⟨RingHom.injective _, fun x => IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero F.q_ne_zero)⟩
  refine ⟨fun j => if j < F.len then m.map σ.symm j else m j, funext fun j => ?_⟩
  simp only [Twist.gal, Gal.map]; split_ifs
  exacts [by ext; exact σ.apply_symm_apply _, rfl]

theorem same_iff {m m' : Gal K} {d} : F.tower.Same d m m' ↔ (G.tower w k).Same d (F.gal m) (F.gal m') := by
  refine ⟨(G.rational_tower w F.toTwist).same, forall₂_imp fun j _ h => ?_⟩
  change _ ∧ _ = _ + ite _ _ _ * _
  split_ifs with l
  · rw [(G.rational_tower w F.toTwist).coef_gal K _ _ j l, ← F.frob_apply] at h
    simpa only [Twist.gal, l, ite_true, Gal.map_apply, ← map_mul, ← map_add, (RingHom.injective (R := K) (S := K) F.frob).eq_iff] using h
  · simpa only [Twist.gal, l, ite_false] using h

theorem map_bijective [IsAlgClosed k] : Function.Bijective F.map.pt := by
  have closed {x y : F.model.X.Point} (p : IsMax x) (q : IsMax y) (h : F.map.pt x = F.map.pt y) : x = y := by
    obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (x.exists_coords p) (y.exists_coords q)
    obtain ⟨⟨m, rfl⟩, m', rfl⟩ := And.intro (F.model.coords_surjective u) (F.model.coords_surjective v)
    rw [map_pt, map_pt] at h
    obtain ⟨χ, h⟩ := (G.model w k).pt_eq_iff.1 h
    choose r e using fun j : Fin w.length => IsAlgClosed.exists_pow_nat_eq (χ (Pi.single j 1))
      (show 0 < if j < F.len then F.q else 1 by have := F.q_ne_zero; split_ifs <;> omega)
    have ne (j) : r j ≠ 0 := ne_zero_pow (by have := F.q_ne_zero; split_ifs <;> omega) ((e j).trans_ne (χ.val_isUnit _).ne_zero)
    let ψ : AddChar (Fin w.length → ℤ) k := ⟨fun g => ∏ j, r j ^ g j, by simp, by simp [zpow_add₀ (ne _), Finset.prod_mul_distrib]⟩
    have (g : Fin w.length → ℤ) : ψ (F.map.deg g) = χ g := by
      refine Pi.single_induction (fun g => ψ (F.map.deg g) = χ g) g (by simp) (by simp +contextual [AddChar.map_add_eq_mul]) fun j x => ?_
      rw [show χ (Pi.single j x) = χ (x • Pi.single j 1) by simp [← Pi.single_smul], χ.map_zsmul_eq_zpow, ← e, ← zpow_natCast, ← _root_.zpow_mul]
      change ∏ i, r i ^ ((if i.1 < F.len then F.q else 1 : ℤ) * (Pi.single j x : _ → ℤ) i) = _
      rw [Fintype.prod_eq_single j (by simp +contextual)]; simp
    refine F.model.pt_eq_iff.2 ⟨ψ, F.same_iff.2 ?_⟩
    convert h
    exact (F.gal_scale (G.tower w k) (ψ.compAddMonoidHom (plain _ _)) m').trans
      (congrArg (Word.scale (G.tower w k).γ · (F.gal m')) (show (ψ.compAddMonoidHom (plain _ _)).compAddMonoidHom F.deg = χ.compAddMonoidHom (plain _ _) from AddChar.ext _ _ fun g => this (plain _ _ g)))
  have le {x y : F.model.X.Point} (h : F.map.pt x = F.map.pt y) : x ≤ y := fun a m => by_contra fun no => by
    obtain ⟨z, l, c, no⟩ := y.exists_isMax_notMem no
    obtain ⟨u, p, e⟩ := F.map.exists_ge (h.trans_le (F.map.pt_mono l))
    obtain ⟨v, q, d⟩ := u.exists_isMax
    obtain ⟨z, rfl⟩ := z.exists_coords c
    exact no (closed c d ((z.pt_map F.map ▸ Coords.isMax_pt _ : IsMax (F.map.pt z.pt)).eq_of_le (e ▸ F.map.pt_mono q)) ▸ q (p m))
  refine ⟨fun _ _ h => (le h).antisymm (le h.symm), fun x => ?_⟩
  obtain ⟨m, v⟩ := (G.model w k).coords_surjective x.coords
  obtain ⟨l, e⟩ := F.gal_surjective (m.map (IsScalarTower.toAlgHom k x.ideal.ResidueField (AlgebraicClosure x.ideal.ResidueField) : _ →+* AlgebraicClosure x.ideal.ResidueField))
  have (g) (f) (h : f ∈ (G.B w k).deg g) : f ∈ ((G.model w k).coords (F.gal l)).pt.ideal ↔ f ∈ ((G.model w k).coords m).pt.ideal := by
    rw [Coords.mem_pt _ h, Coords.mem_pt _ h, e]
    exact (map_value _ m f.1).symm.congr_left.trans (map_eq_zero _)
  rw [v, x.pt_coords] at this
  exact ⟨_, (F.map_pt l).trans ((Word.le_of_forms fun g f h => (this g f h).1).antisymm (Word.le_of_forms fun g f h => (this g f h).2))⟩

end ConeData
end ArthurParameters.Chevalley
