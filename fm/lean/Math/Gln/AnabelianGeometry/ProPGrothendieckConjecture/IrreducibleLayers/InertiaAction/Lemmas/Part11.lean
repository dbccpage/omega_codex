import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative
variable {p : ℕ} [Fact p.Prime] (Y : InertiaTripod p)
theorem tr_ind {C : Set Y.T} (c : IsClosed C) (o : 1 ∈ C) (h : ∀ (i : Fin 2) y, y * Y.x i.castSucc ∈ C ↔ y ∈ C) (y) : y ∈ C := by
  let H : Subgroup Y.T := ⟨⟨⟨{g | ∀ y, y * g ∈ C ↔ y ∈ C}, fun a b y => by rw [← mul_assoc, b, a]⟩, fun y => by rw [mul_one]⟩, fun {g} a y => by rw [← a, inv_mul_cancel_right]⟩
  have e : Y.x 0 * Y.x 1 * Y.x 2 = 1 := by simpa [CuspidalExtension.rel, mul_assoc] using Y.S.one
  refine c.closure_subset_iff.2 (fun g m => ?_) (Y.S.dense y)
  refine one_mul g ▸ ((Subgroup.closure_le H).2 ?_ m 1).2 o
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
  exacts [i.elim0, i.elim0, by
    fin_cases i
    exacts [h 0, h 1, (congrArg (· ∈ H) (eq_inv_of_mul_eq_one_right e)).mpr (inv_mem (mul_mem (h 0) (h 1)))]]
theorem tr_eq {R : Type} [AddCommGroup R] {F G : Y.T → R} {f : Fin 2 → Y.T → R} (c : IsClosed {y | F y = G y}) (o : F 1 = G 1) (a : ∀ i y, F (y * Y.x i.castSucc) = F y + f i y)
    (b : ∀ i y, G (y * Y.x i.castSucc) = G y + f i y) (y) : F y = G y :=
  tr_ind Y c o (fun i y => by simp only [Set.mem_ofPred_eq, a, b, add_left_inj]) y
variable (N : OpenNormalSubgroup Y.T)
theorem tr_fin (k : ℕ) (f : Fin 2 → Y.T ⧸ N.toSubgroup → ZMod (p ^ k)) : ∃ F : Y.T → ZMod (p ^ k), IsLocallyConstant F ∧ F 1 = 0 ∧ ∀ i y, F (y * Y.x i.castSucc) = F y + f i y := by
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology (Y.T ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  obtain ⟨e, he⟩ := Y.S.pro N.toOpenSubgroup
  let w : Fin 2 → RegularWreathProduct (Multiplicative (ZMod (p ^ k))) (Y.T ⧸ N.toSubgroup) := fun i => ⟨fun q => ofAdd (f i q⁻¹), Y.x i.castSucc⟩
  obtain ⟨t, ⟨c, -, -, h⟩, -⟩ := Y.S.univ _ (.of_card (n := k * p ^ e + e) (by
    rw [RegularWreathProduct.card, ← Subgroup.index, he, Nat.card_congr toAdd, Nat.card_zmod, pow_add, pow_mul])) Fin.elim0 Fin.elim0 ![w 0, w 1, (w 0 * w 1)⁻¹] (by simp [CuspidalExtension.rel])
  replace h : ∀ i : Fin 2, t (Y.x i.castSucc) = w i := fun i => by fin_cases i; exacts [h 0, h 1]
  have r := tr_ind Y (C := {y | (t y).right = y}) (isClosed_eq (c.comp (·.right)).continuous QuotientGroup.continuous_mk) (by simp) fun i y => by simp [h, w]
  refine ⟨fun y => ((t y).left 1).toAdd, c.comp fun a => (a.left 1).toAdd, by simp, fun i y => ?_⟩
  simp [h, w, show (t y).right = y from r y]
theorem tr_int (f : Fin 2 → Y.T ⧸ N.toSubgroup → ℤ_[p]) : ∃ F : Y.T → ℤ_[p], Continuous F ∧ F 1 = 0 ∧ ∀ i y, F (y * Y.x i.castSucc) = F y + f i y := by
  choose G a b c using fun k => tr_fin Y N k fun i q => PadicInt.toZModPow k (f i q)
  choose F h using fun y => MeasureValuedCocycles.exists_padicInt_of_compatible_residues₂ (G · y) fun k k' o => tr_eq Y (F := fun y => ZMod.castHom (pow_dvd_pow p o) (ZMod (p ^ k)) (G k' y))
    ⟨(((a k').comp (ZMod.castHom (pow_dvd_pow p o) (ZMod (p ^ k)))).prodMk (a k)) {z | z.1 = z.2}ᶜ⟩ (by simp only [b, map_zero])
    (fun i y => by rw [c, map_add, ZMod.castHom_apply (i := PadicInt.toZModPow _ _), PadicInt.cast_toZModPow _ _ o]) (c k) y
  exact ⟨F, MeasureValuedCocycles.continuous_of_isLocallyConstant_toZModPow₂ F fun k => by simpa only [h] using a k, PadicInt.ext_of_toZModPow.1 fun k => by rw [h, b, map_zero],
    fun i y => PadicInt.ext_of_toZModPow.1 fun k => by rw [map_add, h, h, c]⟩
theorem tr_holds : TripodTreeStatement := by
  classical
  intro p _ Y N f h
  refine ⟨existsUnique_of_exists_of_unique ?_ fun F G a b => funext (tr_eq Y (isClosed_eq a.1.1 b.1.1) (a.1.2.1.trans b.1.2.1.symm) a.2 b.2),
    fun F a b A c m => tr_ind Y (c.preimage a.1) (show F 1 ∈ A from a.2.1 ▸ zero_mem A) fun i y => show F _ ∈ A ↔ F y ∈ A by rw [b, add_mem_cancel_right (m i y)]⟩
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Y.T ⧸ N.toSubgroup)
  choose G a b c using fun z : Fin 2 × Y.T ⧸ N.toSubgroup => tr_int Y N fun i q => if (i, q) = z then 1 else 0
  obtain ⟨F, c0, c1, c2⟩ : ∃ F : Y.T → ℂ_[p], Continuous F ∧ F 1 = 0 ∧ ∀ i y, F (y * Y.x i.castSucc) = F y + f i y := by
    refine ⟨fun y => ∑ z, (G z y : ℚ_[p]) • f z.1 z.2.out, continuous_finsetSum _ fun z _ => (continuous_subtype_val.comp (a z)).smul continuous_const, by simp [b], fun i y => ?_⟩
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup y
    simp only [c, PadicInt.coe_add, add_smul, Finset.sum_add_distrib, add_right_inj]
    rw [Finset.sum_eq_single (i, (y : Y.T ⧸ N.toSubgroup)) (fun z _ o => by simp [o.symm]) (by simp), ← h i _ (N.isNormal'.1 n n.2 y) y]
    simp [e]
  exact ⟨F, ⟨c0, c1, fun n m => tr_eq Y (F := fun y => F (n * y)) (G := fun y => F n + F y) (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [c1])
    (fun i y => by rw [← mul_assoc, c2, h i n m]) fun i y => by rw [c2, add_assoc]⟩, c2⟩
end ProPGrothendieck.IR.J2
