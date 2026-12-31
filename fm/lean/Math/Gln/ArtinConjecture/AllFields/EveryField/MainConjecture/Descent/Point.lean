import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Congruence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter IsLocalRing ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {B : Type} [CommRing B] [IsCNL B] {t : Fin n → B} (ht : ∀ j, t j ∈ maximalIdeal B)
include ht

theorem exists_flag {u} {j k₀ : Mat n B} (h : IsUni (!u) k₀) (c : MatCongruent (maximalIdeal B) j k₀) : ∃ k, IsUni (!u) k ∧ MatCongruent (maximalIdeal B) k k₀ ∧
    ∀ y, IsUnit (Ot.of t y) → ∀ b ∈ tri n B u, triangularAlgebraMul t y j = triangularAlgebraMul t j b → triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k ∈ tri n B u ∧ ∀ i, triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k i i = b i i := by
  have jac (j) : t j ∈ Ring.jacobson B := ringJacobson_eq_maximalIdeal B ▸ ht j
  have uj := c.unit (t := t) (uni_unit h)
  have un {k x : Mat n B} (h : IsUni (!u) k) (e : IsUnit (Ot.of t (triangularAlgebraMul t k x))) : IsUnit (Ot.of t x) := (Units.isUnit_units_mul (uni_unit h).unit _).1 e
  obtain ⟨k, hk, x, hx, rfl⟩ := exists_luDecomposition t jac u uj
  have ck : MatCongruent (maximalIdeal B) k k₀ := luDecomposition_unique (Ideal.Quotient.mk _ ∘ t) (uni_map hk _) (uni_map h _) (tri_map hx _) uni_one.1 ((un hk uj).map (omap t (Ideal.Quotient.mk _)))
    (by rwa [orderMul_one, ← map_orderMul])
  have i1 : triangularAlgebraMul t (uinv t k) k = 1 := congrArg El.y (hk.uinv t).2.1
  have cx := (MatCongruent.refl (uinv t k)).mul (c.trans ck.symm) t
  rw [← orderMul_assoc, i1, one_orderMul] at cx
  refine ⟨k, hk, ck, fun y uy b hb e => ?_⟩
  have uz : IsUnit (Ot.of t (triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k)) := ((uni_unit (hk.uinv t).1).mul uy).mul (uni_unit hk)
  replace e := congrArg (triangularAlgebraMul t (uinv t k)) e
  simp only [← orderMul_assoc, i1, one_orderMul] at e
  obtain ⟨k', hk', z, hz, e'⟩ := exists_luDecomposition t jac u uz
  rw [e'] at e uz ⊢
  obtain rfl : k' = 1 := luDecomposition_unique t hk' uni_one (triangularAlgebraMul_mem_triangular t hz hx).1 (triangularAlgebraMul_mem_triangular t hx hb).1 ((un hk' uz).mul (un hk uj)) (by rwa [one_orderMul, ← orderMul_assoc])
  rw [one_orderMul] at e ⊢
  refine ⟨hz, fun i => (isUnit_of_mem_nonunits_one_sub_self (x i i) (by simpa using cg_iff.1 cx.symm i i)).mul_left_cancel ?_⟩
  rw [← (triangularAlgebraMul_mem_triangular t hx hb).2, ← e, (triangularAlgebraMul_mem_triangular t hz hx).2, mul_comm]

theorem exists_point [Algebra ℤ_[p] B] (hp : (p : B) ∈ maximalIdeal B) (reg : ∀ j, t j ∈ nonZeroDivisors B) (hF : F.F1) (A) {S : F.Lev} (y : F.G → Mat n B)
    (mem : ∀ g, MatCongruent (maximalIdeal B) (y g) 1) (mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)) (cont : ∀ i k, IsCont B fun g => toMat t (y g) i k)
    (unr : ∀ g ∈ inertiaOff F.G S.set, y g = y 1) (δ : F.Prime → F.G → Fin (n + 1) → B) (tors : ∀ v, Wild v → ∀ g ∈ Tors v, ∀ i, δ v g i = 1)
    (fl : ∀ v, Wild v → ∃ j, MatCongruent (maximalIdeal B) j (path n 1 (v.place ∉ A) (up v)) ∧ ∀ g ∈ Dec v, ∃ b ∈ tri n B (up v), triangularAlgebraMul t (y g) j = triangularAlgebraMul t j b ∧ ∀ i, b i i = δ v g i)
    (Φ : B → Prop) (Φ0 : Φ 0) (Φm : ∀ b, Φ b → b ∈ maximalIdeal B)
    (ch : ∀ w ∈ S.primes \ (wildLev F).primes, Deep w ∧ ∃ η : Fin (n + 1) → B, toMat t (y (tau w)) - 1 = ∑ i, η i • (toMat t (y (frob w)) - 1) ^ i.1 ∧ ∀ i, Φ (η i)) :
    ∃ (T : F.Lev) (Q : GPt F n B), T.IsDeep ∧ IsLocPt (.std F A) T Q ∧ Q.t = t ∧ (∀ g, (Q.x g).y = y g) ∧ (∀ w i, Φ (Q.η w i)) ∧ ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, Q.δ v i g = δ v g i := by
  have one : y 1 = 1 := (mem 1).eq_one (t := t) (by rw [← mul, mul_one])
  rw [one] at unr
  simp only [Finset.mem_sdiff, mem_wildLev] at ch
  obtain ⟨T, le, deep, -, l1⟩ := isFrobeniusDense_univ.exists_level (S := S) (fun w m => or_iff_not_imp_left.2 fun n => by
    have := Place.IsDeep.smul (ch (F.prime w) ⟨by simpa, by rwa [Wild, ← F.mover_smul, (isLevel_pPlaces F.G).1.1.smul_mem_iff (F.mover_mem w)]⟩).1 (inv_mem (F.mover_mem w))
    rwa [← F.mover_smul, inv_smul_smul] at this) eventually_L1
  have (w : F.Prime) : ∃ η : Fin (n + 1) → B, (∀ i, Φ (η i)) ∧ (Deep w → y (tau w) = 1 + orderPolyShift t η (y (frob w))) ∧ (¬ (Deep w ∧ w.place ∈ T) → η = 0) := by
    by_cases m : w ∈ S.primes ∧ ¬ Wild w
    · obtain ⟨d, η, e, h⟩ := ch w m
      refine ⟨η, h, fun _ => toMat_injective t reg ?_, fun k => (k ⟨d, le (S.mem_primes.1 m.1)⟩).elim⟩
      simpa only [← Ot.mat_of, orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_pow, map_sub, Ot.of_one, map_one] using eq_add_of_sub_eq' e
    · exact ⟨0, fun _ => Φ0, fun d => by simpa [orderPolyShift] using unr _ ⟨_, fun k => m ⟨S.mem_primes.2 k, d.not_wild⟩, (isTau_tau d.not_wild).1.1.1⟩, fun _ => rfl⟩
  choose η η1 η2 η3 using this
  have (v : F.Prime) : ∃ k, IsUni (!up v) k ∧ MatCongruent (maximalIdeal B) k (((Frame.std F A).o n B).k v) ∧ (¬ Wild v → k = 1) ∧
      (Wild v → ∀ g ∈ Dec v, ∀ e, (unipotentConj t k ⟨y g, e⟩).y ∈ tri n B (up v) ∧ ∀ i, (unipotentConj t k ⟨y g, e⟩).y i i = δ v g i) := by
    by_cases w : Wild v
    · obtain ⟨j, c, H⟩ := fl v w
      obtain ⟨k, a, b, c⟩ := exists_flag ht (path_uni 1) c
      refine ⟨k, a, ?_, fun k => (k w).elim, fun _ g m _ => ?_⟩
      · convert b; ext i k; by_cases e : i = k <;> simp [path, Frame.o, w, e]
        exact @if_congr _ _ _ (_) (_) _ _ _ _ ⟨fun h => (h.resolve_left e).2, fun h => .inr ⟨w, h⟩⟩ rfl rfl
      obtain ⟨b, m, e, d⟩ := H g m
      exact (c _ ((mem g).unit isUnit_one) b m e).imp_right fun h i => (h i).trans (d i)
    · exact ⟨1, uni_one, cg_iff.2 (by simp [Frame.o, w, Matrix.one_apply]), fun _ => rfl, fun k => (w k).elim⟩
  choose k k1 k2 k3 k4 using this
  have ta {v g} (w : Wild v) (m : g ∈ Tors v) (e : Fin n → B) (j) : minor t j (y g) - t j * e j = 1 - t j * (unipotentConj t (k v) ⟨y g, e⟩).e j := by
    have := congrFun ((k1 v).a_unipotentConj t ⟨y g, e⟩) j
    simpa only [El.a, minor_tri t (k4 v w g m.1 e).1, (k4 v w g m.1 e).2, tors v w g m, Finset.prod_const_one] using this.symm
  have cm (j) : IsCont B fun g => minor t j (y g) := IsCont.det fun _ _ => cont _ _
  have (j : Fin n) : ∃ a : F.G →* B, IsCont B a ∧ (∀ g ∈ inertiaOff F.G T.set, a g = 1) ∧ (∀ v, Wild v → ∀ g ∈ Tors v, a g = 1) ∧
      ∀ g, ∃ e ∈ maximalIdeal B, t j * e = minor t j (y g) - a g := by
    have := (Ideal.Quotient.nontrivial_iff (I := .span {t j} * maximalIdeal B)).2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (Ideal.mul_le_inf.trans inf_le_right))
    have r (g) : (y g).map (residue B) = 1 := Eq.trans (mem g) (residue B).mapMatrix.map_one
    simp only [← Ideal.mem_span_singleton_mul, ← Ideal.Quotient.eq]
    refine char_lift hp hF (l1 T le_rfl deep) deep _ Ideal.Quotient.mk_surjective _ (by simp [one]) (fun g h => ?_) (fun g => ?_) (cm j)
      (fun g m => by simp [unr g (inertiaOff_anti le m)]) fun v w g m => ?_
    · rw [Ideal.Quotient.eq, mul, minor_algebraMul_eq_mul_add_defect, add_sub_cancel_left]
      exact Ideal.mem_span_singleton_mul.2 ⟨_, by rw [← residue_eq_zero_iff, map_defect, r, (defect_one ..).1], rfl⟩
    · rw [← residue_eq_zero_iff, map_sub, map_minor, r]; simp
    · refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_mul.2 ⟨(unipotentConj t (k v) ⟨y g, 0⟩).e j, (residue_eq_zero_iff _).1 ?_, by have := ta w m 0 j; rw [Pi.zero_apply] at this; linear_combination this⟩)).symm
      change (El.map (residue B) _).e j = 0
      rw [map_uconj, show El.map (residue B) ⟨y g, 0⟩ = 1 from El.ext (r g) (funext fun _ => (residue B).map_zero), (uni_map (k1 v) _).uconj_one]; rfl
  choose a a1 a2 a3 e e1 e2 using this
  have div {c : B} (h : c ∈ nonZeroDivisors B) {f : F.G → B} (k : IsCont B fun g => c * f g) : IsCont B f :=
    .of_injective (LinearMap.mulLeft B c) (fun _ _ => (mul_cancel_left_mem_nonZeroDivisors h).1) k
  let x (g : F.G) : El n B := ⟨y g, fun j => e j g⟩
  have xa (g j) : (x g).a t j = a j g := by simp [El.a, x, e2]
  have ext {g} {z : El n B} (h : y g = z.y) (k : ∀ j, a j g = El.a t z j) : x g = z := El.ext h (funext fun j => (mul_cancel_left_mem_nonZeroDivisors (reg j)).1 (by simp [x, e2, h, k, El.a]))
  refine ⟨T, ⟨t, x, k, η⟩, deep, ⟨⟨⟨ext one (by simp), fun g h => ext (mul g h) (by simp [xa]), fun i l => div (prod_mem fun j _ => ?_) (cont i l),
    fun j => div (reg j) (((cm j).sub (a1 j)).congr fun g => (e2 j g).symm), fun g m => ext (unr g (inertiaOff_anti le m)) (by simp [a2 _ g m]), k1, k3,
    fun v w g m => (k4 v w g m _).1, fun v w g m => ⟨fun i => ((k4 v w g m.1 _).2 i).trans (tors v w g m i), funext fun j => ?_⟩⟩, by simpa using η2, η3⟩, hp, fun c => ?_⟩,
    rfl, fun _ => rfl, η1, fun v w g m => (k4 v w g m _).2⟩
  · split_ifs; exacts [reg j, one_mem _]
  · refine (mul_cancel_left_mem_nonZeroDivisors (reg j)).1 (show t j * (unipotentConj t (k v) ⟨y g, fun j => e j g⟩).e j = t j * 0 from ?_)
    linear_combination ta w m (fun j => e j g) j + e2 j g - a3 j v w g m
  · have z {b : B} (h : b ∈ maximalIdeal B) : b - 0 ∈ nonunits B := by rwa [sub_zero]
    cases c
    exacts [z (ht _), cg_iff.1 (mem _) _ _, z (e1 _ _), cg_iff.1 (k2 _) _ _, z (Φm _ (η1 _ _))]

end ArtinAllFields.EF.MC.FlagPathCongruence
