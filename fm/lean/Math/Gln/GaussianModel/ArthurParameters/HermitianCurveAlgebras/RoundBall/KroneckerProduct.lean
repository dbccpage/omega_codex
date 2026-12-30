import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.HilbertPolynomial

namespace ArthurParameters.Spectator.Round

open RamanujanBound Variety Function Module Filter
open scoped Kronecker

noncomputable section

variable {k : Type} [Field k] {r : ℕ} {ℜ : (base k r).Alg} [IsMulCommutative ℜ.B] {N : (variety ℜ).Mod} {V W : Bundle ℜ}

abbrev kron (W V : Bundle ℜ) : Bundle ℜ where
  ι := W.ι × V.ι
  twist := W.twist + V.twist
  c := W.c + V.c
  e i := W.e i ⊗ₖ V.e i
  mem _ _ _ := deg_mul (W.mem ..) (V.mem ..)
  mul i j := by rw [← Matrix.mul_kronecker_mul, W.mul, V.mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_add]

theorem column_mul_iff {B X ι : Type} [CommRing B] [AddCommGroup X] [Module B X] [Fintype ι] {P Q : Matrix ι ι B} {a b : B} (reg : IsSMulRegular X (a * b))
    (comm : P * Q = Q * P) (hP : P * P = a • P) (hQ : Q * Q = b • Q) {x : ι → X} : column (P * Q) x = (a * b) • x ↔ column Q x = b • x ∧ column P x = a • x := by
  refine ⟨fun h => ?_, fun h => by rw [column_mul, h.1, column_smul, h.2, smul_smul, mul_comm]⟩
  have H {A : Matrix ι ι B} {c : B} (e : A * (P * Q) = c • (P * Q)) : column A x = c • x := by
    have := congr(column $e x)
    rw [column_mul, smul_column, h, column_smul, smul_comm c] at this
    exact funext fun i => reg (congrFun this i)
  exact ⟨H (by rw [comm, ← mul_assoc, hQ, smul_mul_assoc]), H (by rw [← mul_assoc, hP, smul_mul_assoc])⟩

theorem mem_inside_kron {x} : x ∈ inside N (kron W V) ↔ (∀ a, (fun b => x (a, b)) ∈ inside N V) ∧ ∀ b, (fun a => x (a, b)) ∈ inside N W := by
  classical
  refine mem_inside'.trans ?_
  simp only [mem_inside', forall_comm (β := Fin (r + 1)), ← forall_and]
  refine forall_congr' fun i => ?_
  have := column_mul_iff (P := W.e i ⊗ₖ 1) (Q := 1 ⊗ₖ V.e i) (x := loc N i ∘ x) (.mul (.pow W.c (loc_bijective N i).1) (.pow V.c (loc_bijective N i).1))
    (by simp [← Matrix.mul_kronecker_mul]) (by simp [← Matrix.mul_kronecker_mul, W.mul, Matrix.smul_kronecker])
    (by simp [← Matrix.mul_kronecker_mul, V.mul, Matrix.kronecker_smul])
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul, ← pow_add] at this
  refine this.trans (and_congr ?_ ?_)
  · simp [funext_iff, column, Fintype.sum_prod_type, Matrix.one_apply]
  · simpa [funext_iff, column, Fintype.sum_prod_type, Matrix.one_apply] using forall_comm

theorem hilb_kron (N : (variety ℜ).Mod) (W V : Bundle ℜ) : hilb (times N (kron W V)) = hilb (times (times N V) W) := by
  have H (y : W.ι → times N V) : y ∈ inside _ W ↔ ∀ b, (fun a => (y a).1 b) ∈ inside N W := by
    refine (mem_inside.trans (forall₂_congr fun _ _ => loc_eq_zero')).trans ?_
    simp only [mem_inside, loc_eq_zero', forall_comm (α := V.ι), ← eventually_all (ι := V.ι)]
    simp [column, Subtype.ext_iff, funext_iff]
  refine .symm <| hilb_congr fun j => finrank_eq_of_bijOn
    ⟨⟨fun y => ⟨fun x => (y.1 x.1).1 x.2, mem_inside_kron.2 ⟨fun a => (y.1 a).2, (H _).1 y.2⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    ⟨fun y m x _ => N.mem_of_eq (m x.1 trivial x.2 trivial) (add_assoc ..), fun x _ y _ e => Subtype.ext (funext fun a => Subtype.ext (funext fun b => congr(($e).1 (a, b)))),
      fun x m => ⟨⟨fun a => ⟨_, (mem_inside_kron.1 x.2).1 a⟩, (H _).2 (mem_inside_kron.1 x.2).2⟩, fun a _ b _ => N.mem_of_eq (m (a, b) trivial) (add_assoc j W.twist V.twist).symm, rfl⟩⟩

theorem hilb_comm (N : (variety ℜ).Mod) (W V : Bundle ℜ) : hilb (times N (kron W V)) = hilb (times N (kron V W)) :=
  hilb_equiv (.prodComm ..) (add_comm ..) (add_comm ..) fun _ _ _ => mul_comm ..

theorem hilb_swap (N : (variety ℜ).Mod) (A B C D : Bundle ℜ) : hilb (times N (kron (kron A B) (kron C D))) = hilb (times N (kron (kron A C) (kron B D))) :=
  hilb_equiv (.prodProdProdComm ..) (add_add_add_comm ..) (add_add_add_comm ..) fun _ _ _ => mul_mul_mul_comm ..

def toMod (N : BimoduleSheaf ℜ ℜ) : (variety ℜ).Mod where
  carrier := N.mod
  module := N.action
  tower := .of_algebraMap_smul fun c x => by rw [IsScalarTower.algebraMap_apply k (base k r).A ℜ.B, algebraMap_smul, algebraMap_smul]
  deg := N.mod.deg
  internal := N.mod.internal
  smul_mem := N.toSheaf.smul_mem

instance (N : BimoduleSheaf ℜ ℜ) : Module.Finite ℜ.B (toMod N) := have := N.fg; .of_restrictScalars_finite (base k r).A ℜ.B N.mod

theorem hilb_sections [Module.Finite (base k r).A ℜ.B] (N : BimoduleSheaf ℜ ℜ) (h : ∀ x m, N.right x m = x • m) (V W : Bundle ℜ) :
    hilb (times (toMod N) (kron W V)) = ↑fun j : ℤ => (finrank k (N.sections V W j) : ℝ) := by
  refine Germ.coe_eq.2 <| (eventually_forall_ge_atTop.2 (eventually_loc (toMod N))).mono fun j H => congrArg Nat.cast ?_
  have key {U : Bundle ℜ} {x} (m : x ∈ inside (toMod N) U) (d : ∀ a, x a ∈ (toMod N).deg (j + (W.twist + V.twist : ℕ))) : x ∈ U.sections (toMod N) :=
    fun i => funext fun a => sub_eq_zero.1 <| H (U.c + (j + (W.twist + V.twist : ℕ))) (by omega) _
      (sub_mem (sum_mem fun b _ => (toMod N).smul_mem (U.mem i a b) (d b)) ((toMod N).smul_mem (deg_pow i U.c) (d a))) fun l => by
        simpa [column_comp, sub_eq_zero] using congrFun (loc_mem m l i) a
  let f : times (toMod N) (kron W V) →ₗ[k] W.ι → V.ι → N.mod := ⟨⟨fun x a b => x.1 (a, b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e : j + (W.twist + V.twist : ℕ) = j + V.twist + W.twist := by omega
  refine finrank_eq_of_bijOn f ⟨fun x m => Submodule.subset_span ⟨fun a b => N.mod.mem_of_eq (m (a, b) trivial) e,
    fun a => key ((mem_inside_kron.1 x.2).1 a) fun b => m (a, b) trivial, fun i a b => ?_⟩, fun x _ y _ e => Subtype.ext (funext fun a => congr($e a.1 a.2)),
    (Submodule.span_le (p := .map f _)).2 fun x ⟨d, l, r⟩ => ⟨⟨uncurry x, mem_inside_kron.2 ⟨fun a => inside_of (l a), fun b => inside_of fun i => funext fun a => ?_⟩⟩,
      fun a _ => N.mod.mem_of_eq (d a.1 a.2) e.symm, rfl⟩⟩
  · exact (Finset.sum_congr rfl fun _ _ => h ..).trans (congrFun (key ((mem_inside_kron.1 x.2).2 b) (fun a => m (a, b) trivial) i) a)
  · exact (Finset.sum_congr rfl fun _ _ => (h ..).symm).trans (r i a b)

end

end ArthurParameters.Spectator.Round
