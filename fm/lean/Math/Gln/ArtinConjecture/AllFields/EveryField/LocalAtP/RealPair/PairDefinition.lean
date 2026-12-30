import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.LocalData
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂
open Lo (TriangularComponentFamily)
open Summands₂ (sm)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {n k : ℕ} {S : D.K.Lev} {H H' : Subgroup (𝔾 p)}
  {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} (C : Loc D.K (n + n + 1) E.Λ) {c : TwoLegCoordinates R}

structure Tied : Prop where
  t : ∀ j, C.t j = 0 ↔ j.1 = n
  c : ∀ v ∈ DistinguishedWildPrimes D, ∀ g i a j b, nrm C v g (ix i a) (ix j b) = if i = j then sm 0 n (nrm C v g) a b else 0

def top : TriangularComponentFamily D n E.κ := fun v g => (sm 0 n (nrm C v g)).map (algebraMap _ _)

variable (H k) in
structure Arc where
  isFlaggedDatum₂ : IsFlaggedDatum H C
  tied : Tied C
  {U : ArtinLocalAlgebra E.κ}
  {w : U}
  jt : IsJetRing k w
  V : TriangularComponentFamily D n U
  o : TriangularComponentFamily D n E.κ
  hom : ∀ v ∈ DistinguishedWildPrimes D, Hom E.Λ v 1 (V v)
  link : ∀ v ∈ DistinguishedWildPrimes D, carry D v ∈ H → Link v V
  res : ∀ v ∈ DistinguishedWildPrimes D, ∀ g a b, U.r (V v g a b) = top C v g a b
  coc : ∀ v ∈ DistinguishedWildPrimes D, ∀ g h, o v (opMul v g h) = top C v g * o v h + o v g * top C v h
  cont : ∀ v ∈ DistinguishedWildPrimes D, ∀ a b, IsCont E.Λ (o v · a b)

def angle (ζ : R) : R := -ζ * ∏ j, sI R C j
theorem angle_mul (ζ : R) : angle C ζ * ∏ j, sU R C j = -ζ := by
  rw [angle, mul_right_comm, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => congrFun (sU_mul_sI C) j, mul_one]
theorem angle_nil {ζ : R} (h : IsNilpotent ζ) : IsNilpotent (angle C ζ) := (Commute.all _ _).isNilpotent_mul_right h.neg
theorem angle_map (f : R →ₐ[E.κ] R') (ζ) : f (angle C ζ) = angle C (f ζ) := by simp only [angle, sI, map_mul, map_neg, map_prod, AlgHom.commutes]

theorem one_add_lowerShiftMatrix_eq (ζ t : R) : 1 + lowerShiftMatrix ζ (sU R C * mid n t) = toMat (sI R C) (scal n !![1, 0; ζ * ∏ j, sU R C j, 1]) := by
  suffices ∀ s, toMat s (1 + lowerShiftMatrix ζ (s * mid n t)) = scal n !![1, 0; ζ * ∏ j, s j, 1] by rw [← this, toMat_toMat, mul_comm (sI R C), sU_mul_sI, toMat_id]
  refine fun s => matrix_ext_ix fun i a j b => ?_
  have := halfIndex_cases i a; have := halfIndex_cases j b
  have e : wt s (ix i a) (ix j b) * lowerShiftMatrix ζ (s * mid n t) (ix i a) (ix j b) = if a = b ∧ j < i then ζ * ∏ j, s j else 0 := by
    rw [lowerShiftMatrix, Matrix.of_apply, mul_ite, mul_zero]
    refine if_ctx_congr (by omega) (fun h => ?_) fun _ => rfl
    rw [mul_left_comm, wt, Finset.prod_filter, ← Finset.prod_mul_distrib]
    congr! 2 with e; split_ifs
    exacts [mul_one _, by simp [mid, show e.1 ≠ n by omega]]
  rw [toMat_apply, Matrix.add_apply, mul_add, e, ← toMat_apply, toMat_one, ← scal_one]
  by_cases h : a = b <;> fin_cases i <;> fin_cases j <;> simp [scal, h]

theorem exists_formBd_of_ok (ok : c.Ok k) : ∃ N, Form.Bd k N c := ok.t.imp fun _ h => ⟨by simp [pow_succ, h], ok.T, ok.m⟩
theorem isNilpotentCoordinates_map (ok : c.Ok k) (f : R →ₐ[E.κ] R') : (c.map f).Ok k := let ⟨_, h⟩ := exists_formBd_of_ok ok; (h.map f).ok
theorem admissible_act (ok : c.Ok k) (ζ) : (c.act ζ).Ok k := let ⟨_, h⟩ := exists_formBd_of_ok ok; (h.act ζ).ok

variable {C}
theorem Tied.update (h : Tied C) (t : R) : Function.update (algebraMap _ R ∘ C.t) ⟨n, by omega⟩ t = sU R C * mid n t := funext fun j => by
  by_cases e : j.1 = n <;> simp [Function.update_apply, Fin.ext_iff, e, sU, unitParameter, h.t, mid, ← IsScalarTower.algebraMap_apply]
theorem Tied.update_one (h : Tied C) : Function.update (algebraMap _ R ∘ C.t) ⟨n, by omega⟩ 1 = sU R C := by rw [h.update]; ext; simp [mid]

namespace Arc
variable (A : Arc k H C) {P : Pl D Empty (n + n + 1) R}

def Y (c : TwoLegCoordinates R) : TriangularComponentFamily D (n + n + 1) R := fun v g => kron fun a b => A.jt.el c (A.V v g a b, A.o v g a b)
def loc (c : TwoLegCoordinates R) : Loc D.K (n + n + 1) R := near C (c.T 0 0 + c.T 1 1) (mid n c.t) (A.Y c)

theorem loc_map (f : R →ₐ[E.κ] R') : (A.loc c).map f = A.loc (c.map f) := by
  rw [loc, near_map, loc]; congr 1
  exacts [map_add f _ _, by ext; simp [mid, apply_ite f], funext₂ fun v g => matrix_ext_ix (by simp [Y, IsJetRing.pairElement_map])]

theorem loc_zero : A.loc (⟨0, 0, 0⟩ : TwoLegCoordinates R) = C.map (algebraMap _ _) := by
  simp only [loc, Matrix.zero_apply, add_zero]
  refine A.isFlaggedDatum₂.const (by simp [mid, A.tied.t]) fun v m g => matrix_ext_ix fun i a j b => ?_
  rw [Y, kronecker_halfIndex, A.jt.pairElement_of_matrix_eq_zero rfl]
  by_cases e : i = j <;> simp [A.tied.c v m, A.res v m, e, top, Algebra.algebraMap_eq_smul_one (A := R)]

theorem isPlLoc (le : H' ≤ H) (ok : c.Ok k) (h : c.m = 0 ∨ ∀ v, carry D v ∈ H' → Link v A.o) : IsPlainLocalData 0 H' E.Λ (A.loc c) Empty.elim := by
  refine (A.isFlaggedDatum₂.mono le).isPlLoc (fun v m => ⟨?_, fun g h => ?_, fun x y => ?_⟩) fun v m l g => ?_
  · have : top C v 1 = 1 := by rw [top, (hom_nrm A.isFlaggedDatum₂.pl v).one, Summands₂.submatrix_block_one (by omega)]; simp
    have : A.o v 1 = 0 := by simpa [opMul, this] using A.coc v m 1 1
    rw [← scal_one, Y, this, (A.hom v m).one]
    exact congrArg kron (funext₂ fun a b => by by_cases e : a = b <;> simp [e, Matrix.one_apply, A.jt.pairElement_one ok, Prod.mk_zero_zero])
  · simp only [Y, kron_mul, A.jt.pairElement_mul ok, ← map_sum, ← prod_mk_sum, (A.hom v m).mul, omul_one_eq_mul, A.coc v m, A.res v m, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_add_distrib]
  · obtain ⟨i, a, rfl⟩ := exists_ix_eq x; obtain ⟨j, b, rfl⟩ := exists_ix_eq y
    simpa [Y] using ((((A.hom v m).cont a b).map (.inl _ _ E.κ)).add ((A.cont v m a b).map (.inr _ A.U _))).map
      ((Matrix.entryLinearMap E.κ R i j ∘ₗ A.jt.el c).restrictScalars E.Λ)
  · rw [Y, Y, ← A.link v m (le l)]
    obtain h | h := h
    exacts [by simp only [IsJetRing.pairElement_eq, h, smul_zero], by rw [← h v l]]

include A in
theorem delta_halfIndex {v} (m : v ∈ DistinguishedWildPrimes D) (g i a) : C.δ v g (ix i a) = sm 0 n (nrm C v g) a a := by
  simpa using (A.isFlaggedDatum₂.low v g _ _ le_rfl).symm.trans (A.tied.c v m g i a i a)

theorem loc_turn (e : P.toLoc = A.loc c) (ζ) : (P.turn (angle C ζ)).toLoc = A.loc (c.act ζ) := by
  obtain ⟨⟨L, _, _, _⟩, _, _⟩ := P
  obtain rfl : L = _ := e
  refine Loc.ext (by simp [Pl.turn, Par.swap, loc, near, Form.turn_eq]) (funext₃ fun v g x => congrArg (algebraMap E.Λ R) ?_) rfl (funext₂ fun v g => El.ext ?_ rfl)
  · split_ifs with m; swap; rfl
    obtain ⟨i, a, rfl⟩ := exists_ix_eq x
    rw [A.delta_halfIndex m, ← A.delta_halfIndex m g (i + 1)]
    refine congrArg _ (Fin.ext ?_)
    have := halfIndex_cases (i + 1) a
    rw [sh, Fin.val_ofNat]
    obtain h | h := halfIndex_cases i a
    exacts [by rw [Nat.mod_eq_of_lt] <;> omega, by rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega]
  by_cases m : v ∈ DistinguishedWildPrimes D; swap
  · simp [Pl.turn, loc, near, turnMat_eq, m]
  by_cases u : up v.1 <;> simp only [Pl.turn, loc, near, turnMat_eq, m, u, if_true, if_false, Bool.false_eq_true, tw, ← orderMul_transpose, one_add_lowerShiftMatrix_eq, ← toMat_sI_omul, neg_mul,
    angle_mul, neg_neg, Y, scal_mul, mul_scal, IsJetRing.el_act_eq_turn, TwoLegCoordinates.turn, orderMul_assoc]

theorem half (e : P.toLoc = A.loc c) (v g i j a b) :
    P.half v g i j a b = if v ∈ DistinguishedWildPrimes D then A.jt.el c (A.V v g a b, A.o v g a b) i j else algebraMap _ _ (nrm C v g (ix i a) (ix j b)) := by
  show toMat (Function.update P.toLoc.t _ 1) (nrm P.toLoc v g) (ix i a) (ix j b) = _
  rw [e, loc, nrm_near]; simp only [near, ← A.tied.update, Function.update_idem, A.tied.update_one]
  split
  exacts [by rw [toMat_toMat, sU_mul_sI, toMat_id, Y, kronecker_halfIndex], by rw [toMat_upper _ (A.isFlaggedDatum₂.upper _ v g)]; rfl]

variable [IsScal p O] {Q Q' : ∀ R : ArtinLocalAlgebra E.κ, Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R → Prop}

variable (Q R) in
@[ext] structure Pt where
  co : TwoLegCoordinates R
  jet : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R
  ok : co.Ok k
  mem : Q R jet
  loc : jet.sol.toLoc = A.loc co

variable (Q Q') in
structure Fits : Prop where
  all : ∃ H' ≤ H, Space H' Q ∧ ∀ v, carry D v ∈ H' → Link v A.o
  par : Space H Q'
  le : Q' ≤ Q

variable {A} (h : A.Fits Q Q')
namespace Fits
include h
theorem loc (x : A.Pt R Q) : IsLocalHom x.jet.pt := let ⟨_, _, s, _⟩ := h.all; s.loc x.mem
theorem turn_zero (x : A.Pt R Q) : x.jet.sol.turn 0 = x.jet.sol :=
  let ⟨_, _, s, _⟩ := h.all
  RealPair.turn_zero (by rw [x.loc]; simpa only [angle, neg_zero, zero_mul, Form.act_zero] using A.loc_turn x.loc 0) (s.j_e x.mem)
theorem sol_turn (x : A.Pt R Q) {ζ} (n : IsNilpotent ζ) : (turnJet x.jet (angle C ζ)).sol = x.jet.sol.turn (angle C ζ) := RealPair.sol_turn (h.loc x) (angle_nil C n)

def map (f : R →ₐ[E.κ] R') (x : A.Pt R Q) : A.Pt R' Q :=
  ⟨x.co.map f, x.jet.map f, isNilpotentCoordinates_map x.ok f, let ⟨_, _, s, _⟩ := h.all; s.map x.mem f, by rw [← A.loc_map, ← x.loc]; rfl⟩

def turn {ζ : R} (n : IsNilpotent ζ) (x : A.Pt R Q) : A.Pt R Q := ⟨x.co.act ζ, turnJet x.jet (angle C ζ), admissible_act x.ok ζ,
  let ⟨_, le, s, l⟩ := h.all
  s.turn x.mem (pt_turn (h.loc x) (angle_nil C n) (h.turn_zero x)) (h.sol_turn x n) (by rw [A.loc_turn x.loc]; exact A.isPlLoc le (admissible_act x.ok ζ) (.inr l)),
  by rw [h.sol_turn x n, A.loc_turn x.loc]⟩

abbrev pair : Pair E.κ k where
  X R := A.Pt R Q
  map := h.map
  map_id _ := rfl
  map_map _ _ _ := rfl
  co := Pt.co
  co_map _ _ := rfl
  ok := Pt.ok
  lift f onto c x ok e :=
    let ⟨_, le, s, l⟩ := h.all
    let ⟨y, q, m, l⟩ := s.lift x.mem onto (A.isPlLoc le ok (.inr l)) (by rw [A.loc_map, e, x.loc])
    ⟨⟨c, y, ok, q, l⟩, rfl, Pt.ext e m⟩
  Par R x := x.co.m = 0 ∧ Q' R x.jet
  par_map f x a := ⟨by simp [map, a.1], h.par.map a.2 f⟩
  par_m _ _ := And.left
  par_lift f onto c x ok z e a :=
    let ⟨y, q, m, l⟩ := h.par.lift a.2 onto (A.isPlLoc le_rfl ok (.inl z)) (by rw [A.loc_map, e, x.loc])
    ⟨⟨c, y, ok, h.le _ _ q, l⟩, ⟨z, q⟩, rfl, Pt.ext e m⟩
  act ζ x := if n : IsNilpotent ζ then h.turn n x else x
  act_zero x := (dif_pos .zero).trans (Pt.ext (Form.act_zero _) (sol_ext (h.loc _) ((h.sol_turn x .zero).trans (by rw [angle, neg_zero, zero_mul, h.turn_zero]))))
  map_act f ζ x n := by
    rw [dif_pos n, dif_pos (n.map f)]
    refine Pt.ext (Form.act_map ..) (sol_ext (h.loc _) (.trans ?_ (h.sol_turn (h.map f x) (n.map f)).symm))
    simp only [map, turn, sol_map, h.sol_turn x n, ← angle_map]; exact turn_map f.toRingHom _ _
  co_act ζ x n := by rw [dif_pos n]; rfl
  par_act R ζ x n a := by
    have z : (x.co.act ζ).m = 0 := by simp [a.1]
    rw [dif_pos n]
    exact ⟨z, h.par.turn a.2 (pt_turn (h.loc x) (angle_nil C n) (h.turn_zero x)) (h.sol_turn x n) (by rw [A.loc_turn x.loc]; exact A.isPlLoc le_rfl (admissible_act x.ok ζ) (.inl z))⟩

theorem act_eq {ζ : R} (n : IsNilpotent ζ) (x) : h.pair.act ζ x = h.turn n x := dif_pos n
end Fits
end Arc

variable [IsScal p O] {𝔠 : Cond D.K}
abbrev locAt (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : Loc D.K n E.Λ := (uP O D Empty n).toLoc.map z

theorem eqn_of {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (le : conditionSolutionIdeal O 0 H 𝔠 S ≤ RingHom.ker z) {r} (e : 𝔠.Eqn O (locAt z) r) : r = 0 :=
  Ideal.span_eq_bot.1 ((𝔠.map_ideal _ z).symm.trans ((Ideal.map_eq_bot_iff_le_ker z).2 (le_sup_right.trans le))) r e

theorem IsFlaggedDatum.of {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (_ : IsLocalHom z) (st : Std D (0 : Exp Empty n) H) (le : conditionSolutionIdeal O 0 H 𝔠 S ≤ RingHom.ker z) : IsFlaggedDatum H (locAt z) := by
  have pl := ((st.plainSolutionIdeal_le z).1 (le_sup_left.trans le)).toIsPlainLocalData
  rw [Subsingleton.elim (Pl.l _) Empty.elim] at pl
  refine ⟨pl, eqn_of le .w, fun v g i k l => ?_⟩
  have eqn := fun r => eqn_of le (r := r)
  generalize locAt z = C at eqn ⊢
  obtain rfl | l := l.eq_or_lt
  · rw [if_pos rfl, nrm, tw]; split <;> exact sub_eq_zero.1 (eqn _ (.chr v g k))
  rw [if_neg l.ne', nrm, tw]; split_ifs with u
  exacts [eqn _ (.tri v g i k (by simpa [Out, u])), eqn _ (.tri v g k i (by simpa [Out, u]))]

theorem Tied.of {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ} (le : conditionSolutionIdeal O 0 H 𝔠 S ≤ RingHom.ker z) (tie : DistinguishedWildPrimes D ⊆ 𝔠.tie) (zero : n ∈ 𝔠.zero)
    (t : ∀ j : Fin (n + n + 1), j.1 ≠ n → (uP O D Empty _).t j ∉ RingHom.ker z) : Tied (locAt z) := by
  refine ⟨fun j => ⟨not_imp_not.1 (t j), fun e => eqn_of le (.zero j (by rwa [e]))⟩, fun v m g => ?_⟩
  have eqn := fun r => eqn_of le (r := r)
  generalize locAt z = C at eqn ⊢
  have e := fun i k => sub_eq_zero.1 (eqn _ (.tie v g i k (tie m)))
  rw [show (n + n + 1) / 2 = n by omega] at e
  have this (i a j b) : (C.c v g).y (ix i a) (ix j b) = if i = j then (C.c v g).y (sh 0 a) (sh 0 b) else 0 := by
    split_ifs with h
    · subst h; fin_cases i <;> simp only [ix, zero_mul, one_mul, e]
    · exact eqn _ (.half v g _ _ (tie m) ⟨_, rfl, by have := halfIndex_cases i a; have := halfIndex_cases j b; omega⟩)
  rw [nrm, tw]; split
  exacts [this, fun i a j b => (this j b i a).trans (if_congr eq_comm rfl rfl)]

end ArtinAllFields.EF.LocalAtP.RealPair
