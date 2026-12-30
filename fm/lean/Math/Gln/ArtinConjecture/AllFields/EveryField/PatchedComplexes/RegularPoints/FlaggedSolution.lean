import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CocycleLift
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B C : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing C]
open Gal.Det

def Col (s : Bool) (u : Fin (n + 1) → B) (a c : MatrixVectorAlgebra n B) : Prop := ∀ i l, ¬ Out (!s) i l → a.y i l = c.y i l * u l

theorem Col.mul {s u} {a c : MatrixVectorAlgebra n B} (h : Col s u a c) (x) : Col s u (x * a) (x * c) := fun i l o => by
  simp only [MatrixVectorAlgebra.mul_y, orderMul_apply, Finset.sum_mul, cst_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [h m l (by cases s <;> simp [Out] at o ⊢ <;> omega)]; ring
  · simp

theorem not_out {s} {i l : Fin (n + 1)} : ¬ Out (!s) i l ↔ i = l ∨ Out s i l := by cases s <;> simp [Out] <;> omega
theorem out_ne {s} {i l : Fin (n + 1)} (o : Out s i l) : i ≠ l := fun e => by simp [e, Out] at o

def flagOf (s : Bool) (j : Mat n B) : Mat n B := .of fun i l => if i = l then 1 else if Out s i l then j i l * Ring.inverse (j l l) else 0

theorem uni_flagOf (s) (j : Mat n B) : IsUni (!s) (flagOf s j) := ⟨fun i l o => by simp [flagOf, not_or.1 fun h => not_out.2 h o], by simp [flagOf]⟩

theorem conj_flagOf {s} {x j c : El n B} (hx : ∀ i, IsUnit (x.y i i)) (hj : ∀ i, IsUnit (j.y i i)) (hc : ∀ i, IsUnit (c.y i i)) (e : groupLaw₂ 0 x j = groupLaw₂ 0 j c)
    (tr : c.y ∈ tri n B s) {L} (eL : unipotentConj 0 (flagOf s j.y) x = L) : L.y ∈ tri n B s ∧ (∀ i, L.y i i = c.y i i) ∧ L.e = c.e := by
  have lg {x : El n B} (h : ∀ i, IsUnit (x.y i i)) : ∃ X, toEl X = x := ⟨.mk x.y fun j => x.e j * Ring.inverse (tail j x.y),
    El.ext rfl (funext fun j => Ring.inverse_mul_cancel_right (tail j x.y) _ (IsUnit.prod_iff.2 fun i _ => h i))⟩
  obtain ⟨⟨X, rfl⟩, ⟨J, rfl⟩, ⟨c, rfl⟩⟩ := lg hx, lg hj, lg hc
  subst eL
  simp only [← toEl_mul_eq_gmul, uconj_toEl_eq_toEl_conj, toEl_y] at e hx hj tr ⊢
  replace e := eq_of_toEl_eq_of_isUnit_tail (fun _ => IsUnit.prod_iff.2 fun i _ => by rw [MatrixVectorAlgebra.mul_y, Gal.Det.triangularAlgebraMul_zero_apply_diag]; exact (hj i).mul (hc i)) e
  have inv := flagInv_mul_flag (uni_flagOf s J.y)
  have col : Col s (fun l => J.y l l) J (fl (flagOf s J.y)) := fun i l o => by
    obtain rfl | o := not_out.1 o
    · simp [fl, flagOf]
    · simp [fl, flagOf, o, out_ne o, Ring.inverse_mul_cancel_right _ _ (hj l)]
  generalize flagOf s J.y = κ at inv col ⊢
  replace col := col.mul (fli κ)
  simp only [inv] at col
  replace e : fli κ * X * fl κ * (fli κ * J) = fli κ * J * c := by rw [mul_assoc, ← mul_assoc (fl κ)]; simp only [inv, one_mul, mul_assoc, e]
  generalize fli κ * X * fl κ = L, fli κ * J = W at e col ⊢
  have tW : W.y ∈ tri n B s := fun i l o => by simp [col i l (not_out.2 (.inr o)), out_ne o]
  have dW (i) : W.y i i = J.y i i := by simp [col i i (not_out.2 (.inl rfl))]
  have tL : L.y ∈ tri n B s := fun i l o => by
    have := col.mul L i l (not_out.2 (.inr o))
    rwa [e, mul_one, MatrixVectorAlgebra.mul_y, (triangularAlgebraMul_mem_triangular 0 tW tr).1 i l o, eq_comm, (hj l).mul_left_eq_zero] at this
  have dL (i) : L.y i i = c.y i i := (hj i).mul_left_cancel (by simpa only [MatrixVectorAlgebra.mul_y, Gal.Det.triangularAlgebraMul_zero_apply_diag, dW, mul_comm (L.y i i)] using congrArg (·.y i i) e)
  refine ⟨tL, dL, funext fun j => ?_⟩
  have z {a c : Mat n B} (ha : a ∈ tri n B s) (hc : c ∈ tri n B s) : a j.succ j.castSucc * c j.castSucc j.succ = 0 := by
    cases s
    exacts [mul_eq_zero_of_right _ (hc j.castSucc j.succ Fin.castSucc_lt_succ), mul_eq_zero_of_left (ha j.succ j.castSucc Fin.castSucc_lt_succ) _]
  have := congrArg (·.u j) e
  simp only [MatrixVectorAlgebra.mul_u, z tL tW, z tW tr, dL, dW] at this
  simp only [toEl_e, tail, dL, show L.u j = c.u j from (hj j.succ).mul_left_cancel (by linear_combination this)]

def fp (P : Sol D.K n B) : GPt D.K n B :=
  ⟨0, P.x, fun v => if h : Wild v then flagOf (up v) (P.j ⟨v, h⟩).y else 1, fun v => if h : Wild v then 0 else P.η ⟨v, h⟩⟩

theorem fp_map (P : Sol D.K n B) (f : B →+* C) [IsLocalHom f] : (fp P).map f = fp (P.map f) := by
  have inv (a) : f (Ring.inverse a) = Ring.inverse (f a) := by
    by_cases u : IsUnit a
    · exact (u.map f).mul_left_cancel (by rw [← map_mul, Ring.mul_inverse_cancel _ u, Ring.mul_inverse_cancel _ (u.map f), map_one])
    · simp [u]
  refine GPt.ext (funext fun _ => map_zero f) rfl (funext fun v => ?_) (funext fun v => ?_) <;> ext <;> by_cases h : Wild v <;> simp [fp, h, flagOf, apply_ite f, inv, Matrix.one_apply]

theorem isLocPt_fp [IsCNL B] [Algebra O B] {P : Sol D.K n B} (h : IsSol S P) (dp : ∀ v ∈ S.primes, Wild v ∨ Deep v) (t : P.t = 0) (hp : (p : B) = 0)
    (m : ∀ a, P.co a ∈ maximalIdeal B) {𝔠 : Cond D.K} (z : 𝔠.ideal O P.toLoc = ⊥) : IsLocPt (.std D.K .univ) S (fp P) := by
  replace z {r} (e : 𝔠.Eqn O P.toLoc r) : r = 0 := z.le e.mem
  have un {x : El n B} (m : ∀ a : ElementCoordinate n, a.val x ∈ maximalIdeal B) (i) : IsUnit (x.y i i) := by
    simpa [ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (m (.y i i)))
  have loc (v : WildPrime D.K) (g : Dec v.1) := conj_flagOf (s := up v.1) (L := (fp P).loc v g) (un fun a => m (.x g a)) (un fun a => m (.j v a)) (un fun a => m (.loc (.c v g a)))
    (t ▸ h.frame v g) (fun i l o => z (.tri v g i l o)) (by simp only [GPt.loc, fp, dif_pos v.2])
  refine ⟨⟨⟨h.rep.one, fun g g' => (h.rep.mul g g').trans (by rw [t]; rfl),
    fun i l => ((h.rep.cont (.y i l)).add (.const ((1 : Mat n B) i l))).congr fun _ => by simp [ElementCoordinate.val, fp], fun j => h.rep.cont (.e j), h.unr, fun v => ?_,
    fun _ w => dif_neg w, fun v w g hg => (loc ⟨v, w⟩ ⟨g, hg⟩).1, fun v w g hg => ?_⟩, fun w d => by simpa [fp, t, d.not_wild] using h.chart ⟨w, d.not_wild⟩,
    fun w no => dite_eq_left_iff.2 fun t => h.η_zero _ fun m => no ⟨(dp w m).resolve_left t, S.mem_primes.1 m⟩⟩, by simp [hp], ?_⟩
  · simp only [fp]; split_ifs
    exacts [uni_flagOf _ _, ⟨fun _ _ o => Matrix.one_apply_ne (out_ne o), by simp⟩]
  · obtain ⟨-, d, e⟩ := loc ⟨v, w⟩ ⟨g, hg.1⟩
    exact ⟨fun i => (d i).trans ((sub_eq_zero.1 (z (.chr _ _ i))).trans ((h.chr ⟨v, w⟩ i).tors _ hg)), e.trans (funext fun j => z (.tors _ _ j hg))⟩
  rintro (j | ⟨g, i, l⟩ | ⟨g, j⟩ | ⟨v, i, l⟩ | ⟨v, i⟩)
  · simp [GPt.coord, fp, Gal.Frame.o]
  · exact m (.x g (.y i l))
  · exact sub_mem (m (.x g (.e j))) (zero_mem _)
  · by_cases w : Wild v <;> by_cases e : i = l <;> by_cases o : Out (up v) i l <;> simp [GPt.coord, fp, Gal.Frame.o, w, flagOf, e, o]
    exact fun u => (m (.j ⟨v, w⟩ (.y i l)) (by simpa [Sol.co, ElementCoordinate.val, e] using u)).elim
  · by_cases w : Wild v
    · simp [GPt.coord, fp, Gal.Frame.o, w]
    · simpa [GPt.coord, fp, Gal.Frame.o, w, Sol.co] using m (.η ⟨v, w⟩ i)

end ArtinAllFields.EF.Sh.RegularPoints
