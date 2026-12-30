import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.ConditionsAboveP
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.LinearTerms
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
open Charts
namespace AnticyclotomicAxisPoint

structure Green (P : AnticyclotomicAxisPoint M κ) (b : Bool) extends P.Cond b where
  flips : M.Flips
  reg : ∀ e, (M.sys e b .K).val P.x.tw ≠ 0
  h : Bool → Half D → D.GK → ZMod p → κ
  k : Bool → Marked p → D.GK → ZMod p → κ
  zero : ∀ e, ∀ x ∈ P.Z b P.S, L e x = 0 → x ∈ P.B b
  h_mem : ∀ e j, h e j ∈ P.Z b P.S
  L_h : ∀ e j, L e (h e j) = Pi.single j 1
  k_mem : ∀ e {v}, P.PassesThroughLine₂ b v → k e v ∈ P.Z b (P.S ∪ v.w.prime D.K)
  L_k : ∀ e {v}, P.PassesThroughLine₂ b v → L e (k e v) = 0
  sz_self : ∀ e {v}, P.PassesThroughLine₂ b v → P.sz v (k e v) = 1

theorem Cond.nonempty_green (C : P.Cond b) (fl : M.Flips) (reg : ∀ e, (M.sys e b .K).val P.x.tw ≠ 0) : Nonempty (P.Green b) := by
  have d : Distinct D.K fun i : Empty => (i.elim : Marked p).w := nofun
  have t : ∀ i : Empty, P.PassesThroughLine₂ b i.elim := nofun
  have n (e : Bool) := (through d t e).kuriharaNumber_empty.trans_ne (reg e)
  choose h h1 h2 h3 using fun e j => (C.num d t e).surj (n e) (Pi.single j 1) 0
  choose! k k1 k2 k3 using fun e v (t : P.PassesThroughLine₂ b v) => (C.num (w := fun _ : Unit => v) (fun _ _ _ => rfl) (fun _ => t) e).surj
    ((through (w := fun _ : Unit => v) (fun _ _ _ => rfl) (fun _ => t) e).kuriharaNumber_empty.trans_ne (reg e)) 0 1
  exact ⟨C, fl, reg, h, k, fun e x hx z => ((C.num d t e).ne_zero _).1 (n e) x (cocycles_le_cocyclesRamifiedAtLines hx) z nofun, fun e j => mem_of_sz d t (h1 e j) nofun, h2,
    fun e v t => cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_subset fun _ => subset_rfl)) (k1 e v t), k2, fun e v t => k3 e v t ()⟩

namespace Green
variable (C : P.Green b)

def pair (w : ι → Marked p) : G.Pair ι κ := fun e => of fun a i => P.fz (w a) (C.k e (w i))

def f (e : Bool) (v : Marked p) (j : Half D) : κ := P.fz v (C.h e j)

theorem L_sum (e) (x : Half D → κ) : C.L e (∑ j, x j • C.h e j) = x := by ext; simp [C.L_h, Pi.single_apply]

theorem sum_mem (e) (x : Half D → κ) : ∑ j, x j • C.h e j ∈ P.Z b P.S := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (C.h_mem e j)

theorem fz_eq (t : P.PassesThroughLine₂ b v) (e) {k} (hk : k ∈ P.Z b P.S) : P.fz v k = C.f e v ⬝ᵥ C.L e k := by
  simpa [sub_eq_zero, dotProduct, f, mul_comm] using
    (t.cobd (C.zero e _ (sub_mem hk (C.sum_mem e (C.L e k))) (by rw [map_sub, L_sum, sub_self]))).2

section
variable (t : ∀ i, P.PassesThroughLine₂ b (w i))
include t

theorem f_inj (det : ∀ k ∈ P.Z b P.S, (∀ i, P.fz (w i) k = 0) → k ∈ P.B b) {e x} (h : ∀ i, C.f e (w i) ⬝ᵥ x = 0) : x = 0 :=
  (C.L_sum e x).symm.trans (C.cobd e _ (det _ (C.sum_mem e x) fun i => by rw [C.fz_eq (t i) e (C.sum_mem e x), L_sum, h]))

theorem mem (e i) : C.k e (w i) ∈ P.CocyclesRamifiedAtLines w b := cocycles_mono (fun _ => Or.imp_right fun h => Set.mem_iUnion.2 ⟨i, h⟩) (C.k_mem e (t i))

variable (d : Distinct D.K fun i => (w i).w)
include d

theorem sz_k (e a i) : P.sz (w a) (C.k e (w i)) = if a = i then 1 else 0 := by
  split_ifs with h
  exacts [h ▸ C.sz_self e (t a), (t a).sz_eq (C.k_mem e (t i)) fun m => m.elim (t a).notMem fun m => h (d _ _ m).symm]

theorem kurihara_eq_val_mul_principalMinor (e J) : (M.sys e b .K).kurihara₂ P.x.tw w J = (M.sys e b .K).val P.x.tw * pminor (C.pair w e) J := by
  have := C.reg e
  rw [← (through d t e).kuriharaNumber_empty] at this ⊢
  exact (C.num d t e).minors this _ (C.mem t e) (fun i => C.L_k e (t i)) (C.sz_k t d e) J
end

theorem exists_loc (e) : ∃ A : Matrix (Half D) (Half D) κ, IsUnit A.det ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Marked p} {c},
    Norm D w c → (∀ i, P.PassesThroughLine₂ b (w i)) → ∀ i, C.L (!e) (C.k e (w i)) = A *ᵥ C.f e (w (c i)) := by
  classical
  let N : Matrix (Half D) (Half D) κ := of fun j => C.L' (!e) (C.h e j)
  have key {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Marked p} {c} (n : Norm D w c) (t : ∀ i, P.PassesThroughLine₂ b (w i)) (i) :
      N *ᵥ C.L (!e) (C.k e (w i)) = C.f e (w (c i)) := funext fun j => (dotProduct_comm _ _).trans <|
    (C.recip n t (C.mem t e i) (cocycles_le_cocyclesRamifiedAtLines (C.h_mem e j)) (C.L_k e (t i))).trans
      (by simp [C.sz_k t n.distinct, fun a => (t a).sz_eq (C.h_mem e j) (t a).notMem, f])
  have u : IsUnit N.det := Ne.isUnit fun h => by
    obtain ⟨x, n, h⟩ := exists_vecMul_eq_zero_iff.2 h
    obtain ⟨σ, _, z, tz, det⟩ := P.exists_detect P.level.finite
    refine n (C.f_inj (fun s => (tz.test s).thr b) (det b) (e := e) fun s => ?_)
    rw [← show _ = C.f e (z s) from key tz.norm (tz.thr b) (.inr s), dotProduct_comm, dotProduct_mulVec, h, zero_dotProduct]
  exact ⟨N⁻¹, N.isUnit_nonsing_inv_det u, fun n t i => by rw [← key n t, mulVec_mulVec, N.nonsing_inv_mul u, one_mulVec]⟩

variable (n : Norm D w c) (t : ∀ i, P.PassesThroughLine₂ b (w i))
include n t

theorem skew (e) : IsSkew c (C.pair w e) := by
  obtain ⟨A, -, hA⟩ := C.exists_loc e
  obtain ⟨J, hJ⟩ := C.factor e
  let β := (dotProductBilin κ κ).compl₁₂ A.mulVecLin (J.mulVecLin ∘ₗ A.mulVecLin)
  have key {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Marked p} {c} (n : Norm D w c) (t : ∀ i, P.PassesThroughLine₂ b (w i)) (i j) :
      β (C.f e (w (c i))) (C.f e (w (c j))) = C.pair w e (c i) j + C.pair w e (c j) i := by
    have := C.recip n t (C.mem t e i) (C.mem t e j) (C.L_k e (t i))
    rw [hJ (C.mem t e j) (C.L_k e (t j)), hA n t, hA n t] at this
    exact this.trans (by simp [C.sz_k t n.distinct, Finset.sum_add_distrib, n.invol.eq_iff, pair])
  have all (x : Half D → κ) := mem_values (x := x) (C.h_mem e) fun a h => by simp [(C.L_sum e a).symm.trans (C.cobd e _ h)]
  have (x y : Half D → κ) : β x y = 0 := by
    refine bilinear_mem (C.h_mem e) β ⊥ (fun γ => ?_) (all x) (all y)
    obtain ⟨v, tv, -, h⟩ := P.exists_test γ P.level.1 P.level.finite
    simp only [← (h (C.h_mem e _)).1, ← (h (C.h_mem e _)).2]
    refine (key tv.tests_of_test.norm (tv.tests_of_test.thr b) (.inr ()) (.inl ())).trans ?_
    have := P.laws.kur_inl_add_kur_inr_eq_zero C.flips P.anti P.near tv.tests_of_test.isPairs (fun _ => (tv.thr b).toPasses) (fun _ => (tv.thr true).split rfl) (C.reg e) ()
    rw [C.kurihara_eq_val_mul_principalMinor (tv.tests_of_test.thr b) tv.tests_of_test.norm.distinct, C.kurihara_eq_val_mul_principalMinor (tv.tests_of_test.thr b) tv.tests_of_test.norm.distinct, ← mul_add] at this
    simpa [pminor] using (mul_eq_zero.1 this).resolve_left (C.reg e)
  intro i j
  simpa only [n.invol i, this, eq_neg_iff_add_eq_zero] using (key n t j (c i)).symm

theorem exists_diff : ∃ A : Matrix (Half D) (Half D) κ, IsUnit A.det ∧
    G.diff (C.pair w) = (of fun a => C.f true (w a)) * (A * (of fun i => C.f false (w (c i)))ᵀ) := by
  obtain ⟨A, u, hA⟩ := C.exists_loc false
  refine ⟨A, u, Matrix.ext fun a i => ?_⟩
  refine (C.fz_eq (t a) true (mem_of_sz n.distinct t (sub_mem (C.mem t false i) (C.mem t true i)) (by simp [C.sz_k t n.distinct]))).trans ?_
  rw [map_sub, C.L_k true (t i), sub_zero]; exact congrArg _ (hA n t i)

theorem skewPair : SkewPair c (rk D.toR D.K) (C.pair w) := by
  obtain ⟨A, -, e⟩ := C.exists_diff n t
  exact ⟨C.skew n t, by rw [e, ← card_half]; exact (rank_mul_le_left _ _).trans (rank_le_card_width _)⟩

theorem rank_eq (det : ∀ k ∈ P.Z b P.S, (∀ i, P.fz (w i) k = 0) → k ∈ P.B b) : (G.diff (C.pair w)).rank = rk D.toR D.K := by
  obtain ⟨A, u, e⟩ := C.exists_diff n t
  have key {σ : Type} [Fintype σ] {A : Matrix ι (Half D) κ} (N : Matrix (Half D) σ κ) (h : ∀ x, A *ᵥ x = 0 → x = 0) : (A * N).rank = N.rank := by
    rw [Matrix.rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective A.mulVecLin ((injective_iff_map_eq_zero _).2 h) _).finrank_eq.symm
  rw [e, key, rank_mul_eq_right_of_isUnit_det _ _ u, rank_transpose, ← Matrix.mul_one (of _), key, rank_one, card_half]
  exacts [fun x h => C.f_inj t det (e := false) (n.invol.surjective.forall.2 (congrFun h)), fun x h => C.f_inj t det (congrFun h)]

end Green
end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
