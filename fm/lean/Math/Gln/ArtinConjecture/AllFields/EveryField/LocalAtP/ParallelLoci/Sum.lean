import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Lo
open ArtinSoluble Gal RankInduction₂
open Summands₂ (sm Ends)
open scoped Classical Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def vandermondeDiagonals (t : Fin n → R) (y : Mat n R) : Mat n R := .of fun k i => opow t (y - 1) i k k

theorem orderPolyShift_diag (t : Fin n → R) (η y k) : orderPolyShift t η y k k = (vandermondeDiagonals t y *ᵥ η) k := by simp [orderPolyShift, vandermondeDiagonals, Matrix.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
theorem chart_inj {t : Fin n → R} {η η' y} (u : IsUnit (vandermondeDiagonals t y).det) (h : ∀ k, (1 + orderPolyShift t η y) k k = (1 + orderPolyShift t η' y) k k) : η = η' :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 u) (funext fun k => by simpa [orderPolyShift_diag] using h k)
theorem map_det_vdm (f : R →+* R') (t : Fin n → R) (y) : f (vandermondeDiagonals t y).det = (vandermondeDiagonals (f ∘ t) (y.map f)).det := by
  have : y.map f - 1 = (y - 1).map f := by simp [Matrix.map_sub]
  simp only [f.map_det, vandermondeDiagonals, this, ← map_opow]; rfl
theorem vdm_zero_eq_vandermonde (y : Mat n R) : vandermondeDiagonals 0 y = .vandermonde fun k => y k k - 1 := by
  have (i : ℕ) (k) : opow 0 (y - 1) i k k = (y k k - 1) ^ i := by induction i <;> simp [opow_succ, orderMul_apply, cst_zero, ← le_antisymm_iff, pow_succ, *]
  ext; exact this _ _

def off (n : ℕ) (s : Bool) : ℕ := cond s (n + 1) 0
theorem off_le (n s) : off n s + n ≤ n + n + 1 := by cases s <;> simp only [off, cond] <;> omega
abbrev emb (s : Bool) (i : Fin (n + 1)) : Fin (n + n + 1 + 1) := sh (off n s) i
theorem emb_val (s) (i : Fin (n + 1)) : (emb s i).1 = cond s (n + 1) 0 + i := Summands₂.sh_val (off_le n s) i
theorem emb_inj {s s'} {i k : Fin (n + 1)} : emb s i = emb s' k ↔ s = s' ∧ i = k := by
  cases s <;> cases s' <;> simp [Fin.ext_iff, emb_val] <;> omega
def halves : Bool × Fin (n + 1) ≃ Fin (n + n + 1 + 1) := .ofBijective (fun a => emb a.1 a.2)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => Prod.ext_iff.2 (emb_inj.1 e), by simp; omega⟩)
theorem all_emb {Φ : Fin (n + n + 1 + 1) → Prop} (h : ∀ s i, Φ (emb s i)) : ∀ i, Φ i := halves.surjective.forall.2 fun _ => h _ _
theorem ext_emb {α : Type} {x y : Mat (n + n + 1) α} (h : ∀ s i s' k, x (emb s i) (emb s' k) = y (emb s i) (emb s' k)) : x = y :=
  Matrix.ext (all_emb fun s i => all_emb (h s i))
theorem lt_emb {s} {i : Fin (n + 1)} : n < (emb s i).1 ↔ s := by cases s <;> simp [emb_val] <;> omega
theorem across_emb {s s'} {i k : Fin (n + 1)} : Across {n} (emb s i) (emb s' k) ↔ s ≠ s' := by
  simp only [Across, Set.mem_singleton_iff, exists_eq_left, ← not_lt, lt_emb]; revert s s'; decide
theorem ends_eq {s} {j : Fin (n + n + 1)} (h : j.1 ∈ ends (off n s) n) : j.1 = n := by
  obtain h | h := h <;> cases s <;> simp only [off, cond] at h <;> omega

def bd (y : Bool → Mat n R) : Mat (n + n + 1) R := .of fun i k =>
  if (halves.symm i).1 = (halves.symm k).1 then y (halves.symm i).1 (halves.symm i).2 (halves.symm k).2 else 0

variable {x y : Bool → Mat n R} {t : Fin (n + n + 1) → R}

@[simp] theorem bd_emb {s s' i k} : bd y (emb s i) (emb s' k) = if s = s' then y s i k else 0 := by
  show bd y (halves (s, i)) (halves (s', k)) = _
  simp [bd]
theorem subBlock_blockDiag_offset {s} : sm (off n s) n (bd y) = y s := by ext; exact bd_emb.trans (if_pos rfl)
theorem bd_one (h : ∀ s, y s = 1) : bd y = 1 := ext_emb fun _ _ _ _ => by simp [h, Matrix.one_apply, emb_inj, ite_and]
theorem bd_transpose : (bd y)ᵀ = bd fun s => (y s)ᵀ := ext_emb (by simp)
theorem bd_map (f : R → R') (z : f 0 = 0) : (bd y).map f = bd fun s => (y s).map f := ext_emb (by simp [z])
theorem sum_emb (f : Fin (n + n + 1 + 1) → R) : ∑ i, f i = ∑ s, ∑ i, f (emb s i) := (halves.sum_comp f).symm.trans (Fintype.sum_prod_type _)
theorem bd_mul : bd x * bd y = bd fun s => x s * y s := ext_emb (by simp [Matrix.mul_apply, sum_emb])
theorem blockDiag_twistedMul : triangularAlgebraMul t (bd x) (bd y) = bd fun s => triangularAlgebraMul (blockParameter₂ (off n s) n t) (x s) (y s) :=
  ext_emb (by simp [orderMul_apply, sum_emb, Summands₂.cst_sub (off_le n _)])

theorem vandermondeDiagonals_blockDiag (z : ∀ s, Ends (off n s) n t) (y) : vandermondeDiagonals t (bd fun s => sm (off n s) n y) = vandermondeDiagonals t y := Matrix.ext (all_emb fun s k i => by
  have := (z s).chart (off_le n s) (Pi.single i 1) (bd fun s => sm (off n s) n y)
  rw [subBlock_blockDiag_offset, ← (z s).chart (off_le n s)] at this
  simpa [orderPolyShift_diag] using congrFun₂ this k k)

theorem bd_chart (z : ∀ s, Ends (off n s) n t) (u : IsUnit (vandermondeDiagonals t (bd y)).det) (us : ∀ s, IsUnit (vandermondeDiagonals (blockParameter₂ (off n s) n t) (y s)).det)
    (h : ∀ s, ∃ η, x s = 1 + orderPolyShift (blockParameter₂ (off n s) n t) η (y s)) : ∃ η, bd x = 1 + orderPolyShift t η (bd y) := by
  obtain ⟨η, e⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 u) fun k => bd x k k - 1
  refine ⟨η, ext_emb fun s i s' k => ?_⟩
  obtain rfl | ne := eq_or_ne s s'
  · obtain ⟨ξ, h⟩ := h s
    obtain ⟨ξ', c⟩ : ∃ ξ', _ = 1 + orderPolyShift _ ξ' _ := ⟨_, (z s).chart (off_le n s) η (bd y)⟩
    rw [subBlock_blockDiag_offset] at c
    obtain rfl : ξ = ξ' := chart_inj (us s) fun k => by rw [← c, ← h]; simp [orderPolyShift_diag, e]
    rw [bd_emb, if_pos rfl, h, ← c]; rfl
  · have (m : ℕ) : opow t (bd y - 1) m = bd fun s => opow (blockParameter₂ (off n s) n t) (y s - 1) m := by
      rw [show bd y - 1 = bd fun s => y s - 1 from ext_emb (by simp [Matrix.one_apply, emb_inj])]
      induction m with
      | zero => rw [opow_zero, bd_one fun _ => opow_zero _ _]
      | succ m ih => simp only [opow_succ, ih, blockDiag_twistedMul]
    simp [orderPolyShift, Matrix.sum_apply, this, ne, emb_inj]

theorem exists_t (u : Bool → Fin n → R) : ∃ t : Fin (n + n + 1) → R, (∀ j, j.1 = n → t j = 0) ∧ ∀ s, blockParameter₂ (off n s) n t = u s := by
  refine ⟨fun j => if h : j.1 < n then u false ⟨j, h⟩ else if h : n < j.1 then u true ⟨j - (n + 1), by omega⟩ else 0, fun j e => by simp [e], fun s => funext fun j => ?_⟩
  rw [Summands₂.blockParameter_eq (off_le n s)]
  cases s <;> simp [Summands₂.ed, off, show ¬ n + 1 + j < n by omega, show n < n + 1 + j by omega]

theorem t_ext {t' : Fin (n + n + 1) → R} (z : ∀ j, j.1 = n → t j = t' j) (h : ∀ s, blockParameter₂ (off n s) n t = blockParameter₂ (off n s) n t') : t = t' := funext fun j => by
  have k (s) (i : Fin n) (e : off n s + i = j) : t j = t' j := by
    obtain rfl : Summands₂.ed (off_le n s) i = j := Fin.ext e
    simpa only [Summands₂.blockParameter_eq (off_le n s)] using congrFun (h s) i
  obtain l | l | l := lt_trichotomy j.1 n
  exacts [k false ⟨j, l⟩ (zero_add _), z j l, k true ⟨j - (n + 1), by omega⟩ (Nat.add_sub_cancel' l)]

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {O Λ : Type} [CommRing O] [PComplete p O] [CommRing Λ] [Algebra O R] [Algebra Λ R] {a b : ℕ}

theorem splits {P : Pl D Empty (n + n + 1) R} (z : ∀ j, j.1 = n → P.t j = 0) : P.Splits 0 {i | n < i.1} := fun i m k h h' => by
  have : cst P.t i m k = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨n, by omega⟩) ((if_pos (by simp only [Set.mem_setOf_eq] at h h' ⊢; omega)).trans (z _ rfl))
  rw [Pl.mul, dmul_zero_exp_eq_omul]
  ext a b
  rw [orderMul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by simp only [Matrix.single_apply]; split_ifs <;> simp_all

theorem bd_cont {T : Type} [TopologicalSpace T] {y : T → Bool → Mat n R} (h : ∀ s i k, IsCont Λ (y · s i k)) : ∀ i k, IsCont Λ fun g => bd (y g) i k :=
  all_emb fun s i => all_emb fun s' k => by simp only [bd_emb]; split; exacts [h s i k, .const 0]

def bdY (y : Bool → TriangularComponentFamily D n R) : TriangularComponentFamily D (n + n + 1) R := fun v g => bd (y · v g)

theorem par_bdY {y : Bool → TriangularComponentFamily D n R} (h : ∀ s, par (y s) = y s) : par (bdY y) = bdY y := by
  refine .trans ?_ (congrArg bdY (funext h))
  funext v g; simp only [par, bdY, bd_transpose]; split <;> rfl

variable (D a n b) in
abbrev zCut : Cond D.K := { Bases.zCond D a n b with cut := (Bases.zCond D a n b).cut ⊔ fun _ => {n} }

theorem At.free {𝔠 : Cond D.K} {v} {y : _ → Mat n R} (h : At 𝔠 v O Λ y) : At {} v O Λ y := ⟨h.tri, h.one, h.mul, h.cont, h.tors, nofun, nofun, nofun, nofun⟩

theorem flag_sum (le : b + 2 * D.b ≤ n) (z : ∀ j, j.1 = n → t j = 0) {y : Bool → TriangularComponentFamily D n R} (h : ∀ s v, At {} v O Λ (y s v))
    (h0 : ∀ v, At (RankInduction₂.blk D b) v O Λ (y false v)) (tie : ∀ v ∈ (Bases.zCond D a n b).tie, y true v = y false v) : Flag (zCut n D a b) O Λ t (bdY y) := by
  have cut (v g) : ∀ i k : Fin (n + n + 1 + 1), Across {n} i k → bdY y v g i k = 0 :=
    all_emb fun s i => all_emb fun s' k c => bd_emb.trans (if_neg (across_emb.1 c))
  have e : (n + n + 1) / 2 = n := by omega
  refine ⟨z, fun _ f => f.elim, fun v => ⟨fun g => mem_tri.2 (all_emb fun s i => all_emb fun s' k o => ?_), bd_one fun s => (h s v).one,
    fun _ _ => by simp only [bdY, bd_mul, (h _ v).mul], bd_cont fun s => (h s v).cont, fun g => all_emb fun s i m => by simp [bdY, (h s v).tors g i m],
    fun g => all_emb fun s i k w m => ?_, fun g i k c => cut v g i k (c.imp fun _ => And.imp_left (Or.resolve_left · id)), fun g i k _ c => cut v g i k (by rwa [e] at c), ?_⟩⟩
  · refine bd_emb.trans (ite_eq_right_iff.2 ?_)
    rintro rfl
    exact (h s v).tri g i k (by simpa only [Out, Fin.lt_def, emb_val, add_lt_add_iff_left] using o)
  · cases s <;> simp only [emb_val, cond, zero_add] at w
    · exact bd_emb.trans ((h0 v).wt g i k w m)
    · have : _ < b + (2 * D.b + 1) := (Option.ite_some_none_eq_some.1 w).1.2.2
      omega
  · rw [e]
    exact fun g i k m => show bd _ (emb false i) (emb false k) = bd _ (emb true i) (emb true k) by simp [tie v m]

theorem exists_sum {S} {P : Bool → Pl D Empty n R} (h : ∀ s, IsPlainSolution 0 D.F Λ S (P s)) (uj : ∀ s v, IsScaledMulUnit 0 (P s).t (P s).l ((P s).j v).y)
    (z : ∀ j, j.1 = n → t j = 0) (ht : ∀ s, blockParameter₂ (off n s) n t = (P s).t) (loc : IsPlainLocalData 0 D.F Λ (flag t (bdY fun s => ys (P s).toLoc)) Empty.elim)
    (u : ∀ v : TamePrime D.K, v.1 ∈ S.primes → IsUnit (vandermondeDiagonals t (bd fun s => (P s).r (frob v.1))).det ∧ ∀ s, IsUnit (vandermondeDiagonals (P s).t ((P s).r (frob v.1))).det) :
    ∃ x η, IsPlainSolution 0 D.F Λ S ⟨⟨flag t (bdY fun s => ys (P s).toLoc), x, η, fun v => ⟨bd fun s => ((P s).j v).y, 0⟩⟩, Empty.elim, fun g => bd fun s => (P s).r g⟩ := by
  have mul (x y) : scaledMul 0 t Empty.elim (bd x) (bd y) = bd fun s => (P s).mul 0 (x s) (y s) := by simp only [Pl.mul, dmul_zero_exp_eq_omul, blockDiag_twistedMul, ht]
  have st (g) {y : Bool → Mat n R} (u : ∀ s, IsScaledMulUnit 0 (P s).t (P s).l (y s)) : star D 0 t Empty.elim g (bd y) = bd fun s => star D 0 (P s).t (P s).l g (y s) := by
    by_cases m : g ∈ D.E.E
    · simp only [star_of_mem m]
    · exact isAssociativeExponents_zero.star_eq m (by rw [bd_transpose, mul]; exact bd_one fun s => isAssociativeExponents_zero.mul_star m (u s))
  have (v : TamePrime D.K) : ∃ η, (v.1 ∉ S.primes → η = 0) ∧ (bd fun s => (P s).r (tau v.1)) = 1 + orderPolyShift t η (bd fun s => (P s).r (frob v.1)) := by
    by_cases m : v.1 ∈ S.primes
    · refine (bd_chart (fun s j e => z j (ends_eq e)) (u v m).1 (by simpa only [ht] using (u v m).2) fun s => ⟨(P s).η v, ?_⟩).imp fun _ e => ⟨absurd m, e⟩
      simp only [(h s).chart, ht, Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, orderPolyShift]
    · exact ⟨0, fun _ => rfl, by simpa [orderPolyShift] using bd_one fun s => by simp [(h s).chart, (h s).η_zero v m]⟩
  choose η η0 ch using this
  refine ⟨fun g => ⟨bd fun s => (P s).r g, 0⟩, η, loc, fun g c => bd_one fun s => (h s).junk g c, fun g a k b => ?_, bd_cont fun s => (h s).cont,
    fun _ => rfl, fun g c => bd_one fun s => (h s).unr g c, fun v => ?_, η0, fun _ => rfl, fun v g => ?_, fun v m => ?_⟩ <;>
    dsimp only [Pl.mul, flag, bdY]
  · rw [st g fun s => (h s).unit_r isAssociativeExponents_zero k, mul]; exact congrArg bd (funext fun s => (h s).mul g a k b)
  · simp only [ch, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, orderPolyShift]
  · rw [mul, mul]; exact congrArg bd (funext fun s => (h s).frame v g)
  · rw [st _ fun s => uj s _, mul]; exact congrArg bd (funext fun s => (h s).j_link v m)
end ArtinAllFields.EF.LocalAtP.Lo
