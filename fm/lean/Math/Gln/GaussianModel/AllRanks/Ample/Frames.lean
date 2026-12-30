import Gln.GaussianModel.AllRanks.Ample.Cells
noncomputable section
namespace Grand.Ample.Inner
open Limit Tube Entry Matrix
variable {n j : ℕ}

section
variable {N : Window} {ℓ M : ℝ} {f : FramedBall n N j} {a : Fin n → f.Atom} {c : Matrix (Fin n) (Fin n) (ZMod N.size)} {F : Coord n → ℝ}

def mat (a : Fin n → f.Atom) : Matrix (Fin j) (Fin n) ℤ := .of fun i k => (a k).1 i

theorem fst_comb (a : Fin n → f.Atom) (m : Fin n → ℤ) : (∑ k, m k • a k).1 = mat a *ᵥ m := by
  ext i; simp [Prod.fst_sum, mat, mulVec, dotProduct, mul_comm]

def view (a : Fin n → f.Atom) : Coord n := .mk (f.g * ofInt (mat a)) ((ofInt (mat a))ᵀ * f.q * ofInt (mat a)) f.q'

theorem view_valid (a : Fin n → f.Atom) : (view a).Valid :=
  ⟨by simpa [view] using f.q_nonneg.conjTranspose_mul_mul_same (ofInt (mat a)), by simpa [view] using f.q'_nonneg⟩

theorem view_bounds (h : (view a).HeightLE M) (v) :
    v ⬝ᵥ v ≤ M * quad (gram f) (ofInt (mat a) *ᵥ v) ∧ quad (gram f) (ofInt (mat a) *ᵥ v) ≤ 2 * M ^ 2 * (v ⬝ᵥ v) := by
  simpa only [view, Coord.q_mk, Coord.g_mk, quad_conj, quad_gram_eq, mulVec_mulVec] using And.intro (h.le_length v) (h.length_le v)

theorem len_comb (h : (view a).HeightLE M) {m} {b : f.Atom} (e : b.1 = mat a *ᵥ m) : len f b ≤ 2 * M ^ 2 * (pt m ⬝ᵥ pt m) := by
  grw [len_le, e, ← ofInt_mulVec, (view_bounds h _).2]

theorem len_of_view (h : (view a).HeightLE M) (k) : len f (a k) ≤ 2 * M ^ 2 := by
  simpa using len_comb h (m := Pi.single k 1) (b := a k) (by ext; simp [mat])

theorem rank_of_view (h : (view a).HeightLE M) : j = n := f.rank_le.antisymm <| by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (ofInt (mat a)).mulVecLin) <| (injective_iff_map_eq_zero _).2 fun v (e : _ *ᵥ v = 0) =>
    dotProduct_self_eq_zero.1 (le_antisymm (by simpa [e] using (view_bounds h v).1) (dot_nonneg v))

def read (ℓ : ℝ) (c : Matrix (Fin n) (Fin n) (ZMod N.size)) (B : AtomicBall n N) : Coord n :=
  .mk (.of fun k l => N.den * cellSum ℓ (fun u _ => u k) (c.col l) B) (.of fun k l => N.den ^ 2 / 2 *
    (cellSum ℓ (fun _ b => b) (c.col k + c.col l) B - cellSum ℓ (fun _ b => b) (c.col k) B - cellSum ℓ (fun _ b => b) (c.col l) B)) B.q'

theorem Apart.read (h : Apart (2 * ℓ) f.ball) (p : 0 < ℓ) (e : ∀ k, (f.addr (a k)).2 = c.col k) (l : ∀ k, 4 * len f (a k) ≤ ℓ) : read ℓ c f.ball = view a := by
  have one (k) := h.cellSum p (e k) (by linarith [l k])
  have two (k m) := h.cellSum p (a := a k + a m) (c := c.col k + c.col m) (by rw [map_add, Prod.snd_add, e, e]) (by linarith [l k, l m, len_add_le f (a k) (a m)])
  have := one_le_den N
  simp only [Inner.read, view, one, two]; congr 1 <;> ext k m
  · simp only [of_apply, FramedBall.addr_fst, FramedBall.coord_eq_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_inv_cancel_left₀ (by positivity) _
  have := quad_add_smul f.q_nonneg.1 (f.coord (a k)) (f.coord (a m)) 1
  rw [one_smul, ← map_add] at this
  rw [of_apply, show f.quad = quad f.q from rfl, this, Matrix.mul_assoc]
  change _ = (fun i => ((a k).1 i : ℝ)) ⬝ᵥ f.q *ᵥ fun i => ((a m).1 i : ℝ)
  simp only [FramedBall.coord_eq_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp; ring

open Classical in
def outside (M : ℝ) (c : Matrix (Fin n) (Fin n) (ZMod N.size)) (d : N.Cell n) (T : AddSubgroup (N.Cell n)) : ℝ :=
  if ∃ m, pt m ⬝ᵥ pt m ≤ 4 * M ^ 6 ∧ d - ∑ k, m k • c.col k ∈ T then 0 else 1

def generate (M : ℝ) (c : Matrix (Fin n) (Fin n) (ZMod N.size)) (B : AtomicBall n N) : ℝ :=
  hat (2 * ∑ d, outside M c d B.tors * cellSum (2 * M ^ 3) 1 d B)

theorem cell_comb (e : ∀ k, (f.addr (a k)).2 = c.col k) (m : Fin n → ℤ) : (f.addr (∑ k, m k • a k)).2 = ∑ k, m k • c.col k := by
  simp only [map_sum, map_zsmul, Prod.snd_sum, Prod.smul_snd, e]

theorem generate_eq_one (hd : N.den ≤ M) (e : ∀ k, (f.addr (a k)).2 = c.col k) (H : (view a).HeightLE M) (s : (mat a).mulVec.Surjective) :
    generate M c f.ball = 1 := by
  have := H.pos
  refine (congrArg hat (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => ?_)))).trans hat_zero
  obtain ⟨b, rfl, l⟩ := exists_of_cellSum (by positivity) ne
  obtain ⟨m, k⟩ := s b.1
  refine ite_eq_left ⟨m, ?_, ?_⟩
  · grw [(view_bounds H _).1, ofInt_mulVec, k, ← den_mul_len, l, hd]; linarith
  · rw [← cell_comb e, ← Prod.snd_sub, ← map_sub]; exact cell_mem_tors (by rw [Prod.fst_sub, fst_comb, k, sub_self])

theorem Apart.surjective (h : Apart (8 * M ^ 8) f.ball) (hn : n ≤ M) (e : ∀ k, (f.addr (a k)).2 = c.col k) (H : (view a).HeightLE M)
    (g : generate M c f.ball ≠ 0) : (mat a).mulVec.Surjective := fun t => by
  have := H.pos
  have p3 : 2 * (2 * M ^ 3) ≤ 8 * M ^ 8 := by linarith [pow_le_pow_right₀ H.one_le (show 3 ≤ 8 by simp), pow_pos this 8]
  have short (b : f.Atom) (l : len f b ≤ 2 * M ^ 3) : ∃ m, mat a *ᵥ m = b.1 := by
    obtain ⟨m, k, T⟩ : ∃ m, pt m ⬝ᵥ pt m ≤ 4 * M ^ 6 ∧ (f.addr b).2 - ∑ k, m k • c.col k ∈ f.ball.tors := of_not_not fun k =>
      g (hat_eq_zero (le_mul_of_one_le_right zero_le_two (le_trans (by rw [outside, ite_eq_right k, (h.mono p3).cellSum (by positivity) rfl l]; simp)
        (Finset.single_le_sum (fun d _ => mul_nonneg (by unfold outside; positivity) (count_nonneg ..)) (Finset.mem_univ (f.addr b).2)))))
    have E : (∑ k, m k • a k + ((0, ⟨_, T⟩) : f.Atom)).1 = mat a *ᵥ m := (add_zero _).trans (fst_comb a m)
    exact ⟨m, E.symm.trans (congrArg _ (h.eq (by grw [len_comb H E, k]; linarith) (by linarith [len_nonneg f b])
      (by rw [map_add, Prod.snd_add, cell_comb e, cell_tors, add_sub_cancel])))⟩
  obtain rfl := rank_of_view H
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := (ofInt (mat a)).mulVecLin) ((injective_iff_map_eq_zero _).2 fun v (e : _ *ᵥ v = 0) =>
    dotProduct_self_eq_zero.1 (le_antisymm (by simpa [e] using (view_bounds H v).1) (dot_nonneg v))) (pt t)
  obtain ⟨m, k⟩ := short (t - mat a *ᵥ (⌊v ·⌋), 0) <| by
    have e : pt (t - mat a *ᵥ (⌊v ·⌋)) = ofInt (mat a) *ᵥ (Int.fract <| v ·) := by rw [pt_sub, ← hv, ← ofInt_mulVec, mulVecLin_apply, ← mulVec_sub]; rfl
    have l : (Int.fract <| v ·) ⬝ᵥ (Int.fract <| v ·) ≤ M :=
      (Finset.sum_le_sum (g := 1) fun i _ => (mul_le_of_le_one_left (Int.fract_nonneg _) (Int.fract_lt_one _).le).trans (Int.fract_lt_one _).le).trans (by simpa)
    grw [len_le, e, (view_bounds H _).2, l]; linarith
  exact ⟨m + (⌊v ·⌋), by rw [mulVec_add, k, sub_add_cancel]⟩

def frameTerm (M : ℝ) (c : Matrix (Fin n) (Fin n) (ZMod N.size)) (B : AtomicBall n N) : Coord n :=
  (∏ k, cellSum (4 * M ^ 2) 1 (c.col k) B) • read (32 * M ^ 2) c B

theorem Apart.valid {B : AtomicBall n N} (h : Apart (64 * M ^ 2) B) (p : 0 < M) (c) : (frameTerm M c B).Valid := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have l := Finset.prod_nonneg (s := .univ) fun k _ => count_nonneg (4 * M ^ 2) (c.col k) f.ball
  rcases l.eq_or_lt' with e | e
  · constructor <;> simp only [frameTerm, Coord.q_smul, Coord.q'_smul] <;> simp only [e, zero_smul, PosSemidef.zero]
  choose a ha la using fun k => exists_of_cellSum (by positivity) (Finset.prod_ne_zero_iff.1 e.ne' k (Finset.mem_univ _))
  rw [frameTerm, (h.mono (by linarith)).read (by positivity) ha fun k => by linarith [la k]]
  exact ⟨by simpa using (view_valid a).q.smul l, by simpa using (view_valid a).q'.smul l⟩

theorem exists_atoms {f : FramedBall n N n} {γ} : (f.datum.turn γ).atoms = (⟨f.tors, c⟩ : Datum n N).atoms ↔
    ∃ a : Fin n → f.Atom, mat a = γ.1 ∧ ∀ k, (f.addr (a k)).2 = c.col k := by
  rw [eq_comm, Datum.atoms_eq_iff]
  refine ⟨fun h => ⟨fun k => (γ.1.col k, ⟨_, h.2 k⟩), rfl, fun k => add_sub_cancel _ (c.col k)⟩, fun ⟨a, e, h⟩ => ⟨rfl, fun k => ?_⟩⟩
  change _ ∈ f.tors
  convert (a k).2.2 using 1
  rw [eq_sub_of_add_eq' (h k), Datum.turn, ← e]; rfl

theorem view_eq {f : FramedBall n N n} {a : Fin n → f.Atom} {γ} (e : mat a = γ.1) : view a = f.coords.act γ := by simp [view, Coord.act, e]

theorem Apart.unique {f : FramedBall n N n} (h : Apart (2 * M ^ 2) f.ball) (hF : ∀ x : Coord n, x.Valid → F x ≠ 0 → x.HeightLE M) (c) [DecidableEq (AddSubgroup ((Fin n → ℤ) × N.Cell n))] :
    (Function.support fun γ => if (f.datum.turn γ).atoms = (⟨f.tors, c⟩ : Datum n N).atoms then F (f.coords.act γ) else 0).Subsingleton := by
  intro γ u δ v
  simp only [Function.mem_support, ite_ne_right_iff, exists_atoms] at u v
  obtain ⟨⟨a, e, ha⟩, u⟩ := u
  obtain ⟨⟨b, e', hb⟩, v⟩ := v
  exact Units.ext (e.symm.trans (e' ▸ congrArg mat (funext fun k => h.eq (len_of_view (hF _ (view_valid a) (view_eq e ▸ u)) k)
    (len_of_view (hF _ (view_valid b) (view_eq e' ▸ v)) k) ((ha k).trans (hb k).symm))))

theorem Apart.sum_eq {B : AtomicBall n N} (h : Apart (64 * M ^ 8) B) (hd : N.den ≤ M) (hn : n ≤ M) (hF : ∀ x : Coord n, x.Valid → F x ≠ 0 → x.HeightLE M) (c) :
    (∏ k, Inner.cellSum (2 * M ^ 2) 1 (Matrix.col c k) B) * (F (frameTerm M c B) * generate M c B) = Datum.sum ⟨B.tors, c⟩ F B := by
  classical
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  have M1 := (one_le_den N).trans hd
  have p : 0 < M ^ 2 := by positivity
  have p2 := pow_le_pow_right₀ M1 (show 2 ≤ 8 by simp)
  have term {a : Fin n → f.Atom} (e : ∀ k, (f.addr (a k)).2 = c.col k) (l : ∀ k, len f (a k) ≤ 4 * M ^ 2) : frameTerm M c f.ball = view a := by
    rw [frameTerm, (h.mono (by linarith)).read (by positivity) e fun k => by linarith [l k],
      Finset.prod_eq_one fun k _ => (h.mono (by linarith)).cellSum (by positivity) (e k) (l k) 1, one_smul]
  by_cases K : ∃ a : Fin n → f.Atom, (∀ k, (f.addr (a k)).2 = c.col k) ∧ F (view a) ≠ 0 ∧ (mat a).mulVec.Surjective
  · obtain ⟨a, e, ne, s⟩ := K
    have H := hF _ (view_valid a) ne
    obtain rfl := rank_of_view H
    obtain ⟨γ, g⟩ := mulVec_surjective_iff_isUnit.1 s
    have k := exists_atoms.2 ⟨a, g.symm, e⟩
    rw [Finset.prod_eq_one fun k _ => (h.mono (by linarith)).cellSum (by positivity) (e k) (len_of_view H k) 1, term e fun k => by linarith [len_of_view H k],
      generate_eq_one hd e H s, Datum.sum_ball, AtomicBall.tors_ball, finsum_eq_single _ γ fun δ => not_imp_comm.1 fun u =>
        (h.mono (by linarith)).unique hF c u (by simpa [k, view_eq g.symm] using ne)]
    simp [k, view_eq g.symm]
  refine (of_not_not fun ne => K ?_ : _ = (0 : ℝ)).trans (of_not_not fun ne => K ?_ : _ = (0 : ℝ)).symm
  · choose a e l using fun k => exists_of_cellSum (by positivity) (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ne) k (Finset.mem_univ _))
    rw [term e fun k => by linarith [l k]] at ne
    obtain ⟨u, v⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ne)
    exact ⟨a, e, u, (h.mono (by linarith)).surjective hn e (hF _ (view_valid a) u) v⟩
  obtain rfl : j = n := of_not_not fun k => ne (Datum.sum_of_rank _ F k)
  rw [Datum.sum_ball] at ne
  obtain ⟨γ, k⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ne)
  obtain ⟨k, u⟩ := ite_ne_right_iff.1 k
  obtain ⟨a, g, e⟩ := exists_atoms.1 k
  exact ⟨a, e, view_eq g ▸ u, mulVec_surjective_iff_isUnit.2 ⟨γ, g.symm⟩⟩
end

variable {ι X : Type} {R ε M b : ι → ℝ} {T : ι → Set X} {N : ι → Window} {A : Alg R ε T} {B : ∀ i, X → AtomicBall n (N i)}

theorem Record.frame (h : Record A (fun i => 64 * M i ^ 8) B) (hd : ∀ i, (N i).den ≤ M i) (hn : ∀ i, n ≤ M i) (hb : Bounded R b) (le : ∀ i, b i ≤ M i)
    {F : ι → Coord n → ℝ} (hF : ∀ i, OnFrames (b i) (F i)) (c : ∀ i, Matrix (Fin n) (Fin n) (ZMod (N i).size)) :
    A.Mem fun i x => Datum.sum ⟨(B i x).tors, c i⟩ (F i) (B i x) := by
  have M1 (i) := (one_le_den (N i)).trans (hd i)
  have den : Bounded R fun i => ((N i).den : ℝ) := h.size.of_nonneg (by simp) fun i => den_le_size _
  have cell (a : ℝ) (k : ℕ) (H : 1 ≤ a ∧ a ≤ 32 ∧ k ≤ 8) {g} (hg : Smooth R fun _ u b _ => g u b) (c : ∀ i, (N i).Cell n) :
      A.Mem fun i x => Inner.cellSum (a * M i ^ k) g (c i) (B i x) :=
    have l (i) := one_le_mul_of_one_le_of_one_le H.1 (one_le_pow₀ (n := k) (M1 i))
    h.cellSum (fun i => one_pos.trans_le (l i)) (.inv_of_le one_pos l) (fun i => by nlinarith [pow_le_pow_right₀ (M1 i) H.2.2, one_le_pow₀ (n := k) (M1 i)]) hg c
  have count (a k H) := cell a k H (g := 1) fun _ _ _ _ _ _ _ _ => .const (.const 1)
  have Q := cell 32 2 (by norm_num) (g := fun _ b => b) fun _ _ _ _ _ _ _ a => a.quad
  have V : A.Vec fun i x => frameTerm (M i) (c i) (B i x) := .of_equiv Coord.entries.toLinearEquiv fun ⟨m, k, l⟩ => by
    refine (Alg.Mem.finprod fun k => count 4 2 (by norm_num) fun i => (c i).col k).mul (g := fun i x => Coord.entries (read (32 * M i ^ 2) (c i) (B i x)) (m, k, l)) ?_
    fin_cases m
    · exact (cell 32 2 (by norm_num) (g := fun u _ => u k) (fun _ _ _ _ _ _ _ a => a.addr k) fun i => (c i).col l).smul den
    · exact (((Q fun i => (c i).col k + (c i).col l).sub (Q fun i => (c i).col k)).sub (Q fun i => (c i).col l)).smul ((den.pow 2).div_const 2)
    · exact h.blur k l
  refine ((Alg.Mem.finprod fun k => count 2 2 (by norm_num) fun i => (c i).col k).mul ((V.comp (D := fun _ => {x | x.Valid}) (fun i _ => (hF i).smooth)
    (fun _ x u y v s t a b _ => ⟨by simpa using (u.q.smul a).add (v.q.smul b), by simpa using (u.q'.smul a).add (v.q'.smul b)⟩)
    (fun i x m => ((h.apart i x m).mono (by have := M1 i; gcongr; simp)).valid (by linarith [M1 i]) _) hb fun i k l _ v => (hF i).le v k l).mul
    ((Alg.Mem.sum (m := fun i d x => outside (M i) (c i) d (B i x).tors * Inner.cellSum (2 * M i ^ 3) 1 d (B i x)) h.card fun d =>
      (h.tors (fun i => by linarith [one_le_pow₀ (n := 8) (M1 i)]) _ (.const 1) fun i _ => ?_).mul (count 2 3 (by norm_num) d)).smul (.const 2)).hat)).congr
    fun i x m => (h.apart i x m).sum_eq (hd i) (hn i) (fun _ v e => ((hF i).height v e).mono (le i)) _
  unfold outside; split_ifs <;> simp
end Grand.Ample.Inner
