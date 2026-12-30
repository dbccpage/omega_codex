import Gln.GaussianModel.AllRanks.MirrorAutomorphism.ResiduePrimeFieldModels
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangCurveFunctions
import Gln.GaussianModel.AllRanks.Heights.Matrix

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Polynomial Finset Matrix
open GaussianFoundations.Motives (Qbar)
noncomputable section

section
variable {σ : Scale} {R : (σ → Qbar) → Prop} [AllIntegers R] {k : Lin} [Tensor k] {𝓜 : Ordinary R k} {Q Q' : Width σ} {ι : σ → Type} {κ κ' : Type}
  [Fintype κ] [Fintype κ'] [∀ i, Fintype (ι i)] {d : σ → ℤ} {ω : σ → ℤ[X]} (P : Product 𝓜 Q' Q) (A : Space Q ι κ) (h : Fits Q' ω) (z : Killed 𝓜 d)

theorem remMatrix_mulVec {J : Type} [CommRing J] {n : ℕ} {m : ℤ[X]} (o : m.Monic) {g : J[X]} (l : g.degree < n) (d : m.map (Int.castRingHom J) ∣ g) :
    (remMatrix n m).map (↑) *ᵥ (fun j => g.coeff j) = 0 := by
  ext u
  have := congr(coeff $((modByMonic_eq_zero_iff_dvd (o.map _)).2 d) u)
  rw [← sum_coeff_smul l, ← modByMonicHom_apply, map_sum, finsetSum_coeff] at this
  refine (sum_congr rfl fun j _ => ?_).trans this
  rw [map_smul, modByMonicHom_apply, ← map_X (Int.castRingHom J), ← Polynomial.map_pow, ← map_modByMonic _ o]
  simp [remMatrix, mul_comm]

include z

theorem Product.act_cell_iff (b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) ℤ) (a x l) :
    P.fibre.act (fun i => (b i).map (↑)) (fun _ => P.cell A (.whole κ' Q) ω a x l) = 0 ↔
      ∀ᶠ s in P.samples A h d x, (b s.i).map (↑) *ᵥ (fun j => s.apply a (l, j)) = 0 := by
  classical
  let r i : Matrix (Fin (Q i)) (κ' × Fin (Q i)) ℤ := of fun j u => if u.1 = l then b i j u.2 else 0
  have e y : P.fibre.op (.whole κ' Q) (.block Q) (fun i => (r i).map (↑)) y () = P.fibre.act (fun i => (b i).map (↑)) (fun _ => y l) () := by
    have l' : Space.part (.whole κ' Q) (.block Q) (fun i => (r i).map (↑)) () = fun l' => if l' = l then fun i => (b i).map (↑) else fun _ => 0 := by
      ext l' i u v; by_cases l' = l <;> simp [Space.part, ite_and, r, *]
    rw [Acts.op_apply, l', Fintype.sum_eq_single l fun _ n => by simp [n]]; simp
  have c := P.cell_one h.monic (P.cell A (.whole κ' Q) ω a x) l
  simp only [P.cell_cell _ _ _ h, Matrix.one_mul] at c
  have : P.cell A (.block Q) ω (fun i => (r i).map C * a i) x = P.fibre.act (fun i => (b i).map (↑)) fun _ => P.cell A (.whole κ' Q) ω a x l := by
    funext _
    rw [← P.cell_cell _ (.whole κ' Q) _ h, P.cell_const _ _ h.monic, e]
    conv_rhs => rw [c]
    rw [rem_eq_act _ h.monic]
    exact congr($((commute_of_indep (On.indep (P.line.on_act (entries_int _)) (P.fibre.on_act (entries_int b)) P.disjoint)).eq) _ ())
  rw [← this, P.cell_eq_zero_iff _ _ h z]
  refine eventually_congr (.of_forall fun s => Eq.congr_left ?_)
  rw [Sample.apply, Matrix.map_mul, ← mulVec_mulVec, ← Sample.apply]
  ext j
  simp [mulVec, dotProduct, Fintype.sum_prod_type, r, apply_ite (aeval s.c)]

theorem Product.cell_mem_polys_iff [Q.Linear] {n v} (r : Q.Ratio n v) (a x l) : (fun _ => P.cell A (.whole κ' Q) ω a x l) ∈ P.fibre.polys Unit v ↔
    ∀ᶠ s in P.samples A h d x, ∀ j : Fin (Q s.i), n s.i ≤ j → s.apply a (l, j) = 0 := by
  let b i : Matrix (Fin (Q i)) (Fin (Q i)) ℤ := diagonal fun j => if n i ≤ j then 1 else 0
  have : P.fibre.act (fun i => (b i).map (↑)) = 1 - P.fibre.cut Unit v := by
    rw [← P.fibre.rem_X_pow r, Acts.rem, oper_unit, eq_sub_iff_add_eq, ← P.fibre.act_add (entries_int b) ((IsOper.cut n).entries Width.Linear.short),
      ← P.fibre.act_one]
    refine congrArg _ ?_
    ext i u j
    simp only [Matrix.add_apply, map_apply, operMatrix, of_apply, coeff_modByMonic_X_pow, b, diagonal_apply, one_apply, coeff_X_pow, Fin.val_inj]
    split_ifs <;> first | omega | simp
  have e := P.act_cell_iff A h z b a x l
  rw [this, Lin.Map.sub_apply, sub_eq_zero, eq_comm, Lin.Map.one_apply, ← Acts.mem_polys] at e
  simp [e, b, funext_iff, mulVec_diagonal]

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {Q Q' : Width (deepScale τ p)} {𝕜 : Residue W p} {γ ψ : ZMod p → ℝ}
  {o : ZMod p × ZMod p → ℝ} {v θ κ : ℝ} {β : Type}

variable (Q) in
def jetMatrix (f : β → ZMod p × ZMod p) (i) : Matrix (β × Fin (Q i)) (ZMod p × Fin (Q i)) ℤ[X] := of fun r u =>
  (branch p (depth i + Q i) (f r.1).1.val (f r.1).2.val (C X : ℤ[X][X]) X ^ u.1.val * ((((f r.1).1.val : ℤ) : ℤ[X][X]) + X) ^ u.2.1).coeff r.2

theorem apply_jetMatrix (s : Sample fun i => ZMod p × Fin (Q i)) (f : β → _) (r) :
    s.apply (jetMatrix Q f) r = (taylorAt (depth s.i) s.c s.f (f r.1).1.val (f r.1).2).coeff r.2 := by
  rw [taylorAt, finsetSum_coeff]
  refine sum_congr rfl fun u _ => ?_
  rw [coeff_C_mul, mul_comm (s.f u)]
  refine congrArg (· * _) ((coeff_map (aeval (R := ℤ) s.c).toRingHom _).symm.trans (congrArg (coeff · _) ?_))
  rw [← coe_mapRingHom]
  simp only [map_mul, map_pow, map_branch, map_add, map_intCast]
  simp

theorem dvd_coeff_jetMatrix (f : β → _) {i r u m} (h : p + p * (depth i + r.2.1) < m) : ((p : ℕ) ^ depth i : ℤ) ∣ (jetMatrix Q f i r u).coeff m := by
  let A := ZMod (p ^ depth i)
  have t := tame_mul (tame_pow (branch_mem_tame (n := depth i + Q i) (a := (f r.1).1.val) (k := (f r.1).2.val) (c := (C X : A[X][X])) (δ := X) p.2) u.1.val)
    (tame_pow (add_mem (intCast_mem_tame (e := 0) (f r.1).1.val) var_mem_tame) u.2)
  have := coeff_eq_zero_of_natDegree_lt ((natDegree_coeff_of_tame (D := depth i) (by exact_mod_cast ZMod.natCast_self (p ^ depth i))
    (tame_mono t (e' := p) (by simpa using u.1.val_le)) r.2).trans_lt h)
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine Eq.trans ?_ this
  rw [← eq_intCast (Int.castRingHom A), ← coeff_map, ← coe_mapRingHom, jetMatrix, of_apply, ← coeff_map, ← coe_mapRingHom]
  simp only [map_mul, map_pow, map_branch, map_add, map_intCast]
  simp

variable (Q) in
abbrev JetIndex (o : β → ℝ) (i) := {r : β × Fin (Q i) // r.2 < Q.len (o r.1) i}

variable (Q) in
def jetSpace (o : β → ℝ) : Space Q (JetIndex Q o) β := (Space.whole β Q).comap (fun _ => Subtype.val) (.of_forall fun _ => Subtype.val_injective)

variable (Q) in
def jets (o : ZMod p × ZMod p → ℝ) (i) : Matrix (JetIndex Q o i) (ZMod p × Fin (Q i)) ℤ[X] := (jetMatrix Q id i).submatrix Subtype.val id

namespace Product
variable (P : Product 𝕜.ordinary Q' Q)

def space (γ : ZMod p → ℝ) (v : ℝ) : 𝕜.k.Sub (ZMod p) := (P.line.polys Unit (∑ c, γ c) ⊓ P.fibre.polys Unit v).pow _

def kernel (γ : ZMod p → ℝ) (v : ℝ) (o : ZMod p × ZMod p → ℝ) : 𝕜.k.Sub (ZMod p) :=
  P.space γ v ⊓ (P.cell (.whole _ Q) (jetSpace Q o) (equation Q' γ) (jets Q o)).ker

def split (γ : ZMod p → ℝ) : 𝕜.k.Map (ZMod p) (ZMod p) := P.cell (.whole _ Q) (.whole _ Q) (equation Q' γ) (jetMatrix Q (0, ·))

variable [Q.Linear] [Q'.Linear] (z : 0 ≤ γ) (l : ∑ c, γ c ≤ 1) {x : ZMod p → 𝕜.k.M}

include z in
theorem cell_one_eq (m : x ∈ P.space γ v) : P.cell (.whole _ Q) (.whole _ Q) (equation Q' γ) (fun _ => 1) x = x := funext fun j => by
  rw [P.cell_one monic_equation, P.line.rem_of_mem (isMonic_equation z) (Lin.Sub.mem_inf.1 (Lin.Sub.mem_pow.1 m j)).1]

include z l in
theorem split_mem_line (x k) : (fun _ => P.split γ x k) ∈ P.line.polys Unit (∑ c, γ c) := by
  have c := P.cell_one (monic_equation (Q := Q') (o := γ)) (P.split γ x) k
  simp only [split, P.cell_cell _ _ _ (fits z l), Matrix.one_mul] at c
  rw [split, c]
  exact P.line.rem_mem_polys (isMonic_equation z) _

variable (pos : 0 < Q.scale) (thin : ∀ c, γ c * Q'.scale < θ * Q.scale) (lo : θ ≤ v) (hi : v ≤ 1)
include z l pos thin lo hi

theorem samples_thin (m : x ∈ P.space γ (v - θ)) : ∀ᶠ s in P.samples (.whole _ Q) (fits z l) (fun i => (p : ℕ) ^ depth i) x,
    ((p : ℕ) : s.J) ^ depth s.i = 0 ∧ ((s.c - s.c ^ (p : ℕ)) ^ Q.len θ s.i = 0 ∧ IsNilpotent (∏ c with 0 < γ c, (s.c - ((c.val : ℤ) : s.J)))) ∧
      ∀ k, (taylorAt (depth s.i) s.c s.f 0 k).degree < Q.len v s.i := by
  have t : 0 < θ := pos_of_mul_pos_left ((mul_nonneg (z 0) Q'.scale_nonneg).trans_lt (thin 0)) pos.le
  have a c := Q.le_len (t := θ) (ratio_of_N pos (Width.ratio_add _ ratio_depth (Q'.ratio_N (Q'.ratio_len (z c))))) (by simpa [div_lt_iff₀ pos] using thin c)
  have b k := (P.cell_mem_polys_iff (.whole _ Q) (fits z l) (killed 𝕜) (Q.ratio_len (sub_nonneg.2 lo)) (fun _ => 1) x k).1
    (by rw [P.cell_one_eq z m]; exact (Lin.Sub.mem_pow.1 m k).2)
  filter_upwards [P.eventually_samples _ _ (eventually_all.2 a), eventually_all.2 b] with s ⟨a, d, e⟩ b
  push_cast at d
  have n := cell_nilpotent (c := s.c) (S := {c | 0 < γ c}) (s := fun c : ZMod p => c.val) d (by intro; simp) (by
    rw [← e, equation, map_prod, prod_filter]
    refine prod_congr rfl fun c _ => ?_
    split_ifs with h
    exacts [by simp [-ZMod.natCast_val], by simp [Q'.len_of_nonpos (not_lt.1 h)]]) fun c _ => a c
  refine ⟨d, n, fun k => (degree_taylorAt (n := Q.len (v - θ) s.i) n.1 (fun u h => by simpa [Sample.apply] using b u.1 u.2 h) k).trans_le ?_⟩
  exact Nat.cast_le.2 (by simpa using Q.len_add_le t.le (sub_nonneg.2 lo) s.i)

theorem split_injective (m : x ∈ P.space γ (v - θ)) (e : P.split γ x = 0) : x = 0 := by
  rw [← P.cell_one_eq z m, P.cell_eq_zero_iff _ _ (fits z l) (killed 𝕜)]
  filter_upwards [P.samples_thin z l pos thin lo hi m, (P.cell_eq_zero_iff _ _ (fits z l) (killed 𝕜)).1 e] with s ⟨d, n, b⟩ e
  rw [Sample.apply, eq_zero_of_taylorAt d n.1 (f := s.f) fun k => ?_, mulVec_zero]
  rw [← sum_coeff_smul (n := Q s.i) ((b k).trans_le (Nat.cast_le.2 ((Q.len_mono hi _).trans (by simp [Width.len]))))]
  refine sum_eq_zero fun j _ => ?_
  simpa [apply_jetMatrix] using congr($e (k, j) • (X ^ j.1 : s.J[X]))

theorem split_mem (m : x ∈ P.kernel γ (v - θ) o) {k} (one : ψ ≤ 1) (h : ∀ j c, 0 < γ c → ψ j ≤ o (j, k + c * j)) :
    (fun _ => P.split γ x k) ∈ P.fibre.residueOrderPolys v ψ := by
  have t : 0 < θ := pos_of_mul_pos_left ((mul_nonneg (z 0) Q'.scale_nonneg).trans_lt (thin 0)) pos.le
  have le {t} (h : t ≤ 1) i : Q.len t i ≤ Q i := (Q.len_mono h _).trans (by simp [Width.len])
  rw [Ordinary.Frame.residueOrderPolys, Acts.model, Acts.mem_multiples_iff, ← map_equation, rem_eq_act _ monic_equation, split,
    P.act_cell_iff _ (fits z l) (killed 𝕜), P.cell_mem_polys_iff _ (fits z l) (killed 𝕜) (Q.ratio_len (t.le.trans lo)), ← eventually_and]
  filter_upwards [P.samples_thin z l pos thin lo hi m.1, (P.cell_eq_zero_iff _ _ (fits z l) (killed 𝕜)).1
    (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 (Lin.Sub.mem_inf.1 m).2))] with s ⟨d, n, b⟩ e
  simp only [apply_jetMatrix, ZMod.val_zero, Nat.cast_zero]
  refine ⟨fun j u => coeff_eq_zero_of_degree_lt ((b k).trans_le (Nat.cast_le.2 u)),
    remMatrix_mulVec (monic_equation _) ((b k).trans_le (Nat.cast_le.2 (le hi _))) ?_⟩
  simp only [equation, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eq_intCast (Int.castRingHom _)]
  refine Fintype.prod_dvd_of_coprime (fun i j ne => (isCoprime_X_sub_C_of_isUnit_sub ?_).pow) fun j => ?_
  · rw [← Int.cast_sub]; exact isUnit_intCast ⟨_, d⟩ (by simpa [sub_eq_zero])
  refine dvd_taylorAt d (by intro; simp) n (le (lo.trans hi) _) (le (one j) _) fun c m => X_pow_dvd_iff.2 fun u lt => ?_
  have := (apply_jetMatrix s id ((j, k + c * j), ⟨u, lt.trans_le (le (one j) _)⟩)).symm.trans
    congr($e ⟨((j, k + c * j), ⟨u, lt.trans_le (le (one j) _)⟩), lt.trans_le (Q.len_mono (h j c (by simpa using m)) _)⟩)
  simpa using this

end Product
end
end Grand.Mirror
