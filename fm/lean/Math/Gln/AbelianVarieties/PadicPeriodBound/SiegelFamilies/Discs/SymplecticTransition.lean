import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.TowerPoint

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
  {io : ℂ →+* ℂ_[p]} {z w s : Fin n → ℂ} {x x' : Fin n → ℂ_[p]}

variable (Φ io) in
def G0 (z : Fin n → ℂ) : Prop := z ∈ Φ.T ∧ ¬p ∣ Φ.b ∧ (∀ i, ‖io (Φ.y z i)‖ ≤ 1) ∧ ‖io (MvPolynomial.aeval (Φ.y z) Φ.d)‖ = 1
theorem g0 (hz : z ∈ Φ.T) (h : Φ.Good io z) : G0 Φ io z := ⟨hz, h.1, h.2.1, h.2.2.1⟩
variable (Φ K io) in
def MemDiscOf (z w : Fin n → ℂ) : Prop := z ∈ Φ.T ∧ ∀ G : Fn n, (fun τ : Φ.T => G τ) ∈ RegK Φ K → ‖io (G z) - io (G w)‖ < 1
theorem MemDiscOf.rfl (hw : w ∈ Φ.T) : MemDiscOf Φ K io w w := ⟨hw, fun _ _ => by simp⟩
theorem MemDiscOf.symm (hw : w ∈ Φ.T) (c : MemDiscOf Φ K io z w) : MemDiscOf Φ K io w z := ⟨hw, fun G k => (norm_sub_rev _ _).trans_lt (c.2 G k)⟩
theorem MemDiscOf.trans (c : MemDiscOf Φ K io z s) (d : MemDiscOf Φ K io s w) : MemDiscOf Φ K io z w := ⟨c.1, fun G k => near_trans (c.2 G k) (d.2 G k)⟩
theorem MemDiscOf.near (c : MemDiscOf Φ K io z w) (hx : Φ.Near io w x) : Φ.Near io z x := fun i =>
  near_trans (hx i) ((norm_sub_rev _ _).trans_lt (c.2 (fun τ => Φ.y τ i) (pol_le (coordinate_mem_polynomialSubring i))))
theorem near_self : Φ.Near io w (io ∘ Φ.y w) := fun i => by simp
def ball (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := by simp
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem le_of_near {a b : ℂ_[p]} (h : ‖a - b‖ < 1) (k : ‖b‖ ≤ 1) : ‖a‖ ≤ 1 := sub_add_cancel a b ▸ (ball p).add_mem h.le k
theorem nb {b : ℕ} (h : ¬p ∣ b) : ‖(b : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
theorem n_int {c : ℂ} (h : IsIntegral ℤ c) : ‖io c‖ ≤ 1 := int_norm io (fun r : ℤ => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] r) h
theorem G0.near (h : G0 Φ io w) (hz : z ∈ Φ.T) (k : Φ.Near io z (io ∘ Φ.y w)) : G0 Φ io z := by
  have y : ∀ i, ‖io (Φ.y z i)‖ ≤ 1 := fun i => le_of_near ((norm_sub_rev _ _).trans_lt (k i)) (h.2.2.1 i)
  have ob : IntegersAwayFrom₂ K₀ Φ.b ≤ (ball p).comap io := Subring.closure_le.2 (by
    rintro c (rfl | hc)
    · change ‖io _‖ ≤ 1
      rw [map_inv₀, norm_inv, map_natCast, nb h.2.1, inv_one]
    · exact n_int hc.2)
  have : ∀ P : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b), ‖io (MvPolynomial.aeval (Φ.y w) P)‖ ≤ 1 ∧ ‖io (MvPolynomial.aeval (Φ.y w) P) - io (MvPolynomial.aeval (Φ.y z) P)‖ < 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C, sub_self, norm_zero]; exact ⟨ob a.2, one_pos⟩
    | add P Q a b =>
      simp only [map_add, add_sub_add_comm]
      exact ⟨(ball p).add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a.2 b.2)⟩
    | mul_X P i a =>
      simp only [map_mul, MvPolynomial.aeval_X]
      refine ⟨(ball p).mul_mem a.1 (h.2.2.1 i), near_trans (b := io (MvPolynomial.aeval (Φ.y w) P) * io (Φ.y z i)) ?_ ?_⟩
      · rw [← mul_sub, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right a.1 (norm_nonneg _) (k i)
      · rw [← sub_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a.2 (y i)
  refine ⟨hz, h.2.1, y, le_antisymm (le_of_near ((norm_sub_rev _ _).trans_lt (this _).2) (this _).1) (not_lt.1 fun a => ?_)⟩
  have b := near_trans (this Φ.d).2 (c := 0) (by rwa [sub_zero])
  rw [sub_zero, h.2.2.2] at b
  exact b.false
theorem MemDiscOf.g0 (c : MemDiscOf Φ K io z w) (h : G0 Φ io w) : G0 Φ io z := h.near c.1 (c.near near_self)

variable (h : LG.Std Φ K l)
include h
theorem val_self (hw : w ∈ Φ.T) : Φ.val io w (io ∘ Φ.y w) = fun G => io (G w) := funext fun G => by
  rw [Raw.val, tsum_eq_single 0 fun d hd => by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi))]
  rw [← ser_res h.fam G hw]
  simpa using congrArg io (LG.ser_const h.fam ⟨w, hw⟩ fun τ => G τ)
theorem G0.int (hg : G0 Φ io z) {f : BaseFunction Φ} (hf : IsIntegral (RegK Φ K) f) : ‖io (f ⟨z, hg.1⟩)‖ ≤ 1 := by
  let φ : BaseFunction Φ →+* ℂ_[p] := io.comp (Pi.evalRingHom _ ⟨z, hg.1⟩)
  have hb := nb hg.2.1
  have hP : Pol Φ K ≤ (ball p).comap φ := pol_ind (fun c hc => n_int (mem_localizedIntegers_one_iff.1 hc).2) hg.2.2.1
  have hR : RegK Φ K ≤ (ball p).comap φ := by
    refine reg_le hP ?_ ?_ ?_
    · obtain ⟨k, C, B, w, m, e0, -⟩ := a_root h
      have : ‖io (Φ.b ^ k * Φ.a z)‖ ≤ 1 := int_norm φ (fun r : Pol Φ K => hP r.2) ⟨B, m, e0⟩
      rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, one_pow, one_mul] at this
    · change ‖io (Φ.b ^ _ * _)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, hg.2.2.2]; simp
    · change ‖io (Φ.b : ℂ)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, map_natCast, hb]; simp
  exact int_norm φ (fun r : RegK Φ K => hR r.2) hf
theorem exists_evalHom_tower {N} (X : Tow Φ K N) (hg : G0 Φ io z) (hx : Φ.Near io z x) :
    ∃ ψ : X.S →+* ℂ_[p], ∀ f, ψ f = Φ.val io z x (ext Φ f) ∧ ‖ψ f - io (f.1 ⟨z, hg.1⟩)‖ < 1 ∧ ‖ψ f‖ ≤ 1 := by
  obtain ⟨ψ, a1, -, -, a4⟩ := X.exists_ringHom_residueDisc_point ((io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hg.1⟩)).comp X.S.subtype) h
    (fun f => hg.int h (X.int _ f.2)) x hx
  refine ⟨ψ, fun f => ⟨(a1 f).1.trans (tsum_congr fun β => ?_), (a1 f).2, a4 f⟩⟩
  congr 1
  change io (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _ = _
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]
theorem pt_val (hg : G0 Φ io z) (hx : Φ.Near io z x) : IsTowerPoint l Φ K (Φ.val io z x) := fun ν => by
  obtain ⟨X, e⟩ := tow_gen h ν
  obtain ⟨ψ, k⟩ := exists_evalHom_tower h X hg hx
  refine ⟨ψ.comp (Subring.inclusion e.ge), fun f G a => (k _).1.trans ?_⟩
  rw [← val_res h.fam io hg.1 x G, ← funext a]; rfl
theorem exists_evalHom_regular (hg : G0 Φ io z) (hx : Φ.Near io z x) :
    ∃ ψ : RegK Φ K →+* ℂ_[p], ∀ f, ψ f = Φ.val io z x (ext Φ f) ∧ ‖ψ f - io (f.1 ⟨z, hg.1⟩)‖ < 1 ∧ ‖ψ f‖ ≤ 1 := by
  obtain ⟨X, -⟩ := tow_gen h 0
  obtain ⟨ψ, k⟩ := exists_evalHom_tower h X hg hx
  exact ⟨ψ.comp (Subring.inclusion X.le), fun f => k _⟩
theorem same_val (hw : G0 Φ io w) (c : MemDiscOf Φ K io z w) (hx : Φ.Near io w x) : Same Φ K (Φ.val io z x) (Φ.val io w x) := fun G hG => by
  obtain ⟨ψ, a⟩ := exists_evalHom_regular h (c.g0 hw) (c.near hx)
  obtain ⟨φ, b⟩ := exists_evalHom_regular h hw hx
  have near : ∀ f, ‖ψ f - φ f‖ < 1 := fun f => near_trans (near_trans (a f).2.1 (by
    simpa only [extendZero_apply_of_mem _ _ c.1, extendZero_apply_of_mem _ _ hw.1] using c.2 (ext Φ f.1) (by simpa only [ext_apply] using f.2))) ((norm_sub_rev _ _).trans_lt (b f).2.1)
  have := reg_ind h (ψ.eqLocus φ) (fun d k => by rw [RingHom.mem_eqLocus, (a _).1, (b _).1, val_cst h.fam io c.1, val_cst h.fam io hw.1])
    (fun i => by rw [RingHom.mem_eqLocus, (a _).1, (b _).1, value_extendZero_coordinate h.fam io c.1, value_extendZero_coordinate h.fam io hw.1]) (fun θ Q hQ e u => by
    have q : Q.map ψ = Q.map φ := by ext i; rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact hQ i
    refine root_uniq (Q.map φ) (fun i => by rw [Polynomial.coeff_map]; exact (b _).2.2) (b _).2.2 (near _) ?_ ?_ ?_
    · rw [Polynomial.eval_map_apply, e, map_zero]
    · rw [← q, Polynomial.eval_map_apply, e, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact unit_norm φ (fun f => (b f).2.2) u) ⟨_, hG⟩
  rwa [RingHom.mem_eqLocus, (a _).1, (b _).1, val_res h.fam io c.1, val_res h.fam io hw.1] at this
theorem cl_of_tr (hw : G0 Φ io w) {γ : Mx g ℤ_[l]} (t : Tr Φ io z w γ) : MemDiscOf Φ K io z w := by
  obtain ⟨ψ, a⟩ := exists_evalHom_regular h (hw.near t.1 t.2.1) t.2.1
  let φ : RegK Φ K →+* ℂ_[p] := (io.comp (Pi.evalRingHom _ ⟨w, hw.1⟩)).comp (Subring.subtype _)
  have m : ∀ f : RegK Φ K, f.1 ∈ (ψ.eqLocus φ).map (RegK Φ K).subtype ↔ ψ f = φ f := fun f => mem_map_sub f
  have hP : Pol Φ K ≤ _ := pol_ind (fun c hc => (m ⟨_, pol_le (cst_pol hc)⟩).2 ((a _).1.trans (val_cst h.fam io t.1 _ c)))
    fun i => (m ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).2 ((a _).1.trans (value_extendZero_coordinate h.fam io t.1 _ i))
  have inv : ∀ χ : RegK Φ K →+* ℂ_[p], χ ⟨_, inv_mem_regularFunctions⟩ = (χ ⟨_, pol_le (bd_mem h)⟩)⁻¹ := fun χ =>
    eq_inv_of_mul_eq_one_right ((map_mul χ _ _).symm.trans ((congrArg χ (bd_unit h)).trans (map_one χ)))
  refine ⟨t.1, fun G hG => (norm_sub_rev _ _).trans_lt ?_⟩
  have := (m ⟨_, hG⟩).1 (reg_le hP ((m ⟨_, a_mem⟩).2 ((a _).1.trans ((val_res h.fam io t.1 _ _).trans t.2.2.1)))
    ((m ⟨_, inv_mem_regularFunctions⟩).2 (by rw [inv, inv, (m _).1 (hP (bd_mem h))])) ((m ⟨_, bi_mem⟩).2 ((a _).1.trans (val_cst h.fam io t.1 _ _))) hG)
  exact (show io (G w) = _ from this.symm) ▸ (a ⟨_, hG⟩).2.1
theorem disc (hw : G0 Φ io w) (c : MemDiscOf Φ K io z w) : ∃ γ : Mx g ℤ_[l], ∀ x, Φ.Near io w x → TowerPointData Φ (Φ.val io z x) (Φ.val io w x) γ 1 := by
  have hz := c.g0 hw
  choose! γ χ a using fun x (hx : Φ.Near io w x) => lemA h (pt_val h hw hx) (pt_val h hz (c.near hx)) (same_val h hw c hx)
  refine ⟨γ (io ∘ Φ.y w), fun x hx => ?_⟩
  rw [← (a x hx).one (pt_val h hw hx) fun ν => by
    rw [← val_res h.fam io hz.1, ← val_res h.fam io hw.1]; exact (val_cst h.fam io hz.1 _ _).trans (val_cst h.fam io hw.1 _ _).symm]
  convert a x hx using 1
  refine Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun ν => ?_
  obtain ⟨X, -⟩ := tow_gen h ν
  let φ : X.S →+* ℂ_[p] := (io.comp (Pi.evalRingHom _ ⟨w, hw.1⟩)).comp X.S.subtype
  have key : ∀ x, Φ.Near io w x → ∃ σ : X.G, X.r σ = (γ x).map (PadicInt.toZModPow ν) ∧ ∀ f, ‖φ (σ.1 f) - io (f.1 ⟨z, hz.1⟩)‖ < 1 := fun x hx => by
    obtain ⟨ψ, u⟩ := exists_evalHom_tower h X hw hx
    obtain ⟨ψ', v⟩ := exists_evalHom_tower h X hz (c.near hx)
    obtain ⟨σ, hσ, k⟩ := (X.sep _ ψ).2.1 ψ' fun f hf => by rw [(u f).1, (v f).1]; exact same_val h hw c hx _ (by simpa only [ext_apply] using hf)
    refine ⟨⟨σ, hσ⟩, zmod_matrix_eq_of_mulVec_imp _ _ fun m m' hm => ((a x hx).iff ν m m').1 ?_, fun f => near_trans ((norm_sub_rev _ _).trans_lt (u _).2.1) (k f ▸ (v f).2.1)⟩
    obtain ⟨e, he⟩ := X.law ⟨σ, hσ⟩ m m' hm
    refine ⟨ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e, fun i => ?_⟩
    rw [← val_Y h.fam io hz.1, ← val_Y h.fam io hw.1, ← (u ⟨_, X.fibreDerivative_mem m' i 0⟩).1, ← (v ⟨_, X.fibreDerivative_mem m i 0⟩).1, k, ← map_pow, ← map_mul, ← he]
  obtain ⟨σ, r, k⟩ := key x hx
  obtain ⟨σ', r', k'⟩ := key _ near_self
  have := X.sep_res φ (fun f => hw.int h (X.int _ f.2)) _ (σ * σ'⁻¹).2 fun f =>
    near_trans (k (σ'.1.symm f)) ((norm_sub_rev _ _).trans_lt (by simpa only [RingEquiv.apply_symm_apply] using k' (σ'.1.symm f)))
  obtain rfl : σ = σ' := mul_inv_eq_one.1 (Subtype.ext this)
  exact congr_fun₂ (r'.symm.trans r) i j
theorem tr_of_cl (hw : G0 Φ io w) (c : MemDiscOf Φ K io z w) : ∃ γ : Mx g ℤ_[l], Tr Φ io z w γ := by
  obtain ⟨γ, a⟩ := disc h hw c
  exact ⟨γ, c.1, c.near near_self, by rw [same_val h hw c near_self _ a_mem, val_self h hw.1], by rw [← val_self h hw.1]; exact ((a _ near_self).uniq γ).2 rfl⟩
theorem towerPointData_of_transition (hw : G0 Φ io w) {γ : Mx g ℤ_[l]} (t : Tr Φ io z w γ) (hx : Φ.Near io w x) : TowerPointData Φ (Φ.val io z x) (Φ.val io w x) γ 1 := by
  obtain ⟨γ', a⟩ := disc h hw (cl_of_tr h hw t)
  obtain rfl := ((a _ near_self).uniq γ).1 (by rw [val_self h hw.1]; exact t.2.2.2)
  exact a x hx
theorem tr_uniq (hw : G0 Φ io w) {γ γ' : Mx g ℤ_[l]} (t : Tr Φ io z w γ) (t' : Tr Φ io z w γ') : γ' = γ :=
  ((towerPointData_of_transition h hw t near_self).uniq γ').1 (by rw [val_self h hw.1]; exact t'.2.2.2)
theorem tr_one (hw : w ∈ Φ.T) : Tr Φ io w w (1 : Mx g ℤ_[l]) :=
  ⟨hw, near_self, by rw [val_self h hw], by rw [val_self h hw]; exact sends_one h (pt_ev io hw)⟩
theorem tr_mul (hw : G0 Φ io w) {γ δ : Mx g ℤ_[l]} (t : Tr Φ io z s γ) (u : Tr Φ io s w δ) : Tr Φ io z w (δ * γ) := by
  have hs := hw.near u.1 u.2.1
  obtain ⟨_, a⟩ := tr_of_cl h hw ((cl_of_tr h hs t).trans (cl_of_tr h hw u))
  exact ⟨a.1, a.2.1, a.2.2.1, sends_mul (((towerPointData_of_transition h hs t u.2.1).uniq γ).2 rfl) u.2.2.2⟩

end MumfordTateTateForms.LG.LevelRing.C
