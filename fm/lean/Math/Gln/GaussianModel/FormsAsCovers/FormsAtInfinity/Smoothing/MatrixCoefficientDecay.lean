import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.DifferentialOrders
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix MeasureTheory Asymptotics

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {H : ℝ}

def wedgeNorm (G : Fin n → Fin n → ℂ) : ℝ := ‖fun i j k m => G i k * G j m - G i m * G j k‖

def xi (t : ℝ) (x : Point n) : ℝ :=
  (‖mat false x‖ + ‖mat true x‖) ^ t * (‖mat true x‖⁻¹ * (‖mat false x‖⁻¹ + (wedgeNorm (mat true x))⁻¹) ^ (n - 2)) ^ 2

lemma xi_nonneg (t) (x : Point n) : 0 ≤ xi t x := by unfold xi; positivity

structure Adapted (x : Point (k + 2)) (b : Mat (k + 2)) : Prop where
  orth (i j : Fin (k + 2)) : star (b i) ⬝ᵥ b j = if i = j then 1 else 0
  le (i j : Fin (k + 2)) : ‖b i j‖ ≤ 1
  tau {j : Fin (k + 2)} : j ≠ 0 → tau x ⬝ᵥ b j = 0
  p {j : Fin (k + 2)} : j ≠ 0 → star (b j) ⬝ᵥ x.2.1 = 0
  beta : ∃ c : ℂ, beta x = yAt x • Tail.tau x + c • star (b 1)

lemma exists_adapted {x : Point (k + 2)} (m : x ∈ dom _) : ∃ b, Adapted x b := by
  let w := beta x - yAt x • tau x
  let f (j : Fin (k + 2)) : EuclideanSpace ℂ (Fin (k + 2)) := .toLp 2 (if j = 0 then x.2.1 else star w)
  have d : Module.finrank ℂ (EuclideanSpace ℂ (Fin (k + 2))) = Fintype.card (Fin (k + 2)) := by simp
  have t {i j : Fin (k + 2)} (h : i < j) := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular d f h
  generalize InnerProductSpace.gramSchmidtOrthonormalBasis d f = b at t
  have dot (u v : EuclideanSpace ℂ (Fin (k + 2))) : inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have p {j : Fin (k + 2)} (h : j ≠ 0) := t (Fin.pos_iff_ne_zero.2 h)
  have one (i : Fin (k + 2)) (h : ∀ j ≠ i, inner ℂ (b j) (f i) = 0) : ∃ c : ℂ, f i = c • b i :=
    ⟨_, (b.sum_repr' _).symm.trans (Fintype.sum_eq_single i fun j o => by rw [h j o, zero_smul])⟩
  obtain ⟨c, e⟩ := one 0 fun _ => p
  obtain ⟨c', e'⟩ := one 1 fun j h => by
    by_cases o : j = 0; swap
    · exact t (by simp only [Fin.lt_def, Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h o ⊢; omega)
    have z : inner ℂ (f 0) (f 1) = 0 := inner_eq_zero_symm.2 (by simp [dot, f, w, beta_p, tau_p m, -star_sub])
    have : c ≠ 0 := fun h => m.1 (by simpa [f, h] using e)
    simpa [e, o, this, inner_smul_left] using z
  refine ⟨.of fun j => (b j).ofLp, fun i j => (dot ..).symm.trans (b.inner_eq_ite i j),
    fun i j => (PiLp.norm_apply_le (b i) j).trans (b.norm_eq_one i).le, fun h => ?_, fun h => (dot _ (f 0)).symm.trans (p h), star c', ?_⟩
  · rw [tau_eq, smul_dotProduct]; exact mul_eq_zero_of_right _ ((dot (f 0) _).symm.trans (inner_eq_zero_symm.2 (p h)))
  · exact sub_eq_iff_eq_add'.1 (show w = star c' • star (b 1).ofLp by simpa [f] using congr(star ($e').ofLp))

structure Datum (k : ℕ) (H : ℝ) where
  (l R : ℝ)
  x : Point (k + 2)
  v : Flat (k + 2)
  b : Mat (k + 2)
  nat : Natural H l x
  adapted : Adapted x b
  le : ‖v‖ ≤ H
  one : 1 ≤ l
  radius : 1 ≤ R
  near : l ^ 2 ≤ H * R

instance : Scale (Datum k H) := ⟨Datum.l, Datum.one⟩

namespace Datum

def pt (a : Datum k H) : Pt (Datum k H) (k + 2) := (a, a.x, a.v)
def moved (a : Datum k H) : Point (k + 2) := shift (a.R • a.v) a.x
def row (a : Datum k H) (f : Fin (k + 2) → Period (k + 2)) : Fin (k + 2) → ℂ := (a.R : ℂ) • proj a.x.2.1 (a.v ∘ f)

lemma row_eq (a : Datum k H) (f) : (proj a.x.2.1 fun i => (a.R • a.v) (f i)) = a.row f := by ext; simp [row, proj, mul_sum, mul_assoc]

def Bd (s : Datum k H → Fin (k + 2) → ℂ) : Prop := ∀ i, (s · i) =O[⊤] fun _ => (1 : ℝ)

lemma bound {F} (s : Sym F) : (fun a : Datum k H => F a.pt) =O[⊤] fun _ => (1 : ℝ) :=
  isBigO_top.2 ((s.bdd H).imp fun _ c a => by simpa using c a.pt ⟨a.nat, a.le⟩)

lemma bd {F} (s : IsVectorSymbol F) : Bd fun a : Datum k H => F a.pt := fun i => bound (s i)

lemma sym_b (j) : IsVectorSymbol fun z : Pt (Datum k H) (k + 2) => z.1.b j := fun i => .index (fun a : Datum k H => a.b j i) 1 (·.adapted.le j i)

lemma sym_proj (f : Fin (k + 2) → Period (k + 2)) : IsVectorSymbol fun z : Pt (Datum k H) (k + 2) => proj z.2.1.2.1 (z.2.2 ∘ f) :=
  have v : IsVectorSymbol fun z : Pt (Datum k H) (k + 2) => z.2.2 ∘ f := fun _ => sym_flat _
  ((v.sub (sym_t.smul (v.dot sym_p))).smul (sym_l.mul pos_len.inv)).congr fun z h => by
    rw [proj_eq]; congr 1; have := Complex.ofReal_ne_zero.2 (len_pos h.1).ne'; simp [lS]; field_simp

lemma pairing {s u : Datum k H → Fin (k + 2) → ℂ} (p : Bd s) (q : Bd u) (e) :
    (fun a => s a ⬝ᵥ of (mat e a.moved) *ᵥ u a) =O[⊤] fun a => ‖mat e a.moved‖ := by
  simp only [dotProduct, mulVec, mul_sum]
  refine .fun_sum fun i _ => .fun_sum fun j _ => ?_
  have : (fun a : Datum k H => mat e a.moved i j) =O[⊤] fun a => ‖mat e a.moved‖ :=
    .of_norm_le fun _ => (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
  exact ((p i).mul (this.mul (q j))).congr_right (by simp)

lemma pairing₂ {s u s' u' : Datum k H → Fin (k + 2) → ℂ} (p : Bd s) (q : Bd u) (p' : Bd s') (q' : Bd u') :
    (fun a => s a ⬝ᵥ of (mat true a.moved) *ᵥ u a * s' a ⬝ᵥ of (mat true a.moved) *ᵥ u' a -
      s a ⬝ᵥ of (mat true a.moved) *ᵥ u' a * s' a ⬝ᵥ of (mat true a.moved) *ᵥ u a) =O[⊤] fun a => wedgeNorm (mat true a.moved) := by
  have (i j c d : Fin (k + 2)) : (fun a : Datum k H => mat true a.moved i c * mat true a.moved j d - mat true a.moved i d * mat true a.moved j c)
      =O[⊤] fun a => wedgeNorm (mat true a.moved) := .of_norm_le fun a => by
    have (F : Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → ℂ) : ‖F i j c d‖ ≤ ‖F‖ :=
      (norm_le_pi_norm (F i j c) d).trans ((norm_le_pi_norm (F i j) c).trans ((norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)))
    exact this fun i j c d => mat true a.moved i c * mat true a.moved j d - mat true a.moved i d * mat true a.moved j c
  refine (IsBigO.fun_sum (s := univ) fun i _ => .fun_sum (s := univ) fun j _ => .fun_sum (s := univ) fun c _ => .fun_sum (s := univ) fun d _ =>
    ((((p i).mul (p' j)).mul ((q c).mul (q' d))).mul (this i j c d)).congr_right (by simp)).congr_left fun a => ?_
  simp only [dotProduct, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (_ * (_ *ᵥ u' a) i)]
  simp only [mulVec, dotProduct, mul_sum _ _ (s a i), mul_sum _ _ (s' a j), sum_mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring

lemma moved_g (a : Datum k H) : of (mat false a.moved) = (1 + vecMulVec a.x.2.1 (a.row .inl)) * gm a.x :=
  (shift_g ..).trans (by rw [nil_eq, row_eq]; rfl)

lemma moved_inv (a : Datum k H) : of (mat true a.moved) = ((gm a.x)⁻¹ * (1 - vecMulVec a.x.2.1 (a.row .inl)))ᵀ :=
  congrArg transpose ((shift_inv ..).trans (by rw [nil_eq, row_eq]; rfl))

lemma pair_inv (a : Datum k H) (s c) : s ⬝ᵥ of (mat true a.moved) *ᵥ (c ᵥ* gm a.x) = c ⬝ᵥ s - c ⬝ᵥ a.x.2.1 * a.row .inl ⬝ᵥ s := by
  rw [moved_inv, mulVec_transpose, vecMul_vecMul, ← Matrix.mul_assoc, gm_inv a.nat.mem, dotProduct_comm]; simp [vecMul_sub, vecMul_vecMulVec]

lemma bd_flat {s} (y : IsVectorSymbol s) (z : ∀ a : Datum k H, s a.pt ⬝ᵥ a.x.2.1 = 0) : Bd fun a : Datum k H => s a.pt ᵥ* gm a.x := fun i => by
  have col : HasSymbolNaturalCoords fun z : Pt (Datum k H) (k + 2) => gS z *ᵥ Pi.single i 1 :=
    (IsVectorSymbol.const (Pi.single i 1)).congr fun z h => by simp [Tail.nat, gS, inv_gm h, smul_mulVec, mulVec_smul, -mulVec_single]
  refine (bound (y.dot col.small)).congr_left fun a => ?_
  have z : s a.pt ⬝ᵥ a.pt.2.1.2.1 = 0 := z a
  simp only [perp_mulVec, dotProduct_smul, dotProduct_sub, z, gS, smul_mulVec, dotProduct_mulVec _ (gm _), dotProduct_single_one]; simp; rfl

lemma bd_tiny : Bd fun a : Datum k H => (a.l : ℂ) • star (a.b 1) ᵥ* gm a.x := fun i => by
  choose c e using fun a : Datum k H => a.adapted.beta
  have y := sym_t.smul (nat_p (ι := Datum k H) (n := k + 2)).onB
  obtain ⟨A, p⟩ := isBigO_top.1 (bd_flat (H := H) (sym_b 1).star (fun a => a.adapted.p one_ne_zero) i)
  obtain ⟨B, q⟩ := isBigO_top.1 (bd (sym_a.sub (y.vecMul sym_g)) i)
  obtain ⟨C, r⟩ := isBigO_top.1 (isBigO_pi.2 (bd y))
  refine isBigO_top.2 ⟨H * ((1 + C) * A + B), fun a => ?_⟩
  have l := lam_pos a; have h := (norm_nonneg _).trans a.le
  have p : ‖(star (a.b 1) ᵥ* gm a.x) i‖ ≤ A := by simpa [pt] using p a
  have r : ‖yAt a.x • tau a.x‖ ≤ C := by simpa [pt, onB, pS, tS, beta_p] using r a
  have q : ‖c a‖ * ‖(star (a.b 1) ᵥ* gm a.x) i‖ ≤ lam a * B := (inv_mul_le_iff₀ l).1 (by
    have := q a; simp only [pt, onB, pS, beta_p, aS, ← beta_gm a.nat.mem] at this
    simpa [e, tS, gS, add_vecMul, smul_vecMul, vecMul_smul, abs_of_pos l] using this)
  have f := a.nat.far; simp only [← beta_apply] at f
  have b : ‖beta a.x‖ ≤ C + ‖c a‖ := e a ▸ norm_add_le_of_le r ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    simpa using mul_le_of_le_one_right (norm_nonneg (c a)) (a.adapted.le 1 j))
  have := (norm_nonneg _).trans r; have := (norm_nonneg _).trans p
  change 0 < a.l at l; change _ ≤ a.l * B at q
  rw [norm_one, mul_one]; refine le_of_mul_le_mul_left ?_ l
  calc _ = a.l ^ 2 * ‖(star (a.b 1) ᵥ* gm a.x) i‖ := by simp [abs_of_pos l]; ring
    _ ≤ H * (1 + (C + ‖c a‖)) * ‖(star (a.b 1) ᵥ* gm a.x) i‖ := by gcongr; exact f.trans (by gcongr)
    _ = H * (1 * ((1 + C) * ‖(star (a.b 1) ᵥ* gm a.x) i‖) + ‖c a‖ * ‖(star (a.b 1) ᵥ* gm a.x) i‖) := by ring
    _ ≤ H * (a.l * ((1 + C) * A) + a.l * B) := by gcongr _ * (?_ * (_ * ?_) + ?_); exact a.one
    _ = _ := by ring

lemma l_le : (fun a : Datum k H => (a.l : ℂ)) =O[⊤] fun a => a.R := isBigO_top.2 ⟨H, fun a => by
  rw [Complex.norm_of_nonneg (by linarith [a.one]), Real.norm_of_nonneg (by linarith [a.radius])]; nlinarith [a.one, a.near]⟩

lemma R_le : (fun a : Datum k H => (a.R : ℂ)) =O[⊤] fun a => a.R := .of_bound' (by simp)

theorem xi_le {t : ℝ} (o : 0 ≤ t) :
    (fun a : Datum k H => xi t a.moved * (∏ j : Fin (k + 1), (1 + ‖a.row .inl ⬝ᵥ a.b j.succ‖)) ^ 2) =O[⊤] fun a => a.R ^ t * a.l ^ 2 := by
  have inv {f : Datum k H → ℂ} {g h : Datum k H → ℝ} (p : (fun _ => (1 : ℂ)) =O[⊤] fun a => h a * g a) (q : f =O[⊤] fun a => h a * g a) :
      (fun a => (g a)⁻¹ * (1 + ‖f a‖)) =O[⊤] h := by
    have := (isBigO_refl (fun a => (g a)⁻¹) ⊤).mul (p.norm_left.add q.norm_left); simp only [norm_one] at this
    exact this.trans (.of_bound' (.of_forall fun a => by by_cases z : g a = 0; simp [z]; rw [mul_comm (h a), inv_mul_cancel_left₀ z]))
  have θ : Bd fun a : Datum k H => ((a.l : ℂ)⁻¹ • tau a.x) ᵥ* gm a.x := by
    convert bd (H := H) (k := k) (sym_t.vecMul sym_g) using 2; simp only [gS, vecMul_smul, smul_vecMul]; rfl
  have ne (a : Datum k H) : (a.l : ℂ) ≠ 0 := lam_ne a
  have B (j : Fin (k + 2)) : Bd fun a : Datum k H => a.b j := bd (sym_b j)
  have B' {j : Fin (k + 2)} (h : j ≠ 0) : Bd fun a : Datum k H => star (a.b j) ᵥ* gm a.x := bd_flat (sym_b j).star fun a => a.adapted.p h
  have l : (fun a : Datum k H => (a.l : ℂ)) =O[⊤] fun a => a.l := .of_bound' (by simp)
  have last := inv (f := fun a => a.row .inl ⬝ᵥ a.b 1) ((l.mul (pairing (bd sym_p) θ true)).congr_left fun a => by
    have : a.row .inl ⬝ᵥ a.x.2.1 = 0 := a.row_eq _ ▸ proj_dot ..
    rw [pair_inv]; simp [pS, pt, tau_p a.nat.mem, this, ne a]) ((l.mul (pairing (B 1) θ true)).neg_left.congr_left fun a => by
    rw [pair_inv]; simp [tau_p a.nat.mem, a.adapted.tau, ne a])
  have mid (j : Fin (k + 2)) (z : j ≠ 0) (u : j ≠ 1) : (fun a : Datum k H => (‖mat false a.moved‖⁻¹ + (wedgeNorm (mat true a.moved))⁻¹) *
      (1 + ‖a.row .inl ⬝ᵥ a.b j‖)) =O[⊤] fun _ => (1 : ℝ) := by
    have g : Bd fun a : Datum k H => (gm a.x)⁻¹ *ᵥ a.b j := fun i =>
      (bound (Sym.sum univ fun c => (sym_b j c).mul (sym_rest (Pi.single c 1) i))).congr_left fun a => by
        have : ∑ c, a.b j c * beta a.x c = 0 := (dotProduct_comm ..).trans (by
          obtain ⟨c, e⟩ := a.adapted.beta; simp [e, a.adapted.tau z, a.adapted.orth, u.symm])
        simp [pt, mulVec_sub, mulVec_smul, mul_sub, ← mul_assoc, ← sum_mul, this]; simp [mulVec, dotProduct, mul_comm]
    have e (a : Datum k H) : of (mat false a.moved) *ᵥ (gm a.x)⁻¹ *ᵥ a.b j = a.b j + (a.row .inl ⬝ᵥ a.b j) • a.x.2.1 := by
      simp [moved_g, Matrix.mul_assoc, gm_inv a.nat.mem, add_mulVec, outer_mulVec]
    simp only [add_mul]
    refine .add (inv ?_ ?_) (inv ?_ ?_) <;> simp only [one_mul]
    · exact (pairing (bd (sym_b j).star) g false).congr_left fun a => by rw [e]; simp [pt, a.adapted.orth, a.adapted.p z]
    · exact (pairing (bd sym_t) g false).congr_left fun a => by rw [e]; simp [pt, tS, a.adapted.tau z, tau_p a.nat.mem]
    · exact (pairing₂ (B j) (B' z) (B 1) (B' one_ne_zero)).congr_left fun a => by simp only [pair_inv]; simp [a.adapted.orth, a.adapted.p, z, u]
    · exact (pairing₂ (B j) θ (B 1) bd_tiny).neg_left.congr_left fun a => by
        rw [← smul_vecMul]; simp only [pair_inv]; simp [a.adapted.orth, a.adapted.p, a.adapted.tau z, u.symm, tau_p a.nat.mem]; field_simp [ne a]
  have big (e : Bool) : (fun a : Datum k H => ‖mat e a.moved‖) =O[⊤] fun a => a.R := by
    refine .norm_left (isBigO_pi.2 fun i => isBigO_pi.2 fun j => ?_)
    have (f g : Datum k H → ℂ) (p : f =O[⊤] fun _ => (1 : ℝ)) (q : g =O[⊤] fun _ => (1 : ℝ)) := ((l_le.mul p).add (R_le.mul q)).congr_right fun _ => mul_one _
    cases e
    · refine (this _ _ (bound (sym_g i j)) (((bd sym_p i).mul (bd_flat (sym_proj .inl) (fun _ => proj_dot ..) j)).congr_right (by simp))).congr_left
        fun a => .trans ?_ congr($(a.moved_g) i j).symm
      simp [pt, gS, pS, Matrix.add_mul, vecMulVec_mul, vecMulVec_apply, row, lam, ne a]
    · refine (this _ _ (bound (sym_i j i)) (bound ((sym_k.mul (nat_p j)).mul (sym_proj .inl i)).neg)).congr_left
        fun a => .trans ?_ congr($(a.moved_inv) i j).symm
      simp [pt, iS, pS, kS, Tail.nat, Matrix.mul_sub, mul_vecMulVec, vecMulVec_apply, row, lam, ne a]; ring
  refine ((((big false).add (big true)).rpow o (.of_forall fun a => zero_le_one.trans a.radius)).mul ((last.mul
    (IsBigO.finsetProd (s := univ) fun (j : Fin k) _ => mid j.succ.succ (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _))).pow 2)).congr (fun a => ?_) (by simp)
  simp [xi, Fin.prod_univ_succ, prod_mul_distrib]; ring

end Datum

def spread (s : ℝ) (u : Fin n → ℂ) : ℝ := (∏ j, (1 + ‖u j‖)) ^ s

lemma spread_pos (s) (u : Fin n → ℂ) : 0 < spread s u := by unfold spread; positivity

lemma integral_spread (n) {s : ℝ} (h : 2 < s) : ∃ I ≥ (0 : ℝ), ∀ (M : Mat n) (c : Fin n → ℂ), M.det ≠ 0 →
    ∫⁻ v, ENNReal.ofReal (spread s (M *ᵥ v + c))⁻¹ = .ofReal (I / ‖M.det‖ ^ 2) := by
  have i : Integrable fun u : Fin n → ℂ => (spread s u)⁻¹ := by
    refine (Integrable.fintype_prod fun _ : Fin n => integrable_one_add_norm (E := ℂ) (μ := volume) (r := s) (by simpa using h)).congr (.of_forall fun u => ?_)
    beta_reduce; rw [Real.finsetProd_rpow _ _ fun _ _ => by positivity, Real.rpow_neg (by positivity), spread]
  have p (u : Fin n → ℂ) := (inv_pos.2 (spread_pos s u)).le
  refine ⟨∫ u : Fin n → ℂ, (spread s u)⁻¹, integral_nonneg p, fun M c d => ?_⟩
  have e : (M.toLin'.restrictScalars ℝ).det = ‖M.det‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, Complex.sq_norm]
  refine (lintegral_map (f := fun u => ENNReal.ofReal (spread s (u + c))⁻¹) (g := M.toLin'.restrictScalars ℝ) (by unfold spread; fun_prop)
    (LinearMap.continuous_of_finiteDimensional _).measurable).symm.trans ?_
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by simpa [e] using d), lintegral_smul_measure,
    lintegral_add_right_eq_self (fun u => ENNReal.ofReal (spread s u)⁻¹), ← ofReal_integral_eq_lintegral_ofReal i (.of_forall p), e,
    smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [div_eq_inv_mul]

def stretch (R : ℝ) (x : Point (k + 2)) (b : Mat (k + 2)) : Mat (k + 2) := diagonal (fun j => if j = 0 then 1 else (R / len x.2.1 : ℂ)) * b

def offset (R : ℝ) (x : Point (k + 2)) (b : Mat (k + 2)) (v : Fin (k + 2) → ℂ) (j : Fin (k + 2)) : ℂ :=
  if j = 0 then 0 else beta x ⬝ᵥ b j - yAt x * (stretch R x b *ᵥ v) j

open Datum in
lemma integrand_le {κ : Type} {t ε : ℝ} (o : 0 ≤ t) (e : 0 < ε) {V : κ → Forms (k + 2)} (m : V ∈ tame (xi t) κ) (H : ℝ) :
    ∃ C ≥ 0, ∀ i (a : Datum k H), ‖V i a.moved ∅‖ * (spread (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inl) *
      spread (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inr + offset a.R a.x a.b (a.v ∘ .inl))) ≤ C * (a.R ^ t * a.l ^ 2 * (a.R ^ (k + 1)) ^ ε) := by
  have succ (a : Datum k H) (f) (j : Fin (k + 1)) : (stretch a.R a.x a.b *ᵥ a.v ∘ f) j.succ = a.row f ⬝ᵥ a.b j.succ := by
    simp only [stretch, ← mulVec_mulVec, mulVec_diagonal]
    simp [Datum.row, proj_eq, tauCovector_eq_tau, a.adapted.tau, mulVec, dotProduct_comm (a.v ∘ f)]; ring
  have zero (f) : (fun a : Datum k H => 1 + ‖(stretch a.R a.x a.b *ᵥ a.v ∘ f) 0‖) =O[⊤] fun _ => (1 : ℝ) :=
    (isBigO_refl ..).add ((bound ((Datum.sym_b 0).dot (t := fun z => z.2.2 ∘ f) fun _ => sym_flat _)).congr_left fun a => by
      simp only [stretch, ← mulVec_mulVec, mulVec_diagonal]; simp; rfl).norm_left
  have p : (fun a : Datum k H => ∏ j : Fin (k + 1), (1 + ‖a.row .inl ⬝ᵥ a.b j.succ‖)) =O[⊤] fun a => a.R ^ (k + 1) :=
    (IsBigO.finsetProd (g := fun (_ : Fin (k + 1)) (a : Datum k H) => a.R) fun j _ => .add (.of_norm_le fun a => by simpa using a.radius)
      ((R_le.mul (bound ((sym_proj .inl).dot (Datum.sym_b j.succ)))).congr (by simp [Datum.row, pt]) (by simp)).norm_left).congr_right (by simp)
  let B (a : Datum k H) := 1 + ∑ i, ‖βC i a.moved‖ ^ 2
  have one (a : Datum k H) : 1 ≤ B a := le_add_of_nonneg_right (by positivity)
  have b (i : Fin (k + 2)) : (fun a : Datum k H => βC i a.moved) =O[⊤] B := .of_norm_le fun a => by
    have := single_le_sum (f := fun i => ‖βC i a.moved‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
    simp only [B]; nlinarith [sq_nonneg (‖βC i a.moved‖ - 1)]
  have q := ((zero .inr).mul (IsBigO.finsetProd (s := univ) (g := fun (_ : Fin (k + 1)) => B) fun j _ =>
    .add (f₁ := fun _ => (1 : ℝ)) (.of_norm_le fun a => by simpa using one a)
      (IsBigO.fun_sum (s := univ) fun i _ => ((b i).mul (bd (Datum.sym_b j.succ) i)).congr_right (by simp)).norm_left)).congr_right
    (g₂ := fun a => B a ^ (k + 1)) (by simp)
  have q := (q.rpow (r := 2 + ε) (by positivity) (.of_forall fun a => by positivity)).trans (k := fun a => B a ^ ((k + 1) * ⌈2 + ε⌉₊))
    (.of_norm_le fun a => by
      rw [Real.norm_of_nonneg (by positivity), pow_mul, ← Real.rpow_natCast _ ⌈_⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one a)) (Nat.le_ceil _))
  generalize (k + 1) * ⌈2 + ε⌉₊ = N at q
  obtain ⟨C, c⟩ := m (mul ((1 + ∑ i, (βC i).bar true * βC i) ^ N))
    (mul_mem_ops (pow_mem (add_mem (one_mem _) (sum_mem fun i _ => mul_mem (bar_mem _ (βC_mem i)) (βC_mem i))) _)) H
  obtain ⟨D, d0, d⟩ := q.exists_nonneg
  obtain ⟨E, e0, f⟩ := (((zero .inl).rpow (r := 2 + ε) (by positivity) (.of_forall fun _ => zero_le_one)).mul
    ((xi_le o).mul (p.rpow e.le (.of_forall fun a => pow_nonneg (zero_le_one.trans a.radius) _)))).exists_nonneg
  refine ⟨D * |C| * E, by positivity, fun i a => ?_⟩
  have r := one_pos.trans_le a.radius; have x := xi_nonneg t a.moved
  have c : B a ^ N * ‖V i a.moved ∅‖ ≤ |C| * xi t a.moved := by
    refine le_trans (le_of_eq ?_) ((c i a.moved ((shift_mem ..).2 a.nat.mem) ((size_shift _ a.nat.mem).trans_le a.nat.size)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) x))
    rw [← Complex.norm_of_nonneg (zero_le_one.trans (one a))]; rw [Newton.mul_apply]; simp [B, Complex.conj_mul']
  have d : spread (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inr + offset a.R a.x a.b (a.v ∘ .inl)) ≤ D * B a ^ N := by
    have := (Real.le_norm_self _).trans (isBigOWith_top.1 d a)
    rw [Real.norm_of_nonneg (by positivity)] at this
    convert this using 1; rw [spread, Fin.prod_univ_succ]; congr 2; simp [offset]
    refine prod_congr rfl fun j _ => congrArg (1 + ‖·‖) ?_
    simp only [Pi.add_apply, offset, succ, Fin.succ_ne_zero, ite_false, Datum.moved, βC_shift _ a.nat.mem, Datum.row_eq, pt, dotProduct, beta_apply,
      mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have f : xi t a.moved * spread (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inl) ≤ E * (a.R ^ t * a.l ^ 2 * (a.R ^ (k + 1)) ^ ε) := by
    have := (Real.le_norm_self _).trans (isBigOWith_top.1 f a)
    rw [Real.one_rpow, one_mul, Real.norm_of_nonneg (by positivity)] at this
    convert this using 1; simp only [spread, Fin.prod_univ_succ (n := k + 1), succ]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (x := ∏ _, _) (by positivity), Real.rpow_two]; ring
  have := spread_pos (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inl)
  generalize spread (2 + ε) (stretch a.R a.x a.b *ᵥ a.v ∘ .inl) = s at *
  calc _ ≤ ‖V i a.moved ∅‖ * (s * (D * B a ^ N)) := by gcongr
    _ = D * s * (B a ^ N * ‖V i a.moved ∅‖) := by ring
    _ ≤ D * s * (|C| * xi t a.moved) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = D * |C| * (xi t a.moved * s) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left f (by positivity)).trans_eq (by ring)

theorem mollify_le {κ : Type} {t u : ℝ} (o : 0 ≤ t) (h : t < u) {V : κ → Forms (k + 2)} (m : V ∈ tame (xi t) κ) (φ : Bump (k + 2)) (H : ℝ) :
    ∃ C, ∀ i (l R : ℝ) x, 1 ≤ l → 1 ≤ R → l ^ 2 ≤ H * R → Natural H l x →
      ‖mollify φ R (V i) x ∅‖ ≤ C * (R ^ u * l ^ 2 / R ^ (4 * (k + 1))) := by
  have e : 0 < (u - t) / (k + 1) := div_pos (sub_pos.2 h) (by positivity)
  obtain ⟨C, c0, c⟩ := integrand_le o e m (max H φ.bounded.choose)
  obtain ⟨I, i0, int⟩ := integral_spread (k + 2) (lt_add_of_pos_right 2 e)
  obtain ⟨D, d⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  have d0 := (norm_nonneg _).trans (d 0)
  refine ⟨D * C * I ^ 2 * ((k + 2) * H ^ 2) ^ (2 * (k + 1)), fun i l R x one rad near nat => ?_⟩
  obtain ⟨b, a⟩ := exists_adapted nat.mem
  have r := one_pos.trans_le rad; have p := len_pos nat.mem.1
  have det : ‖(stretch R x b).det‖ ^ 2 = ((R / len x.2.1) ^ (k + 1)) ^ 2 := by
    have : b * bᴴ = 1 := by ext i j; exact ((dotProduct_comm ..).trans (a.orth j i)).trans (if_congr eq_comm rfl rfl)
    have : ‖b.det‖ ^ 2 = 1 := by rw [sq]; simpa using congr(‖Matrix.det $this‖)
    simp [stretch, Fin.prod_univ_succ (n := k + 1), abs_of_pos r, abs_of_pos p, mul_pow, this, div_pow]
  have ne : (stretch R x b).det ≠ 0 := fun z => by rw [z] at det; exact absurd det (by norm_num; positivity)
  set s := 2 + (u - t) / (k + 1)
  let L : ExteriorFockSpace (Idx (k + 2)) →L[ℂ] ℂ := .proj ∅
  change ‖L (mollify φ R (V i) x)‖ ≤ _
  rw [mollify_apply _ _ _ nat.mem, ← L.integral_comp_comm (φ.integrable (contDiff_along _ R nat.mem).continuous)]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  rw [← (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Period (k + 2) => ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (le_trans (b := ∫⁻ v, ∫⁻ w, .ofReal (D * C * (R ^ u * l ^ 2)) * .ofReal (spread s (stretch R x b *ᵥ v + 0))⁻¹ *
    .ofReal (spread s (stretch R x b *ᵥ w + offset R x b v))⁻¹) (lintegral_mono fun v => lintegral_mono fun w => ?_) ?_)
  · have s1 := spread_pos s (stretch R x b *ᵥ v); have s2 := spread_pos s (stretch R x b *ᵥ w + offset R x b v)
    rw [add_zero, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖φ (Sum.elim v w) * V i (shift (R • Sum.elim v w) x) ∅‖ ≤ _
    by_cases z : φ (Sum.elim v w) = 0
    · rw [z, zero_mul, norm_zero]; positivity
    rw [mul_assoc _ _⁻¹, ← _root_.mul_inv, le_mul_inv_iff₀ (by positivity), norm_mul, mul_assoc, mul_assoc D]
    refine mul_le_mul (d _) ((c i ⟨l, R, x, _, b, nat.mono le_sup_left, a, le_sup_of_le_right (φ.bounded.choose_spec _ z), one, rad,
      near.trans (by gcongr; exact le_sup_left)⟩).trans_eq ?_) (by positivity) d0
    dsimp only; rw [← Real.rpow_natCast_mul r.le, mul_right_comm, ← Real.rpow_add r]; congr 3; push_cast; field_simp; ring
  simp only [mul_assoc (ENNReal.ofReal _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, int _ _ ne, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, det]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : len x.2.1 ^ 2 ≤ (k + 2) * H ^ 2 := (Real.sq_sqrt (by positivity)).trans_le
    ((sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans (size_parts nat.size).1) 2).trans (by simp))
  calc _ = D * C * I ^ 2 * (len x.2.1 ^ 2) ^ (2 * (k + 1)) * (R ^ u * l ^ 2 / R ^ (4 * (k + 1))) := by simp only [div_pow]; field_simp; ring
    _ ≤ _ := by gcongr

end FormsAsCovers.Infinity.Tail
