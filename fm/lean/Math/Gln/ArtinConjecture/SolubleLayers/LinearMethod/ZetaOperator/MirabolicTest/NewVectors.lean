import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.MirabolicMonoid
noncomputable section
namespace ArtinSoluble.L.Op.MirabolicTest
open Classical NumberField Matrix ZetaEulerProduct
variable {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {N c j : ℕ} {g k : GL (Fin N) (w.adicCompletion K)}
  {ϖ : (w.adicCompletion K)ˣ} {l l' : Fin N → w.adicCompletion K} {i : Fin N} {z z' : w.adicCompletion K}

open UnitarySimilitudeShimura.HeckePolynomialTransfer LocalHarmonicAnalysis.Sph Finset in
theorem satake (h : RamanujanSelberg.Unif w ϖ) (hj : j ≤ N) (ψ : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N → ℂ) (a : Finset (Fin N) → ℂ)
    (e : ∀ u ∈ SphericalWhittakerSubgroup N w, ∀ S, ψ (QuotientGroup.mk (u * SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind S))) = a S) : ∑ y ∈ orb (RamanujanSelberg.blockScalarDiagonal j ϖ), ψ y =
      (∑ S ∈ powersetCard j univ, (∏ i ∈ S, (SymplecticTransfer.qv w : ℂ) ^ i.rev.1) * a S) / (SymplecticTransfer.qv w : ℂ) ^ j.choose 2 := by
  obtain ⟨k1, k2, J, h1, h2, d, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := N) ϖ h j hj
  rw [coe_injective (coe_orb.symm.trans (RamanujanSelberg.HeckeCosetSatake.orbit_eq h1 h2 d hJ)), sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ
  have e1 (S) := e 1 (one_mem _) S
  simp only [one_mul] at e1
  have inv (g k : GL (Fin N) (w.adicCompletion K)) (m : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) := congrArg ψ (QuotientGroup.mk_mul_of_mem g (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge m))
  obtain ⟨C, -, hC⟩ := LocalHarmonicAnalysis.Sph.hecke (v := w) (Lj N j)
  rw [card_Lj hj] at hC
  have fb := fib hJ _ fun g k hk => integralCosetIndicator_mul_right (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (Lj N j))) g hk
  rw [sum_integralCosetIndicator hJ, hC _ (fun k hk g => integralCosetIndicator_mul_right _ g hk) fun u hu S => integralCosetIndicator_unipotent_mul hu S, sum_eq_single (Lj N j) (fun S hS ne => by
      simp only [integralCosetIndicator]; rw [if_neg fun h => ne (eq_lastIndices_of_mem_integralGL (v := w) (u := 1) SymplecticTransfer.UniT.one (by simpa using h)), mul_zero])
    (fun h => (h (mem_powersetCard.2 ⟨subset_univ _, card_Lj hj⟩)).elim)] at fb
  simp only [integralCosetIndicator, inv_mul_cancel, one_mem, if_true, mul_one] at fb
  rw [← mul_assoc, Complex.ofReal_inv] at fb
  rw [fib hJ (fun g => ψ g) inv, hC (fun g => ψ g) (fun k m g => inv g k m) fun u m S => (e u m S).trans (e1 S).symm,
    ← mul_assoc, eq_of_mul_inv_eq_one fb.symm, RamanujanSelberg.HeckeCosetSatake.delta j hj, Finset.mul_sum, sum_div]
  refine sum_congr rfl fun S m => ?_
  rw [e1, ← mul_assoc, mul_div_right_comm]
  congr 1
  norm_cast
  have q := SymplecticTransfer.residueCard_pos₃ w
  rw [show RamanujanSelberg.q w = SymplecticTransfer.qv w from rfl, SymplecticTransfer.δnh, Real.sqrt_eq_rpow]
  simp only [← Real.rpow_natCast, ← Real.rpow_sum_of_pos q, ← Real.rpow_mul q.le, ← div_eq_mul_inv, ← Real.rpow_sub q]
  congr 1
  have r (i : Fin N) : (i.rev.1 : ℝ) = N - 1 - i := by rw [Fin.val_rev, Nat.cast_sub i.2]; push_cast; ring
  simp only [r]
  simp [LocalHarmonicAnalysis.Sph.ind, (mem_powersetCard.1 m).2, Nat.cast_choose_two, hj]
  ring

variable (w N) in
def LocalUpperBorel : Subgroup (GL (Fin N) (w.adicCompletion K)) where
  carrier := {b | b.1.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {b} h := by have := b.invertible; rw [Set.mem_setOf, coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h

def ent (i : Fin N) : LocalUpperBorel w N →* (w.adicCompletion K)ˣ := MonoidHom.toHomUnits
  { toFun b := b.1.1 i i
    map_one' := one_apply_eq i
    map_mul' a b := Fintype.sum_eq_single (f := fun j => a.1.1 i j * b.1.1 j i) i fun _ n =>
      n.lt_or_gt.elim (fun h => mul_eq_zero_of_left (a.2 h) _) fun h => mul_eq_zero_of_right _ (b.2 h) }

theorem val_ent (b : LocalUpperBorel w N) : (ent i b).val = b.1.1 i i := rfl

variable (c l i) in
def small : AddSubgroup (w.adicCompletion K) where
  carrier := {z | ‖z‖ ≤ rad w c ∨ ∃ j < i, ‖z‖ ≤ ‖l j‖}
  zero_mem' := .inl (by simp [rad_pos.le])
  neg_mem' := by simp
  add_mem' {a b} h k := (le_max_iff.1 (IsUltrametricDist.norm_add_le_max a b)).elim
    (fun e => h.imp e.trans (.imp fun _ => .imp_right e.trans)) fun e => k.imp e.trans (.imp fun _ => .imp_right e.trans)

theorem small_le (h : z ∈ small c l i) (e : ‖z'‖ ≤ ‖z‖) : z' ∈ small c l i := Or.imp e.trans (.imp fun _ => .imp_right e.trans) h

theorem small_mul (h : z ∈ small c l i) (e : ‖z'‖ ≤ 1) : z * z' ∈ small c l i := small_le h ((norm_mul_le_of_le le_rfl e).trans (mul_one _).le)

theorem small_of {b : LocalUpperBorel w N} (h : IsIntegralLocalMatrix₄ b.1.val) (e : IsCongruentModRadius c (l ᵥ* b.1.val) l') (i) : l i * ent i b - l' i ∈ small c l i := by
  have : (l ᵥ* b.1.val - l') i ∈ small c l i := Or.inl (e i)
  rw [Pi.sub_apply, vecMul, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_assoc] at this
  refine (add_mem_cancel_left (sum_mem fun j m => ?_)).1 this
  obtain o | o := (Finset.ne_of_mem_erase m).lt_or_gt
  exacts [small_mul (Or.inr ⟨j, o, le_rfl⟩) (h j i), by rw [b.2 o, mul_zero]; exact zero_mem _]

theorem exists_borel_congruent_vecMul {d : Fin N → (w.adicCompletion K)ˣ} (u : ∀ i, ‖(d i).val‖ = 1) (h : ∀ i, l i * d i - l' i ∈ small c l i) :
    ∃ b : LocalUpperBorel w N, b.1 ∈ RamanujanSelberg.KO w N ∧ (∀ i, ent i b = d i) ∧ IsCongruentModRadius c (l ᵥ* b.1.val) l' := by
  have {i z} (m : z ∈ small c l i) : ∃ v : Fin N → w.adicCompletion K, (∀ j, ‖v j‖ ≤ 1) ∧ (∀ j, i ≤ j → v j = 0) ∧ ‖z - l ⬝ᵥ v‖ ≤ rad w c := by
    obtain e | ⟨j, o, e⟩ := m
    · exact ⟨0, by simpa using e⟩
    refine ⟨Pi.single j (z / l j), fun a => ?_, fun a h => Pi.single_eq_of_ne (o.trans_le h).ne' _, ?_⟩
    · rw [Pi.single_apply]; split_ifs
      exacts [by rw [norm_div]; exact div_le_one_of_le₀ e (norm_nonneg _), by simp]
    · rw [dotProduct_single, mul_div_cancel_of_imp' fun h => by simpa [h] using e]; simp [rad_pos.le]
  choose v a b e using fun i => this (h i)
  let x := diagonal (fun i => (d i).val) - (of v)ᵀ
  have up : x.BlockTriangular id := (blockTriangular_diagonal _).sub fun i j o => b j i (le_of_lt o)
  have dg (i) : x i i = d i := by simp [x, b]
  have dt : ‖x.det‖ = 1 := by simp [det_of_upperTriangular up, dg, u]
  refine ⟨⟨.mkOfDetNeZero x (norm_ne_zero_iff.1 (dt.trans_ne one_ne_zero)), up⟩, mem_maximalCompact_iff_integral_and_norm_det.2 ⟨fun i j => sub_le ?_ (a j i), dt⟩,
    fun i => Units.ext (dg i), fun i => (congrArg norm ?_).trans_le (e i)⟩
  · rw [diagonal_apply]; split_ifs; exacts [(u _).le, by simp]
  · show (l ᵥ* x - l') i = _
    rw [vecMul_sub, sub_right_comm, Pi.sub_apply, Pi.sub_apply, vecMul_diagonal]; rfl

variable (k) in
def row : Fin N → w.adicCompletion K := 1 ᵥ* k⁻¹.val

theorem conj_mem_mirabolic_iff {k' : GL (Fin N) (w.adicCompletion K)} (a : k ∈ RamanujanSelberg.KO w N) (b : k' ∈ RamanujanSelberg.KO w N) :
    (k⁻¹ * g * k').val ∈ mir w N c ↔ IsIntegralLocalMatrix₄ g.val ∧ IsCongruentModRadius c (row k ᵥ* g.val) (row k') :=
  and_congr (integral_mul_mul_iff_of_mem_KO (inv_mem a) b) ⟨fun h => by simpa only [row, vecMul_vecMul, Units.val_mul, Units.mul_inv_cancel_right] using h.mul (integral_of_mem_KO (inv_mem b)),
    fun h => by simpa only [row, vecMul_vecMul, Units.val_mul, Units.inv_mul, vecMul_one] using h.mul (integral_of_mem_KO b)⟩

variable (χ : Fin N → (w.adicCompletion K)ˣ →* ℂ)

def borelCharacter : LocalUpperBorel w N →* ℂ := ∏ i, (χ i).comp (ent i)

theorem borelCharacter_apply (b) : borelCharacter χ b = ∏ i, χ i (ent i b) := by simp [borelCharacter]

def Unr (χ : (w.adicCompletion K)ˣ →* ℂ) : Prop := ∀ u : (w.adicCompletion K)ˣ, ‖u.val‖ = 1 → χ u = 1

variable (c l) in
def Good : Prop := ∀ i, ‖l i‖ ≤ 1 ∧ ∀ u : (w.adicCompletion K)ˣ, ‖u.val‖ = 1 → l i * (u - 1) ∈ small c l i → χ i u = 1

variable (c) in
structure Vec (f : GL (Fin N) (w.adicCompletion K) → ℂ) : Prop where
  left : ∀ (b : LocalUpperBorel w N) g, f (b * g) = borelCharacter χ b * f g
  right : ∀ g, ∀ k ∈ K1 w N c, f (g * k) = f g

variable {χ} {f : GL (Fin N) (w.adicCompletion K) → ℂ}

theorem Vec.good (h : Vec c χ f) (m : k ∈ RamanujanSelberg.KO w N) (n : f k ≠ 0) : Good c (row k) χ := fun i => by
  refine ⟨norm_vecMul_le_of_integral₃ (l := 1) (by simp) (integral_of_mem_KO (inv_mem m)) i, fun u a s => ?_⟩
  obtain ⟨b, o, d, e⟩ := exists_borel_congruent_vecMul (c := c) (l := row k) (l' := row k) (d := fun j => if j = i then u else 1)
    (fun j => by split_ifs; exacts [a, norm_one]) fun j => by split_ifs with e; exacts [by rwa [e, ← mul_sub_one], by simp]
  have := h.right k _ (mem_K1.2 ⟨(conj_mem_mirabolic_iff m m).2 ⟨integral_of_mem_KO o, e⟩, mul_mem (mul_mem (inv_mem m) o) m⟩)
  rw [mul_assoc, mul_inv_cancel_left, h.left, mul_eq_right₀ n] at this
  simpa [borelCharacter_apply, d, apply_ite (χ _)] using this

theorem Good.exists_vec [NeZero N] (h : Good c l χ) : ∃ f, Vec c χ f ∧ f ≠ 0 := by
  have g : Good c (fun i => if i = ⊤ then 1 else l i) χ := fun i => ⟨by dsimp only; split_ifs; exacts [norm_one.le, (h i).1], fun u a s => by
    have le : ‖l i * (u.val - 1)‖ ≤ ‖(if i = ⊤ then 1 else l i) * (u.val - 1)‖ := by
      simp only [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); split_ifs; exacts [(h i).1.trans (by simp), le_rfl]
    exact (h i).2 u a (Or.imp le.trans (fun ⟨j, o, e⟩ => ⟨j, o, by simpa only [if_neg o.ne_top] using le.trans e⟩) s)⟩
  obtain ⟨k, m, e⟩ := exists_row (fun i => (g i).1) (i := ⊤) (by simp)
  replace g : Good c (row k) χ := by rwa [row, e]
  let μ (x : LocalUpperBorel w N × K1 w N c) := x.1.1 * k * x.2.1
  have fac : (fun x : LocalUpperBorel w N × K1 w N c => borelCharacter χ x.1).FactorsThrough μ := fun x y e => by
    obtain ⟨a, b⟩ := (conj_mem_mirabolic_iff (c := c) (g := (y.1⁻¹ * x.1 : LocalUpperBorel w N)) m m).and (Iff.refl _) |>.1 <| mem_K1.1 <| by
      convert (y.2 * x.2⁻¹).2 using 1
      push_cast; rw [eq_inv_mul_of_mul_eq e.symm]; simp only [μ]; group
    rw [mul_mem_cancel_right m, mul_mem_cancel_left (inv_mem m)] at b
    have : borelCharacter χ (y.1⁻¹ * x.1) = 1 := (borelCharacter_apply ..).trans <| Finset.prod_eq_one fun i _ => (g i).2 _ ((a.1 i i).antisymm <| by
      have : ‖(ent i (y.1⁻¹ * x.1)⁻¹).val‖ ≤ 1 := integral_of_mem_KO (inv_mem b) i i
      rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this) (by rw [mul_sub_one]; exact small_of a.1 a.2 i)
    show borelCharacter χ _ = _
    rw [← mul_inv_cancel_left y.1 x.1, map_mul, this, mul_one]
  have key (b : LocalUpperBorel w N) (u : K1 w N c) (g) : Function.extend μ (borelCharacter χ ·.1) 0 (b * g * u) = borelCharacter χ b * Function.extend μ (borelCharacter χ ·.1) 0 g := by
    have t (b : LocalUpperBorel w N) (u : K1 w N c) (x) : b * μ x * u = μ (b * x.1, x.2 * u) := by simp [μ, mul_assoc]
    by_cases r : ∃ x, μ x = g
    · obtain ⟨x, rfl⟩ := r
      rw [t, fac.extend_apply, fac.extend_apply, map_mul]
    · rw [Function.extend_apply' _ _ _ r, Function.extend_apply' _ _ _ fun ⟨x, e⟩ => r ⟨_, (t b⁻¹ u⁻¹ x).symm.trans (by simp [e, mul_assoc])⟩]; simp
  exact ⟨Function.extend μ (borelCharacter χ ·.1) 0, ⟨fun b g => by simpa using key b 1 g, fun g k m => by simpa using key 1 ⟨k, m⟩ g⟩,
    fun e => by simpa [e] using fac.extend_apply 0 1⟩

theorem exists_good (h : ∀ i, ∀ᶠ u in nhds 1, χ i u = 1) : ∃ c l, Good c l χ := by
  have := Filter.eventually_all.2 h
  rw [Units.isEmbedding_val₀.nhds_eq_comap, (Metric.nhds_basis_ball.comap _).eventually_iff] at this
  obtain ⟨ε, p, e⟩ := this
  have q := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  have q0 := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)
  obtain ⟨m, lt⟩ := exists_pow_lt_of_lt_one p q
  refine ⟨m * N, fun i => (SymplecticTransfer.unif w).val ^ (m * i.rev), fun i => ⟨?_, fun u _ s => (e (x := u) (mem_ball_iff_norm.2 (lt.trans_le' ?_)) i)⟩⟩
  · simp only [norm_pow, SymplecticTransfer.norm_unif]; exact pow_le_one₀ q0.le q.le
  obtain ⟨n, o, s⟩ : ∃ n : ℕ, i.rev.1 < n ∧ ‖(SymplecticTransfer.unif w).val ^ (m * i.rev) * (u.val - 1)‖ ≤ rad w (m * n) :=
    Or.elim s (⟨_, i.rev.2, ·⟩) fun ⟨j, o, s⟩ => ⟨j.rev, Fin.rev_lt_rev.2 o, s.trans (by simp only [norm_pow, SymplecticTransfer.norm_unif]; rfl)⟩
  rw [norm_mul, norm_pow, SymplecticTransfer.norm_unif] at s
  exact le_of_mul_le_mul_left (s.trans (by rw [← pow_add]; exact pow_le_pow_of_le_one q0.le q.le (Nat.mul_le_mul_left m o))) (pow_pos q0 _)

variable (min : ∀ n < c, ¬ ∃ l, Good n l χ)
include min

theorem Good.rigid (h : Good c l χ) (h' : Good c l' χ) (i) : ‖l i‖ ≤ rad w c ∨ ∃ j ≤ i, ¬ Unr (χ j) ∧ ‖l i‖ ≤ ‖l' j‖ := by
  obtain _ | c := c
  · exact .inl ((h i).1.trans (pow_zero _).ge)
  by_contra! n
  have q0 := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)
  have p := rad_pos.trans n.1
  have disc {z : w.adicCompletion K} (e : ‖z‖ < ‖l i‖) : ‖z / (SymplecticTransfer.unif w).val‖ ≤ ‖l i‖ := by
    rwa [norm_div, SymplecticTransfer.norm_unif, div_le_comm₀ q0 p, ← norm_div, ← SymplecticTransfer.norm_lt_one_iff, norm_div, div_lt_one p]
  let a (j) := if Unr (χ j) then 0 else l' j / (SymplecticTransfer.unif w).val
  have le {j} (o : j ≤ i) : ‖a j‖ ≤ ‖l i‖ := by dsimp only [a]; split_ifs with u; exacts [by simp, disc (n.2 j o u)]
  refine min c c.lt_succ_self ⟨fun j => if j ≤ i then a j else l j, fun j =>
    ⟨by dsimp only; split_ifs with o; exacts [(le o).trans (h i).1, (h j).1], fun u u1 s => ?_⟩⟩
  by_cases r : Unr (χ j)
  · exact r u u1
  change _ ∨ _ at s
  by_cases o : j ≤ i <;> simp only [o, if_true, if_false] at s
  · rw [show a j = _ from if_neg r, div_mul_eq_mul_div, norm_div, SymplecticTransfer.norm_unif] at s
    simp only [div_le_iff₀ q0] at s
    refine (h' j).2 u u1 (s.imp (·.trans (pow_succ _ _).ge) fun ⟨m, b, e⟩ => ⟨m, b, e.trans ?_⟩)
    rw [if_pos (b.le.trans o), ← SymplecticTransfer.norm_unif, ← norm_mul]; dsimp only [a]; split_ifs <;> simp
  · refine (h j).2 u u1 (Or.inr ?_)
    obtain e | ⟨m, b, e⟩ := s
    · refine ⟨i, not_le.1 o, e.trans ((disc (z := (SymplecticTransfer.unif w).val ^ (c + 1)) (by rw [norm_pow, SymplecticTransfer.norm_unif]; exact n.1)).trans' ?_)⟩
      rw [pow_succ, mul_div_cancel_right₀ _ (Units.ne_zero _), norm_pow, SymplecticTransfer.norm_unif]; rfl
    split_ifs at e with t
    exacts [⟨i, not_le.1 o, e.trans (le t)⟩, ⟨m, b, e⟩]

theorem Vec.cell (h : Vec c χ f) (m : k ∈ RamanujanSelberg.KO w N) (g : Good c (row k) χ) {b : LocalUpperBorel w N} (int : IsIntegralLocalMatrix₄ b.1.val) {S : Finset (Fin N)} (lt : ‖ϖ.val‖ < 1)
    (d : ∀ i, ent i b = if i ∈ S then ϖ else 1) :
    lift c (fun y => f (k * y)) (QuotientGroup.mk (k⁻¹ * b.1)) = (∏ i ∈ S, if Unr (χ i) then χ i ϖ else 0) * f k := by
  rw [Finset.prod_ite_zero]
  split_ifs with u
  · obtain ⟨n, o, e, cg⟩ := exists_borel_congruent_vecMul (c := c) (l := row k) (l' := row k ᵥ* b.1.val) (d := 1) (fun _ => norm_one) fun i => by
      have := small_of (c := c) (l := row k) int .refl i
      rw [d] at this; split_ifs at this with s
      swap; · exact this
      have t : row k i ∈ small c (row k) i := (g.rigid min g i).imp_right fun ⟨j, o, r, e⟩ => ⟨j, o.lt_of_ne fun e => r (e ▸ u i s), e⟩
      simpa using add_mem (sub_mem t (small_mul t lt.le)) this
    have o' := mul_mem (inv_mem o) m
    rw [← QuotientGroup.mk_mul_of_mem _ o', lift_mk (fun a b m => by rw [← mul_assoc, h.right _ b m])
      ((conj_mem_mirabolic_iff m o').2 ⟨int, by simpa only [row, _root_.mul_inv_rev, inv_inv, Units.val_mul, vecMul_vecMul] using cg.symm⟩),
      mul_assoc, mul_inv_cancel_left, h.left, ← Subgroup.coe_inv, h.left]
    simp [borelCharacter_apply, e, d, apply_ite (χ _)]
  push Not at u
  obtain ⟨i, s, r⟩ := u
  rw [zero_mul]
  refine lift_zero fun k' m' e => by_contra fun n => ?_
  have big {z} (m : z ∈ small c (row k) i) : ‖z‖ < ‖row k i‖ :=
    not_le.1 fun e => r fun u a => (g i).2 u a (small_mul (small_le m e) (sub_le a.le norm_one.le))
  rw [mul_assoc, mul_inv_cancel_left, h.left] at n
  obtain o | ⟨j, o, -, le⟩ := g.rigid min (h.good m' (right_ne_zero_of_mul n)) i
  · exact (big (Or.inl o)).false
  rw [← sub_sub_cancel (row k j * ent j b) (row k' j)] at le
  refine le.not_gt (sub_lt ?_ (big (Or.imp_right (.imp fun _ => .imp_left (·.trans_le o)) (small_of int ((conj_mem_mirabolic_iff m m').1 e).2 j))))
  obtain o | rfl := o.lt_or_eq
  · exact big (small_mul (Or.inr ⟨j, o, le_rfl⟩) (int j j))
  · rw [d, if_pos s, norm_mul]; exact mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt (big (zero_mem _))) lt

omit min in
variable (χ j) in
def eig : ℂ := (∑ S ∈ Finset.powersetCard j .univ, ∏ i ∈ S, (SymplecticTransfer.qv w : ℂ) ^ (Fin.rev i).1 * if Unr (χ i) then χ i (SymplecticTransfer.unif w) else 0) / (SymplecticTransfer.qv w : ℂ) ^ j.choose 2

theorem Vec.sum (h : Vec c χ f) (u : RamanujanSelberg.Unif w ϖ) (hj : j ≤ N) (g) : ∑ y ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), f (g * y) = eig j χ * f g := by
  have v : Vec c χ fun g => ∑ y ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), f (g * y) := ⟨fun b g => by simp only [mul_assoc, h.left, Finset.mul_sum], fun g k m => by
    simp only [mul_assoc]; exact sum_reps_mul (f := fun y => f (g * y)) (fun a b m => by rw [← mul_assoc, h.right _ b m]) m⟩
  obtain ⟨b, k, m, rfl⟩ : ∃ b : LocalUpperBorel w N, ∃ k ∈ RamanujanSelberg.KO w N, g = b * k := (SymplecticTransfer.exists_upper g N).elim fun k e =>
    ⟨⟨g * k, fun i j o => e.2 i j o (by omega)⟩, k⁻¹, inv_mem (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge e.1), by simp⟩
  rw [v.left, h.left, mul_left_comm]
  congr 1
  by_cases g : Good c (row k) χ
  swap; · rw [of_not_not (mt (v.good m) g), of_not_not (mt (h.good m) g), mul_zero]
  rw [sum_reps, ← sum_orb (inv_mem m), satake u hj _ (fun S => (∏ i ∈ S, if Unr (χ i) then χ i (SymplecticTransfer.unif w) else 0) * f k)]
  · simp only [eig, Finset.prod_mul_distrib, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  intro n o S
  have up : SymplecticTransfer.UniT n := o.1
  refine h.cell min m g (b := ⟨n * SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind S), fun i j (l : j < i) => by rw [LocalHarmonicAnalysis.Sph.mul_t, up i j l.le, one_apply_ne l.ne', zero_mul]⟩)
    (integralMatrix_mul (integral_of_mem_KO (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge o.2)) (LocalHarmonicAnalysis.Sph.t_int fun a => by rw [LocalHarmonicAnalysis.Sph.ind]; split_ifs <;> simp)) ((SymplecticTransfer.norm_lt_one_iff _).2 (SymplecticTransfer.norm_unif w).le) fun i => Units.ext ?_
  rw [val_ent, LocalHarmonicAnalysis.Sph.mul_t, up i i le_rfl, LocalHarmonicAnalysis.Sph.ind]; split_ifs <;> simp

omit min in
theorem exists_new [NeZero N] (h : ∀ i, ∀ᶠ u in nhds 1, χ i u = 1) : ∃ c, (∃ f, Vec c χ f ∧ f ≠ 0) ∧
    ∀ f, Vec c χ f → ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∀ g, ∑ y ∈ reps c (RamanujanSelberg.blockScalarDiagonal j ϖ), f (g * y) = eig j χ * f g :=
  ⟨_, (Nat.find_spec (exists_good h)).choose_spec.exists_vec, fun _ v _ u _ => v.sum (fun _ => Nat.find_min (exists_good h)) u⟩

end ArtinSoluble.L.Op.MirabolicTest
