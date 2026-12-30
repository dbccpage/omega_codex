import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.JacquetShalikaReduction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TwistedRankinSelbergLog

theorem hasSum_log {z : ℂ} (h : ‖z‖ < 1) : HasSum (fun k : ℕ => z ^ (k + 1) / (k + 1 : ℂ)) (-Complex.log (1 - z)) := by
  have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log h)
  simpa using this

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}

def ps (α : Fin n → ℂ) (r : ℕ) : ℂ := ∑ i, α i ^ r

def T (S : Finset (RamanujanSelberg.Pl F)) (α : RamanujanSelberg.Pl F → Fin n → ℂ) (β : RamanujanSelberg.Pl F → Fin m → ℂ) (t : ℝ) (x : RamanujanSelberg.Pl F × ℕ) : ℂ :=
  if x.1 ∈ S then 0 else ps (α x.1) (x.2 + 1) * ps (β x.1) (x.2 + 1) /
    (((x.2 + 1 : ℕ) : ℂ) * (((SymplecticTransfer.qv x.1 : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ))

def sq (S : Finset (RamanujanSelberg.Pl F)) (α : RamanujanSelberg.Pl F → Fin n → ℂ) (t : ℝ) (x : RamanujanSelberg.Pl F × ℕ) : ℝ :=
  if x.1 ∈ S then 0 else ‖ps (α x.1) (x.2 + 1)‖ ^ 2 * (SymplecticTransfer.qv x.1 : ℝ) ^ (-((x.2 + 1 : ℝ) * t)) / (x.2 + 1)

def Good (S : Finset (RamanujanSelberg.Pl F)) (α : RamanujanSelberg.Pl F → Fin n → ℂ) : Prop :=
  (∀ v ∉ S, ∀ i, ‖α v i‖ ^ 2 < (SymplecticTransfer.qv v : ℝ)) ∧ ∀ t : ℝ, 1 < t → Summable (sq S α t)

theorem good (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hn : 0 < n) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (hu : π.Unitary) {S : Finset (RamanujanSelberg.Pl F)}
    {α : RamanujanSelberg.Pl F → Fin n → ℂ} (h : RankinSelbergTheory.Sat π S α) : Good S α := by
  obtain ⟨h1, h2⟩ := hJ F n π S α hn hu h
  refine ⟨h1, fun t ht => ?_⟩
  let i : {v // v ∉ S} × ℕ → RamanujanSelberg.Pl F × ℕ := fun x => (x.1.1, x.2)
  have hi : Function.Injective i := fun x y e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  refine (hi.summable_iff fun x hx => ?_).1 ((h2 t ht).congr fun x => ?_)
  · have : x.1 ∈ S := by
      by_contra e
      exact hx ⟨(⟨x.1, e⟩, x.2), rfl⟩
    simp [sq, this]
  · simp [sq, i, x.1.2, ps]

variable {S : Finset (RamanujanSelberg.Pl F)} {α : RamanujanSelberg.Pl F → Fin n → ℂ} {β : RamanujanSelberg.Pl F → Fin m → ℂ}

theorem norm_T {s t : ℝ} (hs : s ≤ t) (x : RamanujanSelberg.Pl F × ℕ) : ‖T S α β t x‖ ≤ sq S α s x + sq S β s x := by
  by_cases h : x.1 ∈ S
  · simp [T, sq, h]
  have q1 : (1 : ℝ) < SymplecticTransfer.qv x.1 := SymplecticTransfer.one_lt_residueCard₇ x.1
  have q0 : (0 : ℝ) < SymplecticTransfer.qv x.1 := by linarith
  have k0 : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  have hc : ‖((x.2 + 1 : ℕ) : ℂ)‖ = (x.2 : ℝ) + 1 := by
    rw [Complex.norm_natCast]; push_cast; rfl
  simp only [T, sq, h, if_false]
  rw [norm_div, norm_mul, norm_mul, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos q0 _),
    Real.rpow_neg q0.le, ← add_div, ← add_mul, ← div_eq_mul_inv, div_div, mul_comm ((SymplecticTransfer.qv x.1 : ℝ) ^ _) ((x.2 : ℝ) + 1)]
  refine div_le_div₀ (by positivity) ?_ (mul_pos k0 (Real.rpow_pos_of_pos q0 _)) ?_
  · nlinarith [norm_nonneg (ps (α x.1) (x.2 + 1)), norm_nonneg (ps (β x.1) (x.2 + 1)),
      sq_nonneg (‖ps (α x.1) (x.2 + 1)‖ - ‖ps (β x.1) (x.2 + 1)‖)]
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1.le ?_) k0.le
    push_cast
    nlinarith

theorem summable_norm (ha : Good S α) (hb : Good S β) {t : ℝ} (ht : 1 < t) : Summable fun x => ‖T S α β t x‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_T le_rfl) ((ha.2 t ht).add (hb.2 t ht))

def g (S : Finset (RamanujanSelberg.Pl F)) (α : RamanujanSelberg.Pl F → Fin n → ℂ) (β : RamanujanSelberg.Pl F → Fin m → ℂ) (s : ℂ) (v : RamanujanSelberg.Pl F) : ℂ :=
  if v ∈ S then 1 else (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹

theorem small (ha : Good S α) (hb : Good S β) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {s : ℂ} (hs : 1 ≤ s.re) (i : Fin n) (j : Fin m) :
    ‖α v i * β v j * (SymplecticTransfer.qv v : ℂ) ^ (-s)‖ < 1 := by
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  have hp : ‖α v i‖ * ‖β v j‖ < SymplecticTransfer.qv v := by
    nlinarith [sq_nonneg (‖α v i‖ - ‖β v j‖), ha.1 v hv i, hb.1 v hv j]
  have nX : ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-s)‖ ≤ (SymplecticTransfer.qv v : ℝ)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le q1.le (by simpa using hs)
  rw [norm_mul, norm_mul]
  calc ‖α v i‖ * ‖β v j‖ * ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-s)‖ ≤ ‖α v i‖ * ‖β v j‖ * (SymplecticTransfer.qv v : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left nX (by positivity)
    _ < (SymplecticTransfer.qv v : ℝ) * (SymplecticTransfer.qv v : ℝ)⁻¹ := mul_lt_mul_of_pos_right hp (inv_pos.2 q0)
    _ = 1 := mul_inv_cancel₀ q0.ne'

theorem g_ne (ha : Good S α) (hb : Good S β) {s : ℂ} (hs : 1 ≤ s.re) (v : RamanujanSelberg.Pl F) : g S α β s v ≠ 0 := by
  unfold g
  split_ifs with h
  · exact one_ne_zero
  refine inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ e => ?_)
  have := small ha hb h hs i j
  rw [← sub_eq_zero.1 e] at this
  simp at this

theorem g_cont (ha : Good S α) (hb : Good S β) (v : RamanujanSelberg.Pl F) :
    ContinuousOn (fun t : ℝ => g S α β t v) (Set.Icc 1 2) := by
  intro t ht
  have hne := g_ne ha hb (s := (t : ℂ)) (by simpa using ht.1) v
  unfold g at hne ⊢
  split_ifs with h
  · exact continuousWithinAt_const
  simp only [h, if_false] at hne
  have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'
  have hc : Continuous fun y : ℝ => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(y : ℂ)) :=
    (by fun_prop : Continuous fun y : ℝ => -(y : ℂ)).const_cpow (Or.inl q0)
  have hh : ContinuousAt (fun y : ℝ => RankinSelbergTheory.eul (α v) (β v) (((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(y : ℂ)))) t := by
    unfold RankinSelbergTheory.eul
    exact (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      continuous_const.sub (continuous_const.mul hc)).continuousAt
  exact (hh.inv₀ (fun e => hne (by rw [e, inv_zero]))).continuousWithinAt

theorem exp_T (ha : Good S α) (hb : Good S β) {t : ℝ} (ht : 1 < t) :
    HasProd (g S α β (t : ℂ)) (Complex.exp (∑' x, T S α β t x)) := by
  have hs : Summable fun x => T S α β t x := (summable_norm ha hb ht).of_norm
  have h1 := (hs.hasSum.prod_fiberwise fun v => (hs.prod_factor v).hasSum).cexp
  refine h1.congr_fun fun v => ?_
  by_cases hv : v ∈ S
  · simp [g, T, hv]
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
  set X : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (-(t : ℂ)) with hX
  have lt : ∀ i j, ‖α v i * β v j * X‖ < 1 := fun i j => small ha hb hv (by simpa using ht.le) i j
  have s : HasSum (fun k => T S α β t (v, k)) (∑ i, ∑ j, -Complex.log (1 - α v i * β v j * X)) := by
    have w := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hasSum_log (lt i j)
    refine w.congr_fun fun k => ?_
    have eq : ((((SymplecticTransfer.qv v : ℝ) ^ (((k + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ))⁻¹ = X ^ (k + 1) := by
      rw [hX, Complex.ofReal_cpow q0.le, ← Complex.cpow_neg, ← Complex.cpow_nat_mul]
      congr 1
      push_cast
      ring
    simp only [T, hv, if_false, ps]
    rw [div_mul_eq_div_div, div_eq_mul_inv _ ((((SymplecticTransfer.qv v : ℝ) ^ _ : ℝ) : ℂ)), eq, Finset.sum_mul_sum, Finset.sum_div,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    push_cast
    ring
  simp only [Function.comp_apply, s.tsum_eq, g, hv, if_false, RankinSelbergTheory.eul]
  rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ne : 1 - α v i * β v j * X ≠ 0 := fun h => by
    have := lt i j
    rw [← sub_eq_zero.1 h] at this
    simp at this
  rw [Complex.exp_neg, Complex.exp_log ne]

theorem hasProd_g {L : ℂ → ℂ} (hL : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) {s : ℂ} (hs : 1 < s.re) : HasProd (g S α β s) (L s) := by
  refine (Subtype.val_injective.hasProd_iff fun v hv => ?_).1 ((hL s hs).congr_fun fun v => ?_)
  · have : v ∈ S := by
      by_contra h
      exact hv ⟨⟨v, h⟩, rfl⟩
    simp [g, this]
  · simp [g, v.2]

theorem exp_eq_L (ha : Good S α) (hb : Good S β) {L : ℂ → ℂ} (hL : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) {t : ℝ} (ht : 1 < t) :
    Complex.exp (∑' x, T S α β t x) = L t :=
  (exp_T ha hb ht).unique (hasProd_g hL (by simpa using ht))

theorem cont_T (ha : Good S α) (hb : Good S β) : ContinuousOn (fun t : ℝ => ∑' x, T S α β t x) (Set.Ioi 1) := by
  intro t ht
  rw [Set.mem_Ioi] at ht
  have h0 : 1 < (1 + t) / 2 := by linarith
  have c : ContinuousOn (fun y : ℝ => ∑' x, T S α β y x) (Set.Ici ((1 + t) / 2)) := by
    refine continuousOn_tsum (fun x => ?_) ((ha.2 _ h0).add (hb.2 _ h0)) fun x y hy => norm_T hy x
    have q0 : (SymplecticTransfer.qv x.1 : ℝ) ≠ 0 := (SymplecticTransfer.residueCard_pos₃ x.1).ne'
    refine Continuous.continuousOn ?_
    unfold T
    split_ifs
    · exact continuous_const
    refine continuous_const.div (continuous_const.mul (Complex.continuous_ofReal.comp ?_)) fun y => ?_
    · exact continuous_const.rpow (by fun_prop) fun _ => Or.inl q0
    · exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
        (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ x.1) _).ne')
  exact (c.continuousAt (Ici_mem_nhds (by linarith))).continuousWithinAt

theorem log_bound {Y H : ℝ → ℂ} (hY : ContinuousOn Y (Set.Ioc 1 2)) (hH : ContinuousOn H (Set.Icc 1 2))
    (h0 : ∀ t ∈ Set.Icc (1 : ℝ) 2, H t ≠ 0) (he : ∀ t ∈ Set.Ioc (1 : ℝ) 2, Complex.exp (Y t) = H t) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2, ‖Y t‖ ≤ C := by
  have m1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
  have h1 := h0 1 m1
  have ev : ∀ᶠ t in 𝓝[Set.Icc 1 2] (1 : ℝ), H t / H 1 ∈ Complex.slitPlane :=
    ((hH 1 m1).div_const _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [h1, Complex.one_mem_slitPlane]))
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 ev
  set δ := min (ε / 2) 1 with hδ
  have δ0 : 0 < δ := lt_min (half_pos ε0) one_pos
  have sl : ∀ t ∈ Set.Icc 1 (1 + δ), H t / H 1 ∈ Complex.slitPlane := fun t ht => by
    refine hε ⟨?_, ht.1, le_trans ht.2 (by have := min_le_right (ε / 2) 1; linarith)⟩
    have := min_le_left (ε / 2) 1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have sub : Set.Icc 1 (1 + δ) ⊆ Set.Icc (1 : ℝ) 2 := Set.Icc_subset_Icc le_rfl (by
    have := min_le_right (ε / 2) 1; linarith)
  set P : ℝ → ℂ := fun t => Complex.log (H t / H 1) + Complex.log (H 1) with hP
  have cP : ContinuousOn P (Set.Icc 1 (1 + δ)) := (((hH.mono sub).div_const _).clog sl).add continuousOn_const
  set W : ℝ → ℂ := fun t => Y t - P t with hW
  have cW : ContinuousOn W (Set.Ioc 1 (1 + δ)) :=
    (hY.mono fun t ht => ⟨ht.1, (sub ⟨ht.1.le, ht.2⟩).2⟩).sub (cP.mono Set.Ioc_subset_Icc_self)
  have int : ∀ t ∈ Set.Ioc 1 (1 + δ), ∃ k : ℤ, W t = k * (2 * Real.pi * I) := fun t ht => by
    refine Complex.exp_eq_one_iff.1 ?_
    have ht' := sub ⟨ht.1.le, ht.2⟩
    simp only [hW, hP, Complex.exp_sub, Complex.exp_add, he t ⟨ht.1, ht'.2⟩,
      Complex.exp_log (div_ne_zero (h0 t ht') h1), Complex.exp_log h1]
    field_simp [h0 t ht']
  have x₁ : 1 + δ ∈ Set.Ioc 1 (1 + δ) := ⟨by linarith, le_rfl⟩
  have const : ∀ t ∈ Set.Ioc 1 (1 + δ), W t = W (1 + δ) := by
    have ci : ContinuousOn (fun t => (W t).im / (2 * Real.pi)) (Set.Ioc 1 (1 + δ)) :=
      (Complex.continuous_im.comp_continuousOn cW).div_const _
    have val : ∀ t, ∀ k : ℤ, W t = k * (2 * Real.pi * I) → (W t).im / (2 * Real.pi) = k := fun t k h => by
      rw [h]
      simp
    intro t ht
    obtain ⟨k, hk⟩ := int t ht
    obtain ⟨l, hl⟩ := int _ x₁
    rcases eq_or_ne k l with rfl | hne
    · rw [hk, hl]
    exfalso
    have mem : ((min k l : ℤ) : ℝ) + 1 / 2 ∈ Set.uIcc ((k : ℤ) : ℝ) l := by
      have : min k l + 1 ≤ max k l := by omega
      have : ((min k l : ℤ) : ℝ) + 1 ≤ ((max k l : ℤ) : ℝ) := by exact_mod_cast this
      rw [Set.uIcc, Set.mem_Icc, ← Int.cast_min, ← Int.cast_max]
      constructor <;> linarith
    rw [← val t k hk, ← val _ l hl] at mem
    obtain ⟨w, hw, e⟩ : ((min k l : ℤ) : ℝ) + 1 / 2 ∈ (fun t => (W t).im / (2 * Real.pi)) '' Set.Ioc 1 (1 + δ) :=
      (isPreconnected_Ioc.image _ ci).ordConnected.uIcc_subset ⟨t, ht, rfl⟩ ⟨_, x₁, rfl⟩ mem
    obtain ⟨j, hj⟩ := int w hw
    simp only [val w j hj] at e
    have : (2 * j : ℤ) = 2 * min k l + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 2 * ((min k l : ℤ) : ℝ) + 1)
    omega
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cP
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY.mono fun t (ht : t ∈ Set.Icc (1 + δ) 2) => ⟨by linarith [ht.1], ht.2⟩)
  refine ⟨max B (‖W (1 + δ)‖ + A), fun t ht => ?_⟩
  rcases le_total (1 + δ) t with h | h
  · exact (hB t ⟨h, ht.2⟩).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have e : Y t = W (1 + δ) + P t := by rw [← const t ⟨ht.1, h⟩]; simp [hW]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hA t ⟨ht.1.le, h⟩))

end ArtinGaloisProofs.TwistedRankinSelbergLog
