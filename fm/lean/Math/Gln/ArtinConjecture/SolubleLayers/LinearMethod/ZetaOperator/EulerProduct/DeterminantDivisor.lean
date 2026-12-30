import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.LocalHeckeOperators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
noncomputable section
namespace ArtinSoluble.L.Op.ZetaEulerProduct
open Classical NumberField AdelicRules Filter Topology
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} (I : Set (RamanujanSelberg.Pl K))

def jH (w : RamanujanSelberg.Pl K) : GL (Fin N) (w.adicCompletion K) →* FiniteAdelicGeneralLinear₂ K N := .mk' (finitePlaceInclusion₂ w) localEmbedding_mul₅

theorem finite_detOrder_ne_zero (x : FiniteAdelicGeneralLinear₂ K N) : {w | dg (cpt w x) ≠ 0}.Finite :=
  ((IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 x.det.isUnit).2.mono fun w h => detOrder_eq_iff.2 (by rw [← ev_det]; exact h) :
    ∀ᶠ w in cofinite, dg (cpt w x) = 0)

def deg (x : FiniteAdelicGeneralLinear₂ K N) : I →₀ ℤ := (Finsupp.ofSupportFinite _ (finite_detOrder_ne_zero x)).subtypeDomain (· ∈ I)

@[simp] theorem deg_apply (x : FiniteAdelicGeneralLinear₂ K N) (w) : deg I x w = dg (cpt w.1 x) := rfl

def pw (s : ℂ) : FiniteAdelicGeneralLinear₂ K N →* ℂ where
  toFun x := (adet x : ℂ) ^ s
  map_one' := by simp [adet]
  map_mul' a b := by
    have f (x : FiniteAdelicGeneralLinear₂ K N) : (Function.mulSupport fun w => ‖(cpt w x).val.det‖).Finite := (finite_detOrder_ne_zero x).subset fun w n e => n (by simp [norm_det, e])
    have p (x : FiniteAdelicGeneralLinear₂ K N) : 0 ≤ adet x := finprod_nonneg fun _ => norm_nonneg _
    rw [← Complex.mul_cpow_ofReal_nonneg (p a) (p b)]; simp [adet, finprod_mul_distrib (f a) (f b)]

theorem pw_jF_eq_absNorm_pow_dg (s) (w : RamanujanSelberg.Pl K) (g : GL (Fin N) _) : pw s (finitePlaceInclusion₂ w g) = ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ^ dg g := by
  show (adet _ : ℂ) ^ s = _
  rw [adet, finprod_eq_single _ w fun v n => by simp [cpt_jF_of_ne n], component_localEmbedding₃, norm_det, ← Real.rpow_intCast,
    ← Complex.cpow_mul_ofReal_nonneg (by positivity), ← Complex.cpow_int_mul]
  simp

variable (Φ : FiniteAdelicGeneralLinear₂ K N → ℂ)

def piece (E : Set I) (n : I →₀ ℤ) (x : FiniteAdelicGeneralLinear₂ K N) : ℂ := if deg I x = n ∧ ∀ w ∉ E, IsIntegralLocalMatrix₄ (cpt w.1 x).val then Φ (part Iᶜ x) else 0

variable {I Φ}

theorem piece_eq (w : I) (n x) : piece I Φ ∅ n x = if IsIntegralLocalMatrix₄ (cpt w.1 x).val then piece I Φ {w} n x else 0 := by
  rw [piece, piece, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2 w id, h.1, fun v _ => h.2 v id⟩, fun h => ⟨h.2.1, fun v _ => (eq_or_ne v w).elim (· ▸ h.1) (h.2.2 v)⟩⟩ rfl rfl

theorem piece_conv (w : I) (g n x) :
    ∑ y ∈ orb g, piece I Φ ∅ (n - .single w (dg g)) ((finitePlaceInclusion₂ w.1 y.out)⁻¹ * x) = cnt g (cpt w.1 x).val * piece I Φ {w} n x := by
  rw [cnt_eq, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y m => ?_
  have off {v} (h : v ≠ w.1) : cpt v ((finitePlaceInclusion₂ w.1 y.out)⁻¹ * x) = cpt v x := by simp [cpt_jF_of_ne h]
  rw [piece_eq w, map_mul, map_inv, component_localEmbedding₃, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, boole_mul]
  refine if_congr .rfl (if_congr (and_congr (eq_sub_iff_add_eq.trans (Eq.congr_left (Finsupp.ext fun v => ?_)))
    (forall₂_congr fun v h => by rw [off (Subtype.coe_ne_coe.2 h)])) (congrArg Φ (part_eq_iff.2 fun v h => off fun e => h (e ▸ w.2))) rfl) rfl
  obtain rfl | h := eq_or_ne v w
  · simp [dg_out_eq_of_mem_orb m]
  · rw [Finsupp.add_apply, deg_apply, off (Subtype.coe_ne_coe.2 h)]; simp [h]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) V} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {v u : V} {s : ℂ}

theorem acts_cnt {w : I} {g n c} (h : Acts ρ (pw s) U v u (piece I Φ ∅ (n - .single w (dg g))) c) {a : ℂ}
    (e : ∑ y ∈ orb g, ρ (finitePlaceInclusion₂ w.1 y.out) u = a • u) :
    Acts ρ (pw s) U v u (fun x => cnt g (cpt w.1 x).val * piece I Φ {w} n x) (a * ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ dg g * c) := by
  simp only [← piece_conv]
  exact h.conv (fun y m => by rw [pw_jF_eq_absNorm_pow_dg, dg_out_eq_of_mem_orb m]) e

theorem cnt_zero {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} (ϖ : (w.adicCompletion K)ˣ) (x) :
    cnt (N := N) (RamanujanSelberg.blockScalarDiagonal 0 ϖ) x = if IsIntegralLocalMatrix₄ x then 1 else 0 := by
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) 1
  rw [show RamanujanSelberg.blockScalarDiagonal 0 ϖ = (1 : GL (Fin N) _) from Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal]), cnt_eq, show orb 1 = {(QuotientGroup.mk 1 : _ ⧸ RamanujanSelberg.KO w N)} by
    ext; simp only [mem_orb, (Commute.one_right _).eq, QuotientGroup.mk_mul_of_mem, SetLike.coe_mem, exists_const, Finset.mem_singleton, eq_comm],
    Finset.sum_singleton, e, one_mul]
  exact if_congr (by rw [← integral_mul_mul_iff_of_mem_KO (x := x) (inv_mem b.2) (one_mem _), Units.val_one, mul_one]) rfl rfl

def unif (w : RamanujanSelberg.Pl K) := Classical.epsilon (RamanujanSelberg.Unif w)

theorem unif_spec (w : RamanujanSelberg.Pl K) : RamanujanSelberg.Unif w (unif w) := Classical.epsilon_spec <|
  (w.valuedAdicCompletion_surjective K (WithZero.exp (-1))).elim fun x e => ⟨.mk0 x ((map_ne_zero _).1 (e.trans_ne WithZero.exp_ne_zero)), e⟩

variable {H : RamanujanSelberg.Pl K → Polynomial ℂ} (eig : ∀ w : I, ∀ j ≤ N, ∑ y ∈ orb (RamanujanSelberg.blockScalarDiagonal j (unif w.1)), ρ (finitePlaceInclusion₂ w.1 y.out) u = eigen w.1 (H w) j • u)
include eig

set_option maxHeartbeats 800000 in
theorem exists_acts (base : Acts ρ (pw s) U v u (piece I Φ ∅ 0) 1) (ξ : V →ₗ[ℂ] ℂ) :
    ∃ c : _ → ℂ, (∀ n, Acts ρ (pw s) U v u (piece I Φ ∅ n) (c n)) ∧ ∀ (w : I) n, ∑ j ∈ .range (N + 1),
      (H w).coeff j * ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) ^ j * (c (n - .single w j) * ξ u) = if n w = 0 then c n * ξ u else 0 := by
  let a (w : I) (j : ℕ) : ℂ := (-1) ^ j * Ideal.absNorm w.1.asIdeal ^ j.choose 2
  have tam (w : I) (n x) : ∑ j ∈ .range (N + 1), a w j * (cnt (RamanujanSelberg.blockScalarDiagonal j (unif w.1)) (cpt w.1 x).val * piece I Φ {w} n x) =
      if n w = 0 then piece I Φ ∅ n x else 0 := by
    have := congrArg (Int.cast (R := ℂ)) (sum_cnt (x := (cpt w.1 x).val) (unif_spec w.1))
    push_cast at this
    simp only [← mul_assoc, ← Finset.sum_mul, a, this, Units.val_inj, exists_eq_right, piece_eq w]
    obtain rfl | h := eq_or_ne (deg I x) n
    · by_cases h : dg (cpt w.1 x) = 0 <;> simp [mem_KO_iff_isIntegralLocalMatrix, h]
    · simp [piece, h]
  have neg {n : I →₀ ℤ} {w} (h : n w < 0) : Acts ρ (pw s) U v u (piece I Φ ∅ n) 0 := by
    have (x : FiniteAdelicGeneralLinear₂ K N) : piece I Φ ∅ n x = 0 := if_neg fun k => by
      obtain ⟨z, e⟩ := isIntegralLocalMatrix_iff_mem_range.1 (k.2 w id)
      have := detOrder_eq_iff.1 (DFunLike.congr_fun k.1 w)
      rw [← e, ← RingHom.map_det] at this
      exact (neg_pos.2 h).not_ge (WithZero.exp_le_exp.1 (this.ge.trans z.det.2))
    simp [Acts, this]
  have (n : I →₀ ℤ) : ∃ c, Acts ρ (pw s) U v u (piece I Φ ∅ n) c := by
    induction n using (InvImage.wf (Finsupp.mapRange (α := I) Int.toNat Int.toNat_zero) wellFounded_lt).induction with | h n ih =>
    obtain rfl | ne := eq_or_ne n 0
    · exact ⟨_, base⟩
    obtain ⟨w, ne : n w ≠ 0⟩ := Finsupp.ne_iff.1 ne
    obtain l | l := ne.lt_or_gt
    · exact ⟨_, neg l⟩
    choose c h using fun j : ℕ => ih (n - .single w (j + 1 : ℕ)) (Finsupp.lt_def.2 ⟨fun v => by
      simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega, w, by
      simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, Finsupp.single_eq_same]; omega⟩)
    have := Acts.sum (s := .range N) (fun j => -a w (j + 1)) fun j m =>
      acts_cnt ((detOrder_diagonal (unif_spec w.1) (i := j + 1) (Finset.mem_range.1 m)).symm ▸ h j :) (eig w (j + 1) (Finset.mem_range.1 m))
    refine ⟨_, (congrArg (Acts ρ (pw s) U v u · _) (funext fun x => ?_)).mp this⟩
    have t := tam w n x
    rw [if_neg ne, Finset.sum_range_succ', cnt_zero] at t
    simpa [a, piece_eq w, neg_eq_iff_add_eq_zero] using t
  choose c h using this
  refine ⟨c, h, fun w n => ?_⟩
  have := Acts.sum (s := .range (N + 1)) (a w) (fun j m => acts_cnt (n := n) (h _) (eig w j (Finset.mem_range_succ_iff.1 m))) _ QuotientGroup.out_eq' ξ
  simp only [tam] at this
  refine Eq.trans ?_ (this.unique ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j m => ?_
    have q := q_ne (w := w.1)
    rw [detOrder_diagonal (unif_spec _) (Finset.mem_range_succ_iff.1 m)]
    obtain e | e := neg_one_pow_eq_or ℂ j <;> simp only [a, eigen, e, zpow_natCast] <;> field_simp
  · split_ifs
    exacts [h n _ QuotientGroup.out_eq' ξ, by simp]

omit eig in
theorem sum_star (w : RamanujanSelberg.Pl K) (s : ℂ) {H : Polynomial ℂ} (d : H.natDegree = N) :
    ∑ i ∈ .range (N + 1), (-1) ^ i * Ring.inverse (Ideal.absNorm w.asIdeal : ℂ) ^ (N * i - i.choose 2) *
      (eigen w H (N - i) / eigen w H N * ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) ^ (-i : ℤ)) =
      H.reverse.eval ((Ideal.absNorm w.asIdeal : ℂ) ^ (s - 1)) / H.leadingCoeff := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (d ▸ H.reverse_natDegree_le)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i m => ?_
  rw [Finset.mem_range_succ_iff] at m
  rw [Polynomial.coeff_reverse, Polynomial.leadingCoeff, d, Polynomial.revAt_le m, eigen, eigen]
  clear d
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m
  have a : (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by qify; simp only [Nat.cast_choose_two]; push_cast; ring
  have b : (i + j) * i = i.choose 2 + i + i * j + i.choose 2 := by qify; simp only [Nat.cast_choose_two]; ring
  have q0 := (Nat.cast_ne_zero (R := ℂ)).2 (q_ne (w := w))
  generalize (Ideal.absNorm w.asIdeal : ℂ) = q at q0
  have : (-1 : ℂ) ≠ 0 := by simp
  simp [a, b, pow_add, Complex.cpow_sub _ _ q0, Complex.cpow_neg, div_pow]
  field_simp

end ArtinSoluble.L.Op.ZetaEulerProduct
