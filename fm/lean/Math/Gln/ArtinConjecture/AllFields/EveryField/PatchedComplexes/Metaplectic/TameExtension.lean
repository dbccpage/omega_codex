import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.PowerResidueSymbolLogarithm
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.TameHaarMeasure
namespace ArtinAllFields.EF.Sh.Meta
open _root_.ArtinAllFields.Cx
variable {q : ℕ} {K : Type} [Field K] [NumberField K] {σ : K} {S : Set (Pl K)}

namespace Tm
open IsLocalRing Valued.toNormedField
variable {N n : ℕ} {v : Pl K}

section
variable {L : Type} [NormedField L] {ζ : AddChar (ZMod q) L} {φ : GL (Fin N) L → GL (Fin N) L → ZMod q} {a b c : GL (Fin N) L}

theorem IsLoc.int (h : IsLoc ζ φ) (k : IsInt a) (g) : φ g a = 0 := by rw [← one_mul a, h.right _ _ _ k, h.one]

theorem IsLoc.hom (h : IsLoc ζ φ) (hb : Commute a b) (hc : Commute a c) : φ a (b * c) - φ (b * c) a = φ a b - φ b a + (φ a c - φ c a) := by
  have := h.mul b a c
  rw [← hb.eq, hc.eq] at this
  linear_combination this - h.mul a b c - h.mul b c a

theorem IsLoc.swap (h : IsLoc ζ φ) (o : Odd q) (i j x) :
    φ (dg (Pi.mulSingle i x)) (dg (Pi.mulSingle j x)) = φ (dg (Pi.mulSingle j x)) (dg (Pi.mulSingle i x)) := by
  have key (w s t) (e1 : w * s = t * w) (e2 : w * t = s * w) (e3 : Commute s t) : φ s t = φ t s := by
    refine ((ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 o)).mul_left_cancel ?_
    linear_combination (norm := (simp only [e1, e2, e3.eq]; push_cast; ring)) h.mul w t s - h.mul s w s + h.mul s t w - h.mul w s t + h.mul t w t - h.mul t s w
  have e (k) : .swap L i j * dg (Pi.mulSingle k x) = dg (Pi.mulSingle (Equiv.swap i j k) x) * .swap L i j := by
    ext a b
    simp only [Units.val_mul, val_diagonalGL, Matrix.mul_diagonal, Matrix.diagonal_mul]
    obtain rfl | m := eq_or_ne (Equiv.swap i j a) b
    · simp [Matrix.swap, Pi.mulSingle_apply, Equiv.swap_apply_eq_iff]
    · simp [Matrix.swap, m]
  exact key (.swap L i j) _ _ (by rw [e, Equiv.swap_apply_left]) (by rw [e, Equiv.swap_apply_right]) ((Commute.all _ _).map dg)

theorem hom_gl [CharZero L] [NeZero q] {f : GL (Fin N) L → ZMod q} (h : ∀ a b, f (a * b) = f a + f b) (k : ∀ t, f (dg t) = 0) (a) : f a = 0 := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ a, a.1 = M → f a = 0) a.1 a.det_ne_zero
    (fun D d a e => ?_) (fun t a e => ?_) (fun A B dA dB hA hB a e => ?_) a rfl
  · rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at d
    rw [show a = dg fun i => .mk0 _ (d i (Finset.mem_univ i)) from Units.ext e, k]
  · let u : L →+ ZMod q := .mk' (fun c => f (.mkOfDetNeZero (Matrix.transvection t.i t.j c) (by simp [t.hij]))) fun x y => by
      rw [← h]; exact congrArg f (Units.ext (Matrix.transvection_mul_transvection_same _ _ t.hij x y).symm)
    have := u.map_nsmul (n := q) (a := t.c / q)
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, mul_div_cancel₀ _ (NeZero.ne _)] at this
    exact (congrArg f (Units.ext (by exact e))).trans this
  · rw [show a = .mkOfDetNeZero A dA * .mkOfDetNeZero B dB from Units.ext e, h, hA _ rfl, hB _ rfl, add_zero]

theorem levi_diagonalGL {R : Type} [CommRing R] (t : Fin n → Rˣ) (b : GL (Fin 1) R) : levi (dg t, b) = dg (Fin.snoc t b.det) := by
  apply Lc.block_ext <;> simp [Matrix.diagonal_apply, (Fin.castSucc_ne_last _).symm]
end

theorem norm_one_iff {x : v.adicCompletion K} : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  simp only [eq_iff_le_not_lt, norm_le_one_iff, norm_lt_one_iff]

theorem exists_gauss (h : Ok q σ S) (hv : v ∉ S) {ℓ : (v.adicCompletion K)ˣ → ZMod q} (k : IsLog σ ℓ) :
    ∃ ζ, IsRoot ζ ∧ ∀ s, ord s = 0 → Gauss ζ s.1 (ℓ s) := by
  classical
  have : NeZero q := ⟨h.odd.pos.ne'⟩
  have := Fintype.ofFinite (kv v)
  obtain ⟨z, hz, r, r'⟩ := exists_root h hv
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AddChar (ZMod q) _, ∀ j, ζ j = (z ^ j.val).1 := ⟨.zmodChar q (ζ := z.1) (congrArg Subtype.val r.pow_eq_one), fun _ => rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : AddChar (ZMod q) _, ∀ j, residue _ (z ^ j.val) = η j := ⟨.zmodChar q r'.pow_eq_one, fun _ => map_pow ..⟩
  have sm (x : v.adicCompletionIntegers K) : ‖x.1‖ < 1 ↔ residue _ x = 0 := by rw [res_zero, norm_lt_one_iff]
  have near (x y : v.adicCompletionIntegers K) : ‖x.1 - y.1‖ < 1 ↔ residue _ x = residue _ y := by rw [res_eq, norm_lt_one_iff]
  have un (x : v.adicCompletionIntegers K) (k : residue _ x ≠ 0) : ‖x.1‖ = 1 := (norm_le_one_iff.2 x.2).eq_of_not_lt (mt (sm x).1 k)
  have Z : IsRoot ζ := ⟨fun j => by rw [hζ, un _ (hη j ▸ (η.val_isUnit j).ne_zero)], fun i j n => by
    rw [hζ, hζ]
    exact un (z ^ i.val - z ^ j.val) fun e => n (ZMod.val_injective q (r'.pow_inj i.val_lt j.val_lt (by rwa [map_sub, sub_eq_zero, map_pow, map_pow] at e)))⟩
  obtain ⟨e, se, lc⟩ := Z.exists_sec (v.adicCompletion K)
  choose l hl using residue_surjective (R := v.adicCompletionIntegers K)
  obtain ⟨e', he⟩ : ∃ e' : kv v → ZMod q, ∀ x, residue _ x ≠ 0 → e' (residue _ x) = e x :=
    ⟨fun r => e (l r), fun x n => lc _ _ (by rw [un x n, near, hl])⟩
  refine ⟨ζ, Z, fun s hs => ?_⟩
  rw [ord_zero] at hs
  obtain ⟨t, ht⟩ : ∃ t : v.adicCompletionIntegers K, t.1 = s.1 := ⟨⟨_, hs.le⟩, rfl⟩
  have t0 : residue _ t ≠ 0 := by rw [Ne, res_zero, ht]; exact hs.not_lt
  obtain ⟨T, hT⟩ : ∃ T : Finset (kv v), ∀ r, r ∈ T ↔ r ≠ 0 ∧ e' r = 0 := ⟨Finset.univ.filter fun r => r ≠ 0 ∧ e' r = 0, by simp⟩
  refine ⟨e, _, T, (l ·), fun r => e' (residue _ t * r), se, fun r => norm_le_one_iff.2 (l r).2, (k.iff _ _ hs).2 ?_, fun x le => ?_⟩
  · have := gauss_fin η e' (residue_surjective.forall.2 fun x n j => by
      have m := mul_ne_zero (η.val_isUnit j).ne_zero n
      rw [← hη, ← map_mul] at m ⊢
      rw [he _ m, he _ n, ← se.rot _ (norm_pos_iff.1 (un x n ▸ one_pos)), hζ]; rfl) t0 hT
    rwa [← hη, ← map_pow, res_eq, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, ht, hz, Fintype.card_eq_nat_card, card_residueField_eq_absNorm] at this
  · lift x to v.adicCompletionIntegers K using norm_le_one_iff.1 le
    simp only [near, hl, sm, Finset.sum_ite_eq, hT]
    by_cases n : residue _ x = 0
    · simp only [n, ne_eq, not_true, false_and, if_false]
    · simp only [← map_mul, he x n, he (t * x) (by rw [map_mul]; exact mul_ne_zero t0 n), MulMemClass.coe_mul, ht]

theorem hom_torus {f : (Fin N → (v.adicCompletion K)ˣ) → ZMod q} (h : ∀ a b, f (a * b) = f a + f b) {ϖ} (hϖ : ord ϖ = 1)
    (un : ∀ t, (∀ i, ord (t i) = 0) → f t = 0) (pi : ∀ i, f (Pi.mulSingle i ϖ) = 0) (t) : f t = 0 := by
  induction t using Pi.mulSingle_induction with
  | one => exact hom_one h
  | mul a b ha hb => rw [h, ha, hb, add_zero]
  | mulSingle i x =>
    have := un (Pi.mulSingle i x / Pi.mulSingle i ϖ ^ ord x) fun j => by
      by_cases e : j = i <;> simp [Pi.mulSingle_apply, e, hom_div ord_mul, hom_zpow ord_mul, hom_one ord_mul, hϖ]
    rwa [hom_div h, hom_zpow h, pi, smul_zero, sub_zero] at this

theorem exists_local (h : Ok q σ S) (hv : v ∉ S) {ℓ : (v.adicCompletion K)ˣ → ZMod q} (k : IsLog σ ℓ) (N) : ∃ ζ φ, IsLoc (N := N) ζ φ ∧
    ∀ s t, φ (dg s) (dg t) - φ (dg t) (dg s) = -∑ i, (ord (t i) • ℓ (s i) - ord (s i) • ℓ (t i)) := by
  have : NeZero q := ⟨h.odd.pos.ne'⟩
  have : ProperSpace (v.adicCompletion K) := Valued.integer.properSpace_iff_compactSpace_integer.2
    (inferInstanceAs (CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K))))
  obtain ⟨ζ, z, G⟩ := exists_gauss h hv k
  obtain ⟨φ, H⟩ := z.exists_loc N
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  obtain ⟨B, hB⟩ : ∃ B : _ → _ → ZMod q, ∀ s t, B s t = φ (dg s) (dg t) - φ (dg t) (dg s) + ∑ i, (ord (t i) • ℓ (s i) - ord (s i) • ℓ (t i)) := ⟨_, fun _ _ => rfl⟩
  have skew (s t) (e : B t s = 0) : B s t = 0 := by rw [hB, Finset.sum_sub_distrib] at e ⊢; linear_combination -e
  have hom (s a b) : B s (a * b) = B s a + B s b := by
    simp only [hB, map_mul, H.hom ((Commute.all s a).map dg) ((Commute.all s b).map dg), Pi.mul_apply, ord_mul, k.mul, add_smul, smul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have nm {s : Fin N → (v.adicCompletion K)ˣ} (e : ∀ i, ord (s i) = 0) (i) : ‖(s i).1‖ = 1 := norm_one_iff.2 (ord_zero.1 (e i))
  have un (s) (e : ∀ i, ord (s i) = 0) : ∀ t, B s t = 0 := by
    refine hom_torus (hom s) hϖ (fun t e' => by simp [hB, e, e', H.int (isInt_diagonalGL (nm e)), H.int (isInt_diagonalGL (nm e'))]) fun j => ?_
    rw [hB, H.gauss s j ϖ _ (nm e) (fun x => ?_) (G _ (e j)), H.int (isInt_diagonalGL (nm e))]
    · simp [e, Pi.mulSingle_apply, apply_ite ord, hϖ, hom_one ord_mul]
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simp
    rw [norm_le_one_iff, norm_lt_one_iff, map_mul, map_inv₀, val_eq, val_eq, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero,
      WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega
  refine ⟨ζ, φ, H, fun s t => eq_neg_of_add_eq_zero_left ((hB s t).symm.trans ?_)⟩
  refine hom_torus (hom s) hϖ (fun t e => skew _ _ (un t e s)) (fun i => skew _ _ (hom_torus (hom _) hϖ (fun t e => skew _ _ (un t e _)) (fun j => ?_) s)) t
  rw [hB, H.swap h.odd, sub_self, zero_add]
  exact Finset.sum_eq_zero fun l _ => by simp only [Pi.mulSingle_apply]; split_ifs <;> simp [hom_one ord_mul, hom_one k.mul]

theorem localComponent_rat_diagonalGL (s : Fin N → Kˣ) : Lc.evG v (rat (dg s)) = dg fun i => Lc.evU v (princ (s i)) := by rw [Lc.evalGL_rat, map_diagonalGL₅]; rfl

variable (σ v) in
structure IsAt (φ : GA K (n + 1) → GA K (n + 1) → ZMod q) : Prop where
  mul : ∀ g g' a, φ (g * g') a = φ g (g' * a) + φ g' a - φ g g'
  one : ∀ g, φ g 1 = 0
  right : ∀ g a u, IsInt (Lc.evG v u) → φ g (a * u) = φ g a
  last : ∀ x y, φ (rat (dg (Pi.mulSingle (.last n) x))) (rat (dg (Pi.mulSingle (.last n) y))) = 0
  comm : ∀ s t, φ (rat (dg s)) (rat (dg t)) - φ (rat (dg t)) (rat (dg s)) = tame q σ v (∏ i, s i) (∏ i, t i) - ∑ i, tame q σ v (s i) (t i)
  unit : ∀ u : Kˣ, v.valuation K u = 1 → ∀ a : GA K n × GA K 1, φ (rat (dg (Pi.mulSingle (.last n) u))) (levi a) = ordAt v a.1.det • lg q σ v u

theorem IsInt.det {u : GL (Fin N) (v.adicCompletion K)} (k : IsInt u) : ‖u.det.1‖ = 1 := by
  have le (u : GL (Fin N) (v.adicCompletion K)) (k : ∀ i j, ‖u.1 i j‖ ≤ 1) : ‖u.det.1‖ ≤ 1 := by
    rw [← mem_integers_iff_norm_le_one₂₆, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_integers_iff_norm_le_one₂₆.2 (k _ _))
  have := le _ k.2
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this
  exact (le _ k.1).antisymm this

theorem exists_at (h : Ok q σ S) (n) (v) (hv : v ∉ S) : ∃ φ, IsAt (q := q) (n := n) σ v φ := by
  have : NeZero q := ⟨h.odd.pos.ne'⟩
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨ℓ, k⟩ := h.exists_log hv
  obtain ⟨ζ, φ, H, C⟩ := exists_local h hv k (n + 1)
  obtain ⟨d, hd⟩ : ∃ d : (v.adicCompletion K)ˣ →* _, ∀ x, d x = dg (Pi.mulSingle (.last n) x) :=
    ⟨dg.comp (MonoidHom.mulSingle (fun _ => (v.adicCompletion K)ˣ) (Fin.last n)), fun _ => rfl⟩
  have di {x} (e : ‖x.1‖ = 1) : IsInt (d x) := hd x ▸ isInt_diagonalGL fun i => by rw [Pi.mulSingle_apply]; split_ifs <;> simp [e]
  have C1 (x t) : φ (d x) (dg t) - φ (dg t) (d x) = ord x • ℓ (t (.last n)) - ord (t (.last n)) • ℓ x := by
    simp [hd, C, Fin.sum_univ_castSucc, hom_one ord_mul, hom_one k.mul]
  have C2 (x y) : φ (d x) (d y) - φ (d y) (d x) = ord x • ℓ y - ord y • ℓ x := by rw [hd y, C1, Pi.mulSingle_eq_same]
  have cm (x a) : Commute (d x) (levi a) := by rw [hd]; apply Lc.block_ext <;> simp [mul_comm]
  have C3 (x) := hom_gl (f := fun a => φ (d x) (levi (a, 1)) - φ (levi (a, 1)) (d x))
    (fun a b => by rw [← H.hom (cm x _) (cm x _), ← map_mul, Prod.mk_mul_mk, mul_one]) fun t => by simp [levi_diagonalGL, C1, hom_one ord_mul, hom_one k.mul]
  have C4 (x a b) : φ (d x) (levi (a, b)) - φ (levi (a, b)) (d x) = ord x • ℓ b.det - ord b.det • ℓ x := by
    rw [show (a, b) = (a, 1) * (dg 1, b) by simp, map_mul, H.hom (cm x _) (cm x _), C3, levi_diagonalGL, C1, Fin.snoc_last, zero_add]
  have dd (x) : (d x).det = x := by rw [hd, det_diagonalGL₄, Fintype.prod_pi_mulSingle']
  have e (u) : Lc.evG v (rat (dg (Pi.mulSingle (.last n) u))) = d (Lc.evU v (princ u)) := by
    rw [localComponent_rat_diagonalGL, hd]
    exact congrArg dg (funext fun i => by simp only [Pi.mulSingle_apply]; split_ifs <;> simp only [map_one])
  refine ⟨fun g a => φ (Lc.evG v g) (Lc.evG v a) - φ (d (Lc.evG v g).det) (d (Lc.evG v a).det), fun g g' a => ?_, fun g => ?_, fun g a u m => ?_,
    fun x y => by simp only [e, dd, sub_self], fun s t => ?_, fun u hu a => ?_⟩
  · simp only [map_mul, H.mul]; ring
  · simp only [map_one, H.one, sub_self]
  · simp only [map_mul, H.right _ _ _ m, H.right _ _ _ (di m.det)]
  · rw [sub_sub_sub_comm, C2]
    simp only [localComponent_rat_diagonalGL, C, det_diagonalGL₄, k.tame_eq, ordAt_eq, map_prod]; ring
  · rw [e, dd, k.lg_eq hu, ordAt_eq, Lc.evalUnits_det, Lc.evalGL_levi, Lc.det_levi]
    rw [← val_princ] at hu
    rw [eq_add_of_sub_eq (C4 ..), eq_add_of_sub_eq (C2 ..)]
    simp only [H.int (di (norm_one_iff.2 hu)), ord_zero.2 hu, ord_mul, add_smul, zero_smul]; ring

theorem eventually_le (x : Af K) : ∀ᶠ v : Pl K in .cofinite, ArtinSoluble.Z.K.Ad.val v x ≤ 1 := x.2

theorem eventually_int (a : GA K N) : ∀ᶠ v : Pl K in .cofinite, IsInt (Lc.evG v a) := by
  have (a : GA K N) : ∀ᶠ v : Pl K in .cofinite, ∀ i j, ‖(Lc.evG v a).1 i j‖ ≤ 1 := by
    simp only [Filter.eventually_all, norm_le_one_iff]; exact fun i j => eventually_le (a.1 i j)
  exact (this a).and (this a⁻¹)

theorem eventually_ord (a : (Af K)ˣ) : ∀ᶠ v in .cofinite, ordAt v a = 0 := (eventually_int (dg fun _ : Fin 1 => a)).mono fun v k => by
  simpa only [← Lc.evalUnits_det, det_diagonalGL₄, Fin.prod_univ_one, norm_one_iff, ordAt_eq, ord_zero] using k.det

theorem hasSum_off {f : Pl K → ZMod q} (h : ∀ᶠ v in .cofinite, v ∉ S → f v = 0) : HasSum (fun v : ↥Sᶜ => f v) (∑ᶠ v ∈ Sᶜ, f v) := by
  have fin : (Function.support fun v : ↥Sᶜ => f v).Finite :=
    Filter.eventually_cofinite.1 ((Subtype.val_injective.tendsto_cofinite.eventually h).mono fun v k => k v.2)
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum _ fin]
  exact hasSum_sum_of_ne_finset_zero fun v n => by_contra fun k => n (fin.mem_toFinset.2 k)

end Tm
open Tm

theorem exists_tame (h : Ok q σ S) (n : ℕ) : ∃ φ, IsTame (n := n) q σ S φ := by
  choose! φ H using exists_at h n
  have A (g a) := hasSum_off (S := S) (f := (φ · g a)) ((eventually_int a).mono fun v k hv => by rw [← one_mul a, (H v hv).right _ _ _ k, (H v hv).one])
  have B (x y) := hasSum_off (S := S) (f := (tame q σ · x y)) (((eventually_ord (princ x)).and (eventually_ord (princ y))).mono fun v k hv => by
    simp only [tame, k.1, k.2, zpow_zero, div_one, h.powerResidueSymbolLog_one hv])
  refine ⟨fun γ a => ∑ᶠ v ∈ Sᶜ, φ v (rat γ) a, fun γ γ' a => ?_, fun γ => finsum_mem_of_eqOn_zero fun v hv => (H v hv).one _,
    fun γ a u m => finsum_mem_congr rfl fun v hv => (H v hv).right _ _ _ ?_, fun x y => finsum_mem_of_eqOn_zero fun v hv => (H v hv).last x y, fun s t => ?_,
    fun u hu a => finsum_mem_congr rfl fun v hv => (H v hv).unit u ((val_princ u).symm.trans (hu v hv)) a⟩
  · exact (A _ _).unique ((((A _ _).add (A _ _)).sub (A _ _)).congr_fun fun v => by rw [map_mul, (H v v.2).mul])
  · rw [Lc.mem_cong_one] at m
    rw [← (Lc.evalGL_part Sᶜ v u).trans (if_pos hv)]
    exact ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 (m.1 i j v), fun i j => Valued.toNormedField.norm_le_one_iff.2 (m.2 i j v)⟩
  · exact ((A _ _).sub (A _ _)).unique (((B _ _).sub (hasSum_sum fun i _ => B _ _)).congr_fun fun v => (H v v.2).comm s t)

end ArtinAllFields.EF.Sh.Meta
