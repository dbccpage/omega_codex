import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
variable {K W R : Type} [Field K] [NumberField K] [CommRing W] [CommRing R] {j p : ℕ} [hj : Fact j.Prime] {e : AddChar ℚ W}
open ArtinSoluble.Z.K.Ad (alg_mem of_alg_mem)

theorem int_le (v : Pl K) (x : 𝓞 K) : v.valuation K (x : K) ≤ 1 := v.valuation_le_one x

theorem exists_int {x : Af K} (h : ∀ v, val v x ≤ 1) (m : ℕ) [NeZero m] : ∃ a : 𝓞 K, ∀ v, val v (algebraMap K _ a - x) ≤ v.valuation K m := by
  obtain ⟨a, k⟩ := ArtinSoluble.Z.K.Ad.approx_box (fun _ : Unit => x) (NeZero.ne (m : K))
  have k v : val v (algebraMap K _ (a ()) - x) ≤ v.valuation K m := ArtinSoluble.Z.K.Ad.mem_box.1 k () v trivial
  obtain ⟨b, e⟩ := of_alg_mem (x := a ()) fun v => by
    have := (val v).map_add_le ((k v).trans (valuation_nat_le v m)) (h v)
    rwa [sub_add_cancel] at this
  exact ⟨b, e ▸ k⟩

theorem val_of_ev {v : Pl K} {x : Af K} {a : K} (h : ev v x = algebraMap K _ a) : val v x = v.valuation K a := by rw [val_eq, h, ArtinSoluble.Z.K.Ad.v_alg]

theorem isWildMultiple_iff {z : K} (h : ∀ v ∉ wild j K, v.valuation K z ≤ 1) : IsWildMultiple j z ↔ ∃ x : 𝓞 K, z = j * x := by
  refine ⟨fun d => ?_, by rintro ⟨x, rfl⟩ v -; rw [map_mul]; exact mul_le_of_le_one_right' (int_le v x)⟩
  obtain ⟨b, e⟩ := of_alg_mem (x := z / j) fun v => show val v _ ≤ 1 by
    rw [val_alg, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    by_cases m : v ∈ wild j K
    exacts [d v m, (h v m).trans (valuation_tame m).ge]
  exact ⟨b, by rw [e, mul_div_cancel₀ _ (NeZero.ne _)]⟩

theorem exists_rep {z : K} (h : IsWildUnit j z) : ∃ u : Res K j, ∀ u', IsWildMultiple j (z - rep u') ↔ u' = u := by
  obtain ⟨a, k⟩ := exists_int (x := (atJ j z).1) (fun v => by
    rw [atJ, valuation_part, principalIdeleOrOne, dif_neg h.ne]; split_ifs with m; exacts [((val_alg z).trans (h v m)).le, le_rfl]) j
  have k : IsWildMultiple j (a - z) := fun v m => (val_of_ev (by rw [map_sub, map_sub, atJ, ev_part, if_pos m, principalIdeleOrOne, dif_neg h.ne]; rfl)).ge.trans (k v)
  refine ⟨Ideal.Quotient.mk _ a, fun u => ?_⟩
  have : IsWildMultiple j (z - rep u) ↔ IsWildMultiple j ((a - u.out : 𝓞 K) : K) :=
    ⟨fun c v m => by simpa [rep] using Valuation.map_add_le _ (k v m) (c v m), fun c v m => by simpa [rep] using Valuation.map_add_le _ (k.symm v m) (c v m)⟩
  conv_rhs => rw [eq_comm, ← Ideal.Quotient.mk_out u, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [this, isWildMultiple_iff fun v _ => int_le v _]
  exact exists_congr fun x => by rw [RingOfIntegers.ext_iff]; simp

theorem val_j (v : Pl K) : v.valuation K j = exp (log (v.valuation K j)) := (WithZero.exp_log (by simp [hj.out.ne_zero])).symm
theorem log_j (v : wild j K) : log (v.1.valuation K j) < 0 := WithZero.exp_lt_exp.1 ((val_j v.1).symm.trans_lt (mem_wild.1 v.2))

variable (K) in
theorem nonempty_dat (he : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) : Nonempty (Dat K j e) := by
  let M : Submodule (𝓞 K) K := {
    carrier := {b | Perp e b}
    zero_mem' := by simp [Perp]
    add_mem' a b x := by rw [add_mul, AddChar.map_add_eq_mul, a x, b x, one_mul]
    smul_mem' c b h x := (congrArg (tr e) (by simp only [Algebra.smul_def, map_mul]; ring)).trans (h (c * x)) }
  let d := (integralBasis K).traceDual
  have dm i : d i ∈ M := perp_iff.2 fun k => by
    rw [tr_apply, Module.Basis.trace_traceDual_mul, he]; split_ifs <;> simp [hj.out.ne_one]
  have := d.index_nonempty
  choose i mx using fun v : Pl K => Finite.exists_max fun i => v.valuation K (d i)
  choose π hπ using fun v : Pl K => exists_int (x := (unif v).1) (fun w => by rw [valuation_unif]; split_ifs <;> decide) (j ^ 2)
  have sq (w : wild j K) : w.1.valuation K (j ^ 2 : ℕ) < w.1.valuation K j := by
    rw [Nat.cast_pow, map_pow]; exact pow_lt_self_of_lt_one₀ (by rw [val_j]; exact WithZero.exp_pos) (mem_wild.1 w.2) one_lt_two
  refine ⟨fun v => -log (v.1.valuation K (d (i v))), fun b => ?_, (π ·), fun v w => ?_, fun v w n => ?_⟩
  · have (v : Pl K) := WithZero.exp_log ((v.valuation K).ne_zero_iff.2 (d.ne_zero (i v)))
    simp only [neg_neg, this]
    refine ⟨fun h v => ?_, fun h => ArtinSoluble.Z.K.Ad.of_local M (x := b) fun w => ?_⟩
    · rw [← d.sum_repr b]
      refine Valuation.map_sum_le _ fun k _ => ?_
      have n : ¬ j ∣ (d.repr b k).den := (he _).1 (by simpa [d, tr_apply] using perp_iff.1 h k)
      generalize d.repr b k = r at n
      have : v.1 ∉ wild r.den K := fun m => by
        obtain ⟨x, y, c⟩ := (hj.out.coprime_iff_not_dvd.2 n).cast (R := 𝓞 K)
        exact v.1.isPrime.one_notMem (c ▸ add_mem (Ideal.mul_mem_left _ _ v.2) (Ideal.mul_mem_left _ _ m))
      rw [Rat.smul_def, map_mul, Rat.cast_def, map_div₀, valuation_tame this, div_one]
      exact (mul_le_of_le_one_left' (by simpa using int_le v.1 r.num)).trans (mx _ k)
    by_cases m : w ∈ wild j K
    · obtain ⟨r, n, k⟩ := ArtinSoluble.Z.K.Ad.away (w := w) (x := fun _ : Unit => algebraMap K _ (b / d (i w))) fun _ => by
        rw [val_alg, map_div₀]; exact div_le_one_of_le₀ (h ⟨w, m⟩) zero_le'
      obtain ⟨c, k⟩ := of_alg_mem (x := (r : K) * (b / d (i w))) (by rw [map_mul]; exact k ())
      refine ⟨r, n, (show c • d (i w) = r • b from ?_) ▸ M.smul_mem c (dm (i w))⟩
      change (c : K) * _ = r * b
      rw [k, mul_assoc, div_mul_cancel₀ _ (d.ne_zero _)]
    obtain ⟨n, k⟩ := (eventually_all.2 fun i => eventually_one he (Algebra.trace ℚ K (b * integralBasis K i))).exists
    refine ⟨(j ^ n : ℕ), fun c => m (w.isPrime.mem_of_pow_mem n (by simpa using c)), perp_iff.2 fun i => ?_⟩
    rw [Nat.cast_smul_eq_nsmul, smul_mul_assoc, tr_apply, map_nsmul, nsmul_eq_mul, Nat.cast_pow, k]
  · rw [← val_alg, Valuation.map_eq_of_sub_lt _ (((hπ v w).trans_lt (sq w)).trans_le _), valuation_unif]
    · simp only [Subtype.ext_iff]
    rw [valuation_unif]; split_ifs
    exacts [by rw [val_j, WithZero.exp_le_exp]; have := log_j w; omega, valuation_nat_le _ _]
  · exact (val_of_ev (by rw [map_sub, map_sub, map_one, unif, ev_part, if_neg fun c : w.1 ∈ ({v.1} : Set _) => n (Subtype.ext c)]; rfl)).ge.trans ((hπ v w).trans (sq w).le)

namespace Dat
variable (D : Dat K j e)

theorem π_ne (v) : (D.π v : K) ≠ 0 := fun h => by have := D.val_π v v; rw [h, map_zero, if_pos rfl] at this; exact WithZero.exp_ne_zero this.symm
theorem uniformizerPow_ne_zero₃ (n) : D.pw n ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (D.π_ne v)

theorem valuation_uniformizerPow (v : wild j K) (n) : v.1.valuation K (D.pw n) = exp (-n v) := by
  rw [pw, map_prod, Fintype.prod_eq_single v fun w h => by rw [map_zpow₀, D.val_π, if_neg h.symm, one_zpow], map_zpow₀, D.val_π, if_pos rfl, ← WithZero.exp_zsmul]
  simp

theorem perp_mul_uniformizerPow_iff {n} : Perp e (j * D.pw n) ↔ D.lo ≤ n := (D.perp _).trans <| forall_congr' fun v => by
  rw [map_mul, valuation_uniformizerPow, val_j, ← WithZero.exp_add, WithZero.exp_le_exp, lo]; constructor <;> intro _ <;> linarith

theorem gs_pw_add_single_eq_mul (f : W → R) {χ : K → R} (mul : ∀ a ≠ 0, ∀ b ≠ 0, χ (a * b) = χ a * χ b) {n : _ → ℤ} {v} (h : D.t v ≤ n v) :
    gs j e f χ (D.pw (n + Pi.single v 1)) = χ (D.π v) * gs j e f χ (D.pw n) := by
  have : D.pw (n + Pi.single v 1) = D.π v * D.pw n := by
    simp only [pw, Pi.add_apply, zpow_add₀ (D.π_ne _), Finset.prod_mul_distrib]
    simp [Pi.single_apply, mul_comm]
  rw [gs, gs, mul_ite, mul_zero, Finset.mul_sum]
  refine if_ctx_congr ?_ (fun k => Finset.sum_congr rfl fun u m => ?_) fun _ => rfl
  · rw [perp_mul_uniformizerPow_iff, perp_mul_uniformizerPow_iff]
    refine forall_congr' fun w => ?_
    have := log_j w
    rcases eq_or_ne w v with rfl | c
    exacts [by simp only [lo, Pi.add_apply, Pi.single_eq_same]; omega, by simp [c]]
  have z : Perp e (((D.π v : K) - 1) * D.pw n) := (D.perp _).2 fun w => by
    rcases eq_or_ne w v with rfl | c
    · rw [map_mul, valuation_uniformizerPow]
      exact (mul_le_of_le_one_left' (by simpa using int_le w.1 (D.π w - 1))).trans (WithZero.exp_le_exp.2 (by omega))
    refine le_trans ?_ ((D.perp _).1 k w)
    rw [map_mul, map_mul]; exact mul_le_mul' (D.one v w c) le_rfl
  have z : tr e (D.π v * (D.pw n * rep u)) = tr e (D.pw n * rep u) := by
    rw [← one_mul (tr e (D.pw n * _)), ← z u.out, ← AddChar.map_add_eq_mul, rep]; congr 1; ring
  rw [this, mul_assoc, mul _ (D.π_ne v) _ (mul_ne_zero (D.uniformizerPow_ne_zero₃ n) (Finset.mem_filter.1 m).2.ne), z, mul_assoc]

variable [hp : Fact p.Prime] [CharP R p] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (cop : ¬ p ∣ j) [IsDomain W] (f : W →+* R)
include hζ cop

theorem card_ideal (I : Ideal (Res K j)) : (Fintype.card I : R) = 1 := by
  let z : Res K j := Ideal.Quotient.mk _ hζ.toInteger
  have pr := hζ.toInteger_isPrimitiveRoot
  have := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) (f := MulAction.toEndHom (α := I) z) (by
    rw [pow_one, ← map_pow, ← map_pow, pr.pow_eq_one, map_one, map_one])
  refine (CharP.natCast_eq_natCast' R p this).trans ((congrArg Nat.cast ((@Fintype.card_eq_one_iff _ (_)).2 ?_)).trans Nat.cast_one)
  refine ⟨⟨0, smul_zero z⟩, fun x => Subtype.ext (Subtype.ext ?_)⟩
  have k (i : ℕ) : z ^ i * x.1.1 = x.1.1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, ih]; exact congrArg Subtype.val x.2
  have a : (p : Res K j) * x.1.1 = 0 := by
    simpa [z] using (Finset.sum_congr rfl fun i (_ : i ∈ Finset.range p) => (k i).symm).trans
      (show _ = (0 : Res K j) by simp only [z, ← Finset.sum_mul, ← map_pow, ← map_sum, pr.geom_sum_eq_zero hp.out.one_lt, map_zero, zero_mul])
  have c := (hp.out.coprime_iff_not_dvd.2 cop).cast (R := Res K j)
  rw [show (j : Res K j) = 0 from Ideal.Quotient.mk_singleton_self _, isCoprime_zero_right] at c
  exact c.mul_right_eq_zero.1 a

theorem sum_ideal {b : K} (h : Perp e (j * b)) {I : Ideal (𝓞 K)} (m : (j : 𝓞 K) ∈ I) :
    ∑ u : Res K j, (if u.out ∈ I then f (tr e (b * rep u)) else 0) = if ∀ x ∈ I, tr e (b * x) = 1 then 1 else 0 := by
  have k (x : 𝓞 K) : tr e (b * rep (j := j) (Ideal.Quotient.mk _ x)) = tr e (b * x) := by
    obtain ⟨c, k⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (.span {(j : 𝓞 K)}) x)))
    rw [← one_mul (tr e (b * x)), ← h c, ← AddChar.map_add_eq_mul, rep, eq_add_of_sub_eq k]; congr 1; simp; ring
  let ψ : AddChar (Res K j) W := ⟨fun u => tr e (b * rep u), by simpa using k 0, Ideal.Quotient.mk_surjective.forall₂.2 fun x y => by
    rw [← map_add, k, k, k, ← AddChar.map_add_eq_mul]; simp [mul_add]⟩
  obtain ⟨I', mem⟩ : ∃ I' : Ideal (Res K j), ∀ x, Ideal.Quotient.mk _ x ∈ I' ↔ x ∈ I := ⟨_, fun x => Ideal.mem_quotient_iff_mem (by simpa)⟩
  rw [← Finset.sum_filter, ← map_sum, Finset.sum_subtype (F := inferInstance) (p := (· ∈ I')) _ fun u => by simp [← mem]]
  refine (congrArg f (ψ.compAddMonoidHom I'.subtype.toAddMonoidHom).sum_eq_ite).trans ?_
  rw [apply_ite f, map_natCast, card_ideal hζ cop, map_zero]
  refine if_congr ?_ rfl rfl
  rw [AddChar.eq_zero_iff]
  exact ⟨fun a x m => (k x).symm.trans (a ⟨_, (mem x).2 m⟩), fun a u => a _ ((mem _).1 (by simp))⟩

theorem sum_units {n} (h : D.lo ≤ n) : ∑ u : Res K j with IsWildUnit j (rep u), f (tr e (D.pw n * rep u)) = ∏ v, if n v = D.t v - 1 then -1 else 0 := by
  have mem (v : Pl K) (k : ℕ) (x : 𝓞 K) : x ∈ v.asIdeal ^ k ↔ v.valuation K (x : K) ≤ exp (-(k : ℤ)) := by
    rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := K)]
  have key (T : wild j K → Fin 2) : ∑ u : Res K j, (∏ v : wild j K, if u.out ∈ v.1.asIdeal ^ (T v).1 then 1 else 0) * f (tr e (D.pw n * rep u)) =
      ∏ v, if D.t v ≤ n v + (T v).1 then 1 else 0 := by
    have := sum_ideal hζ cop f (D.perp_mul_uniformizerPow_iff.2 h) (I := ⨅ v : wild j K, v.1.asIdeal ^ (T v).1)
      (Ideal.mem_iInf.2 fun v => Ideal.pow_le_pow_right (T v).is_le (by rw [pow_one]; exact v.2))
    simp only [Ideal.mem_iInf] at this
    simp only [Fintype.prod_boole, boole_mul]
    refine this.trans (if_congr ⟨fun a v => ?_, fun a x m => ?_⟩ rfl rfl)
    · have c : D.pw (fun v => (T v).1) = ((∏ v, D.π v ^ (T v).1 : 𝓞 K) : K) := by simp [pw]
      have := (D.perp (D.pw n * D.pw fun v => (T v).1)).1 (fun x => by
        rw [mul_assoc, c]; exact a (_ * x) fun v => Ideal.mul_mem_right _ _ (by rw [mem, ← c, valuation_uniformizerPow])) v
      rw [map_mul, valuation_uniformizerPow, valuation_uniformizerPow, ← WithZero.exp_add, WithZero.exp_le_exp] at this; omega
    simpa using (D.perp (D.pw n * x)).2 (fun v => by
      rw [map_mul, valuation_uniformizerPow]
      exact (mul_le_mul' le_rfl ((mem ..).1 (m v))).trans (by rw [← WithZero.exp_add, WithZero.exp_le_exp]; have := a v; omega)) 1
  trans ∑ u : Res K j, (∏ v : wild j K, ∑ i : Fin 2, (-1) ^ i.1 * if u.out ∈ v.1.asIdeal ^ i.1 then 1 else 0) * f (tr e (D.pw n * rep u))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_congr rfl (g := fun v : wild j K => if u.out ∉ v.1.asIdeal then (1 : R) else 0) fun v _ => by by_cases c : u.out ∈ v.1.asIdeal <;> simp [c],
      Fintype.prod_boole, boole_mul]
    exact if_congr (.trans (forall₂_congr fun v _ => v.valuation_eq_one_iff_notMem (K := K)) (Subtype.forall (q := fun v : wild j K => u.out ∉ v.1.asIdeal)).symm) rfl rfl
  trans ∏ v, ∑ i : Fin 2, (-1) ^ i.1 * if D.t v ≤ n v + i.1 then 1 else 0
  · simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, key]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  split_ifs <;> first | omega | simp

theorem num_ne [IsDomain R] {χ : K → R} (un : ∀ b ≠ 0, ∀ u, IsWildUnit j u → χ (b * u) = χ b) (ne : ∀ b, χ b ≠ 0) (one : ∀ v, χ (D.π v) ≠ 1) : D.num f χ ≠ 0 := by
  have k {n} (h : D.lo ≤ n) : gs j e f χ (D.pw n) = χ (D.pw n) * ∏ v, if n v = D.t v - 1 then -1 else 0 := by
    rw [gs, if_pos (D.perp_mul_uniformizerPow_iff.2 h), ← D.sum_units hζ cop f h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u m => by rw [un _ (D.uniformizerPow_ne_zero₃ n) _ (Finset.mem_filter.1 m).2]
  have le : D.lo ≤ (D.t · - 1) := fun v => by have := log_j v; simp only [lo]; omega
  rw [num, Finset.sum_eq_single_of_mem _ (Finset.mem_Icc.2 ⟨le, fun v => by simp⟩) fun n m c => ?_, k le]
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [wt, sub_eq_zero] using (one v).symm) (mul_ne_zero (ne _) (by simp))
  obtain ⟨v, c⟩ := Function.ne_iff.1 c
  rw [k (Finset.mem_Icc.1 m).1]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) (if_neg c)))

end Dat

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
