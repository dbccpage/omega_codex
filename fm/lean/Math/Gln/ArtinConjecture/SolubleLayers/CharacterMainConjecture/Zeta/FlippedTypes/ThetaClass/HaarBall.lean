import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
open NumberField IsDedekindDomain WithZero
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (V : Finset (Pl K)) {a b t : K}

def ab : K →* ℝ := ⟨⟨fun a => ∏ v ∈ V, FinitePlace.mk v a, by simp only [map_one, Finset.prod_const_one]⟩, fun _ _ => by simp only [map_mul, Finset.prod_mul_distrib]⟩

def ball (a : K) : AddSubgroup K := .ofSub {y | ∀ v ∈ V, v.valuation K y ≤ v.valuation K a} ⟨a, fun _ _ => le_rfl⟩
  fun _ h _ k v m => Valuation.map_add_le _ (h v m) (by simpa using k v m)

theorem mem_ball {V : Finset (Pl K)} : b ∈ ball V a ↔ ∀ v ∈ V, v.valuation K b ≤ v.valuation K a := .rfl

theorem mk_eq (v : Pl K) (h : a ≠ 0) : FinitePlace.mk v a = (v.asIdeal.absNorm : ℝ) ^ (-ord v a) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', HeckeSeries₂.val_eq v h, WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero, NNReal.coe_zpow]; rfl

theorem ab_eq (h : a ≠ 0) : ab V a = ∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ (-ord v a) := Finset.prod_congr rfl fun v _ => mk_eq v h
theorem ab_pos (h : a ≠ 0) : 0 < ab V a := Finset.prod_pos fun _ _ => FinitePlace.pos_iff.2 h
theorem ab_congr (h : ∀ v ∈ V, v.valuation K a = v.valuation K b) : ab V a = ab V b :=
  Finset.prod_congr rfl fun v m => by simp only [FinitePlace.mk_apply, FinitePlace.norm_embedding', h v m]

theorem exists_val (e : Pl K → ℤ) : ∃ a : K, a ≠ 0 ∧ (∀ v ∈ V, v.valuation K a = exp (-e v)) ∧ ∀ v ∉ V, v.valuation K a ≤ 1 := by
  obtain rfl | ⟨w, hw⟩ := V.eq_empty_or_nonempty
  · exact ⟨1, by simp⟩
  choose x hx using fun v : Pl K => v.valuation_surjective K (exp (-e v))
  obtain ⟨a, h, k⟩ := HeckeSeries₂.approx' V.finite_toSet (fun v => exp (-e v)) (fun _ => exp_ne_zero) fun v => x v
  have H (v) (m : v ∈ V) := (Valuation.map_eq_of_sub_lt _ ((h ⟨v, m⟩).trans_eq (hx v).symm)).trans (hx v)
  exact ⟨a, (w.valuation K).ne_zero_iff.1 ((H w hw).trans_ne exp_ne_zero), H, k⟩

theorem ab_of_val {e : Pl K → ℤ} (a0 : a ≠ 0) (h : ∀ v ∈ V, v.valuation K a = exp (-e v)) : ab V a = ∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ (-e v) :=
  (ab_eq V a0).trans (Finset.prod_congr rfl fun v m => by rw [ord, h v m, log_exp, neg_neg])

theorem exists_int (h : ∀ v ∈ V, v.valuation K a ≤ 1) (k : ∀ v ∉ V, v.valuation K a ≤ 1) : ∃ m : 𝓞 K, (m : K) = a :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K a fun v => (em _).elim (h v) (k v)

theorem exists_small (T : Finset K) : ∃ t : K, t ≠ 0 ∧ ∀ x ∈ T, ∀ y ∈ ball V t, ∀ v ∈ V, v.valuation K (x * y) < 1 := by
  obtain ⟨t, t0, h, -⟩ := exists_val V fun v => log (T.sup (v.valuation K)) + 1
  refine ⟨t, t0, fun x hx y hy v m => ?_⟩
  rw [map_mul]
  refine (mul_le_mul' ((Finset.le_sup hx).trans le_exp_log) ((hy v m).trans_eq (h v m))).trans_lt ?_
  rw [← exp_add, ← exp_zero, exp_lt_exp]; omega

theorem index_ball (a0 : a ≠ 0) (b0 : b ≠ 0) (h : a ∈ ball V b) : (ball V a).relIndex (ball V b) * ab V a = ab V b := by
  have cancel {x y} : b * x ∈ ball V (b * y) ↔ x ∈ ball V y := forall₂_congr fun v _ => by
    rw [map_mul, map_mul, mul_le_mul_iff_right₀ ((Valuation.pos_iff _).2 b0)]
  have one {x} : b * x ∈ ball V b ↔ ∀ v ∈ V, v.valuation K x ≤ 1 := by simpa only [mul_one, mem_ball, map_one] using cancel (x := x) (y := 1)
  obtain ⟨a, rfl⟩ := b0.isUnit.dvd (a := a)
  replace a0 := right_ne_zero_of_mul a0
  obtain ⟨m, m0, hm, k⟩ := exists_val V (ord · a)
  simp only [← HeckeSeries₂.val_eq _ a0] at hm
  obtain ⟨m, rfl⟩ := exists_int V (fun v m => (hm v m).trans_le (one.1 h v m)) k
  obtain ⟨I, hI, e⟩ := Z.K.Ad.exists_ideal (V : Set (Pl K)) (m := m) (by simpa using m0)
  let f : 𝓞 K →+ K := (AddMonoidHom.mulLeft b).comp (algebraMap (𝓞 K) K).toAddMonoidHom
  have h1 : (ball V (b * a)).comap f = I.toAddSubgroup := AddSubgroup.ext fun x =>
    (cancel (x := x)).trans (Iff.trans (forall₂_congr fun v m => by rw [hm v m]) (hI x).symm)
  have h2 : ball V (b * a) ⊔ f.range = ball V b := by
    refine le_antisymm (sup_le (fun x k v m => (k v m).trans (h v m)) fun _ ⟨x, e⟩ => e ▸ one.2 fun v _ => HeckeSeries₂.val_int v x) fun x hx => ?_
    obtain ⟨x, rfl⟩ := b0.isUnit.dvd (a := x)
    obtain ⟨y, l, k⟩ := HeckeSeries₂.approx' V.finite_toSet (fun v => v.1.valuation K a) (by simp [a0]) fun _ => x
    obtain ⟨y, rfl⟩ := exists_int V (fun v m => by simpa using Valuation.map_add_le _ ((l ⟨v, m⟩).le.trans (one.1 h v m)) (one.1 hx v m)) k
    rw [show b * x = b * y - b * (y - x) by ring]
    exact sub_mem (AddSubgroup.mem_sup_right ⟨y, rfl⟩) (AddSubgroup.mem_sup_left (cancel.2 fun v m => (l ⟨v, m⟩).le))
  rw [finprod_mem_coe_finset] at e
  change ab V m * I.toAddSubgroup.index = 1 at e
  rw [← h2, AddSubgroup.relIndex_sup_left, ← AddSubgroup.index_comap, h1, map_mul, ← ab_congr V hm]
  linear_combination ab V b * e

def Has (H : AddSubgroup K) (f : K → ℂ) (z : ℂ) : Prop := HasSum (fun c : K ⧸ H => f c.out) z

theorem out_eq (H : AddSubgroup K) (y : K) : ∃ h ∈ H, (y : K ⧸ H).out = y + h :=
  ⟨_, QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (y : K ⧸ H)).symm, by simp⟩

theorem has_of_reps {H : AddSubgroup K} {Q : Type} [Fintype Q] (r : Q → K) (inj : ∀ a b, r a - r b ∈ H → a = b) {f : K → ℂ}
    (per : ∀ y, ∀ h ∈ H, f (y + h) = f y) (su : ∀ y, f y ≠ 0 → ∃ a, r a - y ∈ H) : Has H f (∑ a, f (r a)) := by
  have i : Function.Injective fun a => (r a : K ⧸ H) := fun a b e => inj a b (QuotientAddGroup.eq_iff_sub_mem.1 e)
  refine (i.hasSum_iff fun c => not_imp_comm.1 fun n => (su _ n).imp fun a h => (QuotientAddGroup.eq_iff_sub_mem.2 h).trans c.out_eq').1 ?_
  exact (hasSum_fintype _).congr_fun fun a => let ⟨h, m, e⟩ := out_eq H (r a); (congrArg f e).trans (per _ h m)

theorem has_coset {H Λ : AddSubgroup K} (le : H ≤ Λ) (fin : H.relIndex Λ ≠ 0) (ψ : AddChar K ℂ) (h : ∀ y ∈ H, ψ y = 1) (x : K) :
    Has H (fun y => if y - x ∈ Λ then ψ y else 0) (if ∀ y ∈ Λ, ψ y = 1 then ψ x * H.relIndex Λ else 0) := by
  have := AddSubgroup.fintypeOfIndexNeZero fin
  have o (y : Λ) : (y : Λ ⧸ H.addSubgroupOf Λ).out.1 - y ∈ H :=
    (QuotientAddGroup.eq_iff_sub_mem (N := H.addSubgroupOf Λ)).1 (QuotientAddGroup.out_eq' (y : Λ ⧸ H.addSubgroupOf Λ))
  have k (y : Λ) : ψ (y : Λ ⧸ H.addSubgroupOf Λ).out = ψ y := by rw [← one_mul (ψ y), ← h _ (o y), ← ψ.map_add_eq_mul, sub_add_cancel]
  convert has_of_reps (H := H) (f := fun y => if y - x ∈ Λ then ψ y else 0) (fun c : Λ ⧸ H.addSubgroupOf Λ => x + c.out)
    (fun a b m => by
      rw [add_sub_add_left_eq_sub] at m; rw [← QuotientAddGroup.out_eq' a, ← QuotientAddGroup.out_eq' b]; exact QuotientAddGroup.eq_iff_sub_mem.2 m)
    (fun y u m => by simp only [add_sub_right_comm, add_mem_cancel_right (le m), ψ.map_add_eq_mul, h u m, mul_one])
    fun y n => ⟨(⟨_, (ite_ne_right_iff.1 n).1⟩ : Λ), by convert o ⟨_, (ite_ne_right_iff.1 n).1⟩ using 1; dsimp only; ring⟩ using 1
  simp only [add_sub_cancel_left, SetLike.coe_mem, if_true, ψ.map_add_eq_mul, ← Finset.mul_sum]
  split_ifs with t
  · simp [t, AddSubgroup.relIndex, AddSubgroup.index]
  obtain ⟨y, m, n⟩ := not_forall₂.1 t
  refine (mul_eq_zero_of_right _ (eq_zero_of_mul_eq_self_left n ?_)).symm
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft ((⟨y, m⟩ : Λ) : Λ ⧸ H.addSubgroupOf Λ)) _ _ (QuotientAddGroup.mk_surjective.forall.2 fun z => by
    rw [k, ← ψ.map_add_eq_mul]; exact (k (⟨y, m⟩ + z)).symm)

theorem has_ball (t0 : t ≠ 0) (a0 : a ≠ 0) (h : t ∈ ball V a) : Has (ball V t) (fun y => if y ∈ ball V a then 1 else 0) (ab V a / ab V t) := by
  have e := index_ball V t0 a0 h
  simpa [← e, (ab_pos V t0).ne'] using has_coset (H := ball V t) (Λ := ball V a) (fun x k v m => (k v m).trans (h v m))
    (Nat.cast_ne_zero.1 (left_ne_zero_of_mul (e.trans_ne (ab_pos V a0).ne'))) 1 (fun _ _ => rfl) 0

theorem has_units (t0 : t ≠ 0) (a0 : a ≠ 0) (h : ∀ v ∈ V, v.valuation K (a * t) < 1) : Has (ball V t)
    (fun y => if ∀ v ∈ V, v.valuation K (a * y) = 1 then 1 else 0) ((∏ v ∈ V, (1 - (v.asIdeal.absNorm : ℂ)⁻¹)) / ab V a / ab V t) := by
  choose π π0 hπ _ using fun T : Finset (Pl K) => exists_val V fun v => if v ∈ T then 1 else 0
  have mem (T y) : y ∈ ball V (π T / a) ↔ ∀ v ∈ V, if v ∈ T then v.valuation K (a * y) < 1 else v.valuation K (a * y) ≤ 1 := forall₂_congr fun v m => by
    rw [map_div₀, le_div_iff₀' ((Valuation.pos_iff _).2 a0), ← map_mul, hπ T v m]
    split_ifs
    exacts [(lt_mul_exp_iff_le exp_ne_zero).symm, .rfl]
  have ex (f g : Pl K → ℂ) : ∏ v ∈ V, (g v - f v) = ∑ T ∈ V.powerset, (-1) ^ T.card * ∏ v ∈ V, if v ∈ T then f v else g v := by
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl fun T m => ?_
    rw [show (∏ v ∈ V, if v ∈ T then f v else g v) = _ from V.prod_piecewise T f g, Finset.inter_eq_right.2 (Finset.mem_powerset.1 m)]; ring
  have := hasSum_sum (s := V.powerset) fun T _ => HasSum.mul_left ((-1) ^ T.card) (has_ball V t0 (div_ne_zero (π0 T) a0)
    ((mem T t).2 fun v m => by split_ifs; exacts [h v m, (h v m).le]))
  refine (congrArg₂ (HasSum · ·) (funext fun c => ?_) ?_).mp this
  · simp only [mem, ← Finset.prod_boole]
    refine Eq.trans ?_ ((ex (fun v => if v.valuation K (a * c.out) < 1 then 1 else 0) fun v => if v.valuation K (a * c.out) ≤ 1 then 1 else 0).symm.trans ?_)
    · exact Finset.sum_congr rfl fun T _ => congrArg _ (Finset.prod_congr rfl fun v _ => by by_cases m : v ∈ T <;> simp [m])
    · exact Finset.prod_congr rfl fun v _ => by split_ifs <;> first | (exfalso; order) | simp
  · rw [ex, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [show ab V (π T / a) = ab V (π T) / ab V a by rw [eq_div_iff (ab_pos V a0).ne', ← map_mul, div_mul_cancel₀ _ a0], ab_of_val V (π0 T) (hπ T)]
    push_cast [mul_div_assoc]
    congr 3; exact Finset.prod_congr rfl fun v _ => by split_ifs <;> simp

theorem has_mean (t0 : t ≠ 0) (a0 : a ≠ 0) (h : ∀ v ∈ V, v.valuation K (a * t) < 1) {f : K → ℂ} (per : ∀ y, ∀ u ∈ ball V t, f (y + u) = f y)
    (su : ∀ y, f y ≠ 0 → ∀ v ∈ V, v.valuation K (a * y) = 1) : Has (ball V t) f
      ((∏ v ∈ V, (1 - (v.asIdeal.absNorm : ℂ)⁻¹)) / ab V a / ab V t * mean fun u : UnitsAt (V : Set (Pl K)) => f (a * u.1)⁻¹) := by
  let i (v : V) : UnitsAt (V : Set (Pl K)) →* UnitsAt {v.1} := Subgroup.inclusion fun x h w e => h w (by rw [e]; exact v.2)
  let C := ⨅ v : V, (HeckeSeries₂.cong v.1 (v.1.valuation K (a * t))).comap (i v)
  have := Subgroup.fintypeOfIndexNeZero (H := C) (Subgroup.index_iInf_ne_zero fun v => by
    have := HeckeSeries₂.finite_cong v.1 (γ := v.1.valuation K (a * t)) (by simp [a0, t0])
    rw [Subgroup.index_comap]; exact ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.relIndex_dvd_index_of_normal _ _))
  have eq (x y : UnitsAt (V : Set (Pl K))) : (x : _ ⧸ C) = y ↔ (a * x.1)⁻¹ - (a * y.1)⁻¹ ∈ ball V t := by
    rw [QuotientGroup.eq, Subgroup.mem_iInf, Subtype.forall]
    refine forall₂_congr fun v m => ?_
    rw [Subgroup.mem_comap, (i _).map_mul, map_inv, ← QuotientGroup.eq, HeckeSeries₂.cong_eq, ← HeckeSeries₂.val_inv_sub, mul_inv, mul_inv, ← mul_sub, map_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ ((Valuation.pos_iff _).2 a0)]; rfl
  have o (x : UnitsAt (V : Set (Pl K))) := (eq _ x).1 (QuotientGroup.out_eq' _)
  have key {f : K → ℂ} (per) (su : ∀ y, f y ≠ 0 → ∀ v ∈ V, v.valuation K (a * y) = 1) := has_of_reps (H := ball V t) (f := f)
    (fun c : _ ⧸ C => (a * c.out.1)⁻¹) (fun x y m => by simpa using (eq _ _).2 m) per fun y n => by
      obtain rfl | y0 := eq_or_ne y 0
      · exact ⟨1, fun v m => by simpa using su 0 n v m⟩
      obtain ⟨u, rfl⟩ : ∃ u : UnitsAt (V : Set (Pl K)), (a * u.1)⁻¹ = y := ⟨⟨.mk0 _ (mul_ne_zero a0 y0), su y n⟩⁻¹, by simp; field_simp⟩
      exact ⟨_, o u⟩
  have card := HasSum.unique (has_units V t0 a0 h) (key (f := fun y => if ∀ v ∈ V, v.valuation K (a * y) = 1 then 1 else 0)
    (fun y u hu => if_congr (forall₂_congr fun v m => by
      have l : v.valuation K (a * u) < 1 := lt_of_le_of_lt (by simp only [map_mul]; exact mul_le_mul' le_rfl (hu v m)) (h v m)
      rw [mul_add]
      exact ⟨fun e => by simpa only [add_sub_cancel_right, e] using Valuation.map_sub_eq_of_lt_left _ (l.trans_eq e.symm),
        fun e => (Valuation.map_add_eq_of_lt_left _ (l.trans_eq e.symm)).trans e⟩) rfl rfl) fun y n => (ite_ne_right_iff.1 n).1)
  rw [Finset.sum_ite_of_true fun (c : _ ⧸ C) _ v m => by simp [c.out.2 v m, a0], Finset.sum_const, nsmul_one] at card
  rw [card, HeckeSeries₂.mean_eq (QuotientGroup.mk' C) QuotientGroup.mk_surjective (fun c => f (a * c.out.1)⁻¹)
    fun u => by rw [← per (a * u.1)⁻¹ _ (o u), add_sub_cancel]; rfl, Finset.card_mul_expect]
  exact key per su

end ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes
