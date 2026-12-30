import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
variable {V C : Type} [Field C] {ω : (V →₀ ℤ) → ℂ} {z : ℂ}

theorem sum_step (h : HasSum ω z) {v c t} (r : ∀ n : V →₀ ℤ, t ≤ n v → ω (n + .single v 1) = c * ω n) : HasSum (fun n : V →₀ ℤ => wt c t (n v) * ω n) ((1 - c) * z) := by
  have a := (h.summable.indicator {n | t ≤ n v}).hasSum.mul_left c
  have b := (Equiv.addRight (Finsupp.single v (1 : ℤ))).hasSum_iff (f := Set.indicator {n : V →₀ ℤ | t < n v} ω) |>.1 <| a.congr_fun fun n => by
    by_cases k : t ≤ n v <;> simp [Set.indicator_apply, k, r, Int.lt_add_one_iff]
  have := ((h.mul_left (1 - c)).add a).sub b
  rw [add_sub_cancel_right] at this
  refine this.congr_fun fun n => ?_
  simp only [wt, Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs <;> first | omega | ring

theorem sum_steps (h : HasSum ω z) {A : V → Prop} {c : Subtype A → ℂ} {t : Subtype A → ℤ} (r : ∀ v (n : V →₀ ℤ), t v ≤ n v → ω (n + .single v.1 1) = c v * ω n) (T : Finset _) :
    HasSum (fun n : V →₀ ℤ => (∏ v ∈ T, wt (c v) (t v) (n v)) * ω n) ((∏ v ∈ T, (1 - c v)) * z) := by
  induction T using Finset.induction with
  | empty => simpa
  | insert v T m ih =>
    simp only [Finset.prod_insert m, mul_assoc]
    refine sum_step ih fun n k => ?_
    rw [r v n k, mul_left_comm]; congr 2
    exact Finset.prod_congr rfl fun w k => by simp [show v.1 ≠ w.1 from fun e => m (Subtype.ext e ▸ k)]

theorem map_wt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c t n) : f (wt c t n) = wt (f c) t n := by simp [wt, apply_ite f]

def Ok (J S : Set V) (n : V →₀ ℤ) : Prop := ∀ v ∉ J, 0 ≤ n v ∧ (v ∈ S → n v = 0)

theorem sum_euler (h : HasSum ω z) {J S : Set V} [Fintype J] (le : J ⊆ S) {ι : ℂ →+* C} {X : (V →₀ ℤ) → C} {g : (J → ℤ) → C} {lo t : J → ℤ} {c : {v // v ∉ S} → ℂ} {d : J → ℂ}
    (add : ∀ a b, X (a + b) = X a * X b) (one : ∀ n : V →₀ ℤ, (∀ v ∉ S, n v = 0) → X n = 1) (hc : ∀ v, ι (c v) = X (.single v.1 1))
    (succ : ∀ (n : J → ℤ) v, t v ≤ n v → g (n + Pi.single v 1) = ι (d v) * g n) (low : ∀ n, g n ≠ 0 → lo ≤ n)
    (eq : ∀ n, ι (ω n) = if Ok J S n then X n * g (n ·) else 0) : ∃ N, ι N = ∑ n ∈ Finset.Icc lo t, (∏ v, wt (ι (d v)) (t v) (n v)) * g n ∧
      Tendsto (fun T : Finset _ => (∏ v ∈ T, (1 - c v)) * ((∏ v, (1 - d v)) * z)) atTop (𝓝 N) := by
  have h₁ := sum_steps h (c := d) (t := t) (fun v n k => ι.injective <| by
    have a : Ok J S (n + .single v.1 1) ↔ Ok J S n := forall₂_congr fun w m => by simp [show v.1 ≠ w from fun e => m (e ▸ v.2)]
    have b : (fun w : J => (n + .single v.1 1 : V →₀ ℤ) w) = (fun w : J => n w) + Pi.single v 1 := by
      ext w; simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
    rw [map_mul, eq, eq, a, b, succ _ v k, add, one (.single _ _) fun w m => by simp [show v.1 ≠ w from fun e => m (le (e ▸ v.2))]]
    split_ifs <;> ring) .univ
  have h₂ := sum_steps h₁ (c := c) (t := fun _ => 0) fun v n k => by
    have a : Ok J S (n + .single v.1 1) ↔ Ok J S n := forall₂_congr fun w m => by
      rcases eq_or_ne v.1 w with rfl | e
      exacts [by simp [v.2]; omega, by simp [e]]
    have b (w : J) : (n + .single v.1 1 : V →₀ ℤ) w = n w := by simp [show v.1 ≠ w from fun e => v.2 (le (e ▸ w.2))]
    refine ι.injective ?_
    simp only [map_mul, eq, a, b, add, hc]
    split_ifs <;> ring
  let ω' (n : V →₀ ℤ) := (∏ v, wt (d v) (t v) (n v)) * ω n
  have ok {n} (k : ω' n ≠ 0) : Ok J S n ∧ X n * g (n ·) ≠ 0 := ite_ne_right_iff.1 (eq n ▸ (map_ne_zero ι).2 (right_ne_zero_of_mul k))
  obtain ⟨E, e₁, e₂⟩ : ∃ E : (J → ℤ) → V →₀ ℤ, (∀ n (v : J), E n v = n v) ∧ ∀ n, ∀ v ∉ J, E n v = 0 :=
    ⟨fun n => (Finsupp.equivFunOnFinite.symm n).extendDomain, by simp, by simp +contextual⟩
  have inj : Function.Injective E := fun a b e => funext fun v => by rw [← e₁ a, e, e₁]
  have e₃ n v (m : v ∉ S) := e₂ n v (mt (@le _) m)
  refine ⟨∑' n : V →₀ ℤ, if ∀ v ∉ S, n v = 0 then ω' n else 0, ?_, ?_⟩
  · rw [tsum_eq_sum' (s := (Finset.Icc lo t).map ⟨E, inj⟩) fun n k => ?_, Finset.sum_map, map_sum]
    · refine Finset.sum_congr rfl fun n _ => (congrArg ι (if_pos (e₃ n))).trans ?_
      simp [ω', map_wt, eq, e₁, one _ (e₃ n), show Ok J S (E n) from fun v m => by simp [e₂ n v m]]
    obtain ⟨z, k⟩ := ite_ne_right_iff.1 k
    refine Finset.mem_map.2 ⟨(n ·), Finset.mem_Icc.2 ⟨low _ (right_ne_zero_of_mul (ok k).2), fun v => not_lt.1 fun c => ?_⟩, Finsupp.ext fun v => ?_⟩
    · exact left_ne_zero_of_mul k (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [wt, c.not_gt, c.ne']))
    by_cases m : v ∈ J
    exacts [e₁ _ ⟨v, m⟩, (e₂ _ v m).trans ((em _).elim ((ok k).1 v m).2 (z v)).symm]
  refine (tendsto_tsum_of_dominated_convergence (f := fun (T : Finset {v // v ∉ S}) (n : V →₀ ℤ) => if ∀ v ∈ T, n v = 0 then ω' n else 0) h₁.summable.norm
    (fun n => tendsto_const_nhds.congr' ?_) (.of_forall fun _ _ => ?_)).congr fun T => ((h₂ T).congr_fun fun n => ?_).tsum_eq
  · filter_upwards [eventually_ge_atTop (n.support.subtype (· ∉ S))] with T l
    exact if_congr ⟨fun a v _ => a v v.2, fun a v m => by_contra fun c => c (a ⟨v, m⟩ (l (by simpa)))⟩ rfl rfl
  · split_ifs; exacts [le_rfl, norm_zero.trans_le (norm_nonneg _)]
  change _ = _ * ω' n
  by_cases k : ω' n = 0; · simp only [k, ite_self, mul_zero]
  rw [Finset.prod_congr rfl fun (v : {v // v ∉ S}) _ => show wt (c v) 0 (n v) = _ from if_neg ((ok k).1 v (mt (@le _) v.2)).1.not_gt, Finset.prod_boole, boole_mul]

variable {K I : Type} [Field K] [NumberField K] {x y : (Af K)ˣ} {v : Pl K}

def ideleDivisor₃ (x : (Af K)ˣ) : Pl K →₀ ℤ := -.ofSupportFinite _ (EpsilonCharacter.finite_log x)
theorem val_eq_exp_neg_ideleDivisor (v) (x : (Af K)ˣ) : val v x.1 = exp (-ideleDivisor₃ x v) := by
  rw [ideleDivisor₃, Finsupp.neg_apply, neg_neg]; exact (WithZero.exp_log (EpsilonCharacter.val_ne v x)).symm
theorem ideleDivisor_eq_iff {n} : ideleDivisor₃ x v = n ↔ val v x.1 = exp (-n) := by rw [val_eq_exp_neg_ideleDivisor, WithZero.exp_inj, neg_inj]
theorem ideleDivisor_mul : ideleDivisor₃ (x * y) = ideleDivisor₃ x + ideleDivisor₃ y := Finsupp.ext fun v => by
  rw [ideleDivisor_eq_iff, Units.val_mul, map_mul, val_eq_exp_neg_ideleDivisor, val_eq_exp_neg_ideleDivisor, ← WithZero.exp_add, Finsupp.add_apply, neg_add]
def divisorHom : (Af K)ˣ →* Multiplicative (Pl K →₀ ℤ) := .mk' (fun x => .ofAdd (ideleDivisor₃ x)) fun _ _ => ideleDivisor_mul
theorem ideleDivisor_div : ideleDivisor₃ (x / y) = ideleDivisor₃ x - ideleDivisor₃ y := by rw [eq_sub_iff_add_eq, ← ideleDivisor_mul, div_mul_cancel]
theorem isSUnit_iff_ideleDivisor {S} : IsSUnit S x ↔ ∀ v ∉ S, ideleDivisor₃ x v = 0 := forall₂_congr fun _ _ => (ideleDivisor_eq_iff (n := 0)).symm

def ofD (n : Pl K →₀ ℤ) : (Af K)ˣ := n.prod fun v k => unif v ^ k
theorem ofDivisor_add (a b : Pl K →₀ ℤ) : ofD (a + b) = ofD a * ofD b := Finsupp.prod_add_index' (fun _ => zpow_zero _) fun _ => zpow_add _
theorem ofDivisor_single (k) : ofD (.single v k) = unif v ^ k := Finsupp.prod_single_index (zpow_zero _)

theorem ideleDivisor_ofDivisor (n : Pl K →₀ ℤ) : ideleDivisor₃ (ofD n) = n := by
  induction n using Finsupp.induction_linear with
  | zero => exact (divisorHom (K := K)).map_one
  | add a b h k => rw [ofDivisor_add, ideleDivisor_mul, h, k]
  | single v k =>
    have : ideleDivisor₃ (unif v) = .single v 1 := Finsupp.ext fun w => by
      rw [ideleDivisor_eq_iff, valuation_unif]; split_ifs with c <;> simp [c]
    rw [ofDivisor_single, show ideleDivisor₃ (unif v ^ k) = k • ideleDivisor₃ (unif v) from divisorHom.map_zpow (unif v) k, this]; simp

theorem sum_classes [Fintype I] {a : I → (Af K)ˣ} (reps : ∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i))
    {f : I → Kˣ ⧸ (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range → ℂ} {z : I → ℂ} (h : ∀ i, HasSum (f i) (z i)) :
    ∃ ω : (Pl K →₀ ℤ) → ℂ, HasSum ω (∑ i, z i) ∧ ∀ n, ∃ (i : I) (l : Kˣ), ideleDivisor₃ (princ l / a i) = n ∧ ω n = f i l := by
  have u {x : (Af K)ˣ} : IsSUnit ∅ x ↔ ideleDivisor₃ x = 0 := by simp [isSUnit_iff_ideleDivisor, Finsupp.ext_iff]
  simp only [u, ideleDivisor_div, ideleDivisor_mul, add_sub_assoc] at reps
  let U := (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range
  have k (l m : Kˣ) : (l : Kˣ ⧸ U) = m ↔ ideleDivisor₃ (princ l) = ideleDivisor₃ (princ m) := by
    rw [QuotientGroup.eq_iff_div_mem, ← sub_eq_zero, ← ideleDivisor_div, ← map_div, ← u]
    generalize l / m = l
    refine ⟨by rintro ⟨l, rfl⟩; exact isSUnit_of_mem _ (ArtinSoluble.Z.K.Ad.alg_mem l.1) (ArtinSoluble.Z.K.Ad.alg_mem l⁻¹.1), fun c => ?_⟩
    have c (v : Pl K) : v.valuation K l.1 = 1 := (val_alg _).symm.trans (c v id)
    obtain ⟨x, hx⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (x := l.1) fun v => show val v _ ≤ 1 by rw [val_alg, c]
    obtain ⟨y, hy⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (x := l.1⁻¹) fun v => show val v _ ≤ 1 by rw [val_alg, map_inv₀, c, inv_one]
    exact ⟨.mkOfMulEqOne x y (RingOfIntegers.ext (by simp [hx, hy])), Units.ext hx⟩
  let E : I × Kˣ ⧸ U ≃ (Pl K →₀ ℤ) := .ofBijective (fun x => ideleDivisor₃ (princ x.2.out) - ideleDivisor₃ (a x.1)) ⟨by
    rintro ⟨i, l⟩ ⟨i', m⟩ e
    dsimp only at e
    obtain rfl : i = i' := (reps (a i / princ l.out)).unique ⟨l.out, by simp [ideleDivisor_div]⟩ ⟨m.out, by simp [← e, ideleDivisor_div]⟩
    simpa using (k _ _).2 (sub_left_injective e), fun n => by
    obtain ⟨i, l, e⟩ := (reps (ofD (-n))).exists
    rw [ideleDivisor_ofDivisor, neg_add_eq_zero] at e
    exact ⟨(i, l), by simp only [e, (k _ l).1 (QuotientGroup.out_eq' _)]⟩⟩
  have s : Summable fun x : I × Kˣ ⧸ U => f x.1 x.2 := .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun i => (h i).summable.norm, .of_finite⟩)
  exact ⟨(fun x : I × Kˣ ⧸ U => f x.1 x.2) ∘ E.symm, E.symm.hasSum_iff.2 ((s.hasSum.prod_fiberwise h).unique (hasSum_fintype z) ▸ s.hasSum), fun n =>
    ⟨(E.symm n).1, (E.symm n).2.out, ideleDivisor_div.trans (E.apply_symm_apply n), congrArg (f _) (QuotientGroup.out_eq' _).symm⟩⟩

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
