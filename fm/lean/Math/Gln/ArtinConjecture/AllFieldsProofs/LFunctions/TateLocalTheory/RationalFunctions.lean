import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.MeanInvariance
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
open ArtinAllFieldsProofs.Z (nrm far nearNeg)
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

def X (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (s : ℂ) : ℂ := (nrm K w : ℂ) ^ (-s)

def ev (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (A : RatFunc ℂ) (s : ℂ) : ℂ := A.eval (RingHom.id ℂ) (X w s)

def Avoid (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (l : Filter ℂ) : Prop := ∀ r : ℂ, ∀ᶠ s in l, X w s ≠ r

theorem re_eq {s r : ℂ} (h : X w s = r) : s.re = -Real.logb (nrm K w) ‖r‖ := by
  have q1 : (1 : ℝ) < nrm K w := by exact_mod_cast nrm_one_lt
  rw [← h, X, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans nrm_one_lt), Real.logb_rpow (by linarith) q1.ne']
  simp

theorem avoid_far : Avoid w far := fun r => by
  filter_upwards [(eventually_gt_atTop (-Real.logb (nrm K w) ‖r‖)).comap Complex.re] with s hs h
  exact hs.ne' (re_eq h)

theorem avoid_near : Avoid w nearNeg := fun r => by
  filter_upwards [(eventually_lt_atBot (-Real.logb (nrm K w) ‖r‖)).comap Complex.re] with s hs h
  exact hs.ne (re_eq h)

theorem far_neBot : far.NeBot := atTop_neBot.comap_of_surj fun x => ⟨x, Complex.ofReal_re x⟩

theorem near_neBot : nearNeg.NeBot := atBot_neBot.comap_of_surj fun x => ⟨x, Complex.ofReal_re x⟩

variable {l : Filter ℂ}

theorem ev_poly (hl : Avoid w l) {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∀ᶠ s in l, P.eval₂ (RingHom.id ℂ) (X w s) ≠ 0 := by
  have h : ∀ᶠ s in l, ∀ r ∈ P.roots.toFinset, X w s ≠ r := (eventually_all_finset _).2 fun r _ => hl r
  filter_upwards [h] with s hs e
  rw [Polynomial.eval₂_id] at e
  exact hs _ (by simp [hP, Polynomial.IsRoot, e]) rfl

theorem ev_add (hl : Avoid w l) (A B : RatFunc ℂ) : ∀ᶠ s in l, ev w (A + B) s = ev w A s + ev w B s := by
  filter_upwards [ev_poly hl A.denom_ne_zero, ev_poly hl B.denom_ne_zero] with s a b
  exact RatFunc.eval_add _ _ a b

theorem ev_mul (hl : Avoid w l) (A B : RatFunc ℂ) : ∀ᶠ s in l, ev w (A * B) s = ev w A s * ev w B s := by
  filter_upwards [ev_poly hl A.denom_ne_zero, ev_poly hl B.denom_ne_zero] with s a b
  exact RatFunc.eval_mul _ _ a b

theorem ev_C (a : ℂ) (s : ℂ) : ev w (RatFunc.C a) s = a := by simp [ev, RatFunc.eval_C]

theorem ev_X (s : ℂ) : ev w RatFunc.X s = X w s := by simp [ev, RatFunc.eval_X]

theorem ev_one (s : ℂ) : ev w 1 s = 1 := by simp [ev, RatFunc.eval_one]

theorem ev_zero (s : ℂ) : ev w 0 s = 0 := by simp [ev, RatFunc.eval_zero]

theorem ev_inv (hl : Avoid w l) (A : RatFunc ℂ) : ∀ᶠ s in l, ev w A⁻¹ s = (ev w A s)⁻¹ := by
  rcases eq_or_ne A 0 with rfl | h
  · exact .of_forall fun s => by simp [ev_zero]
  filter_upwards [ev_mul hl A⁻¹ A] with s e
  rw [inv_mul_cancel₀ h, ev_one] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem ev_sub (hl : Avoid w l) (A B : RatFunc ℂ) : ∀ᶠ s in l, ev w (A - B) s = ev w A s - ev w B s := by
  filter_upwards [ev_add hl (A - B) B] with s e
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem ev_zpow (hl : Avoid w l) (A : RatFunc ℂ) (n : ℤ) : ∀ᶠ s in l, ev w (A ^ n) s = ev w A s ^ n := by
  have nat : ∀ k : ℕ, ∀ᶠ s in l, ev w (A ^ k) s = ev w A s ^ k := fun k => by
    induction k with
    | zero => exact .of_forall fun s => by simp [ev_one]
    | succ k ih =>
      filter_upwards [ih, ev_mul hl (A ^ k) A] with s a b
      rw [pow_succ, b, a, pow_succ]
  cases n with
  | ofNat k => simpa using nat k
  | negSucc k =>
    filter_upwards [nat (k + 1), ev_inv hl (A ^ (k + 1))] with s a b
    rw [zpow_negSucc, zpow_negSucc, b, a]

theorem ev_inj [l.NeBot] (hl : Avoid w l) {A B : RatFunc ℂ} (h : ∀ᶠ s in l, ev w A s = ev w B s) : A = B := by
  by_contra hne
  obtain ⟨s, a, b, c⟩ := (h.and ((ev_sub hl A B).and (ev_mul hl (A - B) (A - B)⁻¹))).exists
  rw [mul_inv_cancel₀ (sub_ne_zero.2 hne), ev_one, b, a, sub_self, zero_mul] at c
  exact one_ne_zero c

theorem ev_sum (hl : Avoid w l) {ι : Type} (t : Finset ι) (A : ι → RatFunc ℂ) :
    ∀ᶠ s in l, ev w (∑ i ∈ t, A i) s = ∑ i ∈ t, ev w (A i) s := by
  induction t using Finset.induction with
  | empty => exact .of_forall fun s => by simp [ev_zero]
  | insert a t ha ih =>
    filter_upwards [ih, ev_add hl (A a) (∑ i ∈ t, A i)] with s x y
    rw [Finset.sum_insert ha, Finset.sum_insert ha, y, x]

theorem exists_series (hl : Avoid w l) (z : ℂ → ℂ) (Z : RatFunc ℂ) (hZ : ∀ᶠ s in l, ev w Z s = z s)
    (z0 : ∀ s, z s ≠ 0) (hz : Tendsto z l (𝓝 0)) (f : ℤ → ℂ) (a b : ℤ) (r : ℂ) (ha : ∀ n < a, f n = 0)
    (hb : ∀ n ≥ b, f (n + 1) = r * f n) :
    ∃ A : RatFunc ℂ, ∀ᶠ s in l, HasSum (fun n : ℤ => f n * z s ^ n) (ev w A s) := by
  refine ⟨(∑ n ∈ Finset.Ico a b, RatFunc.C (f n) * Z ^ n) +
    (if a ≤ b then RatFunc.C (f b) * Z ^ b * (1 - RatFunc.C r * Z)⁻¹ else
      RatFunc.C (f a) * Z ^ a * (1 - RatFunc.C r * Z)⁻¹), ?_⟩
  suffices key : ∀ b, a ≤ b → (∀ n ≥ b, f (n + 1) = r * f n) → ∀ᶠ s in l, HasSum (fun n : ℤ => f n * z s ^ n)
      (ev w ((∑ n ∈ Finset.Ico a b, RatFunc.C (f n) * Z ^ n) + RatFunc.C (f b) * Z ^ b * (1 - RatFunc.C r * Z)⁻¹) s) by
    by_cases h : a ≤ b
    · rw [if_pos h]; exact key b h hb
    · have h' := key a le_rfl fun n hn => hb n (by omega)
      rw [Finset.Ico_self] at h'
      rw [if_neg h, Finset.Ico_eq_empty (by omega)]
      exact h'
  intro b hab hb
  have small : ∀ᶠ s in l, ‖r * z s‖ < 1 := by
    have := (hz.const_mul r).norm
    rw [mul_zero, norm_zero] at this
    exact this.eventually_lt_const zero_lt_one
  have each : ∀ᶠ s in l, ∀ n ∈ Finset.Ico a b, ev w (RatFunc.C (f n) * Z ^ n) s = f n * z s ^ n :=
    (eventually_all_finset _).2 fun n _ => by
      filter_upwards [ev_mul hl (RatFunc.C (f n)) (Z ^ n), ev_zpow hl Z n, hZ] with s x y q
      rw [x, ev_C, y, q]
  filter_upwards [small, each, hZ, ev_add hl (∑ n ∈ Finset.Ico a b, RatFunc.C (f n) * Z ^ n)
      (RatFunc.C (f b) * Z ^ b * (1 - RatFunc.C r * Z)⁻¹), ev_sum hl (Finset.Ico a b) fun n => RatFunc.C (f n) * Z ^ n,
    ev_mul hl (RatFunc.C (f b) * Z ^ b) (1 - RatFunc.C r * Z)⁻¹, ev_mul hl (RatFunc.C (f b)) (Z ^ b),
    ev_zpow hl Z b, ev_inv hl (1 - RatFunc.C r * Z), ev_sub hl 1 (RatFunc.C r * Z), ev_mul hl (RatFunc.C r) Z]
    with s hs he hq e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, e2, e3, e4, ev_C, e5, e6, e7, ev_one, e8, ev_C, hq, Finset.sum_congr rfl he]
  have fin : HasSum (fun n : ℤ => if n < b then f n * z s ^ n else 0) (∑ n ∈ Finset.Ico a b, f n * z s ^ n) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := Finset.Ico a b)
      (f := fun n : ℤ => if n < b then f n * z s ^ n else 0) fun n hn => by
        split_ifs with h
        · rw [ha n (by simp only [Finset.mem_Ico] at hn; omega), zero_mul]
        · rfl
    rwa [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Ico.1 hn).2] at this
  have geo : HasSum (fun n : ℤ => if n < b then 0 else f n * z s ^ n) (f b * z s ^ b * (1 - r * z s)⁻¹) := by
    have hf : ∀ k : ℕ, f (b + k) = r ^ k * f b := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← add_assoc, hb _ (by omega), ih, pow_succ]; ring
    refine ((add_right_injective b).comp Nat.cast_injective).hasSum_iff (fun n hn => if_pos ?_) |>.1 ?_
    · by_contra h
      exact hn ⟨(n - b).toNat, by simp only [Function.comp_apply]; omega⟩
    · refine (hasSum_geometric_of_norm_lt_one hs).mul_left (f b * z s ^ b) |>.congr_fun fun k => ?_
      simp only [Function.comp_apply]
      rw [if_neg (by omega), hf, zpow_add₀ (z0 s), zpow_natCast, mul_pow]
      ring
  refine (fin.add geo).congr_fun fun n => ?_
  split_ifs <;> simp

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation
