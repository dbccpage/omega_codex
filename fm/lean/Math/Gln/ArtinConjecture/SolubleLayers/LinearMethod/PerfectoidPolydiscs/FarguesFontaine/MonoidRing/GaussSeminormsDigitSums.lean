import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.MonoidRing.Digits
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
open C.Rec (Unif)
open C.Rec.LF (O)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]
  (U : Unif p K) {T : Type} [NormedField T] [IsUltrametricDist T] (ρ : O K →+* O T)

variable (K T) in
def R : Type := MonoidAlgebra K T
instance : CommRing (R K T) := inferInstanceAs (CommRing (MonoidAlgebra K T))
instance : Algebra K (R K T) := inferInstanceAs (Algebra K (MonoidAlgebra K T))
def tm : T →* R K T := MonoidAlgebra.of K T
abbrev ι : Λ K (O T) →+* R K T := ev (tm.comp (O T).subtype.toMonoidHom)
def wt (k : K) (c : T) (t : ℝ) : ℝ := ‖k‖ * ‖c‖ ^ Real.exp t
theorem wt_nonneg (k : K) (c : T) (t) : 0 ≤ wt k c t := by unfold wt; positivity
theorem wt_mul (k l : K) (c d : T) (t) : wt (k * l) (c * d) t = wt k c t * wt l d t := by simp [wt, Real.mul_rpow]; ring
theorem wt_cont (k : K) (c : T) : Continuous (wt k c) := continuous_const.mul (continuous_const.rpow Real.continuous_exp fun t => .inr (Real.exp_pos t))
theorem wt_ne {k : K} {c : T} {t} (h : wt k c t ≠ 0) : k ≠ 0 ∧ c ≠ 0 := by constructor <;> rintro rfl <;> simp [wt] at h

theorem exists_hom {B : Type} [CommRing B] [Algebra K B] (m : T →* B) : ∃ f : R K T →ₐ[K] B, ∀ c, f (tm c) = m c := ⟨MonoidAlgebra.lift K B T m, MonoidAlgebra.lift_of m⟩
theorem exists_sum (x : R K T) : ∃ (n : ℕ) (k : Fin n → K) (a : Fin n → T), x = ∑ i, k i • tm (a i) := by
  obtain ⟨n, k, a, h⟩ := Submodule.mem_span_set'.1 (show x ∈ Submodule.span K (Set.range (tm (K := K))) from
    MonoidAlgebra.induction_on x (fun c => Submodule.subset_span ⟨c, rfl⟩) (fun _ _ => Submodule.add_mem _) fun k _ => Submodule.smul_mem _ k)
  choose c hc using fun i => (a i).2
  exact ⟨n, k, c, by simp only [hc, h]⟩

theorem map_mem {B : Type} [CommRing B] (g : O T →+* B) (ρ' : O K →+* B) (e : ∀ o, g (ρ o) = ρ' o) {n : ℕ} {y} (hy : y ∈ J ρ ^ n) :
    lift sc (br.comp g.toMonoidHom) y ∈ J ρ' ^ n := by
  have c : ∀ y, g (lift ρ (.id _) y) = lift ρ' (.id _) (lift sc (br.comp g.toMonoidHom) y) := fun y => ind y (by simp [e]) (by simp +contextual)
  exact Ideal.le_comap_pow (lift sc (br.comp g.toMonoidHom)) (K := J ρ') n (Ideal.pow_right_mono (fun y h => by
    rw [Ideal.mem_comap, mem_J, ← c]; exact ((mem_J ρ).1 h).map g) n hy)

inductive HasTermwiseBound : R K T → (ℝ → ℝ) → Prop
  | gen (k : K) (c : T) (n : ℕ) (y) : y ∈ J ρ ^ n → HasTermwiseBound (k • tm c * ι y) fun t => wt k c t * ‖U.π‖ ^ n
  | add {x y a b} : HasTermwiseBound x a → HasTermwiseBound y b → HasTermwiseBound (x + y) fun t => max (a t) (b t)

def nu (t : ℝ) (x : R K T) : ℝ := ⨅ b : {b // HasTermwiseBound U ρ x b}, b.1 t

variable {U ρ} {x y : R K T} {a b : ℝ → ℝ} {t : ℝ}
theorem HasTermwiseBound.congr (h : HasTermwiseBound U ρ x a) (e : x = y) (e' : ∀ t, a t = b t) : HasTermwiseBound U ρ y b := e ▸ funext e' ▸ h
theorem HasTermwiseBound.mon (k : K) (c : T) : HasTermwiseBound U ρ (k • tm c) (wt k c) := by simpa using HasTermwiseBound.gen (U := U) (ρ := ρ) k c 0 1 (by simp)
theorem HasTermwiseBound.nice (h : HasTermwiseBound U ρ x a) : Continuous a ∧ ∀ t, 0 ≤ a t := by
  induction h with
  | gen k c => exact ⟨(wt_cont k c).mul continuous_const, fun t => by unfold wt; positivity⟩
  | add _ _ a b => exact ⟨a.1.max b.1, fun t => le_max_of_le_left (a.2 t)⟩
theorem HasTermwiseBound.mul (h : HasTermwiseBound U ρ x a) (k : HasTermwiseBound U ρ y b) : HasTermwiseBound U ρ (x * y) fun t => a t * b t := by
  induction h with
  | add _ _ a b => exact (a.add b).congr (by ring) fun t => (max_mul_of_nonneg _ _ (k.nice.2 t)).symm
  | gen l c n z hz =>
    induction k with
    | add _ _ a b => exact (a.add b).congr (by ring) fun t => (mul_max_of_nonneg _ _ (by unfold wt; positivity)).symm
    | gen l' c' n' z' hz' =>
      exact (HasTermwiseBound.gen (l * l') (c * c') (n + n') _ ((pow_add (J ρ) n n').ge (Ideal.mul_mem_mul hz hz'))).congr
        (by simp only [Algebra.smul_def, map_mul]; ring) fun t => by rw [wt_mul]; ring
instance : Nonempty {b // HasTermwiseBound U ρ x b} := by
  obtain ⟨n, k, a, rfl⟩ := exists_sum x
  exact nonempty_subtype.2 (Finset.sum_induction _ (∃ b, HasTermwiseBound U ρ · b) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨_, (HasTermwiseBound.mon 0 1).congr (zero_smul _ _) fun _ => rfl⟩ fun _ _ => ⟨_, .mon _ _⟩)

local notation "ν" => nu U ρ
theorem HasTermwiseBound.le (h : HasTermwiseBound U ρ x a) (t) : ν t x ≤ a t := ciInf_le (f := fun b : {b // HasTermwiseBound U ρ x b} => b.1 t) ⟨0, Set.forall_mem_range.2 fun b => b.2.nice.2 t⟩ ⟨a, h⟩
theorem le_nu {r} (h : ∀ a, HasTermwiseBound U ρ x a → r ≤ a t) : r ≤ ν t x := le_ciInf fun b => h b b.2
theorem nu_nonneg : 0 ≤ ν t x := le_nu fun _ h => h.nice.2 t
theorem le_nu₂ {r} (f : ℝ → ℝ → ℝ) (c : Continuous f.uncurry) (h : ∀ a b, HasTermwiseBound U ρ x a → HasTermwiseBound U ρ y b → r ≤ f (a t) (b t)) : r ≤ f (ν t x) (ν t y) := by
  have m : ∀ x, ν t x ∈ closure (Set.range fun b : {b // HasTermwiseBound U ρ x b} => b.1 t) := fun x =>
    csInf_mem_closure (Set.range_nonempty _) ⟨0, Set.forall_mem_range.2 fun b => b.2.nice.2 t⟩
  exact isClosed_Ici.closure_subset (map_mem_closure₂ c (m x) (m y) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact h _ _ a.2 b.2))
theorem nu_add : IsNonarchimedean (ν t) := fun _ _ => le_nu₂ max continuous_max fun _ _ a b => (a.add b).le t
theorem nu_mul_le : ν t (x * y) ≤ ν t x * ν t y := le_nu₂ (· * ·) continuous_mul fun _ _ a b => (a.mul b).le t
variable (U ρ t)
theorem mon_le (k : K) (c x) : ν t (k • tm c * x) ≤ wt k c t * ν t x := nu_mul_le.trans (mul_le_mul_of_nonneg_right ((HasTermwiseBound.mon k c).le t) nu_nonneg)

def sem : RingSeminorm (R K T) where
  toFun := ν t
  map_zero' := le_antisymm (by simpa [wt] using mon_le U ρ t 0 1 1) nu_nonneg
  add_le' x y := (nu_add x y).trans (max_le_add_of_nonneg nu_nonneg nu_nonneg)
  neg' x := le_antisymm (by simpa [wt] using mon_le U ρ t (-1) 1 x) (by simpa [wt] using mon_le U ρ t (-1) 1 (-x))
  mul_le' _ _ := nu_mul_le

theorem nu_near (x y) : |ν t x - ν t y| ≤ ν t (x - y) := abs_sub_map_le_sub (sem U ρ t) x y

variable [CharP T p]
theorem one_le : 1 ≤ ν t 1 := le_nu fun b hb => not_lt.1 fun lt => by
  let f := (O T).subtype
  have c1 : ∀ y, ev (tm (K := K)) (lift sc (br.comp f.toMonoidHom) y) = ι y := fun y => ind y (by simp [f]) (by simp +contextual)
  have key : ∀ x, HasTermwiseBound U ρ x b → ∀ᶠ N : ℕ in atTop, ∃ u ∈ Ideal.span (br '' IsLocalRing.maximalIdeal (O T)), ∃ v ∈ J (f.comp ρ) ^ (N + 1), ι u + ev tm v = U.π ^ N • x := by
    clear hb
    intro x h
    induction h with
    | add _ _ a b =>
      filter_upwards [a (max_lt_iff.1 lt).1, b (max_lt_iff.1 lt).2] with N ⟨u, hu, v, hv, e⟩ ⟨u', hu', v', hv', e'⟩
      exact ⟨_, add_mem hu hu', _, add_mem hv hv', by rw [smul_add, ← e, ← e', map_add, map_add]; ring⟩
    | gen k c n y hy =>
      obtain h | h := lt_or_ge ‖c‖ 1
      · refine (ev_int U k).mono fun N ⟨o, e⟩ => ⟨_, Ideal.mul_mem_left _ (sc o * y) (Ideal.subset_span ⟨⟨c, h.le⟩,
          (IsLocalRing.residue_eq_zero_iff _).1 ((C.Rec.LF.residue_eq_zero _).2 h), rfl⟩), 0, zero_mem _, ?_⟩
        simp [e, Algebra.smul_def]; ring
      have l : ‖k * U.π ^ n‖ < 1 := lt_of_le_of_lt (by
        rw [norm_mul, norm_pow]; beta_reduce; gcongr; exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow h (Real.exp_pos t).le)) lt
      obtain ⟨o, e⟩ := ϖ_dvd U (a := ⟨_, l.le⟩) l
      replace e : k * U.π ^ n = U.π * o := congrArg Subtype.val e
      have m := map_mem ρ f (f.comp ρ) (fun _ => rfl) hy
      filter_upwards [eventually_ge_atTop n] with N hN
      obtain ⟨j, rfl⟩ := exists_add_of_le hN
      refine ⟨0, zero_mem _, _, Ideal.mul_mem_left _ (sc o * br c) ((pow_add (J (f.comp ρ)) n (j + 1)).ge (Ideal.mul_mem_mul m (Ideal.pow_mem_pow (ϖ_mem U _ (by simp)) _))), ?_⟩
      rw [← smul_mul_assoc, smul_smul, show U.π ^ (n + j) * k = U.π ^ (j + 1) * o by linear_combination U.π ^ j * e]
      simp only [map_mul, c1]; simp [Algebra.smul_def, ϖ]; ring
  obtain ⟨N, u, hu, v, hv, e⟩ := (key 1 hb).exists
  refine not_mem U ρ f Subtype.val_injective (by simp) (by simp) N u hu v hv ((show Function.Injective (ev (K := K) (tm (K := K) (T := T))) from ev_inj) ?_)
  rw [map_add, c1, e]; simp [Algebra.smul_def, ϖ]

theorem mon_mul (k : K) (c x) : ν t (k • tm c * x) = wt k c t * ν t x := (mon_le ..).antisymm (by
  by_cases z : wt k c t = 0
  · rw [z, zero_mul]; exact nu_nonneg
  have := mul_le_mul_of_nonneg_left (mon_le U ρ t k⁻¹ c⁻¹ (k • tm c * x)) (wt_nonneg k c t)
  rw [← mul_assoc, ← mul_assoc, ← wt_mul, smul_mul_smul_comm, ← map_mul] at this
  simpa [wt_ne z, wt] using this)
theorem nu_mon (k : K) (c) : ν t (k • tm c) = wt k c t := ((HasTermwiseBound.mon k c).le t).antisymm (by
  rw [← mul_one (k • _), mon_mul]; exact le_mul_of_one_le_right (wt_nonneg ..) (one_le ..))

def IsDigitSum (x : R K T) : Prop := ∃ (s : Finset ℤ) (c : ℤ → T), x = ∑ i ∈ s, U.π ^ i • tm (c i)

theorem exists_term {s : Finset ℤ} (h : s.Nonempty) (c : ℤ → T) : ∃ i ∈ s, ν t (∑ i ∈ s, U.π ^ i • tm (c i)) ≤ wt (U.π ^ i) (c i) t := by
  exact ((nu_add (U := U) (ρ := ρ) (t := t)).finset_image_add_of_nonempty (fun i => U.π ^ i • tm (c i)) h).imp fun i h => ⟨h.1, h.2.trans ((HasTermwiseBound.mon _ _).le t)⟩

theorem generic (c : ℤ → T) : Dense {t | ∀ (s : Finset ℤ) y, ∀ i ∈ s, wt (U.π ^ i) (c i) t * ν t y ≤ ν t ((∑ i ∈ s, U.π ^ i • tm (c i)) * y)} := by
  have : ∀ i j, {t | i ≠ j ∧ wt (U.π ^ j) (c j) t ≠ 0 ∧ wt (U.π ^ i) (c i) t = wt (U.π ^ j) (c j) t}.Countable := fun i j => Set.Subsingleton.countable (by
    rintro t ⟨n, z, a⟩ u ⟨-, -, b⟩
    have l : ∀ (i : ℤ) {c : T} t, c ≠ 0 → (wt (U.π ^ i) c t).log = i * ‖U.π‖.log + t.exp * ‖c‖.log := fun i c t h => by
      have := norm_pos_iff.2 h; have := norm_pos_iff.2 U.ne
      rw [wt, norm_zpow, Real.log_mul, Real.log_zpow, Real.log_rpow] <;> positivity
    have a' := congrArg Real.log a; have b' := congrArg Real.log b
    rw [l _ _ (wt_ne z).2, l _ _ (wt_ne (a.trans_ne z)).2] at a' b'
    refine Real.exp_injective (mul_right_cancel₀ (b := ‖c i‖.log - ‖c j‖.log) (fun e => n ?_) (by linarith))
    exact Int.cast_injective (mul_right_cancel₀ (Real.log_neg (norm_pos_iff.2 U.ne) U.lt).ne (by linear_combination a' - t.exp * e)))
  refine ((Set.countable_iUnion fun i => Set.countable_iUnion (this i)).dense_compl ℝ).mono fun t ht s y i hi => ?_
  obtain ⟨j, hj, mx⟩ := s.exists_max_image (fun i => wt (U.π ^ i) (c i) t) ⟨i, hi⟩
  refine (mul_le_mul_of_nonneg_right (mx i hi) nu_nonneg).trans ?_
  by_cases z : wt (U.π ^ j) (c j) t * ν t y = 0
  · rw [z]; exact nu_nonneg
  rw [← s.add_sum_erase _ hj, add_mul, ← mon_mul]
  obtain e | ne := (s.erase j).eq_empty_or_nonempty
  · rw [e]; simp
  obtain ⟨k, hk, le⟩ := exists_term U ρ t ne c
  rw [Finset.mem_erase] at hk
  refine (CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt (f := sem U ρ t) nu_add (show ν t _ < ν t _ from ?_)).ge
  rw [mon_mul]
  exact nu_mul_le.trans_lt (mul_lt_mul_of_pos_right (le.trans_lt ((mx k hk.2).lt_of_ne fun e => ht (Set.mem_iUnion₂.2 ⟨k, j, hk.1, left_ne_zero_of_mul z, e⟩)))
    (nu_nonneg.lt_of_ne' (right_ne_zero_of_mul z)))

theorem orth_mul {s : Finset ℤ} (c : ℤ → T) {i} (hi : i ∈ s) (hb : Continuous b) (h : ∀ t, b t ≤ ν t y) :
    wt (U.π ^ i) (c i) t * b t ≤ ν t ((∑ i ∈ s, U.π ^ i • tm (c i)) * y) := le_nu fun _ ha =>
  (generic U ρ c).induction (fun t ht => ((mul_le_mul_of_nonneg_left (h t) (wt_nonneg ..)).trans (ht s y i hi)).trans (ha.le t)) (isClosed_le ((wt_cont _ _).mul hb) ha.nice.1) t
theorem orth {s : Finset ℤ} (c : ℤ → T) {i} (hi : i ∈ s) : wt (U.π ^ i) (c i) t ≤ ν t (∑ i ∈ s, U.π ^ i • tm (c i)) := by
  simpa using orth_mul U ρ t c hi continuous_const (fun t => one_le U ρ t)

variable {U} in
theorem IsDigitSum.lead (h : IsDigitSum U x) : ∃ (k : K) (c : T), ν t x = wt k c t ∧ (∀ u, wt k c u ≤ ν u x) ∧
    ∀ y b, Continuous b → (∀ t, b t ≤ ν t y) → wt k c t * b t ≤ ν t (x * y) := by
  obtain ⟨s, c, rfl⟩ := h
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact ⟨0, 0, (map_zero (sem U ρ t)).trans (by simp [wt]), by simp [wt, nu_nonneg]⟩
  obtain ⟨i, hi, le⟩ := exists_term U ρ t ne c
  exact ⟨_, _, le.antisymm (orth U ρ t c hi), (orth U ρ · c hi), fun _ _ => orth_mul U ρ t c hi⟩

theorem approx [PerfectRing T p] (x : R K T) : ∃ D : ℕ → R K T, (∀ n, IsDigitSum U (D n)) ∧ ∀ t, Tendsto (fun n => ν t (x - D n)) atTop (𝓝 0) := by
  obtain ⟨n, k, a, rfl⟩ := exists_sum x
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (O T)) a
  choose o ho using h
  replace ho : ∀ i, (d : T)⁻¹ * o i = a i := fun i => (inv_mul_eq_iff_eq_mul₀ (by simp)).2 (ho i)
  obtain ⟨κ, h⟩ := digits U ρ (Subtype.ext (by simp)) (fun a => (surjective_frobenius T p a).elim fun b (h : b ^ p = _) =>
    ⟨⟨b, (pow_le_one_iff_of_nonneg (norm_nonneg b) hp.out.ne_zero).1 (by rw [← norm_pow, h]; exact a.2)⟩, Subtype.ext h⟩) k o
  choose s c y hy e using h
  refine ⟨_, fun n => ⟨s n, fun i => (d : T)⁻¹ * c n i, rfl⟩, fun t => squeeze_zero (fun _ => nu_nonneg) (fun n =>
    le_of_eq_of_le (congrArg _ ?_) ((HasTermwiseBound.gen (U := U) κ (d : T)⁻¹ n _ (hy n)).le t)) (by simpa using (tendsto_π U).const_mul _)⟩
  rw [smul_mul_assoc, ← mul_smul_comm, ← e]; simp [← ho, mul_sub, Finset.mul_sum]

end ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
