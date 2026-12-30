import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.G.Descent
open MvPowerSeries Finset
set_option linter.unusedSectionVars false
variable {ι ι' R S : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

def logDerivSeries (π : ι' → ι) (c : Finset ι' → R) (i : ι') : MvPowerSeries ι R := slope (fun J => C (c J)) (fun a => X (π a)) {i}

theorem ev_zero' (c : Finset ι → R) : ev c (fun _ => 0) = c ∅ := by
  rw [ev, sum_eq_single ∅] <;> simp +contextual

theorem isUnit_ev (π : ι' → ι) {c : Finset ι' → R} (h : c ∅ = 1) :
    IsUnit (ev (fun J => C (c J)) (fun a => X (π a)) : MvPowerSeries ι R) := by
  rw [isUnit_iff_constantCoeff, map_ev]; simp [ev_zero', h]

theorem map_coeff_logDeriv (f : R →+* S) (π : ι' → ι) {c : Finset ι' → R} (h : c ∅ = 1) (i m) :
    f (coeff m (logDerivSeries π c i)) = coeff m (logDerivSeries π (fun J => f (c J)) i) := by
  rw [← coeff_map, logDerivSeries, map_slope _ (isUnit_ev π h)]; simp [logDerivSeries]

variable (R) in
def free (q : ι) : Subring (MvPowerSeries ι R) := (rescale (Function.update (1 : ι → R) q 0)).eqLocus (.id _)

theorem mem_free {q : ι} {f : MvPowerSeries ι R} : f ∈ free R q ↔ ∀ m : ι →₀ ℕ, m q ≠ 0 → coeff m f = 0 := by
  have key (m : ι →₀ ℕ) : (m.prod fun s n => Function.update (1 : ι → R) q 0 s ^ n) = 0 ^ m q := by
    rw [Finsupp.prod_fintype _ _ (by simp), prod_eq_single q] <;> simp +contextual
  change rescale _ f = f ↔ _
  simp only [MvPowerSeries.ext_iff, coeff_rescale, key]
  refine forall_congr' fun m => ?_
  by_cases h : m q = 0 <;> simp [h, eq_comm]

theorem free_inv {q : ι} {f g : MvPowerSeries ι R} (hf : f ∈ free R q) (h : f * g = 1) : g ∈ free R q := by
  have h1 : rescale _ f = f := hf
  have h2 := congrArg (rescale (Function.update (1 : ι → R) q 0)) h
  rw [map_mul, map_one, h1] at h2
  change rescale _ g = g
  linear_combination g * h2 - rescale (Function.update (1 : ι → R) q 0) g * h

theorem free_pderiv {q : ι} {f : MvPowerSeries ι R} (hf : f ∈ free R q) (i) : CompatibilityTheory.MvPowerSeries.pderiv R i f ∈ free R q :=
  mem_free.2 fun m hm => by rw [coeff_pderiv, mem_free.1 hf _ (by simp [hm]), zero_mul]

theorem coeff_succ (q : ι) (m : ι →₀ ℕ) {z : MvPowerSeries ι R} (hz : z ∈ free R q) (u) :
    coeff (m + .single q 1) (z + u * X q) = coeff m u := by
  rw [map_add, mem_free.1 hz _ (by simp), zero_add, X, coeff_add_mul_monomial, mul_one]

theorem coeff_geom {q : ι} {Y : MvPowerSeries ι R} (hY : Y ∈ free R q) {m : ι →₀ ℕ} (hm : m q = 0) (j : ℕ) :
    ∀ u z, z ∈ free R q → u * (1 - Y * X q) = z → coeff (m + .single q j) u = coeff m (z * Y ^ j) := by
  induction j with
  | zero =>
    rintro u z - rfl
    simp [mul_sub, ← mul_assoc, X, coeff_mul_monomial, hm]
  | succ j ih =>
    intro u z hz h
    rw [show u = z + u * Y * X q by linear_combination h, Finsupp.single_add, ← add_assoc, coeff_succ q _ hz,
      ih (u * Y) (z * Y) (mul_mem hz hY) (by linear_combination Y * h)]
    congr 1; ring

def ind (J : Finset ι) : ι →₀ ℕ := ∑ i ∈ J, .single i 1

@[simp] theorem ind_apply (J : Finset ι) (i) : ind J i = if i ∈ J then 1 else 0 := by
  simp [ind, Finsupp.single_apply]

def low (q : ι) (c : Finset ι → R) : MvPowerSeries ι R := ∑ J ∈ ({q}ᶜ : Finset ι).powerset, C (c J) * ∏ i ∈ J, X i

theorem coeff_low (q : ι) (c : Finset ι → R) (m) :
    coeff m (low q c) = ∑ J ∈ ({q}ᶜ : Finset ι).powerset, if m = ind J then c J else 0 := by
  simp [low, X, prod_monomial, coeff_monomial]; rfl

theorem coeff_low_ind {q : ι} (c : Finset ι → R) {J} (h : q ∉ J) : coeff (ind J) (low q c) = c J := by
  rw [coeff_low, sum_eq_single J, if_pos rfl]
  · refine fun J' _ n => if_neg fun e => n (Finset.ext fun i => ?_)
    have := congr($e i); simp only [ind_apply] at this; grind
  · simp [h]

theorem low_free (q : ι) (c : Finset ι → R) : low q c ∈ free R q := mem_free.2 fun m hm => by
  rw [coeff_low]; refine sum_eq_zero fun J hJ => if_neg ?_
  rintro rfl; simp_all

theorem ev_eq_low (q : ι) (c : Finset ι → R) :
    ev (fun J => C (c J)) X = low q c + low q (fun J => c (insert q J)) * X q := by
  rw [ev, ← powerset_univ, ← insert_compl_self q, sum_powerset_insert (by simp), low, low, sum_mul]
  congr 1; refine sum_congr rfl fun J hJ => ?_
  rw [prod_insert (by simpa using hJ)]; ring

theorem pderiv_free {q : ι} {f : MvPowerSeries ι R} (hf : f ∈ free R q) : CompatibilityTheory.MvPowerSeries.pderiv R q f = 0 := by
  ext m; rw [coeff_pderiv, mem_free.1 hf _ (by simp)]; simp

theorem logDeriv_mul_ev_eq_pderiv {c : Finset ι → R} (h : c ∅ = 1) (i : ι) :
    logDerivSeries id c i * ev (fun J => C (c J)) X = CompatibilityTheory.MvPowerSeries.pderiv R i (ev (fun J => C (c J)) X) := by
  have : logDerivSeries id c i * ev (fun J => C (c J)) X = low i fun J => c (insert i J) := by
    rw [mul_comm]; exact (Ring.mul_inverse_cancel_left _ _ (isUnit_ev id h)).trans (by simp [shift, low])
  rw [this, ev_eq_low i]; simp [pderiv_free (low_free i _)]

theorem exists_Y {c : Finset ι → R} (h : c ∅ = 1) (q : ι) : ∃ Y : MvPowerSeries ι R,
    low q (fun J => c (insert q J)) = -(Y * low q c) ∧ constantCoeff Y = -c {q} ∧
    (∀ j, coeff (.single q j) (logDerivSeries id c q) = c {q} * (-c {q}) ^ j) ∧
    ∀ i ≠ q, ∀ (m : ι →₀ ℕ) j, m q = 0 → coeff (m + .single q j + .single q 1) (logDerivSeries id c i) = -coeff m (CompatibilityTheory.MvPowerSeries.pderiv R i Y * Y ^ j) := by
  have c0 (c : Finset ι → R) : constantCoeff (low q c) = c ∅ := by
    simpa [ind] using coeff_low_ind c (notMem_empty q)
  obtain ⟨g, hg⟩ := (isUnit_iff_constantCoeff (φ := low q c) |>.2 (by simp [c0, h])).exists_right_inv
  have gf := free_inv (low_free q c) hg
  obtain ⟨Y, hY, e⟩ : ∃ Y ∈ free R q, low q (fun J => c (insert q J)) = -(Y * low q c) :=
    ⟨-(g * low q fun J => c (insert q J)), neg_mem (mul_mem gf (low_free _ _)), by
      linear_combination (-low q fun J => c (insert q J)) * hg⟩
  have Y0 : constantCoeff Y = -c {q} := by
    have := congrArg constantCoeff e; simp [c0, h] at this; simp [this]
  obtain ⟨v, hv⟩ := (isUnit_iff_constantCoeff (φ := 1 - Y * X q) |>.2 (by simp)).exists_right_inv
  have key (i) : logDerivSeries id c i * (1 - Y * X q) = g * CompatibilityTheory.MvPowerSeries.pderiv R i (low q c) * (1 - Y * X q) + CompatibilityTheory.MvPowerSeries.pderiv R i (1 - Y * X q) := by
    have := logDeriv_mul_ev_eq_pderiv h i
    rw [show ev (fun J => C (c J)) X = low q c * (1 - Y * X q) by rw [ev_eq_low q, e]; ring, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul] at this
    linear_combination g * this - (logDerivSeries id c i * (1 - Y * X q) - CompatibilityTheory.MvPowerSeries.pderiv R i (1 - Y * X q)) * hg
  refine ⟨Y, e, Y0, fun j => ?_, fun i hi m j hm => ?_⟩
  · simpa [Y0] using coeff_geom hY (m := 0) rfl j (logDerivSeries id c q) (-Y) (neg_mem hY)
      (by rw [key]; simp [pderiv_free hY, pderiv_free (low_free q c)])
  · have k := key i
    rw [show CompatibilityTheory.MvPowerSeries.pderiv R i (1 - Y * X q) = -(X q * CompatibilityTheory.MvPowerSeries.pderiv R i Y) by simp [pderiv_X_of_ne hi.symm]] at k
    rw [show logDerivSeries id c i = g * CompatibilityTheory.MvPowerSeries.pderiv R i (low q c) + -(v * CompatibilityTheory.MvPowerSeries.pderiv R i Y) * X q by
        linear_combination v * k - (logDerivSeries id c i - g * CompatibilityTheory.MvPowerSeries.pderiv R i (low q c)) * hv,
      coeff_succ q _ (mul_mem gf (free_pderiv (low_free q c) i)), map_neg,
      coeff_geom hY hm j _ _ (free_pderiv hY i) (by linear_combination CompatibilityTheory.MvPowerSeries.pderiv R i Y * hv)]

theorem coeff_mul_mem (B : Subring R) {f g : MvPowerSeries ι R} {m} (hf : ∀ n ≤ m, coeff n f ∈ B) (hg : ∀ n ≤ m, coeff n g ∈ B) :
    coeff m (f * g) ∈ B := by
  rw [coeff_mul]; refine sum_mem fun x hx => ?_
  obtain rfl := mem_antidiagonal.1 hx
  exact mul_mem (hf _ le_self_add) (hg _ le_add_self)

theorem coeff_pow_mem (B : Subring R) {f : MvPowerSeries ι R} (j : ℕ) : ∀ m, (∀ n ≤ m, coeff n f ∈ B) → coeff m (f ^ j) ∈ B := by
  induction j with
  | zero => intro m _; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ j ih => exact fun m h => pow_succ f j ▸ coeff_mul_mem B (fun n hn => ih n fun k hk => h k (hk.trans hn)) h

theorem coeff_mem (T : R →+ S) {c : Finset ι → R} (h : c ∅ = 1) (hT : ∀ i m, T (coeff m (logDerivSeries id c i)) = 0) (E : Subring R)
    (hB : ∀ q, ∃ B ≤ E, -c {q} ∈ B ∧ (∀ u ∈ B, T u = 0) ∧ ∀ u, (∀ j, T (u * (-c {q}) ^ j) = 0) → u ∈ B) (J) : c J ∈ E := by
  induction J using Finset.strongInduction with | H J ih => ?_
  obtain rfl | ⟨q, hq⟩ := J.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨B, le, yB, iso, max⟩ := hB q
  obtain ⟨Y, e, Y0, -, hY⟩ := exists_Y h q
  have key (m : ι →₀ ℕ) : m ≤ ind (J.erase q) → coeff m Y ∈ B := by
    induction m using WellFoundedLT.induction with | _ m ih => ?_
    intro hm
    obtain rfl | n0 := eq_or_ne m 0
    · simpa [Y0] using yB
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 n0
    obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have h1 := hm i
    have h2 := hm q
    simp only [Finsupp.add_apply, Finsupp.single_apply, ind_apply, mem_erase] at h1 h2
    have iq : i ≠ q := by grind
    have mi : m i = 0 := by grind
    have mq : m q = 0 := by grind
    have lt : m < m + .single i 1 := CompatibilityTheory.lt_add_of_pos_right _ (pos_iff_ne_zero.2 (by simp))
    have ih' n (hn : n < m + .single i 1) := ih n hn (hn.le.trans hm)
    refine max _ fun j => ?_
    have := hT i (m + .single q j + .single q 1)
    rw [hY i iq m j mq, map_neg, neg_eq_zero, coeff_mul, ← add_sum_erase _ _ (a := (m, 0)) (by simp), map_add,
      iso (∑ _ ∈ _, _)] at this
    · simpa [coeff_pderiv, mi, Y0] using this
    refine sum_mem fun x hx => ?_
    obtain ⟨ne, hx⟩ := mem_erase.1 hx
    obtain rfl := mem_antidiagonal.1 hx
    rw [coeff_pderiv]
    refine mul_mem (mul_mem (ih' _ ?_) (add_mem (natCast_mem _ _) (one_mem _)))
      (coeff_pow_mem B j _ fun n hn => ih' n ((hn.trans le_add_self).trans_lt lt))
    exact add_lt_add_left (CompatibilityTheory.lt_add_of_pos_right _ (pos_iff_ne_zero.2 fun z => ne (Prod.ext (by simp [z]) z))) _
  rw [← insert_erase hq, ← coeff_low_ind (fun J => c (insert q J)) (notMem_erase q J), e, map_neg]
  refine neg_mem (coeff_mul_mem E (fun n hn => le (key n hn)) fun n hn => ?_)
  rw [coeff_low]; refine sum_mem fun J' _ => ?_
  split_ifs with e
  · refine ih _ (lt_of_le_of_lt (fun i hi => ?_) (erase_ssubset hq))
    have := hn i; simp only [e, ind_apply] at this; grind
  · simp

theorem eq_zero_of_moments [Algebra S R] {Δ : Type} [Fintype Δ] (tr : R →ₗ[S] S) (e : R ≃ₗ[S] Δ → S) (b : Δ → R)
    (hb : ∀ u d, e u d = tr (u * b d)) {y z : R} (gen : Function.Surjective (Polynomial.aeval (R := S) y))
    (mom : ∀ P : Polynomial S, tr (P.aeval y) = tr (P.aeval z)) {v : R} (hv : ∀ P : Polynomial S, tr (v * P.aeval z) = 0) : v = 0 := by
  choose P hP using gen
  let θ : R →ₗ[S] Δ → S := LinearMap.pi fun d => tr ∘ₗ LinearMap.mulRight S ((P (b d)).aeval z)
  have su : Function.Surjective θ := fun f => ⟨(P (e.symm f)).aeval z, funext fun d => by
    have := mom (P (e.symm f) * P (b d))
    simpa [hP, ← hb, θ] using this.symm⟩
  exact OrzechProperty.injective_of_surjective_of_injective e.toLinearMap θ e.injective su (funext fun d => by simp [θ, hv])

theorem aug_eq [Algebra S R] {Δ : Type} [Fintype Δ] (tr : R →ₗ[S] S) (e : R ≃ₗ[S] Δ → S) (b : Δ → R)
    (hb : ∀ u d, e u d = tr (u * b d)) (aug : R →ₐ[S] S) {a a' : Finset ι → R} (h : a ∅ = 1) (h' : a' ∅ = 1)
    (hT : ∀ i m, tr (coeff m (logDerivSeries id a i)) = tr (coeff m (logDerivSeries id a' i)))
    (gen : ∀ q, Function.Surjective (Polynomial.aeval (R := S) (-a {q}))) (h1 : ∀ q, aug (a {q}) = aug (a' {q})) (J) :
    aug (a J) = aug (a' J) := by
  let c (J) : R × R := (a J, a' J)
  have c1 : c ∅ = 1 := Prod.ext h h'
  let T : R × R →ₗ[S] S := tr ∘ₗ LinearMap.fst S R R - tr ∘ₗ LinearMap.snd S R R
  have T_eq (u) : T u = tr u.1 - tr u.2 := rfl
  have hT' (i m) : T (coeff m (logDerivSeries id c i)) = 0 := by
    rw [T_eq, sub_eq_zero]
    exact (congrArg tr (map_coeff_logDeriv (RingHom.fst R R) id c1 i m)).trans
      ((hT i m).trans (congrArg tr (map_coeff_logDeriv (RingHom.snd R R) id c1 i m)).symm)
  let E := AlgHom.equalizer (aug.comp (AlgHom.fst S R R)) (aug.comp (AlgHom.snd S R R))
  refine coeff_mem T.toAddMonoidHom c1 hT' E.toSubring (fun q => ?_) J
  have lin (u) (hu : ∀ j, T (u * (-c {q}) ^ j) = 0) (P : Polynomial S) : T (u * P.aeval (-c {q})) = 0 := by
    simp only [Polynomial.aeval_eq_sum_range, mul_sum, mul_smul_comm, map_sum, map_smul, hu, smul_zero, sum_const_zero]
  obtain ⟨-, -, -, hY, -⟩ := exists_Y c1 q
  have mom := lin 1 fun j => by
    cases j with
    | zero => simp [T_eq]
    | succ j => rw [one_mul, pow_succ', neg_mul, map_neg, ← hY, hT', neg_zero]
  simp only [one_mul] at mom
  have pr (P : Polynomial S) : P.aeval (-c {q}) = (P.aeval (-a {q}), P.aeval (-a' {q})) := Polynomial.aeval_prod_apply _ _
  refine ⟨(Polynomial.aeval (R := S) (-c {q})).range.toSubring, ?_, ⟨.X, by simp⟩, ?_, fun u hu => ?_⟩
  · have : (Polynomial.aeval (R := S) (-c {q})).range ≤ E := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (neg_mem (h1 q)))
    exact fun x hx => this hx
  · rintro _ ⟨P, rfl⟩; exact mom P
  · obtain ⟨P, hP⟩ := gen q u.1
    refine ⟨P, (pr P).trans (Prod.ext hP (sub_eq_zero.1 ?_))⟩
    simp only [T_eq, pr, sub_eq_zero] at mom
    refine eq_zero_of_moments tr e b hb (gen q) mom fun Q => ?_
    have := lin u hu Q
    have m := mom (P * Q)
    simp only [T_eq, pr, Prod.fst_mul, Prod.snd_mul, map_mul, hP] at this m
    rw [sub_mul, map_sub, ← m, this]

end ArtinSoluble.G.Descent
