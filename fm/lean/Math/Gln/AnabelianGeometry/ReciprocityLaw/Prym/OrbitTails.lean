import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitSplit

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Twist

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {U : ValuationSubring F} {Γ : Subgroup (RingAut F)} {C C' : IntermediateField (PadicAlgCl p) F}
  {d d' γ γ' σ : RingAut F} {N m n a b f q : ℕ} {r w x y z : F} {ω : PadicAlgCl p}

structure IsDeck (Γ : Subgroup (RingAut F)) (C : IntermediateField (PadicAlgCl p) F) (d : RingAut F)
    (N : ℕ) : Prop where
  ne_zero : N ≠ 0
  mem : d ∈ Γ
  mapsTo : ∀ γ ∈ Γ, ∀ x ∈ C, γ x ∈ C
  comm : ∀ γ ∈ Γ, ∀ x ∈ C, ∀ a : ℕ, γ ((d ^ a) x) = (d ^ a) (γ x)
  linear : ∀ c : PadicAlgCl p, d (algebraMap _ F c) = algebraMap _ F c
  pow_apply : ∀ x ∈ C, (d ^ N) x = x

namespace IsDeck
variable (h : IsDeck Γ C d N)
include h

theorem apply_mem (a : ℕ) (hx : x ∈ C) : (d ^ a) x ∈ C := h.mapsTo _ (pow_mem h.mem a) x hx

theorem apply_congr (hab : a ≡ b [MOD N]) (hx : x ∈ C) : (d ^ a) x = (d ^ b) x := by
  have (a : ℕ) : (d ^ a) x = (d ^ (a % N)) x := by
    conv_lhs => rw [← Nat.mod_add_div a N]
    rw [pow_add, pow_mul, RingAut.mul_apply, pow_apply_of_fixed (h.pow_apply x hx)]
  rw [this a, this b, hab]

theorem keeps_mul (ha : Keeps U C (d ^ a)) (k : ℕ) : Keeps U C (d ^ (a * k)) := by
  induction k with
  | zero => exact fun _ _ => id
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    exact fun x hC hU => ih _ (h.apply_mem a hC) (ha x hC hU)

theorem near (ha : Keeps U C (d ^ a)) (hx : x ∈ C) (hy : y ∈ C) (hxy : Near U x y) :
    Near U ((d ^ a) x) ((d ^ a) y) := by
  rw [Near, ← map_sub, valuation_lt_one_iff, map_eq_zero, ← map_inv₀]
  refine (valuation_lt_one_iff.1 hxy).imp_right (mt fun hU => ?_)
  have hC := inv_mem (sub_mem hx hy)
  have := h.keeps_mul ha (N - 1) _ (h.apply_mem a hC) hU
  rwa [← RingAut.mul_apply, ← pow_add, ← Nat.mul_add_one, Nat.sub_one_add_one h.ne_zero, pow_mul',
    pow_apply_of_fixed (h.pow_apply _ hC)] at this

theorem near_add_mul (ha : Keeps U C (d ^ a)) (hw : w ∈ C) {j : ℤ} (hj : Near U ((d ^ a) w) (w + j))
    (k : ℕ) : Near U ((d ^ (a * k)) w) (w + k * j) := by
  induction k with
  | zero => simpa using Near.refl w
  | succ k ih =>
    have := h.near (h.keeps_mul ha k) (h.apply_mem a hw) (add_mem hw (intCast_mem C j)) hj
    rw [map_add, map_intCast] at this
    rw [Nat.mul_succ, pow_add, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact this.trans (ih.add_right _)

theorem isInertial_conj (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ) (hσ : σ ∈ Γ)
    (hU : ∀ x ∈ C, γ x ∈ U ↔ γ' ((d ^ b) x) ∈ U) (ha : IsInertial U C (d ^ a * (γ' * σ * γ'⁻¹))) :
    IsInertial U C (d ^ a * (γ * σ * γ⁻¹)) := by
  have hconj {γ} (hγ : γ ∈ Γ) {x} (hx : x ∈ C) :
      (d ^ a * (γ * σ * γ⁻¹)) (γ x) - γ x = γ ((d ^ a) (σ x) - x) := by
    rw [map_sub, h.comm γ hγ _ (h.mapsTo σ hσ x hx)]
    simp
  refine γ.surjective.forall.2 fun x hx hxU => ?_
  replace hx : x ∈ C := by simpa using h.mapsTo _ (inv_mem hγ) _ hx
  have hσx := h.mapsTo σ hσ x hx
  have := ha _ (h.mapsTo γ' hγ' _ (h.apply_mem b hx)) ((hU x hx).1 hxU)
  rw [Near, hconj hγ' (h.apply_mem b hx), h.comm σ hσ x hx, h.comm _ (pow_mem h.mem a) _ hσx,
    ← map_sub] at this
  rw [Near, hconj hγ hx]
  simpa only [valuation_lt_one_iff, map_eq_zero, ← map_inv₀,
    hU _ (inv_mem (sub_mem (h.apply_mem a hσx) hx))] using this

end IsDeck

variable (hU : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1)

include hU in
theorem near_prime_zero : Near U p 0 := by
  rw [Near, sub_zero, ← map_natCast (algebraMap (PadicAlgCl p) F), valuation_constant_lt_one hU,
    ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one

include hU in
theorem exists_near_add_int (hx : x ∈ U) (hy : y ∈ U) (h : Near U (x ^ p - x) (y ^ p - y)) :
    ∃ j : ℤ, Near U x (y + j) := by
  have hnear (a b : U) : Near U a b ↔ IsLocalRing.residue U a = IsLocalRing.residue U b :=
    (U.valuation_lt_one_iff (a - b)).symm.trans Ideal.Quotient.eq.symm
  have : CharP (IsLocalRing.ResidueField U) p := (CharP.charP_iff_prime_eq_zero hp.out).2
    (by simpa using (hnear p 0).1 (near_prime_zero hU))
  lift x to U using hx
  lift y to U using hy
  replace h := (hnear (x ^ p - x) (y ^ p - y)).1 h
  simp only [map_sub, map_pow] at h
  obtain ⟨j, hj⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue U x - IsLocalRing.residue U y)).2
      (by rw [sub_pow_char]; linear_combination h))
  exact ⟨j, (hnear x (y + j)).2 (by simp [hj])⟩

section Wild
variable (h : IsDeck Γ C d (p ^ (m + 1))) (hwC : w ∈ C)
  (hshift : U.valuation ((d ^ p ^ m) w - w - 1) < 1)
include h hwC hshift

theorem dvd_of_near (ha : Keeps U C (d ^ a)) (hw : Near U ((d ^ a) w) w) : p ^ (m + 1) ∣ a := by
  by_contra hnot
  obtain ⟨e, b, hb, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (ne_zero_of_not_dvd hnot) p hp.out.ne_one
  obtain ⟨k, rfl⟩ : ∃ k, m = e + k :=
    Nat.exists_eq_add_of_le (not_lt.1 fun he => hnot ((pow_dvd_pow p he).mul_right b))
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (hp.out.coprime_iff_not_dvd.2 hb).symm hp.out.ne_zero
  have hfix := h.near_add_mul ha hwC (j := 0) (by simpa using hw) (p ^ k * c)
  rw [mul_mul_mul_comm, ← pow_add, h.apply_congr (Nat.ModEq.mul_left' (p ^ (e + k)) hc) hwC] at hfix
  simpa using U.valuation.map_sub_lt hfix hshift

include hU in
theorem dvd_of_keeps (hrC : r ∈ C) (hwU : w ∈ U) (heq : Near U (w ^ p - w) (r ^ 2)) (hr : d r = r)
    (ha : Keeps U C (d ^ a)) : p ^ m ∣ a := by
  have hmoved := h.near ha (sub_mem (pow_mem hwC p) hwC) (pow_mem hrC 2) heq
  rw [map_sub, map_pow, map_pow, pow_apply_of_fixed hr] at hmoved
  obtain ⟨j, hj⟩ := exists_near_add_int hU (ha w hwC hwU) hwU (hmoved.trans heq.symm)
  refine Nat.dvd_of_mul_dvd_mul_right hp.out.pos (dvd_of_near h hwC hshift (h.keeps_mul ha p)
    ((h.near_add_mul ha hwC hj p).trans ?_))
  simpa [Near, mul_comm] using (near_prime_zero hU).mul_left (intCast_mem U j)

theorem modEq_of_isInertial (hwU : w ∈ U) (hσ : σ ∈ Γ) (ha : IsInertial U C (d ^ a * σ))
    (hb : IsInertial U C (d ^ b * σ)) : a ≡ b [MOD p ^ (m + 1)] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have hdiff : IsInertial U C (d ^ (b - a)) := (d ^ a * σ).surjective.forall.2 fun x hx hxU => by
    replace hx : x ∈ C :=
      (d ^ a * σ).symm_apply_apply x ▸ h.mapsTo _ (inv_mem (mul_mem (pow_mem h.mem a) hσ)) _ hx
    rw [← RingAut.mul_apply, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
    exact (hb x hx (ha.mem hx hxU)).trans (ha x hx (ha.mem hx hxU)).symm
  exact (Nat.modEq_iff_dvd' hab).2 (dvd_of_near h hwC hshift hdiff.keeps (hdiff w hwC hwU))

end Wild

structure IsTameCover (Γ : Subgroup (RingAut F)) (C C' : IntermediateField (PadicAlgCl p) F)
    (d : RingAut F) (f q : ℕ) (ω : PadicAlgCl p) : Prop extends IsDeck Γ C' d (f * q) where
  not_dvd : ¬ p ∣ f
  coprime : f.Coprime q
  mem_iff : ∀ x, x ∈ C ↔ x ∈ C' ∧ (d ^ q) x = x
  root : IsPrimitiveRoot ω f
  root_fixed : ∀ γ ∈ Γ, γ (algebraMap _ F ω) = algebraMap _ F ω

namespace IsTameCover
variable (h : IsTameCover Γ C C' d f q ω)
include h

theorem trace_mem (x : F) (hx : x ∈ C') : ∑ j ∈ Finset.range f, ((d ^ q) ^ j) x ∈ C := by
  refine (h.mem_iff _).2 ⟨sum_mem fun j _ => pow_mul d q j ▸ h.apply_mem _ hx, ?_⟩
  have := Finset.sum_range_sub (fun j => ((d ^ q) ^ j) x) f
  rw [← pow_mul' d f q, h.pow_apply x hx] at this
  simpa only [map_sum, pow_succ', RingAut.mul_apply, Finset.sum_sub_distrib, pow_zero,
    RingAut.one_apply, sub_self, sub_eq_zero] using this

variable (hzC : z ∈ C') (hdz : d z = algebraMap _ F ω * z) (hz : Near U z 1)
include hdz

theorem apply_radical (a : ℕ) : (d ^ a) z = algebraMap _ F (ω ^ a) * z := by
  rw [map_pow, pow_apply_of_eigenvector (h.linear ω) hdz]

include hU hzC hz

theorem exists_near (hσ : Keeps U C σ) (hσz : Near U (σ z) 1) (hxC : x ∈ C') (hxU : x ∈ U) :
    ∃ b ∈ C, b ∈ U ∧ Near U x b ∧ Near U (σ x) (σ b) :=
  exists_near_of_split hU h.not_dvd (h.root.pow_of_coprime q h.coprime.symm)
    (fun c => pow_apply_of_fixed (h.linear c) q) h.trace_mem hzC (h.apply_radical hdz q) hz hσ hσz
    hxC hxU

theorem keeps_iff : Keeps U C' (d ^ a) ↔ Keeps U C (d ^ a) ∧ f ∣ a := by
  rw [← h.root.pow_eq_one_iff_dvd]
  refine ⟨fun ha => ⟨fun x hx => ha x ((h.mem_iff x).1 hx).1, ?_⟩, fun ⟨ha, hω⟩ x hxC hxU => ?_⟩
  · have hpow : (ω ^ a) ^ f = 1 := by rw [pow_right_comm, h.root.pow_eq_one, one_pow]
    have hmoved := h.near ha hzC (one_mem C') hz
    rw [h.apply_radical hdz] at hmoved
    refine eq_of_near_rootOfUnity hU h.not_dvd hpow (one_pow f) ?_
    simpa using (hz.mul_left (rootOfUnity_mem hU (ne_zero_of_not_dvd h.not_dvd) hpow)).symm.trans hmoved
  · obtain ⟨b, hbC, hbU, -, hb⟩ := h.exists_near hU hzC hdz hz ha
      (by rwa [h.apply_radical hdz, hω, map_one, one_mul]) hxC hxU
    exact hb.mem (ha b hbC hbU)

theorem exists_isInertial (hσΓ : σ ∈ Γ) (hσC : ∀ x ∈ C, σ x ∈ C) (hσ : IsInertial U C σ) :
    ∃ j, IsInertial U C' (d ^ (q * j) * σ) := by
  have hω := (h.root.pow_of_coprime q h.coprime.symm).map_of_injective (algebraMap _ F).injective
  have hpow : z ^ f ∈ C := (h.mem_iff _).2
    ⟨pow_mem hzC f, by rw [map_pow, h.apply_radical hdz, mul_pow, hω.pow_eq_one, one_mul]⟩
  have hnear := (hσ _ hpow ((hz.pow f).mem U.one_mem)).trans (hz.pow f)
  rw [map_pow] at hnear
  obtain ⟨j, hj⟩ := hnear.exists_root (ne_zero_of_not_dvd h.not_dvd) hω
  have hτ : IsInertial U C (d ^ (q * j) * σ) := fun x hx => by
    rw [RingAut.mul_apply, pow_mul, pow_apply_of_fixed ((h.mem_iff _).1 (hσC x hx)).2]
    exact hσ x hx
  refine ⟨j, fun x hxC hxU => ?_⟩
  obtain ⟨b, hbC, hbU, hb, hτb⟩ := h.exists_near hU hzC hdz hz hτ.keeps (by
    rw [RingAut.mul_apply, ← h.comm σ hσΓ z hzC, h.apply_radical hdz]
    simpa only [map_mul, map_pow, h.root_fixed σ hσΓ, pow_mul] using hj) hxC hxU
  exact (hτb.trans (hτ b hbC hbU)).trans hb.symm

end IsTameCover

theorem tails_of_tameCover (h : IsDeck Γ C d (p ^ (m + 1)))
    (h' : IsTameCover Γ C C' d' f (p ^ (m + 1)) ω)
    (hd : ∀ x ∈ C, ∀ a : ℕ, (d' ^ (f * a)) x = (d ^ a) x)
    (hsplit : ∀ U : ValuationSubring F, (∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) →
      (∀ γ : Fin n → Γ, ∃ i k, i ≠ k ∧ ∃ j : ℕ, ∀ x ∈ C, (γ i).1 x ∈ U ↔ (γ k).1 ((d ^ j) x) ∈ U) ∨
      ∃ z ∈ C', d' z = algebraMap _ F ω * z ∧ Near U z 1)
    (htails : ProPGrothendieck.CurveTowers.M.HasConjugateTails Γ C d m n) : Tails Γ C' d' (f * p ^ (m + 1)) n := by
  obtain ⟨r, hrC, w, hwC, U, hconst, hwU, heq, hr, hshift, hkeeps, γ, hγ⟩ := htails
  have hU (c) := (hconst c).1
  have hconj {σ} (hσ : σ ∈ Γ) (s) : γ s * σ * (γ s).1⁻¹ ∈ Γ :=
    Γ.mul_mem (Γ.mul_mem (γ s).2 hσ) (Γ.inv_mem (γ s).2)
  obtain hfew | ⟨z, hzC, hdz, hz⟩ := hsplit U hU
  · obtain ⟨i, k, hik, j, hj⟩ := hfew γ
    obtain ⟨σ, hσ, a, hne, ha⟩ := hγ i k hik
    exact (hne (modEq_of_isInertial h hwC hshift hwU (hconj hσ i) (ha i)
      (h.isInertial_conj (γ i).2 (γ k).2 hσ hj (ha k)))).elim
  have hkeeps_iff (a) : Keeps U C (d' ^ (f * a)) ↔ Keeps U C (d ^ a) :=
    forall₂_congr fun x hx => by rw [hd x hx]
  have hdiv : f * p ^ (m + 1) / p = f * p ^ m := by
    rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
  have hfactor : (f * p ^ (m + 1)).factorization p = m + 1 := by
    simp [Nat.factorization_mul_apply_of_coprime h'.coprime, hp.out,
      Nat.factorization_eq_zero_of_not_dvd h'.not_dvd]
  have hr' : d' r = r := MulAction.period_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h'.coprime
    ((MulAction.pow_smul_eq_iff_period_dvd (m := d') (a := r)).1 (by simpa [hr] using hd r hrC 1))
    (MulAction.pow_smul_eq_iff_period_dvd.1 ((h'.mem_iff r).1 hrC).2))
  rw [Tails, hdiv, hfactor]
  refine ⟨(dvd_pow_self p m.succ_ne_zero).mul_left f, r, ((h'.mem_iff r).1 hrC).1, w,
    ((h'.mem_iff w).1 hwC).1, U, hconst, hwU, heq, hr', by rwa [hd w hwC],
    (h'.keeps_iff hU hzC hdz hz).2
      ⟨(hkeeps_iff _).2 fun x hx hxU => (hkeeps x hx hxU).1, dvd_mul_right ..⟩,
    fun a ha => ?_, γ, fun i k hik => ?_⟩
  · obtain ⟨hb, b, rfl⟩ := (h'.keeps_iff hU hzC hdz hz).1 ha
    exact mul_dvd_mul_left f (dvd_of_keeps hU h hwC hshift hrC hwU heq hr ((hkeeps_iff b).1 hb))
  obtain ⟨σ, hσ, a, hne, ha⟩ := hγ i k hik
  have hmem (s) := Γ.mul_mem (pow_mem h'.mem (f * a s)) (hconj hσ s)
  choose j hj using fun s => h'.exists_isInertial hU hzC hdz hz (hmem s) (h.mapsTo _ (hmem s))
    fun x hx => by
      rw [RingAut.mul_apply, hd _ (h.mapsTo _ (hconj hσ s) x hx)]
      exact ha s x hx
  refine ⟨σ, hσ, fun s => p ^ (m + 1) * j s + f * a s, fun he => hne
    (Nat.ModEq.cancel_left_of_coprime h'.coprime.symm (by simpa [Nat.ModEq] using he)), fun s => ?_⟩
  rw [pow_add, mul_assoc]
  exact hj s

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Twist
