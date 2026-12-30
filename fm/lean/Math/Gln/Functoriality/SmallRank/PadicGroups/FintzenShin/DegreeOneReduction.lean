import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
open NumberField IsDedekindDomain
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {l : ℕ}

theorem lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le'
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

theorem val_alg (y : F) : Valued.v (algebraMap F (Fv w) y) = w.valuation F y := by
  rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
  simpa using HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w y

theorem ex_glob (z : Fv w) (hz : Valued.v z ≤ 1) :
    ∃ a : 𝓞 F, Valued.v (z - algebraMap F (Fv w) (algebraMap (𝓞 F) F a)) < 1 := by
  have hn : {y : Fv w | Valued.v (y - z) < 1} ∈ nhds z := by
    rw [Valued.mem_nhds]; exact ⟨1, fun y hy => by simpa using hy⟩
  obtain ⟨x, hx⟩ := (w.denseRange_algebraMap F).mem_nhds hn
  have hx' : Valued.v (algebraMap F (Fv w) x) ≤ 1 := by
    have : algebraMap F (Fv w) x = (algebraMap F (Fv w) x - z) + z := by ring
    rw [this]; exact Valuation.map_add_le _ (le_of_lt hx) hz
  rw [val_alg] at hx'
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer w hx' 1
  refine ⟨a, ?_⟩
  have e : z - algebraMap F (Fv w) (algebraMap (𝓞 F) F a) =
      -(algebraMap F (Fv w) x - z) - algebraMap F (Fv w) (algebraMap (𝓞 F) F a - x) := by
    rw [map_sub]; ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  rw [val_alg]; simpa using ha

theorem ex_nat (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l) (a : 𝓞 F) :
    ∃ n : ℕ, a - n ∈ w.asIdeal := by
  haveI := Fact.mk hp
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  letI : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have h0 : ((l : ℕ) : 𝓞 F ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hl
  haveI : CharP (𝓞 F ⧸ w.asIdeal) l := (CharP.charP_iff_prime_eq_zero hp).2 h0
  haveI : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
  have hb : Function.Bijective (ZMod.castHom (dvd_refl l) (𝓞 F ⧸ w.asIdeal)) := by
    refine Function.Injective.bijective_of_nat_card_le (RingHom.injective _) ?_
    rw [hc, Nat.card_zmod]
  obtain ⟨z, hz⟩ := hb.2 (Ideal.Quotient.mk _ a)
  refine ⟨z.val, ?_⟩
  rw [← Ideal.Quotient.eq, ← hz, map_natCast]; simp

theorem v_lt_of_mem {r : 𝓞 F} (h : r ∈ w.asIdeal) :
    Valued.v (algebraMap F (Fv w) (algebraMap (𝓞 F) F r)) < 1 := by
  rw [val_alg]; exact (w.valuation_lt_one_iff_mem r).2 h

theorem ex_res (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l) (z : Fv w)
    (hz : Valued.v z ≤ 1) : ∃ n : ℤ, Valued.v (z - n) < 1 := by
  obtain ⟨a, ha⟩ := ex_glob z hz
  obtain ⟨n, hn⟩ := ex_nat hp hl hc a
  refine ⟨n, ?_⟩
  have e : z - ((n : ℤ) : Fv w) = (z - algebraMap F (Fv w) (algebraMap (𝓞 F) F a)) +
      algebraMap F (Fv w) (algebraMap (𝓞 F) F (a - n)) := by simp
  rw [e]; exact Valuation.map_add_lt _ ha (v_lt_of_mem hn)

theorem v_pow (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (N : ℕ) :
    Valued.v ((l : Fv w) ^ N) = WithZero.exp (-(N : ℤ)) := by
  rw [map_pow, hv, ← WithZero.exp_nsmul]; simp

theorem l_ne (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) : (l : Fv w) ≠ 0 := fun h => by
  rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm

theorem approx (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (N : ℕ) (z : Fv w) (hz : Valued.v z ≤ 1) :
    ∃ n : ℤ, Valued.v (z - n) ≤ WithZero.exp (-(N : ℤ)) := by
  induction N with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ N ih =>
    obtain ⟨n, hn⟩ := ih
    have hl0 := l_ne hv
    set c := (z - n) / (l : Fv w) ^ N with hcdef
    have hc1 : Valued.v c ≤ 1 := by
      rw [map_div₀, v_pow hv, div_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]; exact hn
    obtain ⟨n', hn'⟩ := ex_res hp hl hc c hc1
    refine ⟨n + (l : ℤ) ^ N * n', ?_⟩
    have e : z - ((n + (l : ℤ) ^ N * n' : ℤ) : Fv w) = (l : Fv w) ^ N * (c - n') := by
      rw [hcdef]; push_cast; field_simp; ring
    rw [e, map_mul, v_pow hv]
    calc _ ≤ WithZero.exp (-(N : ℤ)) * WithZero.exp (-1 : ℤ) := mul_le_mul' le_rfl (lt_one_le hn')
      _ = _ := by rw [← WithZero.exp_add]; congr 1; push_cast; ring

theorem v_int_le (k : ℤ) : Valued.v ((k : Fv w)) ≤ 1 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast; exact Valuation.map_add_le _ ih (by simp)
  | pred k ih =>
    push_cast at ih ⊢
    rw [sub_eq_add_neg]; exact Valuation.map_add_le _ ih (by simp)

theorem dvd_one (hp : l.Prime) (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {N : ℤ}
    (h : Valued.v (N : Fv w) < 1) : (l : ℤ) ∣ N := by
  by_contra hn
  have hp' : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u, u', e⟩ := (Irreducible.coprime_iff_not_dvd hp'.irreducible).2 hn
  have e' : (1 : Fv w) = (u : Fv w) * (l : Fv w) + (u' : Fv w) * (N : Fv w) := by exact_mod_cast congrArg (fun k : ℤ => (k : Fv w)) e.symm
  have h1 : Valued.v ((u : Fv w) * (l : Fv w)) < 1 := by
    rw [map_mul, hv]
    calc _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' (v_int_le u) le_rfl
      _ < 1 := by rw [one_mul, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h2 : Valued.v ((u' : Fv w) * (N : Fv w)) < 1 := by
    rw [map_mul]
    calc _ ≤ 1 * Valued.v (N : Fv w) := mul_le_mul' (v_int_le u') le_rfl
      _ < 1 := by rwa [one_mul]
  have := Valuation.map_add_lt (Valued.v : Valuation (Fv w) _) h1 h2
  rw [← e', map_one] at this; exact lt_irrefl _ this

theorem dvd_of_v (hp : l.Prime) (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (m : ℕ) :
    ∀ {N : ℤ}, Valued.v (N : Fv w) ≤ WithZero.exp (-(m : ℤ)) → (l : ℤ) ^ m ∣ N := by
  induction m with
  | zero => intro N _; simp
  | succ m ih =>
    intro N h
    have h1 : Valued.v (N : Fv w) < 1 := lt_of_le_of_lt h (by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    obtain ⟨N₁, rfl⟩ := dvd_one hp hv h1
    have h2 : Valued.v (N₁ : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
      push_cast at h
      rw [map_mul, hv] at h
      have h3 := mul_le_mul' (le_refl (WithZero.exp (1 : ℤ))) h
      rwa [← mul_assoc, ← WithZero.exp_add, ← WithZero.exp_add, show (1 : ℤ) + -1 = 0 by ring,
        WithZero.exp_zero, one_mul, show (1 : ℤ) + -((m : ℤ) + 1) = -(m : ℤ) by ring] at h3
    rw [pow_succ, mul_comm _ (l : ℤ)]
    exact mul_dvd_mul_left _ (ih h2)

variable (w l) in
def reduceModPrimePow₂ (m : ℕ) (z : Fv w) : ZMod (l ^ m) :=
  if h : ∃ n : ℤ, Valued.v (z - n) ≤ WithZero.exp (-(m : ℤ)) then (h.choose : ZMod (l ^ m)) else 0

theorem reduceModPrimePow_eq (hp : l.Prime) (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {m : ℕ} {z : Fv w} {n : ℤ}
    (h : Valued.v (z - n) ≤ WithZero.exp (-(m : ℤ))) : reduceModPrimePow₂ w l m z = n := by
  have hE : ∃ n : ℤ, Valued.v (z - n) ≤ WithZero.exp (-(m : ℤ)) := ⟨n, h⟩
  rw [reduceModPrimePow₂, dif_pos hE]
  have h2 := hE.choose_spec
  have e : ((n - hE.choose : ℤ) : Fv w) = (z - hE.choose) - (z - n) := by push_cast; ring
  have h3 : Valued.v ((n - hE.choose : ℤ) : Fv w) ≤ WithZero.exp (-(m : ℤ)) := by
    rw [e]; exact Valuation.map_sub_le _ h2 h
  have h4 := dvd_of_v hp hv m h3
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
  simpa using h4

theorem reduceModPrimePow_add (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {m : ℕ} {z z' e : Fv w} (hz : Valued.v z ≤ 1)
    (hz' : Valued.v z' ≤ 1) (he : Valued.v e ≤ WithZero.exp (-(m : ℤ))) :
    reduceModPrimePow₂ w l m (z + z' + e) = reduceModPrimePow₂ w l m z + reduceModPrimePow₂ w l m z' := by
  obtain ⟨n, hn⟩ := approx hp hl hc hv m z hz
  obtain ⟨n', hn'⟩ := approx hp hl hc hv m z' hz'
  rw [reduceModPrimePow_eq hp hv hn, reduceModPrimePow_eq hp hv hn', ← Int.cast_add]
  refine reduceModPrimePow_eq hp hv ?_
  have : z + z' + e - ((n + n' : ℤ) : Fv w) = (z - n) + (z' - n') + e := by push_cast; ring
  rw [this]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ hn hn') he

theorem isUnit_reduceModPrimePow (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {m : ℕ} (hm : 0 < m) {z : Fv w} (hz : Valued.v z = 1) :
    IsUnit (reduceModPrimePow₂ w l m z) := by
  obtain ⟨n, hn⟩ := approx hp hl hc hv m z hz.le
  rw [reduceModPrimePow_eq hp hv hn]
  have hnd : ¬ (l : ℤ) ∣ n := by
    rintro ⟨k, rfl⟩
    have h1 : Valued.v (((l : ℤ) * k : ℤ) : Fv w) < 1 := by
      push_cast
      rw [map_mul, hv]
      calc _ ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl (v_int_le k)
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have h2 : Valued.v (z - (((l : ℤ) * k : ℤ) : Fv w)) < 1 := lt_of_le_of_lt hn (by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have h3 := Valuation.map_add_lt _ h2 h1
    rw [sub_add_cancel, hz] at h3
    exact lt_irrefl _ h3
  have hp' : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a, b, e⟩ := ((Irreducible.coprime_iff_not_dvd hp'.irreducible).2 hnd).pow_left (m := m)
  have e2 : ((b : ZMod (l ^ m))) * (n : ZMod (l ^ m)) = 1 := by
    have := congrArg (fun k : ℤ => (k : ZMod (l ^ m))) e
    have h0 : ((l : ZMod (l ^ m))) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (l ^ m)
    simpa [h0] using this
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact e2)

theorem psi_ne {n : ℕ} [NeZero n] (ψ : Multiplicative (ZMod n) →* ℂˣ) (h : ψ ≠ 1) {x : ZMod n} (hx : IsUnit x) :
    ψ (Multiplicative.ofAdd x) ≠ 1 := by
  intro e
  obtain ⟨u, rfl⟩ := hx
  refine h (MonoidHom.ext fun k => ?_)
  have hk : k = (Multiplicative.ofAdd (u : ZMod n)) ^ ((Multiplicative.toAdd k * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val) := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, mul_assoc]
  rw [hk, map_pow, e, one_pow]; rfl
end ArithmeticGroupCohomology.FintzenShinCharacter
