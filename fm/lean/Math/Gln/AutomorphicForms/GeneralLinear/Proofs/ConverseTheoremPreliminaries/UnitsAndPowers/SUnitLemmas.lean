import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical nonZeroDivisors

noncomputable section
namespace GeneralLinearForms.Proofs₂.SUnitsModuloPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem exists_gen (v : Pl k) : ∃ π : 𝓞 k, v.asIdeal ^ classNumber k = Ideal.span {π} := by
  have hv : v.asIdeal ∈ (Ideal (𝓞 k))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hp : (v.asIdeal ^ classNumber k).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv _)]
    have : ClassGroup.mk0 ⟨v.asIdeal, hv⟩ ^ classNumber k = 1 := by
      rw [classNumber]; exact pow_card_eq_one
    rwa [← map_pow, SubmonoidClass.mk_pow] at this
  obtain ⟨π, hπ⟩ := hp.principal
  exact ⟨π, hπ⟩

theorem gen_ne (v : Pl k) (π : 𝓞 k) (h : v.asIdeal ^ classNumber k = Ideal.span {π}) : π ≠ 0 := by
  rintro rfl
  rw [Ideal.span_singleton_eq_bot.mpr rfl] at h
  exact (pow_ne_zero _ v.ne_bot) h

theorem coe_ne (x : 𝓞 k) (hx : x ≠ 0) : (x : k) ≠ 0 :=
  (map_ne_zero_iff (algebraMap (𝓞 k) k) (IsFractionRing.injective (𝓞 k) k)).mpr hx

theorem val_gen (v w : Pl k) (π : 𝓞 k) (h : v.asIdeal ^ classNumber k = Ideal.span {π}) :
    w.valuation k (π : k) = if w = v then WithZero.exp (-(classNumber k : ℤ)) else 1 := by
  have hπ := gen_ne v π h
  have e1 := HeightOneSpectrum.valuation_of_algebraMap (K := k) w π
  have e2 : ((π : 𝓞 k) : k) = algebraMap (𝓞 k) k π := rfl
  rw [e2, e1, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hπ, ← h]
  split_ifs with hw
  · subst hw; rw [multiplicity_pow_self_of_prime w.prime]
  · rw [multiplicity_eq_zero_of_not_dvd]
    · simp
    intro hd
    apply hw
    have h1 : w.asIdeal ∣ v.asIdeal := w.prime.dvd_of_dvd_pow hd
    have h2 : v.asIdeal ≤ w.asIdeal := Ideal.le_of_dvd h1
    have h3 := (v.isMaximal).eq_of_le w.isPrime.ne_top h2
    exact (HeightOneSpectrum.ext h3).symm

theorem val_unit (u : (𝓞 k)ˣ) (w : Pl k) : w.valuation k ((u : 𝓞 k) : k) = 1 := by
  have e2 : ((u : 𝓞 k) : k) = algebraMap (𝓞 k) k (u : 𝓞 k) := rfl
  rw [e2, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact fun h => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)

theorem unit_of (x : k) (hx : x ≠ 0) (h : ∀ v : Pl k, v.valuation k x = 1) :
    ∃ u : (𝓞 k)ˣ, x = ((u : 𝓞 k) : k) := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) (K := k) x
    (fun v => (h v).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) (K := k) x⁻¹
    (fun v => by rw [map_inv₀, h v, inv_one])
  have hab : a * b = 1 := by
    apply IsFractionRing.injective (𝓞 k) k
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  exact ha.symm

theorem units_fin (N : ℕ) (hN : 0 < N) :
    ∃ T : Finset (𝓞 k)ˣ, ∀ u : (𝓞 k)ˣ, ∃ t ∈ T, ∃ w : (𝓞 k)ˣ, u = t * w ^ N := by
  letI := Fintype.ofFinite (Units.torsion k)
  refine ⟨Finset.univ.image (fun p : Units.torsion k × (Fin (Units.rank k) → Fin N) =>
    (p.1 : (𝓞 k)ˣ) * ∏ i, Units.fundSystem k i ^ (p.2 i : ℕ)), fun u => ?_⟩
  obtain ⟨⟨ζ, e⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod k u
  dsimp only at hu
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h0 : ∀ i, 0 ≤ e i % (N : ℤ) := fun i => Int.emod_nonneg (e i) hN'.ne'
  let r : Fin (Units.rank k) → Fin N := fun i => ⟨(e i % N).toNat,
    Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (h0 i)]; exact Int.emod_lt_of_pos (e i) hN')⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (ζ, r)),
    ∏ i, Units.fundSystem k i ^ (e i / N), ?_⟩
  rw [hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  simp only [r]
  rw [Int.toNat_of_nonneg (h0 i)]
  have := Int.emod_def (e i) N
  linarith

theorem sUnit_one (S : Finset (Pl k)) : SU S (1 : k) := ⟨one_ne_zero, fun v _ => map_one _⟩

theorem sUnit_mul {S : Finset (Pl k)} {x y : k} (hx : SU S x) (hy : SU S y) : SU S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv => by rw [map_mul, hx.2 v hv, hy.2 v hv, one_mul]⟩

theorem sUnit_zpow {S : Finset (Pl k)} {x : k} (hx : SU S x) (n : ℤ) : SU S (x ^ n) :=
  ⟨zpow_ne_zero n hx.1, fun v hv => by rw [map_zpow₀, hx.2 v hv, one_zpow]⟩

theorem sUnit_unit (S : Finset (Pl k)) (u : (𝓞 k)ˣ) : SU S ((u : 𝓞 k) : k) :=
  ⟨coe_ne _ u.ne_zero, fun v _ => val_unit u v⟩

theorem sUnit_prod {S : Finset (Pl k)} {ι : Type*} (s : Finset ι) (f : ι → k)
    (h : ∀ i ∈ s, SU S (f i)) : SU S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (SU S) (fun _ _ ha hb => sUnit_mul ha hb) (sUnit_one S) h

theorem val_eq (v : Pl k) {x : k} (hx : x ≠ 0) : v.valuation k x = WithZero.exp (-placeOrder₆ v x) := by
  rw [placeOrder₆, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]

end GeneralLinearForms.Proofs₂.SUnitsModuloPowers
