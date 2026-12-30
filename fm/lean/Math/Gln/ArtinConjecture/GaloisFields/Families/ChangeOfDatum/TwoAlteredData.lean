import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.NeatAuxiliaryPlace

set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base} {D : Datum B}

theorem algebraMap_mem_of_liesOver {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) {x : 𝓞 D.F} (hx : x ∈ v.asIdeal) :
    algebraMap (𝓞 D.F) (𝓞 D.K) x ∈ w.asIdeal := by
  obtain ⟨P, -, h1, h2⟩ := h
  rw [← h1, Ideal.under_def, Ideal.mem_comap]
  rw [← h2, Ideal.under_def, Ideal.mem_comap] at hx
  convert hx using 1
  exact Subtype.ext rfl

theorem valued_le_of_mem_pow {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) {k : ℕ} {x : 𝓞 D.F} (hx : x ∈ v.asIdeal ^ k) :
    Valued.v (baseToCompletion w (x : D.F)) ≤ WithZero.exp (-(k : ℤ)) := by
  have h1 : algebraMap (𝓞 D.F) (𝓞 D.K) x ∈ w.asIdeal ^ k := by
    have : (v.asIdeal ^ k).map (algebraMap (𝓞 D.F) (𝓞 D.K)) ≤ w.asIdeal ^ k := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.2 fun y hy => algebraMap_mem_of_liesOver h hy) k
    exact this (Ideal.mem_map_of_mem _ hx)
  rw [baseToCompletion]
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  erw [HeightOneSpectrum.valuation_of_algebraMap (K := D.K) w (algebraMap (𝓞 D.F) (𝓞 D.K) x)]
  exact (w.intValuation_le_pow_iff_mem _ k).2 h1

theorem infinite_finitePlaces (F : Fld) [NumberField F] : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F

theorem neat_of_level_le_pow {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.S0) (hP : v ∉ D.P) {w : RamanujanSelberg.Pl D.K} (hw : PlaceLiesAbove w v) {k : ℕ}
    (hk : ∀ ℓ : ℕ, ℓ.Prime → WithZero.exp (-(k : ℤ)) < Valued.v ((ℓ : ℕ) : w.adicCompletion D.K))
    (hnn : D.nn ≤ v.asIdeal ^ k) : D.Neat := by
  refine ⟨w, ⟨v, ⟨hv, hP⟩, hw⟩, fun g hg m hm e => ?_⟩
  have : CharZero (w.adicCompletion D.K) := charZero_of_injective_algebraMap (algebraMap D.K _).injective
  refine Units.ext (sub_eq_zero.1 (tors_free Valued.v (ε := WithZero.exp (-(k : ℤ))) ?_ hk m hm _ (fun i j => ?_) ?_))
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · obtain ⟨x, hx, h⟩ := hg.2.2 i j
    rw [Matrix.sub_apply, Units.val_one, Matrix.one_apply]
    exact h.trans (valued_le_of_mem_pow hw (hnn hx))
  · rw [Units.val_one, add_sub_cancel, ← Units.val_pow_eq_pow_val, e, Units.val_one]

theorem not_le_pow {v u : RamanujanSelberg.Pl D.F} (h : v ≠ u) (e : ℕ) : ∃ y ∈ u.asIdeal ^ e, y ∉ v.asIdeal := by
  refine SetLike.not_le_iff_exists.1 fun hle => h ?_
  exact HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) hle)).symm

theorem alts (hD : D.SatisfiesStandingConditions) {v0 : RamanujanSelberg.Pl D.F} (hv0 : v0 ∈ D.S0) (hv0P : v0 ∉ D.P) (hp0 : (B.p : 𝓞 D.F) ∉ v0.asIdeal) :
    ∃ (A A2 : Alt D) (v1 : RamanujanSelberg.Pl D.F), A.σ = A2.σ ∧ v1 ∉ D.S0 ∧ A.S0 = insert v1 D.S0 ∧
      A2.S0 = insert v1 (D.S0.erase v0) ∧ A.dat.SatisfiesStandingConditions ∧ A2.dat.SatisfiesStandingConditions ∧ A.nn ≤ D.nn ∧
      ∀ v : RamanujanSelberg.Pl D.F, v ≠ v0 → ∃ y ∉ v.asIdeal, ∀ x ∈ A2.nn, x * y ∈ D.nn := by
  have := infinite_finitePlaces D.F
  obtain ⟨v1, hv1⟩ := Infinite.exists_notMem_finset D.S0
  have hv1P : v1 ∉ D.P := fun h => hv1 (D.hS0 v1 (ArtinGaloisProofs.f6_65.p_mem h))
  have hv10 : v1 ≠ v0 := fun h => hv1 (h ▸ hv0)
  obtain ⟨σ, inj, le, ev, hne⟩ := sigma_ex (D := D) v1
  obtain ⟨w1, hw1⟩ : ∃ w1 : RamanujanSelberg.Pl D.K, PlaceLiesAbove w1 v1 := by
    obtain ⟨w, hw⟩ := ArtinGaloisProofs.e_e51.exists_over (K := D.K) v1
    obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w
    refine ⟨w, P, hP, e, ?_⟩
    rw [← hw]
    show _ = (w.asIdeal).under (𝓞 D.F)
    rw [← e, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg (fun g => Ideal.comap g P) (RingHom.ext fun x => Subtype.ext rfl)
  obtain ⟨k, hk⟩ := prime_bound w1
  have hirr : Irreducible v0.asIdeal := v0.irreducible
  obtain ⟨e, J, hJ, hnn⟩ := WfDvdMonoid.max_power_factor (show D.nn ≠ 0 from D.hnn) hirr
  have hle : D.nn ≤ J := hnn.trans_le Ideal.mul_le_right
  have hJ0 : J ≠ ⊥ := fun h => D.hnn (le_bot_iff.1 (h ▸ hle))
  have hpk : v1.asIdeal ^ k ≠ ⊥ := pow_ne_zero k v1.ne_bot
  have supp : ∀ (I : Ideal (𝓞 D.F)) (v : RamanujanSelberg.Pl D.F), I * v1.asIdeal ^ k ≤ v.asIdeal → I ≤ v.asIdeal ∨ v = v1 := by
    intro I v h
    rcases (Ideal.IsPrime.mul_le v.isPrime).1 h with h | h
    · exact Or.inl h
    · exact Or.inr (HeightOneSpectrum.ext (v1.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) h)).symm)
  refine ⟨⟨insert v1 D.S0, fun v h => Finset.mem_insert_of_mem (D.hS0 v h), D.nn * v1.asIdeal ^ k,
      mul_ne_zero D.hnn hpk, σ, inj, le, ev,
      fun i n => by simpa [Finset.mem_insert] using ⟨hne i n, D.qS i (σ n)⟩⟩,
    ⟨insert v1 (D.S0.erase v0), fun v h => Finset.mem_insert_of_mem (Finset.mem_erase.2
        ⟨fun h' => hp0 (h' ▸ h), D.hS0 v h⟩), J * v1.asIdeal ^ k,
      mul_ne_zero hJ0 hpk, σ, inj, le, ev,
      fun i n h => (Finset.mem_insert.1 h).elim (hne i n) fun h => D.qS i (σ n) (Finset.mem_of_mem_erase h)⟩,
    v1, rfl, hv1, rfl, rfl, ⟨fun v hv => ?_, ?_⟩, ⟨fun v hv => ?_, ?_⟩, Ideal.mul_le_left, fun v hv => ?_⟩
  · rcases supp D.nn v hv with h | h'
    swap
    · exact ⟨Finset.mem_insert.2 (Or.inl h'), fun hp => hv1P ((congrArg (fun u : RamanujanSelberg.Pl D.F => u ∈ D.P) h').mp hp)⟩
    · exact ⟨Finset.mem_insert_of_mem (hD.1 v h).1, (hD.1 v h).2⟩
  · exact neat_of_level_le_pow (D := Alt.dat _) (Finset.mem_insert_self v1 _) hv1P hw1 hk Ideal.mul_le_right
  · rcases supp J v hv with h | h'
    swap
    · exact ⟨Finset.mem_insert.2 (Or.inl h'), fun hp => hv1P ((congrArg (fun u : RamanujanSelberg.Pl D.F => u ∈ D.P) h').mp hp)⟩
    · refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, (hD.1 v (hle.trans h)).1⟩), (hD.1 v (hle.trans h)).2⟩
      intro h''
      exact hJ (Ideal.dvd_iff_le.2 ((congrArg (fun u : RamanujanSelberg.Pl D.F => J ≤ u.asIdeal) h'').mp h))
  · exact neat_of_level_le_pow (D := Alt.dat _) (Finset.mem_insert_self v1 _) hv1P hw1 hk Ideal.mul_le_right
  · obtain ⟨y, hy, hy'⟩ := not_le_pow hv e
    refine ⟨y, hy', fun x hx => ?_⟩
    rw [hnn, mul_comm (v0.asIdeal ^ e)]
    exact Ideal.mul_mem_mul (Ideal.mul_le_left hx) hy

end ArtinGaloisProofs.F9_two
