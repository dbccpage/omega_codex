import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.LevelSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_pow_mem {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (a : x.K) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → (ϖ : x.K) ^ N' * a ∈ O x := by
  by_cases ha : a = 0
  · exact ⟨0, fun N' _ => by rw [ha, mul_zero]; exact zero_mem _⟩
  have hv : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  refine ⟨(WithZero.log (Valued.v a)).toNat, fun N' hN => ?_⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_pow, unif_v h, ← WithZero.exp_log hv,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  have := Int.self_le_toNat (WithZero.log (Valued.v a))
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  omega

theorem mat_bound {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (A : Matrix (Fin n) (Fin n) x.K) :
    ∃ N : ℕ, ∃ A' : IntegralLocalMatrix x n, A'.map (fun y => (y : x.K)) = ((ϖ : x.K) ^ N) • A := by
  choose N hN using fun p : Fin n × Fin n => exists_pow_mem h (A p.1 p.2)
  let M := Finset.univ.sup N
  have hM : ∀ p q, (ϖ : x.K) ^ M * A p q ∈ O x := fun p q =>
    hN (p, q) M (Finset.le_sup (f := N) (Finset.mem_univ (p, q)))
  exact ⟨M, fun p q => ⟨_, hM p q⟩, rfl⟩

theorem conj_level {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) (m : ℕ) :
    ∃ M, m ≤ M ∧ ∀ (X : IntegralLocalMatrix x n) (k : x.G n), InCongruenceSubgroup₂ ϖ M X k → ∃ Y : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ m Y (g⁻¹ * k * g) := by
  obtain ⟨N1, A, hA⟩ := mat_bound h (g⁻¹).val
  obtain ⟨N2, B, hB⟩ := mat_bound h g.val
  refine ⟨m + N1 + N2, by omega, fun X k hk => ⟨A * X * B, ?_⟩⟩
  have hA' : A.map (ιO x) = ((ϖ : x.K) ^ N1) • (g⁻¹).val := hA
  have hB' : B.map (ιO x) = ((ϖ : x.K) ^ N2) • g.val := hB
  unfold InCongruenceSubgroup₂ at hk ⊢
  show _ = 1 + ((ϖ : x.K) ^ m) • (A * X * B).map (ιO x)
  rw [Units.val_mul, Units.val_mul, hk, Matrix.map_mul, Matrix.map_mul, hA', hB']
  change (g⁻¹).val * (1 + ((ϖ : x.K) ^ (m + N1 + N2)) • X.map (ιO x)) * g.val = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.inv_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, pow_add, pow_add]

theorem inKm_pow_smul_of_le {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m M : ℕ} (hmM : m ≤ M) {X : IntegralLocalMatrix x n} {g : x.G n}
    (hg : InCongruenceSubgroup₂ ϖ M X g) : InCongruenceSubgroup₂ ϖ m ((pO h) ^ (M - m) • X) g := by
  rw [levelCongruence_iff_val_eq_map h] at hg ⊢
  rw [hg, smul_smul, ← pow_add, Nat.add_sub_cancel' hmM]

theorem res_smul_zero {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {k : ℕ} (hk : 1 ≤ k) (Z : IntegralLocalMatrix x n) :
    ((pO h) ^ k • Z).map (IsLocalRing.residue (O x)) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp [residue_uniformizer_eq_zero h, zero_pow (by omega : k ≠ 0)]

theorem thetaV_add (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (X Y : IntegralLocalMatrix x n) :
    thetaV ψ₀ β (X + Y) = thetaV ψ₀ β X * thetaV ψ₀ β Y := by
  unfold thetaV
  rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]

theorem thetaV_deep {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) {k : ℕ} (hk : 1 ≤ k) (Z : IntegralLocalMatrix x n) :
    thetaV ψ₀ β ((pO h) ^ k • Z) = 1 := by
  unfold thetaV
  rw [res_smul_zero h hk, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one]

theorem thetaV_ne (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (X : IntegralLocalMatrix x n) :
    thetaV ψ₀ β X ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _)))
    (-Matrix.trace (β * X.map (IsLocalRing.residue _)))
  unfold thetaV at h0
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
  exact one_ne_zero this

def thG (ϖ : x.Kˣ) (e : ℕ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (g : x.G n) : ℂ :=
  if hx : ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ (e - 1) X g then thetaV ψ₀ β hx.choose else 1

theorem levelCharacter_eq {ϖ : x.Kˣ} {e : ℕ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    {X : IntegralLocalMatrix x n} {g : x.G n} (hg : InCongruenceSubgroup₂ ϖ (e - 1) X g) : thG ϖ e ψ₀ β g = thetaV ψ₀ β X := by
  have hx : ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ (e - 1) X g := ⟨X, hg⟩
  unfold thG
  rw [dif_pos hx, matrix_eq_of_inKm_of_inKm hx.choose_spec hg]

theorem levelCharacter_ne_zero (ϖ : x.Kˣ) (e : ℕ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))
    (g : x.G n) : thG ϖ e ψ₀ β g ≠ 0 := by
  unfold thG
  split_ifs
  · exact thetaV_ne _ _ _
  · exact one_ne_zero

theorem levelCharacter_mul {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) {g g' : x.G n} (hg : g ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n)))
    (hg' : g' ∈ (LevelCongruenceSet₂ ϖ (e - 1) : Set (x.G n))) :
    thG ϖ e ψ₀ β (g * g') = thG ϖ e ψ₀ β g * thG ϖ e ψ₀ β g' := by
  obtain ⟨X, hX⟩ := hg
  obtain ⟨Y, hY⟩ := hg'
  have hXY : InCongruenceSubgroup₂ ϖ (e - 1) (X + Y + (pO h) ^ (e - 1) • (X * Y)) (g * g') := by
    rw [levelCongruence_iff_val_eq_map h] at hX hY ⊢
    rw [Units.val_mul, hX, hY, ← Matrix.map_mul, one_add_mul]
  rw [levelCharacter_eq hXY, levelCharacter_eq hX, levelCharacter_eq hY, thetaV_add, thetaV_add, thetaV_deep h ψ₀ β (by omega), mul_one]

theorem levelCharacter_eq_one_of_deep {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e M : ℕ} (he : 2 ≤ e) (heM : e ≤ M) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) {g : x.G n} (hg : g ∈ (LevelCongruenceSet₂ ϖ M : Set (x.G n))) :
    thG ϖ e ψ₀ β g = 1 := by
  obtain ⟨X, hX⟩ := hg
  rw [levelCharacter_eq (inKm_pow_smul_of_le h (by omega : e - 1 ≤ M) hX), thetaV_deep h ψ₀ β (by omega)]

end ArtinGaloisProofs.a5_e1b
