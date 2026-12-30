import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

theorem dgMul (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem weil_deg_one : deg (1 : x.W) = 0 := rfl
theorem deg_inv_weil (a : x.W) : deg a⁻¹ = - deg a := rfl
theorem dgPow (a : x.W) (k : ℕ) : deg (a ^ k) = k * deg a := by
  induction k with
  | zero => simp [weil_deg_one]
  | succ k ih => rw [pow_succ, dgMul, ih]; push_cast; ring
theorem weil_deg_zpow (a : x.W) (k : ℤ) : deg (a ^ k) = k * deg a := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, dgPow]
  · rw [zpow_neg, zpow_natCast, deg_inv_weil, dgPow]; ring
theorem normPow_eq_one_of_deg_eq_zero (s : ℂ) {w : x.W} (h : deg w = 0) : nrm s w = 1 := by simp [nrm, h]
theorem charZeroK (x : LocalCorrespondence.LF) : CharZero x.K :=
  charZero_of_injective_algebraMap (algebraMap x.F x.K).injective

theorem isOpen_inertia_deg_eq_zero (x : LocalCorrespondence.LF) : IsOpen {w : x.W | deg w = 0} := by
  have e : {w : x.W | deg w = 0} = (fun w : x.W => w.1.2) ⁻¹' {1} := by
    ext w; exact ⟨fun h => Multiplicative.toAdd.injective (by simpa [deg] using h), fun h => by simp_all [deg]⟩
  rw [e]
  exact (isOpen_discrete _).preimage (continuous_snd.comp continuous_subtype_val)

theorem per {M : Type} [Monoid M] {ζ : M} {q m : ℕ} (h : ζ ^ q ^ m = ζ) (a : ℕ) :
    ∀ j, ζ ^ q ^ (a + m * j) = ζ ^ q ^ a := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have : q ^ (a + m * (j + 1)) = q ^ m * q ^ (a + m * j) := by rw [← pow_add]; congr 1; ring
    rw [this, pow_mul, h, ih]

theorem per_eq {M : Type} [Monoid M] {ζ : M} {q m : ℕ} (h : ζ ^ q ^ m = ζ) {a b : ℕ} (hd : (m : ℤ) ∣ (a : ℤ) - b) :
    ζ ^ q ^ a = ζ ^ q ^ b := by
  wlog hab : b ≤ a generalizing a b
  · exact (this (by simpa using hd.neg_right) (by omega)).symm
  have : m ∣ a - b := Int.natCast_dvd_natCast.1 (by rwa [Nat.cast_sub hab])
  obtain ⟨j, hj⟩ := this
  rw [show a = b + m * j by omega, per h]

theorem act (w : x.W) : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → ∀ k : ℕ, (m : ℤ) ∣ (k : ℤ) - deg w →
    w.1.1 ζ = ζ ^ x.q ^ k := by
  obtain ⟨w, hw⟩ := w
  refine Subgroup.closure_induction (p := fun w _ => ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ →
    ∀ k : ℕ, (m : ℤ) ∣ (k : ℤ) - w.2.toAdd → w.1 ζ = ζ ^ x.q ^ k) ?_ ?_ ?_ ?_ hw
  · intro g hg ζ m hm hz k hk
    rw [hg.2 ζ m hm hz]
    rw [hg.1] at hk
    simpa using (per_eq hz (a := k) (b := 1) (by simpa using hk)).symm
  · intro ζ m _ hz k hk
    simpa using (per_eq hz (a := k) (b := 0) (by simpa using hk)).symm
  · intro a b _ _ ha hb ζ m hm hz k hk
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (m : ℤ) ∣ (j : ℤ) - b.2.toAdd :=
      ⟨(b.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; simp⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (m : ℤ) ∣ (i : ℤ) - a.2.toAdd :=
      ⟨(a.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; simp⟩
    show a.1 (b.1 ζ) = _
    rw [hb ζ m hm hz j hj, map_pow, ha ζ m hm hz i hi, ← pow_mul, ← pow_add]
    refine per_eq hz ?_
    have := (hi.add hj).sub hk
    simp only [Prod.snd_mul, toAdd_mul] at this
    obtain ⟨u, hu⟩ := this
    exact ⟨u, by push_cast; linarith⟩
  · intro a _ ha ζ m hm hz k hk
    apply a.1.injective
    show a.1 (a.1.symm ζ) = _
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (m : ℤ) ∣ (i : ℤ) - a.2.toAdd :=
      ⟨(a.2.toAdd % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; simp⟩
    rw [AlgEquiv.apply_symm_apply, map_pow, ha ζ m hm hz i hi, ← pow_mul, ← pow_add]
    have : ζ = ζ ^ x.q ^ 0 := by simp
    conv_lhs => rw [this]
    refine per_eq hz ?_
    have := (hi.add hk).neg_right
    simp only [Prod.snd_inv, toAdd_inv] at this
    obtain ⟨u, hu⟩ := this
    exact ⟨u, by push_cast; linarith⟩

theorem fix0 {w : x.W} (h : deg w = 0) (ζ : x.Kb) (m : ℕ) (hm : 0 < m) (hz : ζ ^ x.q ^ m = ζ) : w.1.1 ζ = ζ := by
  rw [act w ζ m hm hz 0 (by simp [h])]; simp

theorem memFix {Φ : x.W} (hΦ : deg Φ = -1) {g : x.Kb ≃ₐ[x.K] x.Kb}
    (hg : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g ζ = ζ) : (g, 1) ∈ x.W := by
  have hf : (g * (Φ⁻¹).1.1, Multiplicative.ofAdd (1 : ℤ)) ∈ x.W := by
    refine Subgroup.subset_closure ⟨rfl, fun ζ m hm hz => ?_⟩
    show g ((Φ⁻¹).1.1 ζ) = _
    rw [act Φ⁻¹ ζ m hm hz 1 (by simp [deg_inv_weil, hΦ]), pow_one]
    refine hg _ m hm ?_
    rw [← pow_mul, mul_comm, pow_mul, hz]
  have h2 : Φ.1.2 = Multiplicative.ofAdd (-1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    show deg Φ = -1
    exact hΦ
  have := x.W.mul_mem hf (x.W.inv_mem (Φ⁻¹).2)
  convert this using 1
  ext1 <;> simp [h2]

theorem isCompact_inertia_deg_eq_zero {Φ : x.W} (hΦ : deg Φ = -1) : IsCompact {w : x.W | deg w = 0} := by
  have := charZeroK x
  rw [Subtype.isCompact_iff]
  have e : Subtype.val '' {w : x.W | deg w = 0} =
      {g : x.Kb ≃ₐ[x.K] x.Kb | ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g ζ = ζ} ×ˢ ({1} : Set (Multiplicative ℤ)) := by
    ext ⟨g, d⟩
    constructor
    · rintro ⟨w, hw, hwe⟩
      have hd : w.1.2 = 1 := Multiplicative.toAdd.injective (by simpa [deg] using hw)
      have := fix0 (w := w) hw
      rw [hwe] at this hd
      exact ⟨this, hd⟩
    · rintro ⟨h1, h2⟩
      cases Set.mem_singleton_iff.1 h2
      exact ⟨⟨_, memFix hΦ h1⟩, rfl, rfl⟩
  rw [e]
  refine (IsClosed.isCompact ?_).prod isCompact_singleton
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun ζ => isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have : FiniteDimensional x.K (IntermediateField.adjoin x.K {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  convert (IntermediateField.adjoin x.K {ζ}).fixingSubgroup_isClosed using 1
  ext g
  simp [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem z hz => simp_all
    | algebraMap z => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  · exact fun h => h ζ (IntermediateField.mem_adjoin_simple_self _ ζ)

end ArtinGaloisProofs.e_e53
