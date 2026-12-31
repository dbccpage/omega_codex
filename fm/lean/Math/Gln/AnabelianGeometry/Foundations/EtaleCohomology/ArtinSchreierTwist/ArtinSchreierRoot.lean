import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.InertiaValues
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ArtinSchreierRoot₂
open HE FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution InertiaValues
variable {ka : Type} [Field ka] [Finite ka] {l : ℕ} [Fact l.Prime] {d : ℕ}
theorem tw {K : Type} [Field K] [Algebra ka K] (ψ : AddChar ka (LadicAlgebraicClosure₂ l)) (ρ : Gal K l d) {y : Cl K} (hy : ∀ g : GK K, ∃ c : ka, g y = y + algebraMap ka _ c) :
    ∃ σ : Gal K l d, ∀ g c, g y = y + algebraMap ka _ c → (σ.ρ g).val = ψ (-c) • (ρ.ρ g).val := by
  choose c hc using hy
  have u : ∀ g x, g y = y + algebraMap ka _ x → c g = x := fun g x e => (algebraMap ka (Cl K)).injective (add_left_cancel ((hc g).symm.trans e))
  let M : GK K →* Matrix (Fin d) (Fin d) (LadicAlgebraicClosure₂ l) :=
    { toFun := fun g => ψ (-c g) • (ρ.ρ g).val
      map_one' := by rw [u 1 0 (by simp)]; simp
      map_mul' := fun g h => by
        rw [u (g * h) (c g + c h) (by rw [AlgEquiv.mul_apply, hc h, map_add, hc g, map_add, add_assoc]; congr 2; exact (g.restrictScalars ka).commutes _),
          neg_add, AddChar.map_add_eq_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  obtain ⟨E, hE, h⟩ := ρ.fin
  refine ⟨⟨M.toHomUnits, Continuous.smul (IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open fun g => ψ (-c g)).2 fun g => ?_)) ρ.cont,
    E ⊔ IntermediateField.adjoin _ (Set.range ψ), ?_, fun g i j => ?_⟩, fun g x e => by rw [← u g x e]; rfl⟩
  · refine ⟨(g⁻¹ * ·) ⁻¹' MulAction.stabilizer (GK K) y, (stabilizer_isOpen_of_isIntegral y).preimage (continuous_const.mul continuous_id), by simp, fun h e => ?_⟩
    have : g⁻¹ (h y) = y := e
    rw [u h (c g) (by rw [← hc g]; simpa [AlgEquiv.aut_inv] using congrArg g this)]
  · have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := Set.range ψ) fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  · exact mul_mem ((le_sup_right : _ ≤ E ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)) ((le_sup_left : E ≤ _) (h g i j))
theorem nrm (ψ : AddChar ka (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ) (c : ka) : ‖io (ψ c)‖ = 1 := by
  have : ‖io (ψ c)‖ ^ Nat.card ka = 1 := by rw [← norm_pow, ← map_pow, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero', ψ.map_zero_eq_one, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').1 this
variable {kb D : Type} [Field kb] [Algebra ka kb] [CommRing D] [IsDomain D] [Algebra ka D]
theorem tel (u : kb) (n : ℕ) : ∑ i ∈ Finset.range n, (u ^ Nat.card ka - u) ^ Nat.card ka ^ i = u ^ Nat.card ka ^ n - u := by
  have : ∀ (i : ℕ) (x y : kb), (x - y) ^ Nat.card ka ^ i = x ^ Nat.card ka ^ i - y ^ Nat.card ka ^ i := fun i x y => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, sub_pow_natCard, pow_mul, pow_mul]
  simp only [this, ← pow_mul, ← pow_succ']
  simpa using Finset.sum_range_sub (fun i => u ^ Nat.card ka ^ i) n
theorem fr {w : D} {y : FractionFieldClosure D} (hy : y ^ Nat.card ka - y = algebraMap D _ w) {z : D →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup D} (h : Frb z n g) {c : ka}
    (e : g y = y + algebraMap ka _ c) : algebraMap ka kb c = ∑ i ∈ Finset.range n, z w ^ Nat.card ka ^ i := by
  obtain ⟨ph, h1, h2⟩ := h
  have i : IsIntegral D y := ⟨X ^ Nat.card ka - (X + C w), monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast Finite.one_lt_card), by simp [← hy]⟩
  have a := h2 ⟨y, i⟩ (⟨y, i⟩ + algebraMap D _ (algebraMap ka D c)) (by rw [e, IsScalarTower.algebraMap_apply ka D (FractionFieldClosure D)]; rfl)
  have b : (⟨y, i⟩ : Ab D) ^ Nat.card ka - ⟨y, i⟩ = algebraMap D _ w := Subtype.ext hy
  rw [← h1, ← b, map_sub, map_pow, tel, ← a, map_add, h1, z.commutes, add_sub_cancel_left]
theorem exy {F : Type} [Field F] [IsAlgClosed F] (w : F) : ∃ y : F, y ^ Nat.card ka - y = w := by
  have h : (X + C w).degree < (X ^ Nat.card ka : F[X]).degree := by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast Finite.one_lt_card
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ Nat.card ka - (X + C w)) (by rw [degree_sub_eq_left_of_degree_lt h, degree_X_pow]; exact_mod_cast Nat.card_pos.ne')
  exact ⟨y, by simp at hy; linear_combination hy⟩
end PadicSections.G.PurityGeneralLinear.ArtinSchreierRoot₂
