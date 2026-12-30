import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TranslationOnLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineFunctions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ}
  {Ξ : Fin 1 → Finset (Fin h → ℤ_[p])}

theorem n2_orth {G : Type} [CommGroup G] [Finite G] {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype (G →* Kˣ)] {g : G} (hg : g ≠ 1) : ∑ φ : G →* Kˣ, ((φ g : Kˣ) : K) = 0 := by
  have : NeZero ((Monoid.exponent G : ℕ) : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ0, h0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K hg
  have e : ∑ φ : G →* Kˣ, ((φ g : Kˣ) : K) = ((φ0 g : Kˣ) : K) * ∑ φ : G →* Kˣ, ((φ g : Kˣ) : K) := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.mulLeft φ0) _ _ fun φ => by simp).symm
  have h1 : ((φ0 g : Kˣ) : K) - 1 ≠ 0 := fun h => h0 (Units.ext (by simpa [sub_eq_zero] using h))
  have : (((φ0 g : Kˣ) : K) - 1) * ∑ φ : G →* Kˣ, ((φ g : Kˣ) : K) = 0 := by rw [sub_mul, ← e]; ring
  exact (mul_eq_zero.1 this).resolve_left h1

theorem n2_chars (S : thickLeafComponentSetting io β r Ξ) : ∃ (ι : Type) (_ : Fintype ι)
    (χ : ι → AddChar (Fin 1 → Fin h → ℤ_[p]) CC) (ζ : ι → Fin h → ℂ_[p]),
    (∀ x a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ x a = 1) ∧ (∀ x, ∃ k : ℕ, ∀ l, ζ x l ^ p ^ k = 1) ∧
    (∀ x l, χ x (fun _ => Pi.single l 1) = io (ζ x l)) ∧
    ∀ c : (Fin 1 → Fin h → ℤ_[p]) → CC, (∀ x, ∑ a ∈ Fintype.piFinset Ξ, χ x a * c a = 0) →
      ∀ a ∈ Fintype.piFinset Ξ, c a = 0 := by
  classical
  let T := W71.Fn.fn_T (S.lin 0) (r 0) (S.pos 0).le
  have hfin : Finite ((Fin h → ℤ_[p]) ⧸ T) := by
    refine Finite.of_surjective (fun x : Ξ 0 => (QuotientAddGroup.mk x.1 : (Fin h → ℤ_[p]) ⧸ T)) fun y => ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨ξ, ⟨h1, h2⟩, -⟩ := S.rep 0 a
    refine ⟨⟨ξ, h1⟩, QuotientAddGroup.eq.2 ?_⟩
    rw [neg_add_eq_sub]
    exact h2
  let G := Multiplicative ((Fin h → ℤ_[p]) ⧸ T)
  have : Finite G := hfin
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (G →* ℂ_[p]ˣ) := by
    obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ_[p]
    exact Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype (G →* ℂ_[p]ˣ) := Fintype.ofFinite _
  let mk : (Fin h → ℤ_[p]) → G := fun a => Multiplicative.ofAdd (QuotientAddGroup.mk a)
  have mk_add : ∀ a b, mk (a + b) = mk a * mk b := fun a b => rfl
  have mk_one : ∀ a, mk a = 1 ↔ r 0 * ‖β 0 a‖ < expConvergenceRadius p := fun a => QuotientAddGroup.eq_zero_iff a
  let χ : (G →* ℂ_[p]ˣ) → AddChar (Fin 1 → Fin h → ℤ_[p]) CC := fun φ =>
    { toFun := fun a => io ((φ (mk (a 0)) : ℂ_[p]ˣ) : ℂ_[p])
      map_zero_eq_one' := by
        have : mk ((0 : Fin 1 → Fin h → ℤ_[p]) 0) = 1 := rfl
        rw [this]; simp
      map_add_eq_mul' := fun a b => by simp [mk_add] }
  have hχ : ∀ φ a, χ φ a = io ((φ (mk (a 0)) : ℂ_[p]ˣ) : ℂ_[p]) := fun _ _ => rfl
  refine ⟨G →* ℂ_[p]ˣ, inferInstance, χ, fun φ l => (φ (mk (Pi.single l 1)) : ℂ_[p]ˣ), fun φ a ha => ?_,
    fun φ => ?_, fun _ _ => rfl, fun c hc a ha => ?_⟩
  · rw [hχ, (mk_one _).2 (ha 0)]; simp
  · have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) (Set_nn S) (fun (l : Fin h) i => β i (Pi.single l 1))
      (half_pos hom)
    refine ⟨k, fun l => ?_⟩
    have hb : ∀ (n : ℕ) (a : Fin h → ℤ_[p]), β 0 (n • a) = n • β 0 a := fun n a => by
      induction n with
      | zero => simpa using additiveForm_apply_zero (Set_add S) 0
      | succ n ih => rw [succ_nsmul, Set_add S, ih, succ_nsmul]
    have h1 : mk (Pi.single l 1) ^ p ^ k = 1 := by
      have : mk (Pi.single l 1) ^ p ^ k = mk ((p ^ k : ℕ) • Pi.single l 1) := rfl
      rw [this, mk_one, hb]
      exact (hk l 0).trans_lt (half_lt_self hom)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, h1]; simp
  · have key : ∑ φ : G →* ℂ_[p]ˣ, χ φ (-a) * ∑ b ∈ Fintype.piFinset Ξ, χ φ b * c b = 0 :=
      Finset.sum_eq_zero fun φ _ => by rw [hc, mul_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul] at key
    rw [Finset.sum_comm, Finset.sum_eq_single a] at key
    · simp only [neg_add_cancel, AddChar.map_zero_eq_one, one_mul, Finset.sum_const, nsmul_eq_mul] at key
      exact (mul_eq_zero.1 key).resolve_left (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne')
    · intro b hb hne
      rw [← Finset.sum_mul]
      have hg : mk ((-a + b) 0) ≠ 1 := fun h1 => by
        rw [mk_one] at h1
        have h2 : r 0 * ‖β 0 (b 0 - a 0)‖ < expConvergenceRadius p := by
          simpa [neg_add_eq_sub] using h1
        obtain ⟨ξ, -, hu⟩ := S.rep 0 (b 0)
        have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
        have e1 := hu (a 0) ⟨Fintype.mem_piFinset.1 ha 0, h2⟩
        have e2 := hu (b 0) ⟨Fintype.mem_piFinset.1 hb 0, by
          rw [sub_self, additiveForm_apply_zero (Set_add S)]; simpa using hom⟩
        exact hne (funext fun i => by rw [Subsingleton.elim i 0, e1, e2])
      simp_rw [hχ, ← map_sum, n2_orth hg]
      simp
    · intro h; exact absurd ha h

theorem exists_eq_X_mul_of_vanishing (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (χ : ι → AddChar (Fin 1 → Fin h → ℤ_[p]) CC)
    (τ : ι → PS 0 CC →ₗ[CC] PS 0 CC) (hτ : ∀ x, isCharacterTranslation β r (χ x) (τ x))
    (hsep : ∀ c : (Fin 1 → Fin h → ℤ_[p]) → CC, (∀ x, ∑ a ∈ Fintype.piFinset Ξ, χ x a * c a = 0) →
      ∀ a ∈ Fintype.piFinset Ξ, c a = 0) {f : PS 0 CC} (hf : f ∈ HolomorphicFunctions β r)
    (h0 : ∀ x, MvPowerSeries.constantCoeff (τ x f) = 0) : ∃ g ∈ HolomorphicFunctions β r, f = MvPowerSeries.X 0 * g := by
  classical
  obtain ⟨g, hg⟩ := Cmp_exists S hf
  have hc := hsep (fun a => MvPowerSeries.constantCoeff (g a)) fun x => by
    have := h0 x
    rw [hg.1, characterTranslation_sum (hτ x) _ (fun a => a) g hg.2, map_sum] at this
    simpa [AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.constantCoeff_expSeries₃] using this
  have hd : ∀ a ∈ Fintype.piFinset Ξ, ∃ u : PS 0 CC, g a = MvPowerSeries.X 0 * u := fun a ha => by
    refine MvPowerSeries.X_dvd_iff.2 fun I hI => ?_
    have : I = 0 := Finsupp.ext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact hI
    rw [this]
    exact hc a ha
  choose! u hu using hd
  have hcm : isComponentDecomposition β r Ξ (∑ a ∈ Fintype.piFinset Ξ, ex (fun i => β i (a i)) * u a) u := ⟨rfl, fun a ha => by
    obtain ⟨K, -, hK⟩ := Le_of_restr (hg.2 a ha)
    rw [hu a ha] at hK
    exact (Le_of_X_mul S.pos 0 (K := K / r 0) (by rwa [div_mul_cancel₀ _ (S.pos 0).ne'])).1⟩
  refine ⟨_, mem_holomorphic_of_componentDecomposition hcm, ?_⟩
  rw [hg.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [hu a ha]; ring

theorem exists_eq_X_pow_mul_of_vanishing (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (χ : ι → AddChar (Fin 1 → Fin h → ℤ_[p]) CC)
    (τ : ι → PS 0 CC →ₗ[CC] PS 0 CC) (hτ : ∀ x, isCharacterTranslation β r (χ x) (τ x))
    (hsep : ∀ c : (Fin 1 → Fin h → ℤ_[p]) → CC, (∀ x, ∑ a ∈ Fintype.piFinset Ξ, χ x a * c a = 0) →
      ∀ a ∈ Fintype.piFinset Ξ, c a = 0) (k : ℕ) : ∀ {f : PS 0 CC}, f ∈ HolomorphicFunctions β r →
    (∀ x, ∃ u, τ x f = MvPowerSeries.X 0 ^ k * u) → ∃ g ∈ HolomorphicFunctions β r, f = MvPowerSeries.X 0 ^ k * g := by
  induction k with
  | zero => exact fun hf _ => ⟨_, hf, by simp⟩
  | succ k ih =>
    intro f hf h0
    obtain ⟨g, hg, rfl⟩ := exists_eq_X_mul_of_vanishing S χ τ hτ hsep hf fun x => by
      obtain ⟨u, hu⟩ := h0 x
      rw [hu]; simp
    have hX : (MvPowerSeries.X 0 : PS 0 CC) ∈ HolomorphicFunctions β r :=
      ⟨_, HLe_X (additiveForm_apply_zero (Set_add S)) (Set_nn S) 0⟩
    obtain ⟨g', hg', rfl⟩ := ih hg fun x => by
      obtain ⟨u, hu⟩ := h0 x
      rw [characterTranslation_mul (hτ x) (Set_add S) hX hg,
        Tr_restr (hτ x) (additiveForm_apply_zero (Set_add S)) (gaussLe_X (Set_nn S) 0).1, pow_succ', mul_assoc] at hu
      exact ⟨u, mul_left_cancel₀ (mvPowerSeries_X_ne_zero₂ 0) hu⟩
    exact ⟨g', hg', by ring⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineFunctions
