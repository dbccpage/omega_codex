import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing IsDedekindDomain
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}

theorem isTest_move (𝔰 : Stage Q K F) {Y : Set (Mat K N N)} (h : Kron.IsTest (dom p 𝔰.j K N) Y) (γ : GeneralLinearOver K N × GeneralLinearOver K N) :
    Kron.IsTest (dom p 𝔰.j K N) (move (wild p K)ᶜ γ '' Y) := by
  set P := part (wild p K)ᶜ (rat γ.2)
  set R := part (wild p K)ᶜ (rat γ.1⁻¹)
  have hmove : ∀ y, move (wild p K)ᶜ γ y = P.val * y * R.val := fun y => rfl
  let inv : Mat K N N → Mat K N N := fun y => P⁻¹.val * y * R⁻¹.val
  have l1 : ∀ y, inv (move (wild p K)ᶜ γ y) = y := fun y => by
    simp only [hmove, inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have l2 : ∀ y, move (wild p K)ᶜ γ (inv y) = y := fun y => by
    simp only [hmove, inv, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have himg : move (wild p K)ᶜ γ '' Y = inv ⁻¹' Y := congrFun (Set.image_eq_preimage_of_inverse l1 l2) Y
  have hc1 : Continuous (move (wild p K)ᶜ γ) := by
    simp only [funext hmove]
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hc2 : Continuous inv := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ⟨h.compact.image hc1, himg ▸ h.isOpen.preimage hc2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hd := h.sub hy
  have hP : ∀ v : Pl K, ev v P.val.det ≠ 0 := fun v => ((P.isUnit.map Matrix.detMonoidHom).map (ev v)).ne_zero
  have hR : ∀ v : Pl K, ev v R.val.det ≠ 0 := fun v => ((R.isUnit.map Matrix.detMonoidHom).map (ev v)).ne_zero
  have key : ∀ v : Pl K, ev v y.det ≠ 0 → ev v (move (wild p K)ᶜ γ y).det ≠ 0 := fun v hv => by
    rw [hmove, det_mul, det_mul, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (hP v) hv) (hR v)
  refine ⟨fun v hv => key v (hd.1 v hv), ?_⟩
  obtain ⟨v, hv, hne⟩ := hd.2
  exact ⟨v, hv, key v hne⟩

theorem pt_mem_move (𝔰 : Stage Q K F) (Y : Set (Mat K N N)) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (l ξ : SquareMatrix₁₃ N K) :
    𝔰.pt (γ.2.val * l * γ.1⁻¹.val) ξ ∈ move (wild p K)ᶜ γ '' Y ↔ 𝔰.pt l (γ.1⁻¹.val * ξ * γ.2.val) ∈ Y := by
  set Pm := part (wild p K)ᶜ (rat γ.2) with hPm
  set Rm := part (wild p K)ᶜ (rat γ.1⁻¹) with hRm
  have hmove : ∀ y, move (wild p K)ᶜ γ y = Pm.val * y * Rm.val := fun y => rfl
  have hinj : Function.Injective (move (wild p K)ᶜ γ) := by
    have l1 : ∀ y, Pm⁻¹.val * (move (wild p K)ᶜ γ y) * Rm⁻¹.val = y := fun y => by
      simp only [hmove, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact Function.LeftInverse.injective (g := fun z => Pm⁻¹.val * z * Rm⁻¹.val) l1
  have hcop : ∀ w : Pl K, w ∈ wild p K → w ∉ wild 𝔰.j K := fun w hp hj => by
    have hp' : ((p : ℕ) : 𝓞 K) ∈ w.asIdeal := hp
    have hj' : ((𝔰.j : ℕ) : 𝓞 K) ∈ w.asIdeal := hj
    have hc : Nat.Coprime p 𝔰.j := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 𝔰.coprime
    obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 hc)
    have e' : (u : 𝓞 K) * (p : 𝓞 K) + (v : 𝓞 K) * (𝔰.j : 𝓞 K) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) e
      push_cast at this
      exact this
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (e' ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hp') (w.asIdeal.mul_mem_left _ hj')))
  have hK : γ.2.val * (γ.1⁻¹.val * ξ * γ.2.val)⁻¹ * γ.1⁻¹.val = ξ⁻¹ := by
    have h2 : γ.2.val * γ.2.val⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 γ.2.isUnit)
    have h1 : (γ.1⁻¹.val)⁻¹ * γ.1⁻¹.val = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 γ.1⁻¹.isUnit)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : move (wild p K)ᶜ γ (𝔰.pt l (γ.1⁻¹.val * ξ * γ.2.val)) = 𝔰.pt (γ.2.val * l * γ.1⁻¹.val) ξ := by
    refine Matrix.ext fun a b => ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    have hs : ∀ (c : Af K) (M : Mat K N N), (ev w).mapMatrix (c • M) = (ev w c) • (ev w).mapMatrix M := by
      intro c M; ext; simp [Matrix.smul_apply]
    have hm : ∀ M : SquareMatrix₁₃ N K, (ev w).mapMatrix (M.map (algebraMap K (Af K))) = M.map (algebraMap K (w.adicCompletion K)) :=
      fun M => by ext; rfl
    have hP : Pm.val = idem (wild p K)ᶜ • γ.2.val.map (algebraMap K (Af K)) + idem (wild p K)ᶜᶜ • (1 : Mat K N N) := rfl
    have hR : Rm.val = idem (wild p K)ᶜ • γ.1⁻¹.val.map (algebraMap K (Af K)) + idem (wild p K)ᶜᶜ • (1 : Mat K N N) := rfl
    have h : (ev w).mapMatrix (move (wild p K)ᶜ γ (𝔰.pt l (γ.1⁻¹.val * ξ * γ.2.val))) =
        (ev w).mapMatrix (𝔰.pt (γ.2.val * l * γ.1⁻¹.val) ξ) := by
      rw [hmove, RingHom.map_mul, RingHom.map_mul, hP, hR]
      simp only [Stage.pt, map_add, hs, hm, RingHom.map_one, ArtinSoluble.Z.K.Ad.ev_idem, Set.mem_compl_iff, compl_compl]
      by_cases hp : w ∈ wild p K
      · have hj := hcop w hp
        have hpj : w ∈ wild (p * 𝔰.j) K := by
          show (((p * 𝔰.j : ℕ)) : 𝓞 K) ∈ w.asIdeal
          rw [Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ hp
        simp [hp, hj, hpj]
      · by_cases hj : w ∈ wild 𝔰.j K
        · have hpj : w ∈ wild (p * 𝔰.j) K := by
            show (((p * 𝔰.j : ℕ)) : 𝓞 K) ∈ w.asIdeal
            rw [Nat.cast_mul]; exact w.asIdeal.mul_mem_left _ hj
          simp only [hp, hj, hpj, not_false_eq_true, not_true_eq_false, if_true, if_false, one_smul, zero_smul, add_zero,
            zero_add]
          rw [← hK, Matrix.map_mul, Matrix.map_mul]
        · have hpj : w ∉ wild (p * 𝔰.j) K := fun h => by
            have h' : ((p : 𝓞 K) * (𝔰.j : 𝓞 K)) ∈ w.asIdeal := by
              have h0 : (((p * 𝔰.j : ℕ)) : 𝓞 K) ∈ w.asIdeal := h
              rw [Nat.cast_mul] at h0; exact h0
            rcases w.isPrime.mem_or_mem h' with h1 | h1
            · exact hp h1
            · exact hj h1
          simp only [hp, hj, hpj, not_false_eq_true, not_true_eq_false, if_true, if_false, one_smul, zero_smul, add_zero,
            zero_add]
          rw [Matrix.map_mul, Matrix.map_mul]
    exact congrFun (congrFun h a) b
  rw [← key, hinj.mem_set_image]

end ArtinAllFieldsProofs.AdelicMatrixGridSums
