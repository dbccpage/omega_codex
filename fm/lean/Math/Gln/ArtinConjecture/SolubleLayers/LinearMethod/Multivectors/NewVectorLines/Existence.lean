import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.SatakeWeylSymmetry
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology PS
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {R R' : Type} [CommRing R] [Algebra ℂ_[p] R]
  [CommRing R'] [Algebra ℂ_[p] R'] {Λ : Line K N} {η : Fin N → Kˣ →* Rˣ} {ω ω' : GL (Fin N) K → R}

theorem Line.IsSph.unique (h : Λ.IsSph η ω) (h' : Λ.IsSph η ω') : ω = ω' := by
  obtain ⟨f, -, -, un, s⟩ := h.line
  obtain ⟨v, x, E, one, e⟩ := exists_vector h'
  obtain ⟨a, ha⟩ := un v E
  have k : ∀ y, f y = f x * v.1 y := fun y => by simp only [ha, Pi.smul_apply, smul_eq_mul] at one ⊢; linear_combination -f y * one
  refine funext fun g => (isUnit_iff_exists_inv'.2 ⟨a, (congrFun ha x).symm.trans one⟩).mul_right_cancel ?_
  rw [← s, e, mul_comm]
  exact (congrArg _ (funext fun _ => k _)).trans (lin_mean Λ ((lv v).lc (x * · * g)) (.mulLeft R (f x))).symm

theorem Line.IsSph.one (h : Λ.IsSph η ω) : ω 1 = 1 := by
  obtain ⟨v, x, E, one, e⟩ := exists_vector h
  simp [e, Line.mean, E.right, one]

theorem Line.IsSph.isSph_equivariant_onSide (h : Λ.IsSph η ω) (s : Bool) (k : Λ.J) (g) : ω (onSide s k.1 g) = (Λ.ϰ k : ℂ_[p]) • ω g := by
  obtain ⟨v, x, E, one, e⟩ := exists_vector h
  have l := (lv v).lc (x * · * g)
  cases s
  · simpa [e, mul_assoc] using mean_side Λ l true k
  · simpa [e, ← mul_assoc, E.right] using (lin_mean Λ l (LinearMap.lsmul ℂ_[p] R (Λ.ϰ k))).symm

theorem Line.IsSph.centre (h : Λ.IsSph η ω) (u : Kˣ) (g) :
    ω (Matrix.GeneralLinearGroup.scalar (Fin N) u * g) = borel η true (fun _ => u) * ω g := by
  obtain ⟨v, x, E, one, e⟩ := exists_vector h
  rw [e, e]
  refine (congrArg _ (funext fun k => ?_)).trans (lin_mean Λ ((lv v).lc (x * · * g)) (.mulLeft R _)).symm
  rw [← Commute.left_comm (a := Matrix.GeneralLinearGroup.scalar (Fin N) u) (Units.ext (Matrix.scalar_commute u.1 (Commute.all _) _))]
  exact E.left _ _ ⟨Matrix.blockTriangular_diagonal _, Matrix.diagonal_apply_eq _⟩ _

theorem Line.IsMax.eq_K0 (h : Λ.IsMax) : Λ.J = K0 K N := (le_K0 Λ.int).antisymm fun k m => h.mem k (K0_int m) (norm_det ⟨k, m⟩)

theorem Line.IsMax.exists_sum (h : Λ.IsMax) (u : ∀ k (u : Kˣ), ‖(u : K)‖ = 1 → η k u = 1) :
    ∃ f, Λ.Eigen η f ∧ f 1 = 1 ∧ (¬∃ x ∉ cell Λ.J, f x ≠ 0) ∧ Λ.IsSph η fun g => Λ.mean fun k => f (k * g) :=
  exists_isSph (fun k => locConst_of_one (eventually_unit.mono (u k))) (fun b m => by simp [h.one, u _ _ (norm_diagonal_eq_one_of_mem_K0 (h.eq_K0.le m) _)])
    fun _ _ k m _ => ⟨1, k, h.eq_K0.ge m, by simp⟩

theorem exists_line (ϰ : Kˣ →* ℂ_[p]ˣ) (hϰ : IsLocallyConstant ϰ) (i : Fin N) :
    ∃ (Λ : Line K N) (Ω : GL (Fin N) K → MvPolynomial (Fin N × Kˣ) ℂ_[p]), ((∀ u : Kˣ, ‖(u : K)‖ = 1 → ϰ u = 1) → Λ.IsMax) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] (η : Fin N → Kˣ →* Rˣ),
        (∀ k (u : Kˣ), ‖(u : K)‖ = 1 → (η k u : R) = if k = i then algebraMap ℂ_[p] R (ϰ u) else 1) →
        Λ.IsSph η fun g => MvPolynomial.aeval (fun x : Fin N × Kˣ => (η x.1 x.2 : R)) (Ω g) := by
  obtain ⟨Λ, mx, H⟩ : ∃ Λ : Line K N, ((∀ u : Kˣ, ‖(u : K)‖ = 1 → ϰ u = 1) → Λ.IsMax) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] (η : Fin N → Kˣ →* Rˣ),
        (∀ k (u : Kˣ), ‖(u : K)‖ = 1 → (η k u : R) = if k = i then algebraMap ℂ_[p] R (ϰ u) else 1) →
        ∃ f, Λ.Eigen η f ∧ f 1 = 1 ∧ (¬∃ x ∉ cell Λ.J, f x ≠ 0) ∧ Λ.IsSph η fun g => Λ.mean fun k => f (k * g) := by
    by_cases ram : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ϰ u = 1
    · have mx : Line.IsMax ⟨K0 K N, isOpen_K0, fun _ => K0_int, scalar_K0, 1, .const _⟩ := ⟨fun g int d => mem_K0 int fun i j => by
        rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv]
        refine mul_int ((norm_inv _).trans_le (inv_le_one_of_one_le₀ d.ge)) (PS.isIntegral_iff.1 (IsIntegral.det fun a b => PS.isIntegral_iff.2 ?_))
        rw [Matrix.updateRow_apply]; split_ifs; exacts [single_int norm_one.le _ _, int a b], rfl⟩
      exact ⟨_, fun _ => mx, fun R _ _ η h => mx.exists_sum fun k u n => Units.ext (by rw [h k u n, ram u n]; simp)⟩
    refine ⟨newLine i ram hϰ, fun h => (ram h).elim, fun R _ _ η h => exists_isSph (fun k => locConst_of_one ?_) (fun b m => ?_) (new_supp ram hϰ h)⟩
    · filter_upwards [eventually_unit, hϰ.eventually_eq 1] with u n e using Units.ext (by rw [h k u n, e]; simp)
    · simp only [h _ _ (norm_diagonal_eq_one_of_mem_K0 m.1 _), Fintype.prod_ite_eq']
      exact congrArg (fun u => algebraMap ℂ_[p] R (ϰ u)) (Units.mk0_val (dg i b) (Units.ne_zero _)).symm
  choose I _ a d e using exists_formula Λ
  refine ⟨Λ, fun g => ∑ j, a g j • ∏ k, .X (k, d g j k), mx, fun R _ _ η h => ?_⟩
  obtain ⟨f, E, one, z, s⟩ := H R η h
  simpa [fun g => (e g R η f E one).resolve_right z] using s

theorem Line.IsMax.exists_poly (h : Λ.IsMax) : ∃ Ω : GL (Fin N) K → MvPolynomial Kˣ ℂ_[p],
    ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] (η : Fin N → Kˣ →* Rˣ), (∀ k (u : Kˣ), ‖(u : K)‖ = 1 → η k u = 1) →
      Λ.IsSph η fun g => MvPolynomial.aeval (fun u => ∑ k, (η k u : R)) (Ω g) := by
  choose I _ a d e using exists_formula Λ
  choose P hP using exists_permanent (K := K) (N := N) N
  refine ⟨fun g => (Fintype.card (Equiv.Perm (Fin N)) : ℂ_[p])⁻¹ • ∑ j, a g j • P (d g j), fun R _ _ η u => ?_⟩
  choose f E one z s using fun σ : Equiv.Perm (Fin N) => h.exists_sum (η := η ∘ σ) fun k => u (σ k)
  have sp : ∀ σ : Equiv.Perm (Fin N), Sp (tilt (η ∘ σ)) (f σ) := fun σ => ⟨fun i x n => by simp [tilt_apply, modulus_eq_one_of_norm_eq_one n, u _ _ n], one σ,
    by simpa only [tilt_apply, chi_apply] using ((inPrincipalSeries_iff _).1 (E σ).1).2, fun k m g => by simpa [h.one] using (E σ).right g ⟨k, h.eq_K0.ge m⟩⟩
  have mn : ∀ F : _ → R, Λ.mean F = avg p fun k : K0 K N => F k := fun F => by rw [← h.eq_K0]; simp [Line.mean, h.one]
  refine (congrArg (Λ.IsSph η) (funext fun g => ?_)).mpr (s 1)
  rw [map_smul, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_smul_eq_nsmul]
  simp only [map_sum, map_smul, hP, Finset.smul_sum]
  rw [Finset.sum_comm, ← (Equiv.embeddingEquivOfFinite (Fin N)).symm.sum_comp]
  refine Finset.sum_eq_card_nsmul fun σ _ => ((e g R _ _ (E σ) (one σ)).resolve_right (z σ)).symm.trans ?_
  rw [mn, mn]; exact symm_perm σ (η := η) (sp 1) (sp σ) g

end ArtinSoluble.L.Multivectors
