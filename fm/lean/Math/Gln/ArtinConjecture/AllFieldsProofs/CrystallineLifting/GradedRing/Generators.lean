import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GradedRing.Completion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompletedGradedRing
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : PField p} [FiniteDimensional ℚ_[p] E]

abbrev zX (ϖ : IntegerSubring₂ E) : IntegralPowerSeries₄ E := xX * (xX - cX ϖ)

theorem powerSeries_map_const {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    PowerSeries.map f (PowerSeries.C r) = PowerSeries.C (f r) := PowerSeries.ext fun n => by
  simp [PowerSeries.coeff_C]

theorem powerSeries_rescale_C {R : Type} [CommRing R] (a r : R) : PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r :=
  PowerSeries.ext fun n => by
    rcases n with _ | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

theorem exists_ring (ϖ : IntegerSubring₂ E) (h : IsUniformiserCubeDvd ϖ) (K n : ℕ) :
    ∃ (A : Dom E) (ι : IntegralPowerSeries₄ E →+* A) (φ : A →+* PowerSeries (IntegralPowerSeries₄ E)) (s v : Fin n → A),
      Function.Injective φ ∧ IsLocalHom ι ∧ (∀ a : IntegerSubring₂ E, ι (cX a) = algebraMap (IntegerSubring₂ E) A a) ∧
      (∀ r, φ (ι r) = PowerSeries.C r) ∧
      (∀ d, φ (s d) = PowerSeries.C (cX (ϖ ^ (K * (d.val + 1) + 1))) * PowerSeries.X ^ (d.val + 1)) ∧
      (∀ d, φ (v d) = PowerSeries.C (zX ϖ) * PowerSeries.X ^ (d.val + 1)) ∧
      (∀ d, s d ∈ maximalIdeal A) ∧ (∀ d, v d ∈ maximalIdeal A) ∧
      ∀ θ : IntegerSubring₂ E, θ = 0 ∨ θ = ϖ → ∀ e : IntegralPowerSeries₄ E →+* IntegerSubring₂ E, (∀ a, e (cX a) = a) → e xX = θ →
        ∃ a : A.Pt, (∀ r, a.f (ι r) = (e r : PadicAlgCl p)) ∧ (∀ d, a.f (s d) = (ϖ : PadicAlgCl p)) ∧ ∀ d, a.f (v d) = 0 := by
  classical
  let S := PowerSeries (IntegralPowerSeries₄ E)
  let M := MvPowerSeries (Fin n ⊕ Fin n) (IntegralPowerSeries₄ E)
  have : CA.IsCNL S := CA.IsCNL.mk (R := MvPowerSeries Unit (IntegralPowerSeries₄ E))
  have : CA.IsCNL M := CA.IsCNL.mk (R := MvPowerSeries (Fin n ⊕ Fin n) (IntegralPowerSeries₄ E))
  let gen : Fin n ⊕ Fin n → S := Sum.elim
    (fun d => PowerSeries.C (cX (ϖ ^ (K * (d.val + 1) + 1))) * PowerSeries.X ^ (d.val + 1))
    (fun d => PowerSeries.C (zX ϖ) * PowerSeries.X ^ (d.val + 1))
  have gX : ∀ i, PowerSeries.X ∣ gen i := by
    rintro (d | d) <;> exact Dvd.dvd.mul_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
  have hXS : (PowerSeries.X : S) ∈ maximalIdeal S := by
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  letI : Algebra (IntegralPowerSeries₄ E) S := (PowerSeries.C : IntegralPowerSeries₄ E →+* S).toAlgebra
  obtain ⟨Φ, hΦ⟩ := CA.exists_eval (R := IntegralPowerSeries₄ E) (maximalIdeal S) gen fun i => Ideal.mem_of_dvd _ (gX i) hXS
  let q := Ideal.Quotient.mk (RingHom.ker Φ.toRingHom)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : (RingHom.ker Φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  let A₀ := M ⧸ RingHom.ker Φ.toRingHom
  have : IsDomain A₀ := Ideal.Quotient.isDomain _
  have cA : CA.IsCNL A₀ := CA.isCNL_of_surjective_of_nontrivial q hq
  have ΦC : ∀ r, Φ (MvPowerSeries.C r) = PowerSeries.C r := fun r => by
    have := Φ.commutes r
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply] at this
    exact this
  let φ : A₀ →+* S := RingHom.kerLift Φ.toRingHom
  have φi : Function.Injective φ := RingHom.kerLift_injective _
  let ι : IntegralPowerSeries₄ E →+* A₀ := q.comp MvPowerSeries.C
  have φι : ∀ r, φ (ι r) = PowerSeries.C r := fun r => by
    show Φ (MvPowerSeries.C r) = _
    exact ΦC r
  have : IsLocalHom q := IsLocalHom.of_surjective _ hq
  have lC : IsLocalHom (MvPowerSeries.C : IntegralPowerSeries₄ E →+* M) := ⟨fun a u => by simpa using u.map MvPowerSeries.constantCoeff⟩
  have : IsLocalHom (MvPowerSeries.constantCoeff : M →+* IntegralPowerSeries₄ E) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  have lι : IsLocalHom ι := RingHom.isLocalHom_comp _ _
  have lc : IsLocalHom (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
  have : IsLocalHom (ι.comp (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E)) := RingHom.isLocalHom_comp _ _
  have : IsLocalHom (PowerSeries.constantCoeff : IntegralPowerSeries₄ E →+* IntegerSubring₂ E) := ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.2⟩
  have : Finite (ResidueField (IntegralPowerSeries₄ E)) :=
    .of_injective _ (ResidueField.map (PowerSeries.constantCoeff : IntegralPowerSeries₄ E →+* IntegerSubring₂ E)).injective
  have : Finite (ResidueField M) :=
    .of_injective _ (ResidueField.map (MvPowerSeries.constantCoeff : M →+* IntegralPowerSeries₄ E)).injective
  have : Finite (ResidueField A₀) := DomainFamilyAlgebra.finite_res _ (RingHom.Finite.of_surjective q hq)
  have : CharZero S := charZero_of_injective_ringHom (f := (PowerSeries.C : IntegralPowerSeries₄ E →+* S).comp (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E))
    (PowerSeries.C_injective.comp PowerSeries.C_injective)
  have : CharZero A₀ := charZero_of_injective_ringHom (f := ι.comp (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E)) fun a b e => by
    have := congrArg φ e
    simp only [RingHom.comp_apply, φι] at this
    exact PowerSeries.C_injective (PowerSeries.C_injective this)
  let A : Dom E := @Dom.mk p _ E A₀ inferInstance inferInstance inferInstance cA
    (ι.comp (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E)).toAlgebra ‹_› inferInstance inferInstance
  have hm : ∀ i, q (MvPowerSeries.X i) ∈ maximalIdeal A₀ := fun i => by
    have : (MvPowerSeries.X i : M) ∈ maximalIdeal M := by
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]; simp
    exact (mem_maximalIdeal _).2 (map_nonunit q _ ((mem_maximalIdeal _).1 this))
  refine ⟨A, ι, φ, fun d => q (MvPowerSeries.X (Sum.inl d)), fun d => q (MvPowerSeries.X (Sum.inr d)), φi, lι, fun a => rfl, φι,
    fun d => hΦ (Sum.inl d), fun d => hΦ (Sum.inr d), fun d => hm _, fun d => hm _, fun θ hθ e ec ex => ?_⟩
  have θm : θ ∈ maximalIdeal (IntegerSubring₂ E) := by rcases hθ with rfl | rfl; exacts [zero_mem _, varpi_mem h]
  have ez : e (zX ϖ) = 0 := by rcases hθ with rfl | rfl <;> simp [zX, ec, ex]
  obtain ⟨χ, hχ⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (PowerSeries (IntegerSubring₂ E)))
    (Sum.elim (fun d : Fin n => PowerSeries.C ϖ * PowerSeries.X ^ (d.val + 1)) fun _ : Fin n => 0) (by
      rintro (d | d)
      · refine Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ _ d.val.succ_pos)
        rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
        simp
      · exact zero_mem _)
  obtain ⟨ev, hev⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (IntegerSubring₂ E))
    (Sum.elim (fun _ : Fin n => ϖ) fun _ : Fin n => 0) (by rintro (d | d); exacts [varpi_mem h, zero_mem _])
  let L : M →+* PowerSeries (IntegerSubring₂ E) := (PowerSeries.map e).comp Φ.toRingHom
  let G : M →+* PowerSeries (IntegerSubring₂ E) := ((PowerSeries.rescale (ϖ ^ K)).comp χ.toRingHom).comp (MvPowerSeries.map e)
  have LG : L = G := by
    refine ext_of_X (fun r => ?_) (fun i => ?_) fun i => ?_
    · show PowerSeries.map e (Φ (MvPowerSeries.C r)) = PowerSeries.rescale _ (χ (MvPowerSeries.map e (MvPowerSeries.C r)))
      rw [MvPowerSeries.map_C, ΦC,
        show χ (MvPowerSeries.C (e r)) = PowerSeries.C (e r) from χ.commutes _, powerSeries_map_const, powerSeries_rescale_C]
    · rcases i with d | d
      · show PowerSeries.map e (Φ (MvPowerSeries.X (Sum.inl d))) =
          PowerSeries.rescale _ (χ (MvPowerSeries.map e (MvPowerSeries.X (Sum.inl d))))
        rw [MvPowerSeries.map_X, hΦ, hχ]
        show PowerSeries.map e (PowerSeries.C (cX (ϖ ^ (K * (d.val + 1) + 1))) * PowerSeries.X ^ (d.val + 1)) =
          PowerSeries.rescale _ (PowerSeries.C ϖ * PowerSeries.X ^ (d.val + 1))
        rw [map_mul, map_mul, map_pow, map_pow, powerSeries_map_const, powerSeries_rescale_C, ec, PowerSeries.map_X, PowerSeries.rescale_X, mul_pow,
          ← map_pow, ← mul_assoc, ← map_mul, ← pow_mul, ← pow_succ']
      · show PowerSeries.map e (Φ (MvPowerSeries.X (Sum.inr d))) =
          PowerSeries.rescale _ (χ (MvPowerSeries.map e (MvPowerSeries.X (Sum.inr d))))
        rw [MvPowerSeries.map_X, hΦ, hχ]
        show PowerSeries.map e (PowerSeries.C (zX ϖ) * PowerSeries.X ^ (d.val + 1)) = PowerSeries.rescale _ 0
        rw [map_mul, powerSeries_map_const, ez, map_zero, zero_mul, map_zero]
    · have := map_dvd (PowerSeries.map e) (gX i)
      simpa [L, hΦ] using this
  have kil : ∀ x ∈ RingHom.ker Φ.toRingHom, (Subring.subtype (IntegerSubring₂ E)).comp (ev.toRingHom.comp (MvPowerSeries.map e)) x = 0 := by
    intro x hx
    have hG : G x = 0 := by
      have hΦx : Φ x = 0 := hx
      rw [← LG, show L x = PowerSeries.map e (Φ x) from rfl, hΦx, map_zero]
    have hχ0 : χ (MvPowerSeries.map e x) = 0 := by
      refine PowerSeries.ext fun m => ?_
      have := congrArg (PowerSeries.coeff m) hG
      simpa [G, PowerSeries.coeff_rescale, varpi_ne h] using this
    simp [eval_one_eq_zero h χ (fun d => hχ _) (fun d => hχ _) ev (fun d => hev _) (fun d => hev _) hχ0]
  let f : A₀ →+* PadicAlgCl p := Ideal.Quotient.lift _ _ kil
  have fι : ∀ r, f (ι r) = (e r : PadicAlgCl p) := fun r => by
    show ((ev (MvPowerSeries.map e (MvPowerSeries.C r)) : IntegerSubring₂ E) : PadicAlgCl p) = _
    rw [MvPowerSeries.map_C]
    exact congrArg Subtype.val (ev.commutes (e r))
  obtain ⟨a, ha⟩ := A.exists_pt f fun o => (fι (cX o)).trans (congrArg Subtype.val (ec o))
  refine ⟨a, fun r => by rw [ha]; exact fι r, fun d => ?_, fun d => ?_⟩ <;> rw [ha]
  · show ((ev (MvPowerSeries.map e (MvPowerSeries.X (Sum.inl d))) : IntegerSubring₂ E) : PadicAlgCl p) = _
    rw [MvPowerSeries.map_X, hev, Sum.elim_inl]
  · show ((ev (MvPowerSeries.map e (MvPowerSeries.X (Sum.inr d))) : IntegerSubring₂ E) : PadicAlgCl p) = _
    rw [MvPowerSeries.map_X, hev, Sum.elim_inr, ZeroMemClass.coe_zero]

end ArtinAllFieldsProofs.CompletedGradedRing
