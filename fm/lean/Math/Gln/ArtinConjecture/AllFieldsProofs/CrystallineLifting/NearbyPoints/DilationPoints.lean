import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NearConjugatePoint
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem pow_p_ne (n : ℕ) : (p : PadicAlgCl p) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)

theorem exists_point (X : Dom E) (x₀ : X.Pt) {r : ℕ} (g : Fin r → X) (hg : ∀ i, x₀.f (g i) = 0) (M : ℕ)
    {a : X} (a0 : a ≠ 0) : ∃ y : X.Pt, y.f a ≠ 0 ∧ ∀ i, ‖y.f (g i)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ M := by
  have := X.fd
  have p0 : (p : X) ≠ 0 := NeZero.ne _
  let S := Localization.Away (p : X)
  have hle : Submonoid.powers (p : X) ≤ nonZeroDivisors X := powers_le_nonZeroDivisors_of_noZeroDivisors p0
  have : IsDomain S := IsLocalization.isDomain_localization hle
  have injS : Function.Injective (algebraMap X S) := IsLocalization.injective S hle
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := S) (p : X)).pow M
  let ev : MvPolynomial (Fin r) X →ₐ[X] S := MvPolynomial.aeval fun i => (↑u⁻¹ : S) * algebraMap X S (g i)
  let Q : Ideal (MvPolynomial (Fin r) X) := RingHom.ker ev
  have : Q.IsPrime := RingHom.ker_isPrime ev
  have hp : IsUnit (x₀.f (p : X)) := by rw [map_natCast]; exact (NeZero.ne _).isUnit
  let Φ : S →+* PadicAlgCl p := IsLocalization.Away.lift (p : X) hp
  have hΦ : ∀ c, Φ (algebraMap X S c) = x₀.f c := IsLocalization.Away.lift_eq (p : X) hp
  have key : Φ.comp ev.toRingHom = x₀.f.comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [ev, hΦ]
    · simp [ev, hΦ, hg]
  let m₀ : Ideal (MvPolynomial (Fin r) X) := (IsLocalRing.maximalIdeal X).comap MvPolynomial.constantCoeff
  have Qm : Q ≤ m₀ := fun P hP => by
    show MvPolynomial.constantCoeff P ∈ IsLocalRing.maximalIdeal X
    have z : x₀.f (MvPolynomial.constantCoeff P) = 0 := by
      rw [← RingHom.comp_apply, ← key]; simp [(RingHom.mem_ker).1 hP]
    exact fun hu => (hu.map x₀.f).ne_zero z
  let A := MvPolynomial (Fin r) X ⧸ Q
  let mk : MvPolynomial (Fin r) X →+* A := Ideal.Quotient.mk Q
  let 𝔪 : Ideal A := m₀.map mk
  have cs : Function.Surjective (MvPolynomial.constantCoeff : MvPolynomial (Fin r) X →+* X) :=
    fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C _ c⟩
  have m₀ne : m₀ ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal X).ne_top
    (by rw [← Ideal.map_comap_of_surjective _ cs (IsLocalRing.maximalIdeal X)]; simp [show (IsLocalRing.maximalIdeal X).comap MvPolynomial.constantCoeff = ⊤ from h, Ideal.map_top])
  have mne : 𝔪 ≠ ⊤ := fun h => m₀ne (by
    have := Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective m₀
    rw [show Ideal.map mk m₀ = ⊤ from h, Ideal.comap_top] at this
    rw [this]
    exact (sup_eq_left.2 (fun x hx => Qm (Ideal.Quotient.eq_zero_iff_mem.1 (Ideal.mem_comap.1 hx)) : Ideal.comap mk ⊥ ≤ m₀)).symm)
  let C := AdicCompletion 𝔪 A
  have fg : 𝔪.FG := IsNoetherian.noetherian 𝔪
  have : IsAdicComplete (𝔪.map (algebraMap A C)) C := AdicCompletion.isAdicComplete_self 𝔪 fg
  let toC : MvPolynomial (Fin r) X →+* C := (algebraMap A C).comp mk
  let _ : Algebra X C := (toC.comp MvPolynomial.C).toAlgebra
  obtain ⟨f, hf⟩ := CA.exists_eval (R := X) (𝔪.map (algebraMap A C)) (fun i => toC (MvPolynomial.X i))
    fun i => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (by simp [m₀]))
  let B := MvPowerSeries (Fin r) X
  let I : Ideal B := Ideal.span (Set.range fun i => algebraMap X B ((p : X) ^ M) * MvPowerSeries.X i - algebraMap X B (g i))
  have If : I ≤ RingHom.ker f := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    have : MvPolynomial.C ((p : X) ^ M) * MvPolynomial.X i - MvPolynomial.C (g i) ∈ Q := by
      show ev _ = 0
      have c : (p : S) ^ M * ↑u⁻¹ = 1 := by rw [← map_natCast (algebraMap X S), ← hu, Units.mul_inv]
      simp [ev, ← mul_assoc, c]
    have z : toC (MvPolynomial.C ((p : X) ^ M) * MvPolynomial.X i - MvPolynomial.C (g i)) = 0 := by
      show algebraMap A C (mk _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 this, map_zero]
    rw [map_sub, map_mul] at z
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, f.commutes, f.commutes, hf]
    exact z)
  have nm : algebraMap X B (p * a) ∉ I.radical := by
    rintro ⟨k, hk⟩
    have z : algebraMap A C (mk (MvPolynomial.C ((p * a) ^ k))) = 0 := by
      have h := (RingHom.mem_ker).1 (If hk)
      rw [map_pow, f.commutes, ← map_pow] at h
      exact h
    have z' : mk (MvPolynomial.C ((p * a) ^ k)) = 0 := by
      generalize mk (MvPolynomial.C ((p * a) ^ k)) = w at z ⊢
      refine IsHausdorff.haus (I := 𝔪) ⟨fun x hx => ?_⟩ _ fun n => ?_
      · have : x ∈ ⨅ n, 𝔪 ^ n := Submodule.mem_iInf _ |>.2 fun n => by simpa using SModEq.zero.1 (hx n)
        rwa [Ideal.iInf_pow_eq_bot_of_isDomain 𝔪 mne] at this
      · rw [SModEq.zero]
        have : AdicCompletion.evalₐ 𝔪 n (algebraMap A (AdicCompletion 𝔪 A) w) = 0 := by
          rw [show algebraMap A (AdicCompletion 𝔪 A) w = 0 from z, map_zero]
        simpa [Ideal.Quotient.eq_zero_iff_mem] using this
    have : algebraMap X S ((p * a) ^ k) = 0 := by simpa [ev] using (RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 z')
    exact pow_ne_zero k (mul_ne_zero p0 a0) (injS (this.trans (map_zero _).symm))
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at nm
  push_neg at nm
  obtain ⟨P, ⟨IP, hP⟩, pa⟩ := nm
  have : CA.IsCNL B := {}
  let D := B ⧸ P
  have s : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
  have : CA.IsCNL D := CA.isCNL_of_surjective_of_nontrivial _ s
  have : IsLocalHom (Ideal.Quotient.mk P) := IsLocalHom.of_surjective _ s
  have sc : Function.Surjective (MvPowerSeries.constantCoeff : B →+* X) := fun c => ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩
  have : IsLocalHom (MvPowerSeries.constantCoeff : B →+* X) := IsLocalHom.of_surjective _ sc
  have : Finite (IsLocalRing.ResidueField B) :=
    Finite.of_injective _ (IsLocalRing.ResidueField.map (MvPowerSeries.constantCoeff : B →+* X)).injective
  have : Finite (IsLocalRing.ResidueField D) := DomainFamilyAlgebra.finite_res _ (.of_surjective _ s)
  let ι : X →+* D := (Ideal.Quotient.mk P).comp (algebraMap X B)
  have : IsLocalHom (algebraMap X B) := ⟨fun c h => by
    have := h.map (MvPowerSeries.constantCoeff : B →+* X)
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply] at this⟩
  have : IsLocalHom ι := RingHom.isLocalHom_comp _ _
  let _ : Algebra (IntegerSubring₂ E) D := (ι.comp (algebraMap (IntegerSubring₂ E) X)).toAlgebra
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) D) := RingHom.isLocalHom_comp ι _
  have pD : (p : D) ≠ 0 := fun z => pa (Ideal.Quotient.eq_zero_iff_mem.1 (show ι (p * a) = 0 by rw [map_mul, map_natCast, z, zero_mul]))
  have : CharZero D := charZero_of_injective_ringHom (IntegerSubring₂.injective (algebraMap (IntegerSubring₂ E) D) pD)
  let DD : Dom E := ⟨D⟩
  obtain ⟨b, hb⟩ : ∃ b : DD.Pt, b.f (ι (p * a)) ≠ 0 := by
    by_contra h
    push_neg at h
    exact pa (Ideal.Quotient.eq_zero_iff_mem.1 (DD.dense (ι (p * a)) fun b _ => h b))
  obtain ⟨y, hy⟩ := X.exists_pt (b.f.comp ι) fun c => b.lin c
  refine ⟨y, fun z => hb ?_, fun i => ?_⟩
  · show (b.f.comp ι) (p * a) = 0
    rw [← hy, map_mul, z, mul_zero]
  · have e : ι ((p : X) ^ M) * Ideal.Quotient.mk P (MvPowerSeries.X i) = ι (g i) :=
      (map_mul (Ideal.Quotient.mk P) _ _).symm.trans (Ideal.Quotient.eq.2 (IP (Ideal.subset_span ⟨i, rfl⟩)))
    rw [hy, RingHom.comp_apply, ← e]
    calc ‖b.f (ι ((p : X) ^ M) * Ideal.Quotient.mk P (MvPowerSeries.X i))‖
        = ‖(p : PadicAlgCl p)‖ ^ M * ‖b.f (Ideal.Quotient.mk P (MvPowerSeries.X i))‖ := by
          simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (b.le _)

end ArtinAllFieldsProofs.NearConjugatePoint
