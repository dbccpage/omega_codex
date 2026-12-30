import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.FiniteIndexFixer
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.InertiaExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

open Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z

theorem ext_basis (E : Type) [Field E] [Algebra E ℂ] {ι : Type} {v : ι → ℂ} (hv : IsTranscendenceBasis E v)
    (e : MvPolynomial ι E ≃+* MvPolynomial ι E) : ∃ σ : ℂ ≃+* ℂ, ∀ P, σ (MvPolynomial.aeval v P) = MvPolynomial.aeval v (e P) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let A := hv.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (A.symm.trans (e.trans A)), fun P => ?_⟩
  have h3 := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ (A.symm.trans (e.trans A)) (A P)
  have h4 : ∀ Q, algebraMap _ ℂ (A Q) = MvPolynomial.aeval v Q := fun Q => hv.1.algebraMap_aevalEquiv Q
  rw [h4] at h3
  rw [h3, ← h4]
  simp

theorem fixed (F : Subfield ℂ) (x : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F, σ z = z) → σ x = x) : x ∈ F := by
  classical
  by_cases ha : IsAlgebraic F x
  · let E := algebraicClosure F ℂ
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E ℂ
    let y : E := ⟨x, mem_algebraicClosure_iff.2 ha⟩
    have : IsGalois F E := {}
    have hy : y ∈ (⊥ : IntermediateField F E) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro τ
      obtain ⟨σ, hσ⟩ := ext_basis E hs (MvPolynomial.mapEquiv s τ.toRingEquiv)
      have k : ∀ a : E, σ a = (τ a : E) := fun a => by simpa using hσ (MvPolynomial.C a)
      refine Subtype.ext ((k y).symm.trans (h σ fun z hz => ?_))
      have := k (algebraMap F E ⟨z, hz⟩)
      rw [τ.commutes] at this
      exact this
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 hy
    have : (z : ℂ) = x := congrArg Subtype.val hz
    exact this ▸ z.2
  · exfalso
    have hi : AlgebraicIndependent F ((↑) : ({x} : Set ℂ) → ℂ) := by
      rw [algebraicIndependent_unique_type_iff]
      exact ha
    obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset hi
    let u : s → MvPolynomial s F := fun i => -MvPolynomial.X i
    have hu : (MvPolynomial.aeval u).comp (MvPolynomial.aeval u) = AlgHom.id F _ := by
      ext i : 1
      simp [u]
    obtain ⟨σ, hσ⟩ := ext_basis F hs (AlgEquiv.ofAlgHom _ _ hu hu).toRingEquiv
    have h1 := hσ (MvPolynomial.X ⟨x, hxs rfl⟩)
    have h2 := h σ fun z hz => by
      have := hσ (MvPolynomial.C ⟨z, hz⟩)
      simp at this
      exact this
    simp [u, h2] at h1
    have : x = 0 := by linear_combination h1 / 2
    exact ha (this ▸ isAlgebraic_zero)

theorem dense (p : ℕ) [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) : Dense (io '' Qb) := by
  let e : Qb →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl p)).toRingHom
  have h1 : DenseRange (((↑) : PadicAlgCl p → ℂ_[p]) ∘ e) :=
    UniformSpace.Completion.denseRange_coe.comp (denseRange_place e) (UniformSpace.Completion.continuous_coe _)
  refine h1.mono ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨io.symm _, ?_, io.apply_symm_apply _⟩
  let f : Qb →+* ℂ := io.symm.toRingHom.comp ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e)
  exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom f.toRatAlgHom)

theorem clear (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (x : ℂ) (hx : x ∈ K) : ∃ M ≠ 0, ∀ b ≠ 0, M ∣ b → x ∈ IntegersAwayFrom₂ K b := by
  have ha : IsAlgebraic ℚ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : K)).algHom K.val
  obtain ⟨d, H, hd, hi, -⟩ := exists_nat_mul_isSmallAlgebraicInteger ha
  refine ⟨d, hd, ?_⟩
  rintro _ hb ⟨c, rfl⟩
  have h1 : (d : ℂ) * x ∈ IntegersAwayFrom₂ K (d * c) := Subring.subset_closure (.inr ⟨mul_mem (natCast_mem _ _) hx, hi⟩)
  have h2 : ((d * c : ℕ) : ℂ)⁻¹ ∈ IntegersAwayFrom₂ K (d * c) := Subring.subset_closure (.inl rfl)
  have h3 : ((d * c : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hb
  convert mul_mem (mul_mem h2 (natCast_mem _ c)) h1 using 1
  field_simp
  push_cast
  ring
end Z

theorem fieldRow : FieldRow := by
  refine ⟨fun p _ => ⟨?_, Z.dense p⟩, Z.fixed, fun R _ _ φ ψ h => ?_, fun K _ => Z.clear K⟩
  · obtain ⟨κ, -⟩ := exists_iso (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl p)).toRingHom
    exact ⟨κ⟩
  · have := RingHom.ker_isPrime φ
    have : Countable (R ⧸ RingHom.ker φ) := Ideal.Quotient.mk_surjective.countable
    obtain ⟨σ, hσ⟩ := aut_dom (RingHom.kerLift φ) (Ideal.Quotient.lift _ ψ fun a ha => by rwa [h] at ha) (RingHom.kerLift_injective φ)
      (RingHom.lift_injective_of_ker_le_ideal _ _ h.ge)
    exact ⟨σ, fun r => hσ (Ideal.Quotient.mk _ r)⟩

theorem brgRow : BrgRow := by
  intro K₀ n g Φ hb0 f
  have hbC : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast hb0
  have hbinv : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ∈ RegK Φ K₀ := Subring.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
  have hbdi : (bd Φ)⁻¹ ∈ RegK Φ K₀ := Subring.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have hconst : ∀ z ∈ IntegersAwayFrom₂ K₀ 1, (fun _ : Φ.T => z) ∈ RegK Φ K₀ := fun z hz =>
    pol_le (Subring.subset_closure (Or.inl ⟨z, hz, rfl⟩))
  constructor
  · let r : Fn n →+* BaseFunction Φ := Pi.ringHom fun τ : Φ.T => Pi.evalRingHom _ τ.1
    have hc : ∀ z ∈ IntegersAwayFrom₂ K₀ Φ.b, (fun _ : Φ.T => z) ∈ Φ.Reg.toSubring.map r := fun z hz => ⟨_, Φ.Reg.algebraMap_mem ⟨z, hz⟩, rfl⟩
    have hi : (Φ.b : ℂ)⁻¹ ∈ IntegersAwayFrom₂ K₀ Φ.b := Subring.subset_closure (.inl rfl)
    have : RegK Φ K₀ ≤ Φ.Reg.toSubring.map r := by
      rw [RegK, Subring.closure_le]
      rintro f (hf | rfl | rfl | rfl)
      · refine (Subring.closure_le.2 ?_ : Pol Φ K₀ ≤ _) hf
        rintro f (⟨c, h, rfl⟩ | ⟨i, rfl⟩)
        · exact hc c (Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 h)))
        · exact ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)), rfl⟩
      · exact ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
      · have h2 : r _ ∈ Φ.Reg.toSubring.map r := ⟨_, Algebra.subset_adjoin (.inr (.inl rfl)), rfl⟩
        show _ ∈ Φ.Reg.toSubring.map r
        convert mul_mem (hc _ (pow_mem hi (cc Φ))) h2 using 1
        funext τ
        simp [bd, r, mul_comm]
        exact .inl rfl
      · exact hc _ hi
    intro hf
    obtain ⟨h, h1, h2⟩ := this hf
    exact ⟨h, h1, fun τ => h2 ▸ rfl⟩
  · rintro ⟨f', hf, e⟩
    obtain rfl : f = fun τ : Φ.T => f' τ := funext e
    clear e
    change f' ∈ Algebra.adjoin (IntegersAwayFrom₂ K₀ Φ.b) _ at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | ⟨i, rfl⟩
      · exact Subring.subset_closure (Or.inr (Or.inl rfl))
      · have hm := mul_mem (hconst _ (pow_mem (natCast_mem (IntegersAwayFrom₂ K₀ 1) Φ.b) (cc Φ))) hbdi
        convert hm using 1
        funext τ
        simp only [Pi.mul_apply, Pi.inv_apply, bd, mul_inv]
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbC), one_mul]
      · exact pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
    | algebraMap r =>
      obtain ⟨k, hk⟩ := exists_pow_mul_mem_integers₄ hb0 le_rfl r.2
      have hm := mul_mem (hconst _ (hk k le_rfl)) (pow_mem hbinv k)
      convert hm using 1
      funext τ
      simp only [Pi.mul_apply, Pi.pow_apply]
      have e : (Φ.b : ℂ) ^ k * (r : ℂ) * (Φ.b : ℂ)⁻¹ ^ k = r := by
        rw [mul_comm ((Φ.b : ℂ) ^ k), mul_assoc, ← mul_pow, mul_inv_cancel₀ hbC, one_pow, mul_one]
      rw [e]
      rfl
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

end MumfordTateTateForms.LG.LevelRing
