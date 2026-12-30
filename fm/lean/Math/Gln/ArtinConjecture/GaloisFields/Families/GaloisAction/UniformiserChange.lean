import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FiniteFactors
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisPOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {w w' : RamanujanSelberg.Pl D.K}

theorem unif_map (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) {π : w.adicCompletion D.K} (hπ : IsUnif π) :
    IsUnif (φ π) := by
  refine le_antisymm (by simpa using ArtinGaloisProofs.LevelGaloisStability.map_le_exp φ (c := 1) (le_of_eq hπ)) ?_
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_unif w'
  have h1 : Valued.v (φ.symm ϖ) ≤ Valued.v π := by
    rw [show Valued.v π = _ from hπ]
    simpa using ArtinGaloisProofs.LevelGaloisStability.map_le_exp φ.symm (c := 1) (le_of_eq hϖ)
  have h2 := ArtinGaloisProofs.LevelGaloisStability.map_mono φ h1
  rw [RingEquiv.apply_symm_apply, hϖ] at h2
  exact h2

theorem cont_iso (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, ((Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _))]
  intro γ _
  obtain ⟨z, hz⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
  have hz0 : φ.symm z ≠ 0 := by
    intro h
    rw [map_eq_zero_iff φ.symm φ.symm.injective] at h
    rw [h, map_zero] at hz
    exact γ.ne_zero hz.symm
  refine ⟨Units.mk0 (Valued.v.restrict (φ.symm z)) ((Valuation.ne_zero_iff _).2 hz0), trivial, fun x hx => ?_⟩
  have hx' : Valued.v x < Valued.v (φ.symm z) := (Valuation.restrict_lt_iff _).1 hx
  have key : Valued.v (φ x) < Valued.v z := by
    refine lt_of_not_ge fun h => (not_le.2 hx') ?_
    have := ArtinGaloisProofs.LevelGaloisStability.map_mono φ.symm h
    rwa [RingEquiv.symm_apply_apply] at this
  show Valued.v.restrict (φ x) < _
  rw [← hz]
  exact (Valuation.restrict_lt_iff _).2 key

theorem norm_map_le (σ : w.adicCompletion D.K →+* Ql B.p) (hσ : Continuous σ) {x : w.adicCompletion D.K}
    (hx : Valued.v x ≤ 1) : ‖σ x‖ ≤ 1 := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_unif w
  have hπ1 : Valued.v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hb : ∀ k : ℕ, ‖σ x‖ ^ k * ‖σ π‖ < 1 := fun k => by
    rw [← norm_pow, ← norm_mul, ← map_pow, ← map_mul]
    refine ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_map_lt σ hσ ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hx k)) hπ1
  by_contra h
  rw [not_le] at h
  have h0 : 0 < ‖σ π‖ := norm_pos_iff.2 ((map_ne_zero σ).2 fun e => by rw [e, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖σ π‖) h
  rw [div_lt_iff₀ h0] at hk
  exact lt_irrefl _ (hk.trans (hb k))

def NmQ (w : PlP D) (x : w.1.adicCompletion D.K) : Ql B.p :=
  ∏ᶠ σ : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}, σ.1 x

theorem finite_emb (w : PlP D) : Finite {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} :=
  Finite.of_injective (fun σ => (⟨w, σ⟩ : Fac D)) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem NmQ_mul (w : PlP D) (x y : w.1.adicCompletion D.K) : NmQ w (x * y) = NmQ w x * NmQ w y := by
  haveI := finite_emb w
  unfold NmQ
  simp only [map_mul]
  exact finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)

theorem NmQ_one (w : PlP D) : NmQ w 1 = 1 := by simp [NmQ]

theorem lowestWeightEigenvalue_NmQ (w : PlP D) (π : w.1.adicCompletion D.K) : lowestWeightEigenvalue (basic D) w π = NmQ w π ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D := by
  haveI := finite_emb w
  haveI : Fintype (Fac D) := Fintype.ofFinite _
  haveI : ∀ w : PlP D, Fintype {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} :=
    fun w => @Fintype.ofFinite _ (finite_emb w)
  rw [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.lowestWeightEigenvalue_eq, NmQ, finprod_eq_prod_of_fintype, ← Finset.prod_zpow]
  refine (Finset.prod_bij_ne_one (fun σ _ _ => (⟨w, σ⟩ : Fac D)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · exact fun _ _ _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨v, σ⟩ _ hne
    by_cases hv : v = w
    · subst hv
      rw [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.tv_apply_self] at hne
      exact ⟨σ, Finset.mem_univ _, hne, rfl⟩
    · exact (hne (by simp [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.tv, hv])).elim
  · intro σ _ _
    rw [ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.tv_apply_self]

theorem NmQ_ringEquiv {w w' : PlP D} (φ : w.1.adicCompletion D.K ≃+* w'.1.adicCompletion D.K) (x : w.1.adicCompletion D.K) :
    NmQ w' (φ x) = NmQ w x := by
  unfold NmQ
  exact finprod_eq_of_bijective (fun σ => ⟨σ.1.comp φ.toRingHom, σ.2.comp (cont_iso φ)⟩)
    ⟨fun σ τ h => Subtype.ext (RingHom.ext fun y => by
        have := RingHom.congr_fun (congrArg Subtype.val h) (φ.symm y)
        simpa using this),
      fun σ => ⟨⟨σ.1.comp φ.symm.toRingHom, σ.2.comp (cont_iso φ.symm)⟩, Subtype.ext (RingHom.ext fun y => by simp)⟩⟩
    fun σ => rfl

theorem norm_NmQ_le_one (w : PlP D) {x : w.1.adicCompletion D.K} (hx : Valued.v x ≤ 1) : ‖NmQ w x‖ ≤ 1 := by
  haveI := finite_emb w
  haveI := Fintype.ofFinite {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}
  rw [NmQ, finprod_eq_prod_of_fintype, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun σ _ => norm_map_le σ.1 σ.2 hx

theorem cont_gal {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) : Continuous s :=
  (AddMonoidHomClass.isometry_of_norm s (ArtinGaloisProofs.LatticeIntegralStability.norm_gal s)).continuous

theorem NmQ_mem_Ep (c : Coef B) (w : PlP D) (x : w.1.adicCompletion D.K) : NmQ w x ∈ c.Ep := by
  haveI := finite_emb w
  haveI := Fintype.ofFinite {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}
  have hfix : ∀ s : Ql B.p ≃ₐ[c.Ep] Ql B.p, s (NmQ w x) = NmQ w x := fun s => by
    rw [NmQ, finprod_eq_prod_of_fintype, map_prod]
    refine Fintype.prod_bijective (fun σ => ⟨(s : Ql B.p →+* Ql B.p).comp σ.1, (cont_gal s).comp σ.2⟩)
      ⟨fun σ τ h => Subtype.ext (RingHom.ext fun y =>
          s.injective (RingHom.congr_fun (congrArg Subtype.val h) y)),
        fun σ => ⟨⟨(s.symm : Ql B.p →+* Ql B.p).comp σ.1, (cont_gal s.symm).comp σ.2⟩,
          Subtype.ext (RingHom.ext fun y => by simp)⟩⟩ _ _ fun σ => rfl
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := c.Ep) (NmQ w x)).2 hfix
  rw [← hy]
  exact y.2

theorem exists_unit_eq_NmQ (c : Coef B) (w : PlP D) {x : w.1.adicCompletion D.K} (hx : Valued.v x = 1) :
    ∃ r : c.Oˣ, ((r : c.O) : Ql B.p) = NmQ w x := by
  have hi : Valued.v x⁻¹ ≤ 1 := by simp [hx]
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have m : ∀ y : w.1.adicCompletion D.K, Valued.v y ≤ 1 → NmQ w y ∈ Oof B c.Ep := fun y hy =>
    ⟨NmQ_mem_Ep c w y, ArtinGaloisProofs.LatticeIntegralStability.mem_Zbp.2 (norm_NmQ_le_one w hy)⟩
  refine ⟨⟨⟨_, m x hx.le⟩, ⟨_, m _ hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · show NmQ w x * NmQ w x⁻¹ = 1
    rw [← NmQ_mul, mul_inv_cancel₀ hx0, NmQ_one]
  · show NmQ w x⁻¹ * NmQ w x = 1
    rw [← NmQ_mul, inv_mul_cancel₀ hx0, NmQ_one]

theorem lowestWeightEigenvalue_cmp (c : Coef B) {w w' : PlP D} (φ : w.1.adicCompletion D.K ≃+* w'.1.adicCompletion D.K)
    {π : w.1.adicCompletion D.K} (hπ : IsUnif π) {π' : w'.1.adicCompletion D.K} (hπ' : IsUnif π') :
    ∃ r : c.Oˣ, (lowestWeightEigenvalue (basic D) w' π')⁻¹ = ((r : c.O) : Ql B.p) * (lowestWeightEigenvalue (basic D) w π)⁻¹ := by
  have h1 : φ π ≠ 0 := fun h => by
    have := unif_map φ hπ
    rw [IsUnif, h, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have hε : Valued.v (φ π / π') = 1 := by
    rw [map_div₀, show Valued.v (φ π) = _ from unif_map φ hπ, show Valued.v π' = _ from hπ', div_self WithZero.exp_ne_zero]
  obtain ⟨r, hr⟩ := exists_unit_eq_NmQ c w' hε
  have h0 : π' ≠ 0 := fun h => by rw [IsUnif, h, map_zero] at hπ'; exact WithZero.exp_ne_zero hπ'.symm
  have e : NmQ w π = NmQ w' (φ π / π') * NmQ w' π' := by rw [← NmQ_mul, div_mul_cancel₀ _ h0, NmQ_ringEquiv]
  refine ⟨r ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D, ?_⟩
  rw [lowestWeightEigenvalue_NmQ, lowestWeightEigenvalue_NmQ, e, ← hr]
  have hc : (((r ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D : c.Oˣ) : c.O) : Ql B.p) = ((r : c.O) : Ql B.p) ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D := by
    have := map_zpow (Units.map (Subring.subtype (Oof B c.Ep)).toMonoidHom) r (ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D)
    exact (congrArg Units.val this).trans (Units.val_zpow_eq_zpow_val _ _)
  have hr0 : ((r : c.O) : Ql B.p) ≠ 0 := fun h => r.ne_zero (Subtype.ext h)
  rw [hc, mul_zpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hr0), one_mul]

end ArtinGaloisProofs.GaloisPOperator
