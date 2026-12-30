import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.RankTwo

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem of_lat (hLat : StableLatticeExists₂) : QuadraticFamilyRankTwo := by
  intro l p _ _ hp hp2 hlp F _ _ _ hF ψ χ hψ hχ hSys hCnt
  classical
  obtain ⟨E, _, _, _, ι, hval⟩ := exists_finite_padic_extension_containing_characters l ψ χ
  letI : TopologicalSpace E := moduleTopology ℚ_[l] E
  have hCZ : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  haveI := hCZ
  haveI : IsTopologicalRing E := IsModuleTopology.isTopologicalRing ℚ_[l] E
  obtain ⟨M, _, _, _, _, ρ, τ, hcomm, hcont, hunr, htr⟩ := hSys
  let bM : Module.Basis (Fin _) ℤ_[l] M :=
    (Module.Free.chooseBasis ℤ_[l] M).reindex (Fintype.equivFin _)
  let toM : (M ≃ₗ[ℤ_[l]] M) →* Matrix _ _ E := AutMatrixBaseChange bM
  let R := toM.comp ρ
  let T := toM.comp τ
  have hRT : ∀ g h, R g * T h = T h * R g := fun g h => by
    simp only [R, T, MonoidHom.comp_apply, ← map_mul, hcomm]
  have hw : ∀ h : ShiftScaleGroup p F, ∃ e : E,
      algebraMap E (AlgebraicClosure E) e = ι (QuadraticFamilyWeight p ψ χ h) := by
    intro h
    obtain ⟨a, ha⟩ := (hval (-((Multiplicative.toAdd h.1).val : F) / 2)).1
    obtain ⟨b, hb⟩ := (hval ((h.2⁻¹ : Fˣ) : F)).2
    exact ⟨a * b, by rw [map_mul, ha, hb, QuadraticFamilyWeight, map_mul]⟩
  choose θ hθ using hw
  have hθm : ∀ h k, θ (h * k) = θ h * θ k := by
    intro h k; apply (algebraMap E (AlgebraicClosure E)).injective
    rw [map_mul, hθ, hθ, hθ, quadraticFamilyWeight_mul p ψ χ hψ hχ, map_mul]
  have hcard : Fintype.card (ShiftScaleGroup p F) = p * (Fintype.card F - 1) := card_shiftScaleGroup p
  have hF1 : 1 ≤ Fintype.card F - 1 := by
    rw [hF]; have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hn : ((Fintype.card (ShiftScaleGroup p F) : ℕ) : E) ≠ 0 := by
    rw [hcard, Nat.cast_ne_zero]; exact Nat.mul_ne_zero hp.ne_zero (by omega)
  set P := ((Fintype.card (ShiftScaleGroup p F) : ℕ) : E)⁻¹ • ∑ h, θ h • T h with hPdef
  have hP : P * P = P := character_average_mul_self T θ hθm hn
  have hc : ∀ g, R g * P = P * R g := fun g => mul_comm_smul_sum_character_smul T θ (R g) (hRT g) _
  have key : ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∀ m, 1 ≤ m →
        algebraMap E (AlgebraicClosure E) (Matrix.trace (R g ^ m * P)) =
          ι ((∑ h : ShiftScaleGroup p F, QuadraticFamilyWeight p ψ χ h *
            (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) -
              (QuadraticFixedPointCount p t₀ m h : AlgebraicClosure ℚ))) /
            ((p * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ)) := by
    intro t₀ w hw hv g hg m hm
    rw [trace_mul_smul_sum_character_smul]
    have e1 : ∀ h, Matrix.trace (R g ^ m * T h) =
        ((Fintype.card F ^ m : ℕ) : E) - (QuadraticFixedPointCount p t₀ m h : E) := by
      intro h
      rw [show R g ^ m * T h = toM (ρ g ^ m * τ h) by simp [R, T, map_mul, map_pow],
        autMatrixBaseChange_trace, htr t₀ w hw hv g hg m hm h]
      simp
    simp only [e1]
    rw [map_mul, map_inv₀, map_natCast, map_sum, map_div₀, map_sum, hcard, map_natCast,
      div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_mul, hθ, map_mul, map_sub, map_sub, map_natCast, map_natCast, map_natCast,
      map_natCast]
  have hrank : ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → Module.finrank E (IdempotentRange P) = 2 := by
    intro t₀ w hw hv g hg
    obtain ⟨hD, α, β, hab, hab2, hpow⟩ := hCnt t₀
    refine finrank_idempotentRange_eq_two₂ (algebraMap E (AlgebraicClosure E)) R P hP hc g (ι α) (ι β) ?_ ?_
    · rw [← map_mul, hab2]; exact (_root_.map_ne_zero ι).mpr hD
    · intro m hm; rw [key t₀ w hw hv g hg m hm, hpow m hm, map_add, map_pow, map_pow]
  have hfrob : ∀ V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E,
      (∀ g (m : ℕ), Matrix.trace ((V g : Matrix (Fin 2) (Fin 2) E) ^ m) =
        Matrix.trace (R g ^ m * P)) →
      ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w →
        algebraMap E (AlgebraicClosure E) (HE.tau V g) = ι (TwistedQuadraticSum ψ χ t₀ ^ 2 / QuadraticGaussSumProduct ψ χ t₀) := by
    intro V hV t₀ w hw hv g hg
    obtain ⟨hD, α, β, hab, hab2, hpow⟩ := hCnt t₀
    have h1 : algebraMap E (AlgebraicClosure E) (Matrix.trace (V g : Matrix (Fin 2) (Fin 2) E)) =
        ι α + ι β := by
      have := hV g 1
      rw [pow_one] at this
      rw [this, key t₀ w hw hv g hg 1 le_rfl, hpow 1 le_rfl, pow_one, pow_one, map_add]
    have h2 : algebraMap E (AlgebraicClosure E) (Matrix.trace ((V g : Matrix (Fin 2) (Fin 2) E) *
        (V g : Matrix (Fin 2) (Fin 2) E))) = ι α ^ 2 + ι β ^ 2 := by
      rw [← sq, hV g 2, key t₀ w hw hv g hg 2 (by norm_num), hpow 2 (by norm_num), map_add,
        map_pow, map_pow]
    unfold HE.tau
    rw [map_trace_sq_div_det_eq (algebraMap E (AlgebraicClosure E)) _ (ι α) (ι β) h1 h2, ← map_add,
      ← map_mul, hab, hab2, map_neg, neg_sq, ← map_pow, ← map_div₀]
  by_cases h2 : Module.finrank E (IdempotentRange P) = 2
  · obtain ⟨V0, u, ⟨L, hL⟩, htrV, hspan, hlat⟩ := exists_rank_two_rep_trace_eq_span_eq_top R P hP hc h2
    obtain ⟨Q, hQ⟩ := hLat l E (Set.range fun g => (V0 g : Matrix (Fin 2) (Fin 2) E)) _ u hspan
      (by
        rintro _ ⟨g, rfl⟩ k
        exact ⟨fun j => LinearMap.toMatrix bM bM (ρ g : M →ₗ[ℤ_[l]] M) j k,
          by rw [hlat]; rfl⟩)
    let V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E :=
      (MulAut.conj Q⁻¹).toMonoidHom.comp V0
    have hV : ∀ g, (V g : Matrix (Fin 2) (Fin 2) E) =
        ((Q⁻¹ : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
          (V0 g : Matrix (Fin 2) (Fin 2) E) * (Q : Matrix (Fin 2) (Fin 2) E) := by
      intro g; simp [V, MulAut.conj_apply]
    refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, V,
      ⟨?_, ?_, ?_⟩, hfrob V ?_⟩
    · intro i j
      let L' : Matrix (Fin _) (Fin _) E →ₗ[E] E :=
        { toFun := fun N => (((Q⁻¹ : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
            L N * (Q : Matrix (Fin 2) (Fin 2) E)) i j
          map_add' := by intro N N'; simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := by intro c N; simp [Matrix.mul_smul, Matrix.smul_mul] }
      have e : (fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) =
          fun g => ∑ k, ∑ k', R g k k' * L' (Matrix.single k k' 1) := by
        funext g; rw [← linearMap_matrix_eq_sum_single L' (R g), hV, hL]; rfl
      rw [e]
      refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun k' _ => ?_
      refine Continuous.mul ?_ continuous_const
      have : (fun g => R g k k') =
          fun g => (algebraMap ℚ_[l] E) ((bM.repr (ρ g (bM k')) k : ℤ_[l]) : ℚ_[l]) := by
        funext g; simp [R, toM, AutMatrixBaseChange, LinearMap.toMatrix_apply]; rfl
      rw [this]
      exact (continuous_algebraMap ℚ_[l] E).comp
        (continuous_subtype_val.comp (continuous_repr_of_congruent_one_on_open_subgroup bM ρ hcont k k'))
    · intro g i j
      rw [hV]; exact hQ _ ⟨g, rfl⟩ i j
    · intro w hw hnot g hin
      have hρ1 := hunr w hw hnot g hin
      have : V0 g = 1 := by
        apply Units.ext
        rw [hL, show R g = R 1 by simp [R, hρ1], ← hL, map_one]
      simp [V, this]
    · intro g m
      rw [← htrV g m, ← Units.val_pow_eq_pow_val, ← map_pow, hV, Matrix.trace_units_conj',
        map_pow, Units.val_pow_eq_pow_val]
  · refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, 1,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j; simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const
    · intro g i j
      simp only [MonoidHom.one_apply, Units.val_one]
      have : (1 : Matrix (Fin 2) (Fin 2) E) i j = (algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom
          ((1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j) := by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [this]; exact isPadicIntIntegral_algebraMap_coe l _
    · intro w _ _ g _; rfl
    · intro t₀ w hw hv g hg
      exact absurd (hrank t₀ w hw hv g hg) h2

end G
end PadicSections
