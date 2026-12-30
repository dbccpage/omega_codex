import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.FieldTheory.TranscendenceDegree.Tower

open Complex Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG
open Raw MumfordTateTateForms.GP

theorem nonempty_ringHom_complex_padicComplex (p : ℕ) [Fact p.Prime] : Nonempty (ℂ →+* ℂ_[p]) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ_[p]
  have c1 : Cardinal.continuum ≤ Cardinal.mk ℂ_[p] := continuum_le_cardinal_of_nontriviallyNormedField _
  have le : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp) (Cardinal.aleph0_lt_continuum.trans_le c1)]
    exact (Cardinal.mk_set_le s).trans (Cardinal.mk_complex.trans_le c1)
  obtain ⟨e⟩ := le
  have ai := ht.1.comp e e.injective
  let A := Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))
  let φ : A →ₐ[ℚ] ℂ_[p] := (MvPolynomial.aeval (Subtype.val ∘ e)).comp hs.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective φ := fun a b h => hs.1.aevalEquiv.symm.injective (algebraicIndependent_iff_injective_aeval.1 ai h)
  letI := φ.toRingHom.toAlgebra
  have := hs.isAlgebraic
  have : FaithfulSMul A ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  exact ⟨(IsAlgClosed.lift (R := A) (S := ℂ) (M := ℂ_[p])).toRingHom⟩

theorem transport_of (orb : OrbitProperty) (Sd : Cond) (hD : DegreeOf Sd 1) (hH : Holds Sd) : Transport := by
  intro p hp x p5 hx tr
  obtain ⟨l, hl, Φ, z, lp, L, hS⟩ := hH p hp.out p5
  obtain ⟨io⟩ := nonempty_ringHom_complex_padicComplex p
  obtain ⟨gd, h⟩ := minus_one_disc_transport l p Φ z io L fun h => ((Nat.Prime.dvd_mul hp.out).1 h).elim
    (fun h => by have := Nat.le_of_dvd two_pos h; omega) fun h => lp ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).1 h).symm
  obtain ⟨J, hJ, dJ, u, u2, hv⟩ := h x hx
  refine ⟨J, hJ, dJ, ?_⟩
  set ι := algebraMap ℚ_[p] ℂ_[p]
  have nr : Φ.Near io z fun _ => ι x := fun i => by
    rw [Subsingleton.elim i 0, L.y_eq, map_neg, map_one, sub_neg_eq_add, ← map_one ι, ← map_add, norm_algebraMap']; exact hx
  have tr' : Transcendental ℚ (ι x) := (transcendental_algebraMap_iff ι.injective).2 tr
  have mem : ∀ {F : IntermediateField ℚ ℂ_[p]} {y}, y ∈ F → IsAlgebraic F y := fun {F _} h => isAlgebraic_algebraMap (⟨_, h⟩ : F)
  have sq : ∀ {E : Type} [Field E] [CharZero E] {y : E}, y ^ 2 = -1 → IsIntegral ℚ y := fun h =>
    IsIntegral.of_pow two_pos (h ▸ isIntegral_one.neg)
  have fin : FiniteDimensional ℚ BaseSubfield₂ := adjoin.finiteDimensional (sq I_sq)
  have pt : Φ.PointDegOne io BaseSubfield₂ z fun _ => ι x := ⟨gd, nr, ⟨fun _ => by
    refine map_mem_closure (continuous_algebraMap _ _) (Padic.denseRange_ratCast p x) ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨q, SubfieldClass.ratCast_mem _ q, by simp⟩, .inl (by omega)⟩, by
    rw [← trdeg_adjoin_singleton_of_transcendental _ tr']
    refine le_antisymm (trdeg_adjoin_le_of_isAlgebraic_image (RingHom.id _) _ _ ?_) (trdeg_adjoin_le_of_isAlgebraic_image (RingHom.id _) _ _ ?_)
    · rintro _ (rfl | ⟨c, hc, rfl⟩ | ⟨_, rfl⟩)
      · rw [L.a_eq]; exact ((val_const 0).trans (map_zero io)).symm ▸ isAlgebraic_zero
      · exact ((IsAlgebraic.of_finite ℚ (⟨c, hc⟩ : BaseSubfield₂)).algHom (io.toRatAlgHom.comp BaseSubfield₂.val)).tower_top _
      · exact mem (subset_adjoin _ _ ⟨_, rfl, rfl⟩)
    · rintro _ rfl
      exact mem (subset_adjoin _ _ ⟨_, .inr (.inr ⟨0, rfl⟩), rfl⟩)⟩
  have := (hD BaseSubfield₂ 1 1 l Φ L.fam BaseSubfield₂ p 2 io z _ e₀ _ pt hS (orb l p Φ z io _ L gd nr tr')).trans (add_le_add le_rfl
    (trdeg_adjoin_le_of_isAlgebraic_image ι (insert x (Set.range (Function.uncurry (J * !![1, 0; 0, -1] * J.adjugate)))) _ (by
      rintro _ (⟨_, rfl⟩ | ⟨s, rfl⟩)
      · exact mem (subset_adjoin _ _ ⟨_, .inl rfl, rfl⟩)
      · simp only [hv]
        refine ((sq u2).isAlgebraic.tower_top _).mul (mem ?_)
        have k : ∀ a b, ι ((J * !![1, 0; 0, -1] * J.adjugate : M2 _) a b) ∈ adjoin ℚ _ := fun a b : Fin 2 => subset_adjoin ℚ (ι '' insert x (Set.range (Function.uncurry (J * !![1, 0; 0, -1] * J.adjugate))))
          ⟨_, .inr ⟨(a, b), rfl⟩, rfl⟩
        have e : !![1, 0; 0, -1] * J * !![0, -1; -1, 0] * Jᵀ * !![1, 0; 0, -1] =
            !![1, 0; 0, -1] * (J * !![1, 0; 0, -1] * J.adjugate) * !![0, 1; 1, 0] := by
          rw [eta_fin_two J]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, vecMul, dotProduct] <;> ring
        rw [e]
        generalize J * !![1, 0; 0, -1] * J.adjugate = M at k ⊢
        generalize s 0 = a, s 1 = b
        fin_cases a <;> fin_cases b <;> simpa [Matrix.mul_apply, vecMul, dotProduct] using k _ _)))
  rw [Nat.cast_one, add_comm 1] at this
  exact Cardinal.add_one_le_add_one_iff.1 this

theorem joinProperty_holds (orb : OrbitProperty) (periodBound_kedlaya_frobenius : KedlayaProposition) : JoinProperty := fun Sd hD hH =>
  ⟨transport_of orb Sd hD hH, periodBound_kedlaya_frobenius (transport_of orb Sd hD hH)⟩

end MumfordTateTateForms.LG
