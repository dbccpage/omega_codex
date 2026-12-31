import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.AlgebraicCentres.TaylorSums
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
open Filter Topology Matrix MumfordTateTateForms.LG ProP.Family.Varieties.Centre
open ProP.Family.Varieties (endomorphismsSpecialise)

namespace Centre
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {ι : ℂ ≃+* ℂ_[2]} {Φ : Raw K₀ n g} {w s : Fin n → ℂ}

theorem mem_bounded_of_converges (hF : Φ.Fam l) (hw : w ∈ Φ.T) {r : ℝ} {ρ : ℂ} (le : ‖ι ρ‖ ≤ r) {G : Fn n}
    (h : Converges ι Φ w r G) : G ∈ bounded ι.toRingHom Φ w ρ := by
  obtain ⟨an, M, hM⟩ := h
  replace an := hF.mem_analyticSubring_of_analyticAt hw an
  refine ⟨an.comp_of_eq (LevelRing.W.analyticAt_const_smul_id ρ 0) (smul_zero ρ), M, fun d => le_trans ?_ (hM d)⟩
  rw [rescaled_eq, LevelRing.W.scale _ ρ d _ an, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (norm_nonneg _)

variable [Fact l.Prime]

variable (Φ s) in
def specialisingLatticeMaps (γ : Mx g ℤ_[l]) (T : Mx g ℂ) : AddSubgroup (Mx g ℤ) :=
  .ofSub {φ | ∃ φ', LevelRing.Hom Φ s s φ' ∧
      φ'.map (Int.cast : ℤ → ℤ_[l]) * γ = γ * φ.map (Int.cast : ℤ → ℤ_[l]) ∧
      φ'.map (Int.cast : ℤ → ℂ) * T = T * φ.map (Int.cast : ℤ → ℂ)}
    ⟨0, 0, LevelRing.W.hom_iff.2 ⟨0, by simp⟩, by simp, by simp⟩ (by
      rintro φ ⟨φ', h, a, b⟩ ψ ⟨ψ', k, a', b'⟩
      obtain ⟨A, h⟩ := LevelRing.W.hom_iff.1 h
      obtain ⟨B, k⟩ := LevelRing.W.hom_iff.1 k
      refine ⟨φ' - ψ', LevelRing.W.hom_iff.2 ⟨A - B, ?_⟩, ?_, ?_⟩ <;>
        simp only [← sub_eq_add_neg, Matrix.map_sub _ Int.cast_sub, Matrix.mul_sub, Matrix.sub_mul]
      exacts [congrArg₂ _ h k, congrArg₂ _ a a', congrArg₂ _ b b'])

theorem intertwines_of_deRham (hF : Φ.Fam l) (hw : w ∈ Φ.T) {γ : Mx g ℤ_[l]} {T : Mx g ℂ}
    (t : Carries ι Φ w s γ T) {φ φ' : Mx g ℤ}
    (h : (LevelRing.dRm Φ s φ').map ι * LevelRing.Jm Φ ι.toRingHom w (ι ∘ Φ.y s) =
      LevelRing.Jm Φ ι.toRingHom w (ι ∘ Φ.y s) * (LevelRing.dRm Φ w φ).map ι) :
    φ'.map (Int.cast : ℤ → ℂ) * T = T * φ.map (Int.cast : ℤ → ℂ) := by
  have us := hF.per_unit t.mem
  have uw := hF.per_unit hw
  have back (A : Mx g ℂ) : (A.map ι).map ι.symm = A := Matrix.ext fun _ _ => ι.symm_apply_apply _
  have frame : (LevelRing.Jm Φ ι.toRingHom w (ι ∘ Φ.y s)).map ι.symm = Φ.per s * T * (Φ.per w)⁻¹ := by
    rw [← t.transport, ProP.Count.Periods.transport, mul_nonsing_inv_cancel_right _ _ uw]
  have := congrArg ι.symm.mapMatrix h
  rw [_root_.map_mul, _root_.map_mul] at this
  simp only [RingEquiv.mapMatrix_apply, back, frame] at this
  simpa only [LevelRing.dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ us,
    nonsing_inv_mul_cancel_left _ _ uw, nonsing_inv_mul _ uw, Matrix.mul_one]
    using congrArg ((Φ.per s)⁻¹ * · * Φ.per w) this

end Centre

open SmallDisc.Centre in
theorem centresExist_of (ι : ℂ ≃+* ℂ_[2]) (discs : SmallDiscsExist ι) : CentresExist ι := by
  intro K₀ n g Φ Z c l _ hS hF w hw
  have disc := discs K₀ n g Φ Z c l hS hF w hw
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have pre := (LevelRing.preRow K₀ n g Φ Z c l hS hF).1
  refine frequently_iff.2 fun {V} hV => ?_
  obtain ⟨r, r0, reg, per, jets⟩ := disc.converges
  obtain ⟨ε, ε0, onto⟩ := Metric.mem_nhds_iff.1 (disc.onto (image_mem_map (inter_mem hV disc.carries)))
  obtain ⟨ρ, ρ0, small⟩ := NormedField.exists_norm_lt ℂ_[2] (lt_min r0 ε0)
  obtain ⟨ρ, rfl⟩ := ι.surjective ρ
  replace ρ0 : ρ ≠ 0 := by simpa using ρ0
  rw [lt_min_iff] at small
  have bound {G} := mem_bounded_of_converges hF hw small.1.le (G := G)
  replace per (i j) := bound (per i j)
  obtain ⟨Γ, I, hΓ, free, alg⟩ := exists_isBranchRing ι.toRingHom (Φ.y w)
  obtain ⟨τ, hτ⟩ := exists_isPath hΓ hF hw
  obtain ⟨E, hE, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {φ | LevelRing.Hom Φ w w φ}).1 (IsNoetherian.noetherian _)
  choose F spec using fun φ : E => endomorphismsSpecialise K₀ n g Φ Z c l hS hF w hw φ.1 (hE φ.2)
  obtain ⟨R, ψ, η, sub, hη, algebraic, sum⟩ :=
    exists_specialisation hτ hΓ hF ρ0 free alg (Set.finite_iUnion fun φ => (F φ).finite_toSet)
  obtain ⟨s, ⟨hs, γ, T, t⟩, (hx : ι ∘ Φ.y s = _)⟩ := onto (a := ι.toRingHom ∘ Φ.y w + ι.toRingHom ρ • η) (by
    refine add_mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ small.2)
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hη.le))
  rw [← hx] at sum
  have regular (G) (hG : G ∈ Φ.Reg) : Takes ψ (G w) (G s) := by
    simpa only [t.regular G hG, ι.symm_apply_apply] using
      sum G (bound (reg G hG)) (hτ.regular_mem hΓ std hG)
  refine ⟨s, hs, LevelRing.W.alg_of std t.mem fun i =>
    algebraic i _ (regular (Φ.y · i) (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))), γ, T, t, ?_⟩
  suffices Submodule.span ℤ E ≤ (specialisingLatticeMaps Φ s γ T).toIntSubmodule from
    fun φ hφ => this (span ▸ Submodule.subset_span hφ)
  refine Submodule.span_le.2 fun φ hφ => ?_
  obtain ⟨φ', hφ', deRham, tate⟩ := spec ⟨φ, hφ⟩ R ψ s t.mem
    (fun a ha => sub (Set.mem_iUnion.2 ⟨_, ha⟩))
    (fun q => (sum _ (const_mem_bounded (q : ℂ)) (hΓ.const_mem (isIntegral_algebraMap (x := q)))).fst) regular
  refine ⟨φ', hφ', tate (fun G => ι.symm (Φ.val ι.toRingHom w (ι ∘ Φ.y s) G)) γ
    (fun a m => ((t.point.map ι.symm.toRingHom).sep std a m).1)
    (fun a m i => sum _ ?_ (hτ.tower_mem hΓ std (torsion_mem_tower _ m i))) fun a m m' k => ?_,
    intertwines_of_deRham hF hw t ?_⟩
  · exact mem_bounded_congr hF hw (bound (jets (l ^ a) hF.b_dvd.1.pow m i 0)) fun v hv =>
      (MumfordTateTateForms.LG.ext_apply _ ⟨v, hv⟩).trans (congrFun (thetaJet_zero m i) _)
  · obtain ⟨u, e⟩ := t.sends a m m' k
    exact ⟨ι.symm u, fun i => ι.symm_apply_eq.2 ((e i).trans (by simp))⟩
  · have : sumMatrix ι.toRingHom Φ w (ι ∘ Φ.y s) (LevelRing.dRm Φ · φ) = (LevelRing.dRm Φ s φ').map ι :=
      Matrix.ext fun i j => ι.symm_apply_eq.1 ((sum _ (deRham_mem_bounded hF pre hw per φ i j)
        (hτ.deRham_mem endomorphismsSpecialise hΓ hS hF (hE hφ) i j)).unique (deRham i j))
    exact this ▸ sumMatrix_deRham hF pre hw ρ0 hη hx per φ

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
