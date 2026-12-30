import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.CharacterFamilies.UnitaryFamily
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.CharacterFamilies.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Quotient
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
noncomputable section
namespace ArtinSoluble.X.PrincipalBernsteinBlock.Blk
open LocalCorrespondence LocalCorrespondence.LF Matrix
variable {x : LF} {n : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

theorem exists_unitary {ω : x.Kˣ →* ℂˣ} (c : Continuous ω) : ∃ χ : UnitaryCharacter x, ∀ t, ‖t.1‖ = 1 → χ.c t = ω t := by
  have cv : Continuous fun t => (ω t : ℂ) := Units.continuous_val.comp c
  obtain ⟨m, hm, mx⟩ := (Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere (0 : x.K) 1)
    fun t h => ⟨.mk0 t (by rintro rfl; simp at h), rfl⟩).exists_isMaxOn ⟨1, by simp⟩ cv.norm.continuousOn
  have le (t : x.Kˣ) (h : ‖t.1‖ = 1) : ‖(ω t : ℂ)‖ ≤ 1 := by simpa using mx (a := t * m) (by simpa [h] using hm)
  let f : x.Kˣ →* ℂ := ⟨⟨fun t => ω t / (‖(ω t : ℂ)‖ : ℂ), by simp⟩, fun s t => by simp [mul_div_mul_comm]⟩
  refine ⟨⟨f.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (cv.div (Complex.continuous_ofReal.comp cv.norm) (by simp)), by simp [f]⟩, fun t h => Units.ext ?_⟩
  simp [f, (le t h).antisymm (by simpa [inv_le_one₀] using le t⁻¹ (by simpa using h))]

variable (L : IsLocalLanglandsData a ε r)
include L

theorem norm_artinMap_eq_one_iff₂ {w : x.W} : ‖(a x w).1‖ = 1 ↔ deg w = 0 := by
  rw [(L.1 x).2.1, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (show (1 : ℝ) < x.q from SymplecticTransfer.one_lt_residueCard₇ x.v).ne']

theorem exists_pow (c : x.Kˣ →* ℂˣ) (h : ∀ t, ‖t.1‖ = 1 → c t = 1) : ∃ z : ℂ, ∀ t, c t = (‖t.1‖ : ℂ) ^ z := by
  have q1 : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v
  have q0 := one_pos.trans q1
  have l := Complex.ofReal_ne_zero.2 (Real.log_pos q1).ne'
  refine ⟨-Complex.log (c (SymplecticTransfer.unif x.v)) / Real.log x.q, (L.1 x).1.forall.2 fun w => ?_⟩
  have u k : ‖((SymplecticTransfer.unif x.v ^ k : x.Kˣ) : x.K)‖ = SymplecticTransfer.qv x.v ^ (-k : ℤ) := by simpa using open SymplecticTransfer SymplecticTransfer.G1 WhittakerFunctionals in norm_unif_zpow (v := x.v) k
  have := h (SymplecticTransfer.unif x.v ^ deg w * a x w) (by rw [Units.val_mul, norm_mul, u, (L.1 x).2.1]; exact zpow_neg_mul_zpow_self _ q0.ne')
  rw [map_mul, map_zpow] at this
  rw [eq_inv_of_mul_eq_one_right this, ← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, ← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero (by simp),
    Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (norm_nonneg _), (L.1 x).2.1, Real.log_zpow]
  generalize Real.log x.q = t at l
  push_cast; field_simp

theorem trace_con {σ : Irr x n} {C} (h : ArtinGalois.PrincipalSeriesJacquet.Con C σ) (w) : ((r x n σ).ρ w).trace = ∑ i, (C i (a x w) : ℂ) := by
  obtain ⟨U, s, c⟩ := ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.main L n σ C h
  obtain ⟨_, ⟨J, rfl⟩, -, e⟩ := ArtinGaloisProofs.F13_zero.sum_mat s
  refine (congrArg trace (J.eq_mul_inv_iff_mul_eq.2 (e w))).trans ?_
  rw [trace_units_conj, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => c i w

theorem exists_con {σ : Irr x n} {U : Fin n → WD x 1} (h : WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ))) : ∃ C, ArtinGalois.PrincipalSeriesJacquet.Con C σ := by
  obtain ⟨C, _, T, -, su, E⟩ := ArtinGalois.Fam.quoPS_holds a ε r L x n σ U h
  have st := ArtinGalois.PrincipalSeriesJacquet.pSStab_holds x n C
  exact ⟨C, ArtinGalois.PrincipalSeriesJacquet.PS C ⊓ LinearMap.ker T, _, le_rfl, inf_le_left, fun g f m => ⟨st g f m.1, (E g f m.1).trans ((congrArg _ m.2).trans (map_zero _))⟩,
    st, T, su, fun f m => ⟨(⟨m, ·⟩), (·.2)⟩, E⟩

theorem inFam_iff (χ : Fin n → UnitaryCharacter x) (σ : Irr x n) : InFam (fam χ) σ.π ↔ ∀ u, deg u = 0 → ((r x n σ).ρ u).trace = ∑ i, ((χ i).c (a x u) : ℂ) := by
  refine ⟨fun ⟨z, q⟩ u d => ?_, fun h => ?_⟩
  · let ν (z : ℂ) : x.Kˣ →* ℂ := ⟨⟨fun t => (‖t.1‖ : ℂ) ^ z, by simp⟩, fun s t => by simp [Complex.mul_cpow_ofReal_nonneg]⟩
    rw [trace_con L ((subquotient_iff_constituent (C := fun i => (ν (z i)).toHomUnits * (χ i).c) (χ := χ) (z := z) (fun _ _ => rfl) σ).1 q)]
    simp [ν, (norm_artinMap_eq_one_iff₂ L).2 d]
  obtain ⟨U, s⟩ := exists_sum _ (fun i => (χ i).c.comp (a x)) h
  obtain ⟨C, con⟩ := exists_con L s
  let O : Submonoid x.Kˣ := ⟨⟨{t | ‖t.1‖ = 1}, by simp +contextual⟩, by simp⟩
  let res (c : x.Kˣ →* ℂˣ) : O →* ℂ := (Units.coeHom ℂ).comp (c.comp O.subtype)
  obtain ⟨e, he⟩ := ArtinGaloisProofs.PrincipalSeriesQuotient.perm_of_map _ _ <| multiset_eq (fun i => res (C i)) (fun i => res (χ i).c) fun ⟨t, m⟩ => by
    obtain ⟨w, rfl⟩ := (L.1 x).1 t
    exact (trace_con L con w).symm.trans (h w ((norm_artinMap_eq_one_iff₂ L).1 m))
  choose z hz using fun i => exists_pow L (C i / (χ (e i)).c) fun t m => div_eq_one.2 (Units.ext (DFunLike.congr_fun (he i) (⟨t, m⟩ : O)).symm)
  exact inFam_perm χ e (GenericIrreducibleCharacters.good σ) ⟨z, (subquotient_iff_constituent (z := z) (fun i t => by simp [← hz]) σ).2 con⟩

theorem main (U : Fin n → WD x 1) : ∃ 𝔤 : SymplecticTransfer.Fam n x.v, 𝔤.IsSupercuspidalFamily₂ ∧ Princ 𝔤 {z | ∃ i u, deg u = 0 ∧ (U i).ρ u 0 0 = z} ∧
    ∀ σ : Irr x n, InFam 𝔤 σ.π ↔ ∀ u, deg u = 0 → ((r _ n σ).ρ u).trace = ∑ i, (U i).ρ u 0 0 := by
  have (i : Fin n) : ∃ χ : UnitaryCharacter x, ∀ u, deg u = 0 → (U i).ρ u 0 0 = χ.c (a x u) := by
    obtain ⟨σ, X, -, e⟩ := L.2.2.surj x 1 (U i)
    obtain ⟨ω, c, cc⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x 1 σ
    refine (exists_unitary c).imp fun χ h u d => mul_right_cancel₀ X.det_ne_zero ?_
    rw [h _ ((norm_artinMap_eq_one_iff₂ L).2 d), ← L.2.2.cc x 1 σ ω cc, ← det_fin_one ((U i).ρ u), ← det_mul, e, det_mul, mul_comm]
  choose χ h using this
  refine ⟨fam χ, fam_sc χ, ⟨fun _ _ => id, fun _ => Module.finrank_self ℂ, fun i g m => ?_⟩,
    fun σ => (inFam_iff L χ σ).trans (forall₂_congr fun u d => by simp only [h _ u d])⟩
  obtain ⟨w, e⟩ := (L.1 x).1 (GeneralLinearGroup.det g)
  have d := (norm_artinMap_eq_one_iff₂ L (w := w)).1 (by rw [e]; exact open SymplecticTransfer SymplecticTransfer.LB in norm_det_integralGLSubgroup m)
  exact ⟨(χ i).c (a x w), ⟨i, w, d, h i w d⟩, by rw [e]; rfl⟩
end ArtinSoluble.X.PrincipalBernsteinBlock.Blk
