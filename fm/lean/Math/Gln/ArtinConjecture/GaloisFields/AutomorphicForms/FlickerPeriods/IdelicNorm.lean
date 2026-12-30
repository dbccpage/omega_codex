import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.RationalPoints
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.ConjugationFixedRationalPoints
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG eR eC)

section norm
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : CMBaseChange.Emb K L)

def toI : (AdeleRingProduct L)ˣ →* AutomorphicRepresentationsGL.IdeleGroup₃ L :=
  ((MonoidHom.pi fun w => Units.map (eR w).toMonoidHom).prod
    (MonoidHom.pi fun w => Units.map (eC w).toMonoidHom)).prod (Units.map (RingHom.snd _ _).toMonoidHom)

def iE : AutomorphicRepresentationsGL.IdeleGroup₃ K →* AutomorphicRepresentationsGL.IdeleGroup₃ L := toI.comp ((Units.map E.A.toMonoidHom).comp (ideleToAdele (K := K)).toHomUnits)

theorem vI_iE_eq_adeleMap_vI (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : ideleToAdele (iE E x) = E.A (ideleToAdele x) := rfl

theorem continuous_ideleEmbedding : Continuous (iE E) := by
  have u : Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ K => (Units.map E.A.toMonoidHom) ((ideleToAdele (K := K)).toHomUnits x) :=
    Units.continuous_iff.2 ⟨(RankinSelbergTheory.AsC.A_cont E).comp LocalHarmonicAnalysis.FlathNumberField.continuous_vI,
      show Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ K => E.A (ideleToAdele x⁻¹) from (RankinSelbergTheory.AsC.A_cont E).comp (LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp continuous_inv)⟩
  exact ((continuous_pi fun w => (Continuous.units_map _ (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).comp u).prodMk
    (continuous_pi fun w => (Continuous.units_map _ (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)).comp u)).prodMk
    ((Continuous.units_map _ continuous_snd).comp u)

theorem iE_ratI_eq_ratI_map (a : Kˣ) : iE E (AutomorphicRepresentationsGL.principalIdele₂ K a) = AutomorphicRepresentationsGL.principalIdele₂ L (Units.map (algebraMap K L).toMonoidHom a) :=
  LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [vI_iE_eq_adeleMap_vI, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; exact E.rat _)

theorem ideleComponents_expIdele (t : ℝ) : ideleToAdele (AutomorphicRepresentationsGL.aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K) = (Real.exp t • (1 : ArchimedeanCompletionProduct K), 1) :=
  Prod.ext (Prod.ext (funext fun w => by simp [ideleToAdele, AutomorphicRepresentationsGL.aI]) (funext fun w => by simp [ideleToAdele, AutomorphicRepresentationsGL.aI])) rfl

theorem iE_aI_eq_aI (t : ℝ) : iE E (AutomorphicRepresentationsGL.aI t) = AutomorphicRepresentationsGL.aI t := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [vI_iE_eq_adeleMap_vI, ideleComponents_expIdele, ideleComponents_expIdele, RankinSelbergTheory.AsC.A_ap]
  simp [E.R_smul])

def qn (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : ℝ := AutomorphicRepresentationsGL.abI (iE E x) / AutomorphicRepresentationsGL.abI x ^ 2

theorem normQuotient_pos (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : 0 < qn E x := div_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) (pow_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) 2)

theorem qn_map_mul (x y : AutomorphicRepresentationsGL.IdeleGroup₃ K) : qn E (x * y) = qn E x * qn E y := by
  simp only [qn, map_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃]; rw [mul_pow, mul_div_mul_comm]

theorem qn_map_pow (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℕ) : qn E (x ^ m) = qn E x ^ m := by
  induction m with
  | zero => simp [qn, AutomorphicRepresentationsGL.ideleNorm_one₂]
  | succ m ih => rw [pow_succ, qn_map_mul, ih, pow_succ]

theorem qn_map_inv (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : qn E x⁻¹ = (qn E x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← qn_map_mul, inv_mul_cancel]; simp [qn, AutomorphicRepresentationsGL.ideleNorm_one₂])

theorem continuous_qn₂ : Continuous (qn E) :=
  (AutomorphicRepresentationsGL.continuous_ideleNorm₃.comp (continuous_ideleEmbedding E)).div (AutomorphicRepresentationsGL.continuous_ideleNorm₃.pow 2) fun x => (pow_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) 2).ne'

theorem qn_ratI_eq_one (a : Kˣ) : qn E (AutomorphicRepresentationsGL.principalIdele₂ K a) = 1 := by simp [qn, iE_ratI_eq_ratI_map, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]

theorem qn_aI_eq_one (t : ℝ) : qn E (AutomorphicRepresentationsGL.aI t) = 1 := by
  rw [qn, iE_aI_eq_aI, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, E.dk, ← Real.exp_nat_mul, div_eq_one_iff_eq (Real.exp_pos _).ne']
  congr 1; push_cast; ring

theorem exists_forall_qn_le : ∃ B, ∀ x : AutomorphicRepresentationsGL.IdeleGroup₃ K, qn E x ≤ B := by
  obtain ⟨C, hC, -, h⟩ := AutomorphicRepresentationsGL.idele1_cpt (K := K)
  obtain ⟨B, hB⟩ := hC.bddAbove_image (continuous_qn₂ E).continuousOn
  refine ⟨B, fun x => ?_⟩
  have d : (AutomorphicRepresentationsGL.dK K : ℝ) ≠ 0 := by exact_mod_cast (AutomorphicRepresentationsGL.dK_pos (K := K)).ne'
  set t := Real.log (AutomorphicRepresentationsGL.abI x) / AutomorphicRepresentationsGL.dK K with ht
  have e1 : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.aI (-t) * x : AutomorphicRepresentationsGL.IdeleGroup₃ K) = 1 := by
    rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, mul_neg, ht, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _),
      inv_mul_cancel₀ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']
  obtain ⟨q, hq⟩ := h _ e1
  have := hB ⟨_, hq, rfl⟩
  rwa [qn_map_mul, qn_map_mul, qn_ratI_eq_one, qn_aI_eq_one, one_mul, one_mul] at this

theorem qn_eq_one₂ (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : qn E x = 1 := by
  obtain ⟨B, hB⟩ := exists_forall_qn_le E
  have key : ∀ y : AutomorphicRepresentationsGL.IdeleGroup₃ K, qn E y ≤ 1 := fun y => by
    by_contra hy
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (not_le.1 hy)
    exact absurd (hB (y ^ m)) (by rw [qn_map_pow]; exact not_le.2 hm)
  refine le_antisymm (key x) ?_
  have := key x⁻¹
  rw [qn_map_inv] at this
  exact (inv_le_one₀ (normQuotient_pos E x)).1 this

theorem idelicNorm_ideleEmbedding (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : AutomorphicRepresentationsGL.abI (iE E x) = AutomorphicRepresentationsGL.abI x ^ 2 := by
  have := qn_eq_one₂ E x
  rwa [qn, div_eq_one_iff_eq (pow_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) 2).ne'] at this

theorem adelicDet_embedding {n : ℕ} (g : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.adelicDet (E.ι g) = iE E (AutomorphicRepresentationsGL.adelicDet g) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [vI_iE_eq_adeleMap_vI, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, RankinSelbergTheory.AsC.jG_iota_eq_map]
  exact (RingHom.map_det E.A _).symm)

theorem idelicNorm_adelicDet_embedding {n : ℕ} (g : AutomorphicRepresentationsGL.GA K (Fin n)) : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (E.ι g)) = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) ^ 2 := by
  rw [adelicDet_embedding, idelicNorm_ideleEmbedding]

end norm
end ArtinGaloisProofs.ConjugationFixedRationalPoints
