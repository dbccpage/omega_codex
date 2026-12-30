import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.HeckeCosetProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GT
namespace HeckeCosetRepresentation
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det)
open AdelicSymplecticBasics (Pl Fv)
open HeckeCosetMatrices (al int2)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} [Fintype ι]
def w (A : Type) [CommRing A] : G2 A :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem w_mem : w (Fv K v) ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨int2 (by simp) (by simp) (by simp) (by simp), by simp [w, det_fin_two]⟩
theorem swap (ϖ : (Fv K v)ˣ) : diag 1 ϖ = w (Fv K v) * diag ϖ 1 * w (Fv K v) := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w, diag, Matrix.mul_apply, Fin.sum_univ_two])
theorem coset {ϖ : (Fv K v)ˣ} {b : ι → Fv K v} (hb : Reps b) (hϖ : Unif ϖ) (g : G2 (Fv K v)) :
    (∃ k ∈ IntegralGLSubgroup v (Fin 2), ∃ k' ∈ IntegralGLSubgroup v (Fin 2), g = k * diag ϖ 1 * k') ↔
      ∃ o, (al ϖ b o)⁻¹ * g ∈ IntegralGLSubgroup v (Fin 2) := by
  constructor
  · rintro ⟨k, hk, k', hk', rfl⟩
    have hd : (diag ϖ 1 : G2 (Fv K v)).val = !![(ϖ : Fv K v), 0; 0, 1] := by simp [diag]
    have k1 := mem_integralGL_iff_norm_det.1 hk
    have k2 := mem_integralGL_iff_norm_det.1 hk'
    refine HeckeCosetMatrices.cex hb hϖ _ ?_ ?_
    · rw [Units.val_mul, Units.val_mul, hd]
      exact (k1.1.mul (int2 hϖ.1.le (by simp) (by simp) (by simp))).mul k2.1
    · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, k1.2, k2.2, hd]
      simp [det_fin_two]
  · rintro ⟨o, ho⟩
    cases o with
    | none =>
      refine ⟨w _, w_mem, w _ * ((al ϖ b none)⁻¹ * g), mul_mem w_mem ho, ?_⟩
      have e : al ϖ b none = w (Fv K v) * diag ϖ 1 * w (Fv K v) := swap ϖ
      rw [e]; group
    | some i =>
      refine ⟨n (b i), Loc.n_mem_K (hb.1 i), _, ho, ?_⟩
      have e : al ϖ b (some i) = n (b i) * diag ϖ 1 := rfl
      rw [e]; group
end HeckeCosetRepresentation
theorem sanCoset : HeckeCosetRepresentatives := fun F _ _ v => by
  have : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  refine ⟨⟨SymplecticTransfer.unif v, (Loc.unif_iff' _).1 ((Loc.unif_iff _).2 (SymplecticTransfer.norm_unif v))⟩, fun ϖ hϖ => ?_⟩
  have hu : Unif ϖ := (Loc.unif_iff' ϖ).2 hϖ
  have hK : ∀ k, k ∈ (GeneralLinearGroup.map (n := Fin 2) (v.adicCompletionIntegers F).subtype).range ↔
      k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := fun k => (Loc.mem_K k).symm
  intro K r g
  simp only [K, hK]
  exact ⟨HeckeCosetRepresentation.coset Loc.quot_reps hu g, fun i j h => HeckeCosetMatrices.eq_of_heckeMatrix_coset_eq Loc.quot_reps hu h⟩
end GT
