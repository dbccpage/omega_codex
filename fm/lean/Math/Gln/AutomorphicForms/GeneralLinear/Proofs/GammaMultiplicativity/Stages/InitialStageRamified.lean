import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.FactorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.Strong
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.CompactBoxes
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.InitialStageRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem commute_localEmbedding_of_component_one (C : AdelicGLComponentProperties k n) {y₀ : G k n} (h0 : gv v y₀ = 1) (u : GL (Fin n) (v.adicCompletion k)) : y₀ * finitePlaceEmbedding v u = finitePlaceEmbedding v u * y₀ := by
  refine C.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (C.jF v u).1, mul_one, one_mul]
  · rw [map_mul, map_mul]
    by_cases e : w = v
    · subst e; rw [h0, mul_one, one_mul]
    · rw [(C.jF v u).2.2 w e, mul_one, one_mul]

theorem zs1 {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : IsUnipotentTrivialColumns₂ (0 + 1) y := by
  refine ⟨h, fun a b hb hab => ?_⟩
  have : b ≤ a := by rw [Fin.le_def]; omega
  rw [h a b this, if_neg hab]

theorem level_of_relations {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} {t' : v.adicCompletion k}
    (rel : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m F = 0) (hφ : HasLevelAlong v (finitePlaceEmbedding v) t' φ) : HasLevelAlong v (MonoidHom.id _) t' F := by
  intro κ hκ g
  have key : ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (g : H),
      (Finsupp.single κ (1 : ℂ) - Finsupp.single 1 1).sum (fun y a => a * Φ (g * j y)) = Φ (g * j κ) - Φ g := by
    intro H _ j Φ g
    rw [Finsupp.sum_sub_index (fun _ _ _ => by ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_one, mul_one, one_mul, one_mul]
  have h1 := rel (Finsupp.single κ (1 : ℂ) - Finsupp.single 1 1) (by
    funext h
    unfold aJ act
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring), key _ (finitePlaceEmbedding v) φ h, hφ κ hκ h, sub_self]; rfl)
  have h2 := congrFun h1 g
  have h3 := key _ (MonoidHom.id _) F g
  unfold act at h2
  simp only [MonoidHom.id_apply] at h3 ⊢
  rw [h2] at h3
  exact (sub_eq_zero.1 h3.symm)

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → ClassAdmissibility.ClassRightTranslate → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalZetaFunction.LevelIffLocalLevel → SeriesScalarsTransferByRelations → ExistsRamifiedInitialStage := by
  intro _ hbas hcmp _ _ _ hco2 hco4 _ hcoL hlevj hser k _ _ _ _ v μ _ ϖ t f φ c₀ hLab hCl hGs
  have C := hcmp k f.n
  have hbox := GeneralLinearForms.Proofs₂.AdeleCompactBoxes.main hbas
  have hsa := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.main hbas hbox
  have hmu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main hbas hbox hsa
  have havg := GeneralLinearForms.Proofs₂.AdelicAverages.main hbas hbox hsa hmu
  have hcusp := GeneralLinearForms.Proofs₂.AdelicCuspForms.main hsa hmu havg
  obtain ⟨hcf, -, M', -, hLev'⟩ := id hCl
  obtain ⟨B, hB⟩ := hcf.bdd
  have hinv : IsInvariantRationalUnipotentFromRow f.n φ := fun γ g _ => hcf.inv γ g
  have hW : co (1 : k) 0 φ ≠ 0 := (hco4 k f.n 1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont B hB) one_ne_zero ((hcusp k f.n φ).1 hcf)).2
    (fun h => hcf.ne (by have := congrArg (fun F : AdelicBoundedContinuous k f.n => (F : G k f.n → ℂ)) h; exact this))
  have hty : ∀ y g, IsUnipotentTrivialColumns₂ (0 + 1) y → co (1 : k) 0 φ (y * g) = psi (algebraMap k _ (1 : k) * sup 0 y) * co (1 : k) 0 φ g :=
    (hco2 k f.n 1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hcf.cont B hB) hinv 0).2.1
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hW
  set y₀ : G k f.n := y * finitePlaceEmbedding v (gv v y)⁻¹ with hy₀
  have h0 : gv v y₀ = 1 := by rw [hy₀, map_mul, (C.jF v _).2.1, mul_inv_cancel]
  have rel : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, aJ v m φ = 0 → act m (fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v x)) = 0 := by
    intro m hm
    funext g
    have ea : ∀ Φ : G k f.n → ℂ, ∀ h, act (m.mapDomain (finitePlaceEmbedding v)) Φ h = m.sum (fun x a => a * Φ (h * finitePlaceEmbedding v x)) := fun Φ h => by
      unfold act
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    have e1 : act (m.mapDomain (finitePlaceEmbedding v)) φ = act 0 φ := by
      have : act (m.mapDomain (finitePlaceEmbedding v)) φ = 0 := hm
      rw [this]; funext h; simp [act]
    have e2 := hcoL k f.n 1 0 (m.mapDomain (finitePlaceEmbedding v)) φ hcf.cont
    rw [e1, hcoL k f.n 1 0 0 φ hcf.cont] at e2
    have e3 := congrFun e2 (y₀ * finitePlaceEmbedding v g)
    rw [ea] at e3
    show m.sum (fun x a => a * co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (g * x))) = 0
    simp only [map_mul, ← mul_assoc]
    rw [← e3]; simp [act]
  have hLv : Lev {v} M' φ := fun y g hy => hLev' y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hLj := (hlevj k v f.n M' _).1 hLv
  have ht' : pv v M'.val ≠ 0 := (M'.isUnit.map (pv v)).ne_zero
  refine ⟨fun x => co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v x), ⟨rfl, by simp, fun u g hu => ?_, fun τ g hτ => ?_, _, ht', level_of_relations rel hLj⟩, fun h => ?_, rel,
    hser k v μ ϖ t f.n φ _ c₀ _ hLab ht' hLj rel hGs, fun η => ⟨1, 0, one_ne_zero, by simp⟩⟩
  · show co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (u * g)) = _ * co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v g)
    rw [map_mul, ← mul_assoc, commute_localEmbedding_of_component_one C h0, mul_assoc, hty _ _ (zs1 (GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent.unipotent_localEmbedding v u hu)), map_one, one_mul, GeneralLinearForms.Proofs₂.LocalEmbeddingUnipotent.superdiagonal_localEmbedding]
  · have e : τ = fun _ => 1 := funext fun j => hτ j (Nat.zero_le _)
    have e1 : dg (fun _ : Fin f.n => (1 : (v.adicCompletion k)ˣ)) = 1 := Units.ext (by simp [dg])
    rw [e, e1, one_mul]
    simp [chL, chX, chU]
  · have := congrFun h (gv v y)
    apply hy
    have e : co (1 : k) 0 φ (y₀ * finitePlaceEmbedding v (gv v y)) = 0 := this
    rwa [hy₀, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at e

end GeneralLinearForms.Proofs₂.InitialStageRamified
