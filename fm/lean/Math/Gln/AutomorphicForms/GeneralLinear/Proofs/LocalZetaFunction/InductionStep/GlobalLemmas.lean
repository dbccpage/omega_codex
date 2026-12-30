import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalSections.FactorSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.EisensteinLinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.SuperdiagonalMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.UnramifiedTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.WhittakerSectionFactorization (off adeleAwayFromPlace component_offPlace_self component_offPlace_of_ne infinitePart_offPlace off_v off_mul)
open GeneralLinearForms.Proofs₂.InductionStepUnfolding (localAction_eq_sum)
open GeneralLinearForms.Proofs₂.WhittakerSuperdiagonal (sup_map)
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_add)
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem lev_tr (hlj : LevelIffLocalLevel) (hk : CongruenceSubgroupConjugate) (M : (Ad k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ t : v.adicCompletion k, t ≠ 0 ∧ ∀ F : G k n → ℂ, Lev Set.univ M F → HasLevelAlong v (finitePlaceEmbedding v) t (fun h => F (h * finitePlaceEmbedding v g)) := by
  have h0 : pv v M.val ≠ 0 := (Units.map (pv v).toMonoidHom M).ne_zero
  obtain ⟨t, ht, -, hc⟩ := hk k v n (pv v M.val) g⁻¹ h0
  refine ⟨t, ht, fun F hF κ hκ h => ?_⟩
  have h1 : Lev {v} M F := fun y g hy => hF y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have h2 := (hlj k v n M F).1 h1 _ (hc κ hκ) (h * finitePlaceEmbedding v g)
  show F (h * finitePlaceEmbedding v κ * finitePlaceEmbedding v g) = F (h * finitePlaceEmbedding v g)
  rw [← h2, inv_inv, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  congr 3; group

def TranslatedWeightedSum (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (σ : GL (Fin n) (v.adicCompletion k) → ℂ) (g x : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  ∑ y ∈ m.support, m y * σ (x * y * g)

theorem aJ_translate_eq_Tg_gv_mul (hc : AdelicGLComponentProperties k n) {FW : G k n → ℂ} {σ : GL (Fin n) (v.adicCompletion k) → ℂ} {s' : G k n → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h)
    (hF : ∀ h, FW h = σ (gv v h) * s' h) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin n) (v.adicCompletion k)) (h : G k n) :
    aJ v m (fun h => FW (h * finitePlaceEmbedding v g)) h = TranslatedWeightedSum m σ g (gv v h) * s' h := by
  rw [localAction_eq_sum, TranslatedWeightedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hF, hs, hs, map_mul, map_mul, (hc.jF v _).2.1, (hc.jF v _).2.1]; ring

theorem aJ_translate_off_mul_jFin_eq_Tg_mul (hc : AdelicGLComponentProperties k n) {FW : G k n → ℂ} {σ : GL (Fin n) (v.adicCompletion k) → ℂ} {s' : G k n → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h)
    (hF : ∀ h, FW h = σ (gv v h) * s' h) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin n) (v.adicCompletion k)) (h₀ : G k n) (x : GL (Fin n) (v.adicCompletion k)) :
    aJ v m (fun h => FW (h * finitePlaceEmbedding v g)) (off v h₀ * finitePlaceEmbedding v x) = TranslatedWeightedSum m σ g x * s' h₀ := by
  rw [aJ_translate_eq_Tg_gv_mul hc hs hF, hs, off, hs, ← off, map_mul, off_v hc, (hc.jF v _).2.1, one_mul]

theorem Lj_Tg_of_Lj_aJ_translate (hc : AdelicGLComponentProperties k n) {FW : G k n → ℂ} {σ : GL (Fin n) (v.adicCompletion k) → ℂ} {s' : G k n → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h)
    (hF : ∀ h, FW h = σ (gv v h) * s' h) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin n) (v.adicCompletion k)) {h₀ : G k n} (h0 : s' h₀ ≠ 0)
    {t : v.adicCompletion k} (hL : HasLevelAlong v (finitePlaceEmbedding v) t (aJ v m (fun h => FW (h * finitePlaceEmbedding v g)))) : HasLevelAlong v (MonoidHom.id _) t (TranslatedWeightedSum m σ g) := by
  intro κ hκ x
  apply mul_right_cancel₀ h0
  show TranslatedWeightedSum m σ g (x * κ) * _ = _
  rw [← aJ_translate_off_mul_jFin_eq_Tg_mul hc hs hF, ← aJ_translate_off_mul_jFin_eq_Tg_mul hc hs hF, map_mul, ← mul_assoc, hL κ hκ]

theorem Tg_eq_zero_of_Nst (hc : AdelicGLComponentProperties k (n + 1)) {FW : G k (n + 1) → ℂ} {σ : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ} {s' : G k (n + 1) → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h)
    (hF : ∀ h, FW h = σ (gv v h) * s' h) (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin (n + 1)) (v.adicCompletion k)) {h₀ : G k (n + 1)} (h0 : s' h₀ ≠ 0)
    {ε : ℝ} (hV : ∀ h, Nst 1 ε (gv v h) → aJ v m (fun h => FW (h * finitePlaceEmbedding v g)) h = 0) (x : GL (Fin (n + 1)) (v.adicCompletion k)) (hx : Nst 1 ε x) : TranslatedWeightedSum m σ g x = 0 := by
  have := aJ_translate_off_mul_jFin_eq_Tg_mul hc hs hF m g h₀ x
  rw [hV _ (by rw [map_mul, off_v hc, (hc.jF v _).2.1, one_mul]; exact hx)] at this
  exact (mul_eq_zero.1 this.symm).resolve_right h0

theorem comm_v (hc : AdelicGLComponentProperties k n) {y : G k n} (hy : gv v y = 1) (x : GL (Fin n) (v.adicCompletion k)) : finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v x := by
  apply hc.ext
  · rw [map_mul, map_mul, (hc.jF v _).1, one_mul, mul_one]
  · intro w
    by_cases hw : w = v
    · subst hw; rw [map_mul, map_mul, hy, one_mul, mul_one]
    · rw [map_mul, map_mul, (hc.jF v _).2.2 w hw, one_mul, mul_one]

def CharacterTwistedSectionIntegrand (v : Pl k) (c : k) (s' : G k (i + 1) → ℂ) (y : G k (i + 1)) (X : Blk (i + 1) 1 → Ad k) : ℂ :=
  s' (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * adeleAwayFromPlace v (SymmetricFunctions.sup 0 (uni X : G k (i + 1)))))

theorem offFactor_add_local (hb : St_bas) (hc : St_cmp) (c : k) {s' : G k (i + 1) → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h) {y : G k (i + 1)} (hy : gv v y = 1)
    (X : Blk (i + 1) 1 → Ad k) (x : Blk (i + 1) 1 → v.adicCompletion k) : CharacterTwistedSectionIntegrand v c s' y (X + fun j => ev v (x j)) = CharacterTwistedSectionIntegrand v c s' y X := by
  unfold CharacterTwistedSectionIntegrand
  have e1 : wb i 1 * uni (X + fun j => ev v (x j)) * y = wb i 1 * uni X * y * finitePlaceEmbedding v (uni x) := by
    rw [uni_add, ← GeneralLinearForms.Proofs₂.SectionSatakeParameters.localEmbedding_unipotentBlock hb hc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, comm_v (hc k _) hy]
  have e2 : adeleAwayFromPlace v (SymmetricFunctions.sup 0 (uni (X + fun j => ev v (x j)) : G k (i + 1))) = adeleAwayFromPlace v (SymmetricFunctions.sup 0 (uni X : G k (i + 1))) := by
    apply (hb k).ext
    · rw [infinitePart_offPlace (hb k), infinitePart_offPlace (hb k), ← sup_map, ← sup_map, map_uni, map_uni]
      congr 2; funext p
      show pinf (X p + ev v (x p)) = pinf (X p)
      rw [map_add, ((hb k).ev v _).1, add_zero]
    · intro w
      by_cases hw : w = v
      · subst hw; rw [component_offPlace_self (hb k), component_offPlace_self (hb k)]
      · rw [component_offPlace_of_ne (hb k) hw, component_offPlace_of_ne (hb k) hw, ← sup_map, ← sup_map, map_uni, map_uni]
        congr 2; funext p
        show pv w (X p + ev v (x p)) = pv w (X p)
        rw [map_add, ((hb k).ev v _).2.2 w hw, add_zero]
  rw [e1, e2, hs]

theorem integrand (hp : St_psi) (hc : AdelicGLComponentProperties k (i + 1)) (c : k) {FW : G k (i + 1) → ℂ} {σ : GL (Fin (i + 1)) (v.adicCompletion k) → ℂ} {s' : G k (i + 1) → ℂ} (hs : ∀ x h, s' (h * finitePlaceEmbedding v x) = s' h)
    (hF : ∀ h, FW h = σ (gv v h) * s' h) (m : GL (Fin (i + 1)) (v.adicCompletion k) →₀ ℂ) (g : GL (Fin (i + 1)) (v.adicCompletion k)) {y : G k (i + 1)} (hy : gv v y = 1) (X : Blk (i + 1) 1 → Ad k) :
    aJ v m (fun h => FW (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * SymmetricFunctions.sup 0 (uni X : G k (i + 1)))) =
      th (TranslatedWeightedSum m σ g) (fun x => psi (algebraMap k _ c * ev v x)) (fun j => pv v (X j)) * CharacterTwistedSectionIntegrand v c s' y X := by
  rw [aJ_translate_eq_Tg_gv_mul hc hs hF]
  have e1 : gv v (wb i 1 * uni X * y) = wb i 1 * uni fun j => pv v (X j) := by
    rw [map_mul, hy, mul_one, map_mul]
    show GeneralLinearGroup.map (pv v) _ * GeneralLinearGroup.map (pv v) _ = _
    rw [map_blockWeyl, map_uni]; rfl
  have e2 : SymmetricFunctions.sup 0 (uni (fun j => pv v (X j)) : GL (Fin (i + 1)) (v.adicCompletion k)) = pv v (SymmetricFunctions.sup 0 (uni X : G k (i + 1))) := by
    rw [← sup_map, map_uni]; rfl
  have e3 : psi (algebraMap k _ c * SymmetricFunctions.sup 0 (uni X : G k (i + 1))) = psi (algebraMap k _ c * ev v (pv v (SymmetricFunctions.sup 0 (uni X : G k (i + 1))))) * psi (algebraMap k _ c * adeleAwayFromPlace v (SymmetricFunctions.sup 0 (uni X : G k (i + 1)))) := by
    rw [← (hp k).1, ← mul_add, adeleAwayFromPlace, add_sub_cancel]
  unfold th CharacterTwistedSectionIntegrand
  rw [e1, e2, e3, map_mul]; ring
end GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
