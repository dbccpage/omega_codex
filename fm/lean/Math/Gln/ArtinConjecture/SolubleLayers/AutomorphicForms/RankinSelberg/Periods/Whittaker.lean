import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.PureTensors
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.LocalModel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

variable {a : Lˣ} {φ : G L (n + 1) → ℂ} {f : ArchimedeanGL₃ L (n + 1) → ℂ} {W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ}

theorem Pure.toNorm (h : Pure a φ f W) : Norm.Pure (χa a) φ f W := ⟨RankinSelbergTheory.AsC.ps_a a, Norm.cuspFunction_of_cb h.cb, h.cb.ne, h.ae, h.wk⟩

theorem globalCharacter_superdiagonalSum_local (w : Pl L) (u : GLv (Fin n) w) : χa a (SymplecticTransfer.supA (LocalHarmonicAnalysis.FlathNumberField.jG (finitePlaceEmbeddingGL w u)).val) = ψd a w (SymplecticTransfer.supA u.val) := by
  have h1 : (SymplecticTransfer.supA (LocalHarmonicAnalysis.FlathNumberField.jG (finitePlaceEmbeddingGL w u)).val).1 = 0 := Prod.ext
    (funext fun v => (SymplecticTransfer.superdiagonalSum_map₂ (f := LocalHarmonicAnalysis.FlathNumberField.eR v) _).symm.trans (by simp : SymplecticTransfer.supA (1 : Matrix (Fin n) (Fin n) ℝ) = 0))
    (funext fun v => (SymplecticTransfer.superdiagonalSum_map₂ (f := LocalHarmonicAnalysis.FlathNumberField.eC v) _).symm.trans (by simp : SymplecticTransfer.supA (1 : Matrix (Fin n) (Fin n) ℂ) = 0))
  have h2 (v) : AutomorphicRepresentationsGL.ev v (SymplecticTransfer.supA (LocalHarmonicAnalysis.FlathNumberField.jG (finitePlaceEmbeddingGL w u)).val).2 = SymplecticTransfer.supA (Loc.cp v (finitePlaceEmbeddingGL w u).2).val := (SymplecticTransfer.superdiagonalSum_map₂ (f := (AutomorphicRepresentationsGL.ev v).comp (.snd _ _)) (LocalHarmonicAnalysis.FlathNumberField.jG (finitePlaceEmbeddingGL w u)).val).symm
  have : (LocalHarmonicAnalysis.FlathNumberField.φK L a * SymplecticTransfer.supA (LocalHarmonicAnalysis.FlathNumberField.jG (finitePlaceEmbeddingGL w u)).val).2 = AutomorphicRepresentationsGL.upd w 0 (algebraMap L (Fv L w) a * SymplecticTransfer.supA u.val) := AutomorphicRepresentationsGL.ext_ev fun v => by
    rw [Prod.snd_mul, map_mul, h2]
    obtain rfl | ne := eq_or_ne v w
    · rw [Loc.cp_jF_snd, AutomorphicRepresentationsGL.ev_update_self]; rfl
    · rw [Loc.localComponent_finiteEmbedding_of_ne₂ ne, AutomorphicRepresentationsGL.ev_update_ne ne]; simp
  rw [χa, AddChar.mulShift_apply, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, this, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update, Prod.fst_mul, h1]; simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, ψd]

theorem Pure.ne (h : Pure a φ f W) (w) : W w ≠ 0 := fun z => h.toNorm.exists_ne.elim fun g ne => ne (by simp [Norm.productWhittaker_eq_rest_mul h.ae w, z])

theorem Pure.lev (h : Pure a φ f W) : ∃ U : Subgroup (GF L (n + 1)), IsOpen (U : Set (GF L (n + 1))) ∧ RankinSelbergTheory.Fix U φ := h.toNorm.exists_fix fun w =>
  let ⟨j, le⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((h.smooth w).mem_nhds (by simp)); ⟨j + 1, j.succ_pos, fun _ m => le _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti j.le_succ m)⟩

theorem Pure.factor_mem_whittakerModel_of_pure (h : Pure a φ f W) {π : Cusp L (Fin (n + 1))} (u : π.Unitary) (hπ : φ ∈ π.1) (w) : W w ∈ Wh (π.loc w) (ψd a w) := by
  obtain ⟨U, o, fix⟩ := h.lev
  obtain ⟨c, g, e⟩ := h.toNorm.fin_eq w
  have c1 : Continuous (ψd a w) := ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w).comp (continuous_const_mul (algebraMap L (Fv L w) a))).congr fun _ => (AddChar.mulShift_apply ..).symm
  have c2 : ψd a w ≠ 1 := by rw [ψd]; exact AddChar.IsPrimitive.of_ne_one (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w) ((map_ne_zero _).2 a.ne_zero)
  have sm : ∀ᶠ k : GLv (Fin (n + 1)) w in 𝓝 1, SymplecticTransfer.rt (finitePlaceEmbeddingGL w k) φ = φ := by
    filter_upwards [(o.preimage (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (n := n + 1) w).snd).mem_nhds (x := 1) (by simp)] with k m
    exact funext (fix (finitePlaceEmbeddingGL w k).2 m)
  suffices ∃ l : π.1 →ₗ[ℂ] ℂ, ∀ F, l F = c * PartialWhittakerCoefficient (χa a) 1 F.1 g by
    obtain ⟨l, hl⟩ := this
    exact WhittakerModels.XArch.mem_whittakerModel_of_equivariant n.succ_pos u c1 c2 hπ sm l (fun y => by rw [hl, WhittakerModels.partialWhittakerCoefficient_rightTranslate₂]; simpa only [map_one, one_mul] using e 1 y)
      fun x hx y => by rw [h.toNorm.unip w hx, globalCharacter_superdiagonalSum_local]
  refine ⟨⟨⟨fun F => c * PartialWhittakerCoefficient (χa a) 1 F.1 g, fun F F' => ?_⟩, fun t F => ?_⟩, fun _ => rfl⟩
  · simp only [PartialWhittakerCoefficient, Submodule.coe_add, Pi.add_apply, add_mul]
    rw [integral_add (Norm.integrableOn_whittaker_integrand h.toNorm.ps (π.cont F.2) g) (Norm.integrableOn_whittaker_integrand h.toNorm.ps (π.cont F'.2) g), mul_add]
  · simp only [PartialWhittakerCoefficient, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]; exact mul_left_comm ..

end ArtinSoluble.X.A12.Per
