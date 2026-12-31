import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.OpenSubgroups
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin')
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem invariant_of_forall_local_invariant {f : GK K n → ℂ} (hf : Fin' f) (S : Finset (Pl K))
    (hinv : ∀ v ∉ S, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f) :
    ∀ h ∈ Kf K (Fin n), (∀ v ∈ S, cp v h = 1) → ∀ g, f (g * ((1, h) : GK K n)) = f g := by
  obtain ⟨U, hU, hfix⟩ := hf.lev
  obtain ⟨SJ, hSJ⟩ := exists_finset_trivial_at_mem_open_subgroup hU
  have key : ∀ T : Finset (Pl K), ∀ h ∈ Kf K (Fin n), (∀ v ∈ S, cp v h = 1) → (∀ v ∈ SJ, v ∉ T → cp v h = 1) →
      ∀ g, f (g * ((1, h) : GK K n)) = f g := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun h hh h1 h2 g => hfix h (hSJ h hh fun v hv => h2 v hv (Finset.notMem_empty v)) g
    | insert v T hv ih =>
      intro h hh h1 h2 g
      by_cases hvS : v ∈ S
      · exact ih h hh h1 (fun w hw hwT => by
          by_cases e : w = v
          · exact e ▸ h1 v hvS
          · exact h2 w hw (by simp [e, hwT])) g
      set k := cp v h
      have hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (mem_Kf.1 hh) v
      have hx : (finitePlaceEmbeddingGL v k).2 ∈ Kf K (Fin n) := ((LocalHarmonicAnalysis.NumberFieldFlath.mem_KA' ).1 (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)).2
      set h' := h * ((finitePlaceEmbeddingGL v k).2)⁻¹
      have hh' : h' ∈ Kf K (Fin n) := (Kf K (Fin n)).mul_mem hh ((Kf K (Fin n)).inv_mem hx)
      have cpv : ∀ w, w ≠ v → cp w h' = cp w h := fun w e => by
        simp only [h', map_mul, map_inv, localComponent_finiteEmbedding_of_ne₂ e, inv_one, mul_one]
      have cpv' : cp v h' = 1 := by
        simp only [h', map_mul, map_inv]; rw [show cp v (finitePlaceEmbeddingGL v k).2 = k from cp_jF_snd v k, mul_inv_cancel]
      have e1 : g * ((1, h) : GK K n) = g * ((1, h') : GK K n) * finitePlaceEmbeddingGL v k := by
        rw [mul_assoc]; congr 1
        refine Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) ?_
        simp [h']
      rw [e1, show f (g * ((1, h') : GK K n) * finitePlaceEmbeddingGL v k) = rt (finitePlaceEmbeddingGL v k) f (g * ((1, h') : GK K n)) from rfl,
        hinv v hvS k hk]
      refine ih h' hh' (fun w hw => ?_) (fun w hw hwT => ?_) g
      · rw [cpv w (fun e => hvS (e ▸ hw)), h1 w hw]
      · by_cases e : w = v
        · exact e ▸ cpv'
        · rw [cpv w e]; exact h2 w hw (by simp [e, hwT])
  exact fun h hh h1 => key SJ h hh h1 fun v hv hn => absurd hv hn
end InducedModule.TypeSpaceFiniteDim
