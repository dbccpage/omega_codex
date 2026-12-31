import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.GL2

open NumberField RamanujanSelberg Matrix Matrix.GeneralLinearGroup
open RankTwoForms.Statement (diagonalGL)
open Automorphic.Existence (coset coset_inj)

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top

namespace RankTwoSatakeParameters
def p0 : Blk 2 1 := ⟨(0, 1), by decide⟩
instance : Unique (Blk 2 1) := ⟨⟨p0⟩, by decide⟩

section
variable {A : Type} [CommRing A]
theorem uni_eq (x : Blk 2 1 → A) : uni x = upperRightHom (x p0) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [uni, blk, p0]
theorem dia_one_eq_diagonalGL (t : Aˣ) : (blockScalarDiagonal 1 t : GL (Fin 2) A) = diagonalGL t 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal, diagonalGL]
theorem dia_two_eq_diagonalGL (t : Aˣ) : (blockScalarDiagonal 2 t : GL (Fin 2) A) = diagonalGL t t := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal, diagonalGL]
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ϖ : (v.adicCompletion K)ˣ} {φ : G K 2 → ℂ}

theorem heckeOperatorU_eq_finsum (g : G K 2) : opU v ϖ φ g =
    ∑ᶠ b : 𝓞 K ⧸ v.asIdeal, φ (g * finitePlaceEmbedding v (upperRightHom (algebraMap (𝓞 K) _ b.out) * diagonalGL ϖ 1)) := by
  rw [← finsum_comp_equiv (Equiv.funUnique (Blk 2 1) _), opU]
  exact finsum_congr fun b => by rw [uni_eq, dia_one_eq_diagonalGL]; rfl

theorem hecke_eq (h : Unif v ϖ) (hφ : ∀ k ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G K 2) :
    hecke v (blockScalarDiagonal 1 ϖ) φ g = opU v ϖ φ g + opV v ϖ φ g := by
  have hn : ‖ϖ.val‖ = (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ := (((adelic_analysis_basis_statement K).nrm v ϖ.val).2.1 1).1 h |>.trans (zpow_neg_one _)
  have e : (RamanujanBound.Statement.heckeMatrix ϖ 1 : GL (Fin 2) _) = blockScalarDiagonal 1 ϖ :=
    Units.ext (congrArg diagonal (funext fun a => apply_ite Units.val _ _ _))
  have o : MulAction.orbit (KO v 2) ((blockScalarDiagonal 1 ϖ : GL (Fin 2) _) : _ ⧸ KO v 2) = Set.range fun i => ((coset ϖ i : GL (Fin 2) _) : _ ⧸ KO v 2) := by
    rw [← e]; exact RamanujanBound.Cusp.Spectrum.orbit_eq hn
  have inj : Function.Injective fun i => ((coset ϖ i : GL (Fin 2) _) : _ ⧸ KO v 2) := fun i j c =>
    coset_inj hn (by rw [RamanujanBound.Cusp.Spectrum.localLevel_top]; exact QuotientGroup.eq.1 c)
  have out (x : GL (Fin 2) (v.adicCompletion K)) : φ (g * finitePlaceEmbedding v (x : _ ⧸ KO v 2).out) = φ (g * finitePlaceEmbedding v x) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KO v 2) x
    rw [hk, map_mul, ← mul_assoc, hφ _ k.2]
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  rw [hecke, o, finsum_mem_range inj, finsum_option (Set.toFinite _), add_comm, heckeOperatorU_eq_finsum]
  simp only [out]
  rfl
end RankTwoSatakeParameters

theorem s_cos (K : Type) [Field K] [NumberField K] : St_cos K := by
  intro v φ α β
  have pl := (s_Ve_uniformiserAndDetCompatibility K 2 v).2.2.2.2.2 φ
  have e1 : ({α, β} : Multiset ℂ).esymm 1 = α + β := by simp [Multiset.esymm, Multiset.powersetCard_one, add_comm]
  have e2 : ({α, β} : Multiset ℂ).esymm 2 = α * β := by simp [Multiset.esymm, Multiset.powersetCard_one]
  have e0 : ({α, β} : Multiset ℂ).esymm 0 = 1 := by simp [Multiset.esymm]
  refine ⟨fun h => ⟨h.2.1, fun ϖ hϖ g => ⟨?_, ?_⟩⟩, fun h => ⟨rfl, h.1, fun ϖ hϖ i hi g => ?_⟩⟩
  · rw [← RankTwoSatakeParameters.hecke_eq hϖ h.2.1, h.2.2 ϖ hϖ 1 one_le_two, e1]; simp [q]
  · rw [← (pl ϖ h.2.1 g).1, h.2.2 ϖ hϖ 2 le_rfl, e2]; simp
  · interval_cases i
    · rw [(pl ϖ h.1 g).2, e0]; simp
    · rw [RankTwoSatakeParameters.hecke_eq hϖ h.1, (h.2 ϖ hϖ g).1, e1]; simp [q]
    · rw [(pl ϖ h.1 g).1, (h.2 ϖ hϖ g).2, e2]; simp

end GeneralLinearForms.Examples₂
