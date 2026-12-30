import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.MirabolicFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.InducedVectors
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalZetaIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KirillovVectorExistence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem mir_of_mem_Pr {g : x.G (m + 1)} (hg : g ∈ (MirabolicSet (m + 1) : Set (x.G (m + 1)))) : IsMirabolic₂ g := by
  intro i
  rw [hg (Fin.last m) i (by simp)]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem mir_of_mem_UTs {w : x.G (m + 1)} (hw : w ∈ (UTs (m + 1) : Set (x.G (m + 1)))) : IsMirabolic₂ w := by
  intro i
  by_cases h : i = Fin.last m
  · subst h; rw [if_pos rfl]; exact hw.2 _
  · rw [if_neg h]
    exact hw.1 (show id i < id (Fin.last m) from lt_of_le_of_ne (Fin.le_last i) h)

theorem norm_uniformizer_pow₂ (D : LocalCorrespondence.Ms x) (l : ℕ) : ‖(D.ϖ : x.K) ^ l‖ = (SymplecticTransfer.qv x.v)⁻¹ ^ l := by
  have := norm_uniformizer_zpow_eq_inv_zpow D (l : ℤ)
  rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val] at this
  exact this

theorem mem_principalCongruenceSubgroup_of_inKm₂ (D : LocalCorrespondence.Ms x) {l : ℕ} (hl : 0 < l) {X : IntegralLocalMatrix x m} {g : x.G m} (hg : InCongruenceSubgroup₂ D.ϖ l X g) :
    g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l := by
  refine (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hl).2 fun i j => ?_
  unfold InCongruenceSubgroup₂ at hg
  rw [hg, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_uniformizer_pow₂, Matrix.map_apply]
  have hX : ‖((X i j : x.v.adicCompletionIntegers x.F) : x.K)‖ ≤ 1 := ArtinGaloisProofs.TorusConjugationUnipotent.norm_O (X i j)
  have h0 : 0 ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ _).le) _
  calc (SymplecticTransfer.qv x.v)⁻¹ ^ l * ‖((X i j : x.v.adicCompletionIntegers x.F) : x.K)‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l * 1 :=
        mul_le_mul_of_nonneg_left hX h0
    _ = _ := mul_one _

theorem exists_inKm_of_norm_sub_one_le (D : LocalCorrespondence.Ms x) (l : ℕ) {b : x.G m} (hb : ∀ i j, ‖(b.val - 1) i j‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l) :
    ∃ X : IntegralLocalMatrix x m, InCongruenceSubgroup₂ D.ϖ l X b := by
  have hq : 0 < (SymplecticTransfer.qv x.v)⁻¹ ^ l := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) _
  have hne : ((D.ϖ : x.K) ^ l) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  set E : Matrix (Fin m) (Fin m) x.K := ((D.ϖ : x.K) ^ l)⁻¹ • (b.val - 1) with hE
  have hEb : ∀ i j, ‖E i j‖ ≤ 1 := fun i j => by
    rw [hE, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_uniformizer_pow₂]
    rw [inv_mul_le_iff₀ hq, mul_one]; exact hb i j
  refine ⟨ArtinGaloisProofs.TorusConjugationUnipotent.lift E hEb, ?_⟩
  unfold InCongruenceSubgroup₂
  rw [ArtinGaloisProofs.TorusConjugationUnipotent.lift_map, hE, smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]

end ArtinGaloisProofs.KirillovVectorExistence
