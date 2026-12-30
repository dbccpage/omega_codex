import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LatticeActionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem renameVarsAlgHom_cst {m n : ℕ} (hmn : m = n) (f : padicIntMvPowerSeries p n) :
    renameVarsAlgHom (finCongr hmn.symm) f = castVariables hmn f := by
  subst hmn
  unfold renameVarsAlgHom castVariables
  simp only [finCongr_refl, Equiv.coe_refl]
  exact rename_id_apply f

section Leaf

variable {e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))}
  {c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]} {up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])}
  {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

def leafActionMatrix (hg : S.g = 1 + e) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))) :
    padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p] :=
  reindexedMatrixFun (finCongr hg.symm) (fun σ => Matrix.of (latticeActionMatrixEntry p act σ))

theorem iwasawaEmbedding_eq_map_rename (hg : S.g = 1 + e) (f : padicIntMvPowerSeries p (1 + e)) :
    padicSeriesToLeafSeries hg f = MvPowerSeries.map S.ι (renameVarsAlgHom (finCongr hg.symm) f) := by
  rw [iwasawaEmbedding_eq_map_castVariables, renameVarsAlgHom_cst]

theorem act_X_eq_map_galoisSubstSeries (hHT : isHodgeTateLatticeAction p e act c0 up) (hB : isBaseBuiltFromLattice p e act c0 up S)
    (hM : isMultiplicativeGroupLeaf p S L Y) (hg : S.g = 1 + e) (σ : padicInertiaSubgroup p) (k : Fin S.g) :
    Y.act σ (X k) = MvPowerSeries.map S.ι (galoisSubstSeries p (leafActionMatrix hg act) σ k) := by
  obtain ⟨-, -, -, -, -, -, hh, -, hact, -, -⟩ := hB
  obtain ⟨hg', hua, hY, -, -⟩ := hM
  have hX : ∀ i : Fin S.h, Y.ua (Pi.single i 1) = groupLikeSeries hg hh (Pi.single i 1) := by
    intro i
    have h1 := hua (Fin.cast hg'.symm i)
    have h2 := groupLikeSeries_single (p := p) hg hh (Fin.cast hh i)
    have e1 : Fin.cast hg' (Fin.cast hg'.symm i) = i := Fin.ext rfl
    have e2 : Fin.cast hh.symm (Fin.cast hh i) = i := Fin.ext rfl
    have e3 : Fin.cast hg.symm (Fin.cast hh i) = Fin.cast hg'.symm i := Fin.ext rfl
    rw [e1] at h1
    rw [e2, e3] at h2
    rw [h1, h2]
  set w : padicRationalSpace p S.h := S.act σ (Pi.single (Fin.cast hg' k) 1) with hw
  have hwm : w ∈ S.lat 0 := by
    intro j
    simp only [pow_zero]
    exact S.act_lat σ _ (fun i => norm_single_one_le_one (p := p) _ i) j
  have hsing : (Pi.single (Fin.cast hg' k) (1 : ℚ_[p]) : padicRationalSpace p S.h) =
      (Pi.single (Fin.cast hg k) (1 : ℚ_[p]) : padicRationalSpace p (1 + e)) ∘ Fin.cast hh := by
    funext m
    simp only [Function.comp_apply, Pi.single_apply]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  have hwv : ∀ j : Fin (1 + e), w (Fin.cast hh.symm j) = act σ (Pi.single (Fin.cast hg k) 1) j := by
    intro j
    rw [hw, hsing, hact]
    simp only [Function.comp_apply]
    congr 1
  rw [hY σ k, ua_eq_groupLikeSeries hg hh Y hX hwm]
  unfold groupLikeSeries
  have hcrd : ∀ j : Fin (1 + e), latticeCoord w (Fin.cast hh.symm j) = latticeActionMatrixEntry p act σ (Fin.cast hg k) j := by
    intro j
    unfold latticeCoord latticeActionMatrixEntry
    rw [hwv j]
  simp only [hcrd]
  rw [iwasawaEmbedding_eq_map_rename, ← map_one (MvPowerSeries.map S.ι), ← map_sub, ← map_one (renameVarsAlgHom (finCongr hg.symm)),
    ← map_sub]
  congr 1
  have := renameVarsAlgHom_galoisSubstSeries (p := p) (finCongr hg.symm) (fun σ => Matrix.of (latticeActionMatrixEntry p act σ)) σ
    (Fin.cast hg k)
  rw [show (finCongr hg.symm) (Fin.cast hg k) = k from Fin.ext rfl] at this
  exact this

end Leaf

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
