import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.IdeleOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem placeCoord_mul (w : InfinitePlace k) (x y : EE k) : cz w (x * y) = cz w x * cz w y := by
  by_cases h : w.IsReal
  · simp [cz, h]
  · simp [cz, h]

theorem placeCoord_one (w : InfinitePlace k) : cz w (1 : EE k) = 1 := by
  by_cases h : w.IsReal
  · simp [cz, h]
  · simp [cz, h]

theorem placeCoord_unit_ne_zero (w : InfinitePlace k) (u : (EE k)ˣ) : cz w (u : EE k) ≠ 0 := by
  intro h
  have := placeCoord_mul w (u : EE k) (↑u⁻¹)
  rw [Units.mul_inv, placeCoord_one, h, zero_mul] at this
  exact zero_ne_one this.symm

theorem continuous_placeCoord (w : InfinitePlace k) : Continuous (cz w : EE k → ℂ) := by
  by_cases h : w.IsReal
  · have e : (cz w : EE k → ℂ) = fun x => ((x.1 ⟨w, h⟩ : ℝ) : ℂ) := funext fun x => dif_pos h
    rw [e]
    exact continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · have e : (cz w : EE k → ℂ) = fun x => x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩ :=
      funext fun x => dif_neg h
    rw [e]
    exact (continuous_apply _).comp continuous_snd

theorem archCharacter_mul (m : InfinitePlace k → ℕ) (x y : EE k) : om m (x * y) = om m x * om m y := by
  unfold om
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← mul_pow, placeCoord_mul, norm_mul, ofReal_mul, mul_div_mul_comm]

theorem archCharacter_one (m : InfinitePlace k → ℕ) : om m (1 : EE k) = 1 := by
  simp [om, placeCoord_one]

theorem norm_archCharacter_unit (m : InfinitePlace k → ℕ) (u : (EE k)ˣ) : ‖om m (u : EE k)‖ = 1 := by
  unfold om
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (placeCoord_unit_ne_zero w u)), one_pow]

theorem continuous_archCharacter_comp (m : InfinitePlace k → ℕ) {X : Type} [TopologicalSpace X] (F : X → EE k) (hF : Continuous F)
    (hu : ∀ x w, cz w (F x) ≠ 0) : Continuous fun x => om m (F x) := by
  unfold om
  refine continuous_finsetProd _ fun w _ => ?_
  refine Continuous.pow ?_ _
  exact ((continuous_placeCoord w).comp hF).div (continuous_ofReal.comp (continuous_norm.comp ((continuous_placeCoord w).comp hF)))
    fun x => ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu x w))

def ui (a : (Ad k)ˣ) : (EE k)ˣ := Units.map (pinf (k := k)).toMonoidHom a

theorem val_ui_eq_pinf (a : (Ad k)ˣ) : ((ui a : (EE k)ˣ) : EE k) = pinf (a : Ad k) := rfl

def D (v : Pl k) (t : (v.adicCompletion k)ˣ) : (Ad k)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)

theorem fst_jFin (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)) :
    ((GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1) : (Ad k)ˣ) : Ad k).1 = 1 := by
  simp [Matrix.det_unique, finitePlaceEmbedding, emb]
  exact show (1 : InfiniteAdeleRing k) + ((0 : InfiniteAdeleRing k) - 0) = 1 by simp

theorem pinf_D_eq_one (v : Pl k) (t : (v.adicCompletion k)ˣ) : pinf ((D v t : (Ad k)ˣ) : Ad k) = 1 := by
  show (InfiniteAdeleRing.ringEquiv_mixedSpace k) ((D v t : (Ad k)ˣ) : Ad k).1 = 1
  rw [D, fst_jFin, map_one]

theorem component_localIdele (v : Pl k) (t : (v.adicCompletion k)ˣ) : GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.cp v ((D v t : (Ad k)ˣ) : Ad k) = t := by
  rw [D, GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.cp_det_jFin_self]
  simp [blockScalarDiagonal]

theorem cp_D_eq_one_of_ne (v w : Pl k) (t : (v.adicCompletion k)ˣ) (hw : w ≠ v) :
    GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.cp w ((D v t : (Ad k)ˣ) : Ad k) = 1 :=
  GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.cp_det_jFin_of_ne v w _ hw

theorem ord_D (v : Pl k) (t : (v.adicCompletion k)ˣ) (j : ℤ) (ht : Valued.v (t : v.adicCompletion k) = WithZero.exp (-j)) :
    GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord v (D v t) = j := by
  rw [GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord, component_localIdele, ht, WithZero.log_exp, neg_neg]

theorem ord_eq_zero_of_component_eq_one (w : Pl k) (a : (Ad k)ˣ) (h : GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.cp w (a : Ad k) = 1) : GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord w a = 0 := by
  rw [GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord, h, map_one, WithZero.log_one, neg_zero]

theorem pinf_algebraMap_eq_mixedEmbedding (x : k) : pinf (algebraMap k (Ad k) x) = mixedEmbedding k x := by
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]; rfl

theorem ord_alg (v : Pl k) (y : kˣ) :
    GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord v (Units.map (algebraMap k (Ad k)).toMonoidHom y) = ConverseTheoremPreliminaries.placeOrder₆ v (y : k) := by
  rw [GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord, ConverseTheoremPreliminaries.placeOrder₆, Units.coe_map]
  erw [GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.localComponent_algebraMap, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem isOpen_near (v : Pl k) : IsOpen {y : v.adicCompletion k | Valued.v (y - 1) < 1} := by
  have h := Valued.isOpen_ball (v.adicCompletion k) 1
  simp only [Valuation.restrict_lt_one_iff] at h
  exact h.preimage (continuous_id.sub continuous_const)

end GeneralLinearForms.Proofs₂.CharacterExtension₂
