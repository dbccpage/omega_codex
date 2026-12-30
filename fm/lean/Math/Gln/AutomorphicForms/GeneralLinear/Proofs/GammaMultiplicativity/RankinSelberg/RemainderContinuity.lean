import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.FactorContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def ph (χ : (Ad k)ˣ →* ℂ) (s : ℂ) (h : G k m) : ℂ := χ (GeneralLinearGroup.det h) * exp ((s - 1 / 2) * lnd h)
def LocalFactorRemainder (φ : G k m → ℂ) (P : Finset (Pl k)) (h : G k m) : ℂ := φ h / ∏ u ∈ P, φ (finitePlaceEmbedding u (gv u h))

structure Mul (φ : G k m → ℂ) : Prop where
  mul : ∀ g h, φ (g * h) = φ g * φ h
  ne : ∀ g, φ g ≠ 0
  uni : ∀ y, Uni y → φ y = 1
  cont : Continuous φ

theorem Mul.one {φ : G k m → ℂ} (M : Mul φ) : φ 1 = 1 := by
  have := M.mul 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (M.ne 1)).1 this.symm

theorem det_cont : Continuous fun h : G k m => GeneralLinearGroup.det h :=
  Continuous.units_map (Matrix.detMonoidHom (n := Fin m) (R := Ad k)) (continuous_id.matrix_det)

theorem logNormDet_unipotent (hm : St_mat) (hl : AllIdeleLogNormProperties) (y : G k m) (hy : Uni y) : lnd y = 0 := by
  unfold lnd
  rw [((hm (Ad k) m).z0 y).2.2.2.2.2.2 hy]
  have := (hl k).mul 1 1
  rw [mul_one] at this
  linarith

theorem multiplicative_ph (ho : ReductionTheoryDef3) (hm : St_mat) (hl : AllIdeleLogNormProperties) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (s : ℂ) : Mul (ph (m := m) χ s) where
  mul g h := by
    unfold ph
    rw [map_mul, map_mul, (ho k m).lnd.2.1, ofReal_add, mul_add, Complex.exp_add]; ring
  ne g := mul_ne_zero (fun e => by have := hχ.abs (GeneralLinearGroup.det g); rw [e, norm_zero] at this; exact zero_ne_one this) (Complex.exp_ne_zero _)
  uni y hy := by
    unfold ph
    rw [logNormDet_unipotent hm hl y hy, ((hm (Ad k) m).z0 y).2.2.2.2.2.2 hy]; simp
  cont := (hχ.cont.comp det_cont).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (ho k m).lnd.1)))

theorem det_localEmbedding₂ (hb : St_bas) (hc : St_cmp) (hm : St_mat) (u : Pl k) (x : GL (Fin m) (u.adicCompletion k)) :
    GeneralLinearGroup.det (finitePlaceEmbedding u x : G k m) = GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 (GeneralLinearGroup.det x)) : G k 1) := by
  have d1 : (blockScalarDiagonal 1 (GeneralLinearGroup.det x) : GL (Fin 1) (u.adicCompletion k)).val.det = x.val.det := by
    show (diagonal fun a : Fin 1 => if a.val < 1 then ((GeneralLinearGroup.det x : (u.adicCompletion k)ˣ) : u.adicCompletion k) else 1).det = _
    rw [det_diagonal]; simp
  apply Units.ext
  refine (hb k).ext _ _ ?_ fun w => ?_
  · rw [infinitePart_det₃, infinitePart_det₃, ((hc k m).jF u x).1, ((hc k 1).jF u _).1]; simp
  · rw [localPart_det, localPart_det]
    by_cases e : w = u
    · subst e; rw [((hc k m).jF _ x).2.1, ((hc k 1).jF _ _).2.1, d1]
    · rw [((hc k m).jF u x).2.2 w e, ((hc k 1).jF u _).2.2 w e]; simp

theorem localCharacter_det (hb : St_bas) (hc : St_cmp) (hm : St_mat) (χ : (Ad k)ˣ →* ℂ) (u : Pl k) (x : GL (Fin m) (u.adicCompletion k)) :
    cu χ u (GeneralLinearGroup.det x) = χ (GeneralLinearGroup.det (finitePlaceEmbedding u x : G k m)) := by
  unfold cu; rw [det_localEmbedding₂ hb hc hm u x]

theorem ph_jFin_eq_cu_mul_norm_det_cpow (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hl : AllIdeleLogNormProperties) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) (u : Pl k) (x : GL (Fin m) (u.adicCompletion k)) :
    ph χ s (finitePlaceEmbedding u x : G k m) = cu χ u (GeneralLinearGroup.det x) * (‖(GeneralLinearGroup.det x).val‖ : ℂ) ^ (s - 1 / 2) := by
  unfold ph
  rw [localCharacter_det hb hc hm, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hc hl]
  have h0 : ‖(GeneralLinearGroup.det x).val‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det x).ne_zero
  rw [cpow_def_of_ne_zero (by exact_mod_cast h0), ← ofReal_log (norm_nonneg _), mul_comm (s - 1 / 2)]
  rfl

section rr
variable {φ : G k m → ℂ} (M : Mul φ) (P : Finset (Pl k))
include M

theorem eq_prod_local_mul_remainder (h : G k m) : φ h = (∏ u ∈ P, φ (finitePlaceEmbedding u (gv u h))) * LocalFactorRemainder φ P h := by
  unfold LocalFactorRemainder
  rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun u _ => M.ne _)]

theorem remainder_mul_localEmbedding (hc : St_cmp) (u : Pl k) (hu : u ∈ P) (x) (h : G k m) : LocalFactorRemainder φ P (h * finitePlaceEmbedding u x) = LocalFactorRemainder φ P h := by
  unfold LocalFactorRemainder
  have e : ∀ w ∈ P, φ (finitePlaceEmbedding w (gv w (h * finitePlaceEmbedding u x))) = φ (finitePlaceEmbedding w (gv w h)) * (if w = u then φ (finitePlaceEmbedding u x) else 1) := by
    intro w _
    by_cases e : w = u
    · subst e; rw [if_pos rfl, map_mul, ((hc k m).jF _ x).2.1, map_mul, M.mul]
    · rw [if_neg e, map_mul, ((hc k m).jF u x).2.2 w e, mul_one, mul_one]
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite_eq' P u (fun _ => φ (finitePlaceEmbedding u x)), if_pos hu, M.mul,
    mul_div_mul_right _ _ (M.ne _)]

theorem remainder_unipotent_mul (hm : St_mat) (y h : G k m) (hy : Uni y) : LocalFactorRemainder φ P (y * h) = LocalFactorRemainder φ P h := by
  unfold LocalFactorRemainder
  rw [M.mul, M.uni y hy, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, M.mul, M.uni _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed u _ (unipotent_localComponent₅ hm u hy)), one_mul]

theorem continuous_remainder (hb : St_bas) (hc : St_cmp) : Continuous (LocalFactorRemainder φ P) := by
  unfold LocalFactorRemainder
  refine M.cont.div (continuous_finsetProd _ fun u _ => M.cont.comp ((jFin_cont (hb k) u).comp ((hc k m).cont.2.2 u))) fun h => ?_
  exact Finset.prod_ne_zero_iff.2 fun u _ => M.ne _

end rr

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
