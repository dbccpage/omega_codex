import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.ThetaOfOrder
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace H
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {z : Fin n → ℂ} {e : ℕ}

def fc (Φ : Raw K₀ n g) (z : Fin n → ℂ) (x : Vr g) : ℂ := exp (-((Φ.η z *ᵥ rc x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P z *ᵥ rc x + 0)))
def sc (Φ : Raw K₀ n g) (z : Fin n → ℂ) (e : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] Vr g → ℂ :=
  LinearMap.pi fun x => fc Φ z x ^ e • LinearMap.proj (Φ.P z *ᵥ rc x)
theorem sc_apply (f x) : sc Φ z e f x = fc Φ z x ^ e * f (Φ.P z *ᵥ rc x) := rfl
theorem sc_inj (h : Φ.Fam l) (hz : z ∈ Φ.T) : Function.Injective (sc Φ z e) := fun f f' k => funext fun v => by
  obtain ⟨x, rfl⟩ := Q.onto h hz v
  exact mul_left_cancel₀ (pow_ne_zero e (exp_ne_zero _)) (congrFun k x)

theorem sc_per (hS : Std Φ Z c) (h : Φ.Fam l) (hz : z ∈ Φ.T) (f m) : translateOfOrder e (zr (4 • m)) (sc Φ z e f) = sc Φ z e f ↔
    ∀ v, f (v + Φ.P z *ᵥ zc (4 • m)) = exp (e * ((Φ.η z *ᵥ zc (4 • m)) ⬝ᵥ (v + Φ.P z *ᵥ zc (2 • m)))) * f v := by
  have e4 : rc (zr (4 • m)) = zc (4 • m) := by funext j; simp [rc, zr, zc]
  have e2 : zc (2 • m) = (1 / 2 : ℂ) • zc (4 • m) := by funext j; simp [zc]; ring
  rw [funext_iff, Function.Surjective.forall (f := fun x => Φ.P z *ᵥ rc x) (Q.onto h hz)]
  refine forall_congr' fun x => ?_
  have : fc Φ z x ^ e = ee (e * RealAlternatingForm (zr (4 • m)) x / 2) * fc Φ z (x + zr (4 • m)) ^ e *
      exp (e * ((Φ.η z *ᵥ zc (4 • m)) ⬝ᵥ (Φ.P z *ᵥ rc x + Φ.P z *ᵥ zc (2 • m)))) := by
    rw [mul_div_assoc, expTwoPiI_natCast_mul, Q.exp_half_symplecticForm_eq, ← hS.E_eq, ← Q.leg h hz, e2]
    simp only [fc, ← exp_nat_mul, ← exp_add, rc_add, e4, mulVec_add, add_dotProduct, dotProduct_add, smul_add, dotProduct_smul, smul_eq_mul,
      mulVec_smul, add_zero]
    congr 1; ring
  rw [translateOfOrder_apply, sc_apply, sc_apply, this, ← mul_assoc, mul_assoc (_ * _), rc_add, mulVec_add, e4]
  exact mul_right_inj' (mul_ne_zero (B.exp_two_pi_I_ne_zero _) (pow_ne_zero e (exp_ne_zero _)))

theorem sc_Th [Fact l.Prime] (hP : PreRow) (hH : ShapeRow) (hS : Std Φ Z c) (h : Φ.Fam l) (hz : z ∈ Φ.T) : sc Φ z e '' Th Φ z e = ThetaFunctionsOfOrder (Z z) e := by
  obtain ⟨β, ν, A, Q, -, -, k⟩ := hH _ _ _ Φ Z c hS (hP _ _ _ Φ Z c l hS h).1
  obtain ⟨-, a, -, p, q, -⟩ := k z hz
  have i : ∀ x, (A z)⁻¹ *ᵥ Φ.P z *ᵥ x = NormalizedPeriodMatrix (Z z) *ᵥ x := fun x => by
    rw [p, mulVec_mulVec, nonsing_inv_mul_cancel_left _ _ a.isUnit]
  have i' : ∀ x, A z *ᵥ NormalizedPeriodMatrix (Z z) *ᵥ x = Φ.P z *ᵥ x := fun x => by rw [p, mulVec_mulVec]
  let s := fun v : Fin g → ℂ => (e : ℂ) * ((Q z *ᵥ v) ⬝ᵥ v / 2)
  have ds : Differentiable ℂ s := by simp only [s, dotProduct, mulVec]; fun_prop
  have dm : ∀ M : Mat ℂ g, Differentiable ℂ fun v => M *ᵥ v := fun M => (LinearMap.toContinuousLinearMap (mulVecLin M)).differentiable
  have f : ∀ x, fc Φ z x ^ e * exp (s (Φ.P z *ᵥ rc x)) = fac (Z z) x ^ e := fun x => by
    simp only [fc, fac, s, ← exp_nat_mul, ← exp_add, q, add_mulVec, ← mulVec_mulVec, add_zero, add_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [mulVec_transpose, ← dotProduct_mulVec, i, AH.Je.bot_O₀, smul_dotProduct, smul_eq_mul]
    congr 1; ring
  ext F
  constructor
  · rintro ⟨f', ⟨d, k⟩, rfl⟩
    refine ⟨⟨fun v => exp (-s (A z *ᵥ v)) * f' (A z *ᵥ v), (ds.comp (dm _)).neg.cexp.mul (d.comp (dm _)), fun x => ?_⟩, fun m => (sc_per hS h hz _ m).2 (k m)⟩
    simp only [i', ← f, sc_apply]
    rw [exp_neg, mul_assoc, mul_inv_cancel_left₀ (exp_ne_zero _)]
  · rintro ⟨⟨f', d, k⟩, k'⟩
    have : sc Φ z e (fun v => exp (s v) * f' ((A z)⁻¹ *ᵥ v)) = F := funext fun x => by rw [sc_apply, k, i, ← f, mul_assoc]
    exact ⟨_, ⟨ds.cexp.mul (d.comp (dm _)), fun m => (sc_per hS h hz _ m).1 (this ▸ k' m)⟩, this⟩

theorem sc_frm (hS : Std Φ Z c) (hz : z ∈ Φ.T) : sc Φ z e '' (frm Φ z '' {F | F.IsHomogeneous e}) = (Sp (Z z) ^ e : Submodule ℂ _) := by
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, hν⟩ := hβ z hz
  have s : Submodule.span ℂ (Set.range fun i => ν • X0 (Z z) (β i)) = Sp (Z z) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rintro _ ⟨b, rfl⟩
      exact (Submodule.smul_mem_iff _ h0).1 (Submodule.subset_span ⟨β.symm b, by simp⟩)
  have : Sp (Z z) ^ e = (MvPolynomial.homogeneousSubmodule Φ.ι ℂ e).map (MvPolynomial.aeval fun i => ν • X0 (Z z) (β i)).toLinearMap := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
      ← Set.range_comp, ← s]
    simp [Function.comp_def]
  rw [this, Set.image_image, Submodule.map_coe]
  refine Set.image_congr fun F hF => funext fun x => ?_
  rw [sc_apply, frm, ← hom_smul hF]
  refine Eq.trans ?_ (MvPolynomial.comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) x) F).symm
  refine congrArg (MvPolynomial.eval · F) (funext fun i => Eq.trans ?_ (hν i x))
  simp [Raw.Ψ, fc]
end H
open H

theorem dimRow_of (hS : Stk) (hP : PreRow) (hH : ShapeRow) : DimRow := by
  intro K₀ n g Φ Z c l _ s h z hz e he
  have : NeZero e := ⟨he⟩
  rw [(Submodule.equivMapOfInjective _ (sc_inj (e := e) h hz) _).finrank_eq, Submodule.map_span, sc_Th hP hH s h hz, Submodule.span_eq]
  exact finrank_thetaOrderSpace (hS.facts g) (s.sieg z hz).1

theorem spanRow_of (hS : Stk) (hR : RieRow) (hU : SupRow) (hP : PreRow) (hH : ShapeRow) : SpanRow := by
  intro K₀ n g Φ Z c l _ s h z hz r
  refine (sc_inj (e := 2 ^ r) h hz).image_injective ?_
  rw [sc_Th hP hH s h hz, sc_frm s hz, Vo_pow (hS.facts g) hR hU (s.sieg z hz).1]

end MumfordTateTateForms.LG.LevelRing
