import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.SymplecticTransition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} {Φ : Raw K₀ n g}

def Holomorphic (hΦ : Φ.Fam l) : Type := AnalyticFunctionRing hΦ

namespace Holomorphic
variable (hΦ : Φ.Fam l)

instance instCommRing : CommRing (Holomorphic hΦ) := inferInstanceAs (CommRing (AnalyticFunctionRing hΦ))

def const : ℂ →+* Holomorphic hΦ := (cst Φ).codRestrict (AnalyticFunctionRing hΦ) (const_mem_analyticSubring hΦ)

instance instAlgebraRat : Algebra ℚ (Holomorphic hΦ) := ((const hΦ).comp (algebraMap ℚ ℂ)).toAlgebra

def of (F : Fn n) (hF : AnalyticOnNhd ℂ F Φ.T) : Holomorphic hΦ := ⟨fun y => F y, isAnalytic_restrict hΦ hF⟩

def value (y : Φ.T) : Holomorphic hΦ →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) y).comp (AnalyticFunctionRing hΦ).subtype

def taylor (z : Φ.T) : Holomorphic hΦ →+* MvPowerSeries (Fin n) ℂ := serHom hΦ z

def deriv (ν : Fin n) : Derivation ℚ (Holomorphic hΦ) (Holomorphic hΦ) :=
  .mk' (AddMonoidHom.mk' (M := Holomorphic hΦ) (G := Holomorphic hΦ)
    (fun f => ⟨dy Φ (.single ν 1) f.1, coordDeriv_mem_analyticSubring hΦ _ f.2⟩)
    fun f h => Subtype.ext (coordDeriv_add hΦ _ f.2 h.2)).toRatLinearMap fun f h => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm h, add_comm]
      exact Subtype.ext (coordDeriv_single_mul hΦ ν f.2 h.2)

def regular : Subring (Holomorphic hΦ) := (RegK Φ K₀).comap (AnalyticFunctionRing hΦ).subtype

variable {hΦ} {f h : Holomorphic hΦ} {F : Fn n}

theorem ext_value (e : ∀ y, value hΦ y f = value hΦ y h) : f = h := Subtype.ext (funext e)

@[simp] theorem value_const (y : Φ.T) (c : ℂ) : value hΦ y (const hΦ c) = c := rfl

@[simp] theorem value_of (y : Φ.T) (hF : AnalyticOnNhd ℂ F Φ.T) : value hΦ y (of hΦ F hF) = F y := rfl

theorem value_deriv (e : ∀ y, value hΦ y f = F y) (ν : Fin n) (y : Φ.T) :
    value hΦ y (deriv hΦ ν f) = MumfordTateTateForms.partialDerivAt ν (fun ξ => F (Φ.sec y ξ)) 0 :=
  (congrArg (dy Φ (.single ν 1) · y) (funext e)).trans (coordDeriv_single_restrict hΦ ν F y)

theorem taylor_eq (e : ∀ y, value hΦ y f = F y) (z : Φ.T) : taylor hΦ z f = Φ.ser z F :=
  (congrArg (fun f => Φ.ser z (MumfordTateTateForms.LG.ext Φ f)) (funext e)).trans (ser_res hΦ F z.2)

@[simp] theorem deriv_const (ν : Fin n) (c : ℂ) : deriv hΦ ν (const hΦ c) = 0 :=
  Subtype.ext (coordDeriv_const_of_ne_zero hΦ (by simp) c)

@[simp] theorem constantCoeff_taylor (z : Φ.T) : constantCoeff (taylor hΦ z f) = value hΦ z f :=
  ser_const hΦ z f.1

theorem taylor_deriv (z : Φ.T) (ν : Fin n) : taylor hΦ z (deriv hΦ ν f) = pderiv ν (taylor hΦ z f) := by
  refine (MumfordTateTateForms.taylorSeries_congr₂ (coordDeriv_comp_section_eventuallyEq hΦ (.single ν 1) f.1 z.2)).trans
    (.trans ?_ (MumfordTateTateForms.taylorSeries_partialDeriv_eq_pderiv (analyticAt_extendZero_comp_section hΦ f.2 z.2) ν))
  simp

theorem exists_reg {f : BaseFunction Φ} (hf : f ∈ RegK Φ K₀) : ∃ F ∈ Φ.Reg, (fun y : Φ.T => F y) = f := by
  let res : Fn n →+* BaseFunction Φ := RingHom.pi fun y => Pi.evalRingHom (fun _ => ℂ) y.1
  have hc {c} (h : c ∈ IntegersAwayFrom₂ K₀ Φ.b) : (fun _ => c) ∈ Φ.Reg := Φ.Reg.algebraMap_mem ⟨c, h⟩
  have hb := hc (c := (Φ.b : ℂ)⁻¹) (Subring.subset_closure (.inl rfl))
  refine reg_le (A := Φ.Reg.toSubring.map res) (pol_ind ?_ ?_) ?_ ?_ ⟨_, hb, rfl⟩ hf
  · exact fun c h => ⟨_, hc (Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 h))), rfl⟩
  · exact fun i => ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)), rfl⟩
  · exact ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
  · refine ⟨_, Φ.Reg.mul_mem (Φ.Reg.pow_mem hb (cc Φ)) (Algebra.subset_adjoin (.inr (.inl rfl))), ?_⟩
    ext y
    simp [res, bd, mul_comm]

variable [hK : FiniteDimensional ℚ K₀]

variable (hΦ) in
def ofReg : Φ.Reg →+* Holomorphic hΦ where
  toFun c := ⟨fun y => c.1 y, regularSubring_le_analyticSubring hΦ (reg_mem ⟨hΦ, le_rfl, hK⟩ c)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem value_ofReg (y : Φ.T) (c : Φ.Reg) : value hΦ y (ofReg hΦ c) = c.1 y := rfl

theorem ofReg_mem (c : Φ.Reg) : ofReg hΦ c ∈ regular hΦ := reg_mem ⟨hΦ, le_rfl, hK⟩ c

theorem deriv_mem (ν : Fin n) (hf : f ∈ regular hΦ) : deriv hΦ ν f ∈ regular hΦ :=
  coordDeriv_mem_regular ⟨hΦ, le_rfl, hK⟩ _ hf

variable [Fact p.Prime] [Fact l.Prime] {ι : ℂ →+* ℂ_[p]} {z y : Fin n → ℂ}

theorem norm_coeff_taylor_le (hz : Family.IsIntegralPoint Φ ι z) (hf : f ∈ regular hΦ)
    (d : Fin n →₀ ℕ) : ‖ι (coeff d (taylor hΦ ⟨z, hz.mem⟩ f))‖ ≤ 1 := by
  have hs : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hΦ, le_rfl, hK⟩
  have h0 : LevelRing.C.G0 Φ ι z := ⟨hz.mem, hz.not_dvd, hz.norm_y, hz.norm_d⟩
  refine map_regular_mem_integralSeries hs (regSer hΦ ι ⟨z, hz.mem⟩) (fun h => ?_) (fun c _ => ⟨ι c, ?_⟩)
    (fun i => ⟨ι (Φ.y z i), ?_⟩) ⟨f.1, hf⟩ d
  · exact (congrArg (‖ι ·‖) (ser_const hΦ _ h.1)).trans_le (h0.int hs (isIntegral_algebraMap (x := h)))
  · exact (congrArg (map ι) (ser_cst hΦ c _)).trans (by simp)
  · exact (congrArg (map ι) (chartSeries_coordinate hΦ i _)).trans (by simp)

omit hK in
theorem norm_sub_lt_one (hy : Family.InDisc Φ ι z y) (i : Fin n) : ‖ι (Φ.y y i) - ι (Φ.y z i)‖ < 1 := by
  simpa using hy.2 _ (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))

theorem hasSum_taylor (hz : Family.IsIntegralPoint Φ ι z) (hy : Family.InDisc Φ ι z y)
    (hf : f ∈ regular hΦ) :
    HasSum (fun d => ι (coeff d (taylor hΦ ⟨z, hz.mem⟩ f)) * ∏ i, (ι (Φ.y y i) - ι (Φ.y z i)) ^ d i)
      (ι (value hΦ ⟨y, hy.1⟩ f)) := by
  have hs : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hΦ, le_rfl, hK⟩
  have hc : LevelRing.C.MemDiscOf Φ K₀ ι y z := ⟨hy.1, fun G hG => by
    obtain ⟨F, hF, e⟩ := exists_reg hG
    rw [← show F y = G y from congrFun e ⟨y, hy.1⟩, ← show F z = G z from congrFun e ⟨z, hz.mem⟩,
      ← map_sub]
    exact hy.2 F hF⟩
  obtain ⟨F, hF, e⟩ := exists_reg (f := f.1) hf
  have e' (y : Φ.T) : value hΦ y f = F y := (congrFun e y).symm
  have key := LevelRing.C.same_val hs ⟨hz.mem, hz.not_dvd, hz.norm_y, hz.norm_d⟩ hc (x := ι ∘ Φ.y y)
    (norm_sub_lt_one hy) F (reg_mem hs ⟨F, hF⟩)
  rw [LevelRing.C.val_self hs hy.1] at key
  have sum := (HasPolynomialGrowthCoeff.summable (norm_sub_lt_one hy) (polynomialGrowth_of_mem_integralSeries (F := map ι (taylor hΦ ⟨z, hz.mem⟩ f))
    (norm_coeff_taylor_le hz hf))).hasSum
  rw [taylor_eq e'] at sum ⊢
  rw [e', show ι (F y) = _ from key]
  exact sum

end Holomorphic
end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
