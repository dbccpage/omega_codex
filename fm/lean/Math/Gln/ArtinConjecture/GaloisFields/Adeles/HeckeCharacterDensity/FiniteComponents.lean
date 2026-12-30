import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.IdeleSplitting
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WithZero Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.e_dens
variable {K : Type} [Field K] [NumberField K]

def IdelesNearOneAt (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := {x | ∀ v ∈ S, Valued.v (x.val v - 1) < 1}

theorem isOpen_VS (S : Finset (HeightOneSpectrum (𝓞 K))) : IsOpen (IdelesNearOneAt S) := by
  have : IdelesNearOneAt S = ⋂ v ∈ S, {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ | Valued.v (x.val v - 1) < 1} := by
    ext x; simp [IdelesNearOneAt]
  rw [this]
  refine isOpen_biInter_finset fun v _ => (ArtinGaloisProofs.GrunwaldWangTheorem.isOpen_ltOne v).preimage ?_
  have h1 : Continuous fun x : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => (x : AutomorphicRepresentationsGL.FiniteAdeles₄ K) :=
    Units.continuous_val (M := AutomorphicRepresentationsGL.FiniteAdeles₄ K)
  have h2 : Continuous fun x : AutomorphicRepresentationsGL.FiniteAdeles₄ K => (x v : v.adicCompletion K) := RestrictedProduct.continuous_eval v
  exact (h2.comp h1).sub continuous_const

theorem one_mem_idelesNearOneAt (S : Finset (HeightOneSpectrum (𝓞 K))) : (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) ∈ IdelesNearOneAt S := fun v _ => by
  show Valued.v ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) v - 1) < 1
  rw [show (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) v = 1 from rfl, sub_self, Valuation.map_zero]
  exact zero_lt_one

theorem ord_eq_zero_of_mem_idelesNearOneAt {S : Finset (HeightOneSpectrum (𝓞 K))} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ} (hx : x ∈ IdelesNearOneAt S) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ S) : ord v x = 0 := by
  unfold ord; rw [ArtinGaloisProofs.GrunwaldWangTheorem.val_eq_one_of_sub (hx v hv)]; rfl

theorem isLocallyConstant_ord (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsLocallyConstant (fun a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => fun v : S => ord v.1 a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have ho : IsOpen {b : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ | a⁻¹ * b ∈ IdelesNearOneAt S} := (isOpen_VS S).preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (show a⁻¹ * a ∈ IdelesNearOneAt S by rw [inv_mul_cancel]; exact one_mem_idelesNearOneAt S)] with b hb
  funext v
  have e : b = a * (a⁻¹ * b) := by rw [mul_inv_cancel_left]
  calc ord v.1 b = ord v.1 (a * (a⁻¹ * b)) := by rw [← e]
    _ = ord v.1 a := by rw [ord_mul, ord_eq_zero_of_mem_idelesNearOneAt hb v.2, add_zero]

def rho (S : Finset (HeightOneSpectrum (𝓞 K))) (w : S → ℂˣ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* ℂˣ :=
  MonoidHom.mk' (fun a => ∏ v : S, w v ^ ord v.1 a) fun a b => by
    simp only [ord_mul, zpow_add, Finset.prod_mul_distrib]

theorem rho_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (w : S → ℂˣ) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) :
    rho S w a = ∏ v : S, w v ^ ord v.1 a := rfl

theorem rho_of_ord (S : Finset (HeightOneSpectrum (𝓞 K))) (w : S → ℂˣ) (a : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (h : ∀ v ∈ S, ord v a = 0) :
    rho S w a = 1 := by
  rw [rho_apply]; exact Finset.prod_eq_one fun v _ => by rw [h v.1 v.2, zpow_zero]

theorem rho_πI (S : Finset (HeightOneSpectrum (𝓞 K))) (w : S → ℂˣ) (v : S) : rho S w (πI v.1) = (w v)⁻¹ := by
  rw [rho_apply, Finset.prod_eq_single v]
  · rw [ord_πI, if_pos rfl, zpow_neg_one]
  · intro u _ hu
    rw [ord_πI, if_neg (fun e => hu (Subtype.ext e)), zpow_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem roots (t : ℂ) (ht : ‖t‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, ‖Complex.exp (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) - t‖ < ε := by
  have hte : Complex.exp ((Complex.arg t : ℂ) * Complex.I) = t := by
    have := Complex.norm_mul_exp_arg_mul_I t
    rwa [ht, Complex.ofReal_one, one_mul] at this
  have hcont : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨η, η0, hη⟩ := Metric.continuous_iff.1 hcont (Complex.arg t) ε hε
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (Complex.arg t - η) / (2 * Real.pi) < (Complex.arg t + η) / (2 * Real.pi) from
    div_lt_div_of_pos_right (by linarith) hpi)
  refine ⟨q, ?_⟩
  have h1 : Complex.arg t - η < 2 * Real.pi * q := by
    have := (div_lt_iff₀ hpi).1 hq1; linarith
  have h2 : 2 * Real.pi * q < Complex.arg t + η := by
    have := (lt_div_iff₀ hpi).1 hq2; linarith
  have h := hη (2 * Real.pi * q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [dist_eq_norm, hte] at h
  exact h

end ArtinGaloisProofs.e_dens
