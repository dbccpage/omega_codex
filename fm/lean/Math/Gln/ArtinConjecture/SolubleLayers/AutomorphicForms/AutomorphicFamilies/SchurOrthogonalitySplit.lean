import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SchurOrthogonality.MirabolicPeriod
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SchurOrthogonality.CentralShell
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Existence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SplitPlace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.SpectralMass
noncomputable section
namespace ArtinSoluble.X.Schur
open MeasureTheory Set ArtinGaloisProofs.SupercuspidalFixedPlace ArtinGalois.EllipticWhittakerLocal
open scoped ComplexConjugate

theorem cc_dual {x n} {σ₁ σ₂ : LocalCorrespondence.Irr x n} {ω} (du : σ₁.IsDual σ₂) (cc : σ₁.IsCentralCharacter ω) : σ₂.IsCentralCharacter ω⁻¹ := fun z y => by
  obtain ⟨B, B0, h⟩ := du
  have := ((ArtinGaloisProofs.SupercuspidalGeneric.irred σ₂).2 (LinearMap.ker B.flip) fun g y hy => LinearMap.ext fun a => by
    simpa using (h g (σ₁.π g⁻¹ a) y).trans (LinearMap.congr_fun hy _)).resolve_right
    fun e => B0 (LinearMap.ext₂ fun a b => LinearMap.congr_fun (e.ge (Submodule.mem_top (x := b))) a)
  refine LinearMap.ker_eq_bot.1 this (LinearMap.ext fun a => ?_)
  simp [← h (RamanujanSelberg.blockScalarDiagonal n z) a y, cc z]

theorem generic_of {x n} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} (c : Continuous ψ) (ne : ψ ≠ 1) {W} (h : W ∈ σ.Wh ψ) (e : W 1 = 1) : σ.Generic := by
  obtain ⟨Λ, y, h, k⟩ := h
  exact (LocalCorrespondence.LocalGenericityComparison.gen σ ψ c ne).2 ⟨W, ⟨Λ, isWhittakerFunctional_transfer h, y, k⟩, fun z => by simp [z] at e⟩

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m : ℕ}

def pair (W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ) : ℂ := ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.1) ∂hG Q.x (m + 1)

variable {Q} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} (sc : σ₁.SC) (du : σ₁.IsDual σ₂)
include sc

theorem localFactor_unique (g₂ : σ₂.Generic) {Φ b b'} (h : Q.Bv Φ σ₁ σ₂ b) (h' : Q.Bv Φ σ₁ σ₂ b') : b = b' := by
  obtain ⟨W₁, h1, W₂, h2, e, rfl⟩ := h
  obtain ⟨W₃, h3, W₄, h4, e', rfl⟩ := h'
  obtain ⟨J₀, o, hK, hJ⟩ := exists_J (x := Q.x) Q.D.cont Q.D.ne (m + 1)
  obtain ⟨J₁, f1⟩ := exists_fix h1
  obtain ⟨J₂, f2⟩ := exists_fix h2
  obtain ⟨J₃, f3⟩ := exists_fix h3
  obtain ⟨J₄, f4⟩ := exists_fix h4
  let J : OpenSubgroup _ := J₁ ⊓ J₂ ⊓ (J₃ ⊓ J₄) ⊓ ⟨J₀, o⟩
  obtain ⟨u₁, m1, d1, one⟩ := delta (J := J.1) (ArtinGaloisProofs.SupercuspidalGeneric.gen σ₁ m.succ_pos sc) Q.D.cont Q.D.ne J.2 (fun _ h => hK h.2) fun _ h => hJ _ h.2
  obtain ⟨u₂, m2, d2, -⟩ := delta (J := J.1) (ψ := Q.D.ψ⁻¹) g₂ (LocalHarmonicAnalysis.MirabolicRankinSelberg.cont_inv Q.D.cont) (inv_ne_one.2 Q.D.ne) J.2 (fun _ h => hK h.2)
    fun u h => by rw [AddChar.inv_apply', hJ u h.2, inv_one]
  obtain ⟨κ, κ0, hκ⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  have n : kirD Q.D u₁ u₁ ≠ 0 := (hκ ..).trans_ne (mul_ne_zero κ0 (LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero (sc_cs supercuspidalWhittakerMirabolicSupport_holds Q.D.cont Q.D.ne sc m1) (by simp [one])))
  have s : kirD Q.D u₂ u₂ = kirD Q.D u₁ u₁ := by simp only [hκ, dl_conj m1 m2 d1 d2, Complex.conj_conj, mul_comm (conj (u₁ _))]
  have := (e _ m1 _ m2).trans (e' _ m1 _ m2).symm
  rw [kirillovProduct_delta _ h1 m1 d1 fun j h => f1 j h.1.1.1, kirillovProduct_delta _ h2 m2 d2 fun j h => f2 j h.1.1.2,
    kirillovProduct_delta _ h3 m1 d1 fun j h => f3 j h.1.2.1, kirillovProduct_delta _ h4 m2 d2 fun j h => f4 j h.1.2.2, s] at this
  exact mul_right_cancel₀ (mul_ne_zero n n) (by linear_combination this)

include du
theorem cpt {W₁ W₂} (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) : HasCompactSupport (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂)) := by
  obtain ⟨C, a, b, c⟩ := test_cpt supercuspidalWhittakerMirabolicSupport_holds Q.D.cont Q.D.ne sc (dist Q sc du) h1 h2
  exact cut_cs m.succ_pos a b fun g h => (c _ h).2

variable (N : IsCompactMeasureNormalized Q.D) (Ny : IsCompactMeasureNormalized Q.Dy) {ω : Q.x.Kˣ →* ℂˣ} (cc : σ₁.IsCentralCharacter ω) (un : ∀ a, ‖(ω a : ℂ)‖ = 1)
include N Ny cc un

theorem pair_left {W₂ u₂} (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (m2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) : ∃ a, ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₁ ∈ σ₁.Wh Q.D.ψ,
    pair Q W₁ W₂ u₁ u₂ = a * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₁ (dG h) * conj (u₁ (dG h)) := by
  have D := dist Q sc du
  obtain ⟨ρ, ρ0, hρ⟩ := integral_pi_splitQuotientMeasure Q (m + 1)
  obtain ⟨κ, -, hκ⟩ := per_eq Q m
  obtain ⟨a, ha⟩ := shell.inner Q.D m2 (cc_dual du cc) (by simpa using un) fun g => ρ⁻¹ * W₂ g
  refine ⟨_, fun W₁ h1 u₁ m1 => split₁ (a := a) supercuspidalWhittakerMirabolicSupport_holds sc hκ (cut_lc (phi_lc D h1 h2)) (cpt sc du h1 h2) m1 m2 fun h => ?_⟩
  generalize dG h = h
  have t := rightTranslate_mem_whittakerModel₃ h1 h
  have e (g : Q.x.G (m + 1)) : Q.SplitTestFunctionOfWhittaker (fun a => W₁ (a * h)) W₂ (h * g).1 = Q.SplitTestFunctionOfWhittaker W₁ W₂ g.1 := by
    rw [phi_val, phi_val, ← per_inv D h1 (rightTranslate_mem_whittakerModel₃ h2 g) h]; simp only [mul_assoc]
  have := ha _ (W₁ h) (phi_lc D t h2).continuous (cpt sc du t h2) (fun z g => by rw [centralElement_mul, test_cc (cc_dual du cc) h2]) (fun g => by
    have := (wp (W₁ := fun a => W₁ (a * h)) hρ (phi_lc D t h2) (splitWhittakerProductOfUnique_holds whittakerFunctionalUnique_holds supercuspidalWhittakerMirabolicSupport_holds G Q m N Ny _ _ sc D _ t _ h2) ρ0 1 g).2
    simpa only [inv_one, one_mul, inv_addChar_apply_eq_conj, Complex.conj_conj, mul_left_comm ρ⁻¹] using this) h
  simp only [e] at this; exact this

theorem pair_right {W₁ u₁} (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (m1 : u₁ ∈ σ₁.Wh Q.D.ψ) : ∃ a, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
    pair Q W₁ W₂ u₁ u₂ = a * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₂ (dG h) * conj (u₂ (dG h)) := by
  have D := dist Q sc du
  obtain ⟨ρ, ρ0, hρ⟩ := integral_pi_splitQuotientMeasure Q (m + 1)
  obtain ⟨κ, -, hκ⟩ := per_eq Q m
  obtain ⟨c, -, hc⟩ := inv_int Q.x (m + 1)
  obtain ⟨a, ha⟩ := shell_inv.inner Q.D m1 cc un fun g => ρ⁻¹ * W₁ g
  refine ⟨_, fun W₂ h2 u₂ m2 => split₂ (a := a) supercuspidalWhittakerMirabolicSupport_holds sc D hκ hc (cut_lc (phi_lc D h1 h2)) (cpt sc du h1 h2) m1 m2 fun h => ?_⟩
  generalize dG h = h
  have t := rightTranslate_mem_whittakerModel₃ h2 h
  have e (g : Q.x.G (m + 1)) : Q.SplitTestFunctionOfWhittaker W₁ (fun a => W₂ (a * h)) (h * g)⁻¹.1 = Q.SplitTestFunctionOfWhittaker W₁ W₂ g⁻¹.1 := by
    rw [phi_val, phi_val]; simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have := ha (fun g => Q.SplitTestFunctionOfWhittaker W₁ (fun a => W₂ (a * h)) g⁻¹.1) (W₂ h) ((phi_lc D h1 t).continuous.comp continuous_inv)
    ((cpt sc du h1 t).comp_homeomorph (.inv _))
    (fun z g => by rw [(centralElement_commute z g).mul_inv, ← map_inv, centralElement_mul, test_cc (cc_dual du cc) t, MonoidHom.inv_apply, map_inv, inv_inv]) (fun g => by
    have := (wp (W₂ := fun a => W₂ (a * h)) hρ (phi_lc D h1 t) (splitWhittakerProductOfUnique_holds whittakerFunctionalUnique_holds supercuspidalWhittakerMirabolicSupport_holds G Q m N Ny _ _ sc D _ h1 _ t) ρ0 g 1).1
    simp only [one_mul, mul_one, ← mul_inv_rev] at this
    exact this.trans (by ring)) h
  simp only [e] at this; exact this

theorem orth {W} (h : W ∈ σ₁.Wh Q.D.ψ) (one : W 1 = 1) : ∃ b, ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ (W₁ 1 * (b * W₂ 1)) := by
  have D := dist Q sc du
  obtain ⟨a, ha⟩ := pair_right sc du N Ny cc un h h
  obtain ⟨C, -, hC⟩ := unipotent_integral_eq_const_mul_haar Q.D (m + 1)
  obtain ⟨κ, κ0, hκ⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  obtain ⟨p, hp, p0⟩ : ∃ p, AutomorphicRepresentationsGL.intN (v := Q.x.v) (fun h : Q.x.G m => W (dG h) * conj (W (dG h))) = p ∧ p ≠ 0 :=
    ⟨_, rfl, LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero (sc_cs supercuspidalWhittakerMirabolicSupport_holds Q.D.cont Q.D.ne sc h) (by simp [one])⟩
  refine ⟨C * a / p / κ ^ 2, fun W₁ h1 W₂ h2 => ⟨W₁, h1, _, const_mul_mem_whittakerModel₂ h2 _, fun u₁ m1 u₂ m2 => ?_, rfl⟩⟩
  have z : Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = C * pair Q W₁ W₂ u₁ u₂ := by
    have e (f f' : _ → ℂ) : cut (fun s => f s * f' s) = fun g : Q.x.G (m + 1) => cut f g * f' g.1 := funext fun g => by simp [cut]
    rw [haarModCentre_eq_cut, e]
    exact hC _ ((cut_lc (phi_lc D h1 h2)).continuous.mul (Complex.continuous_conj.comp (phi_lc D m1 m2).continuous)) (cpt sc du h1 h2).mul_right
  obtain ⟨c, hc⟩ := pair_left sc du N Ny cc un h2 m2
  have := (hc W h W h).symm.trans (ha _ h2 _ m2)
  rw [hp, ← eq_div_iff p0] at this
  rw [z, hc _ h1 _ m1, this, hκ, hκ]
  simp only [mul_assoc (C * a / p / κ ^ 2), intN_mul]
  have (I J : ℂ) : κ * I * (κ * (C * a / p / κ ^ 2 * J)) = C * (a * J / p * I) := by field_simp
  refine Eq.trans ?_ (this ..)
  exact congrArg _ (congrArg _ (intN_mul (x := Q.x) _ _))

omit sc du N Ny cc un in
theorem SchurS_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS := by
  rintro F k _ _ _ _ _ G Q m N Ny σ₁ σ₂ sc du ⟨ω, cc, un⟩
  refine ⟨dist Q sc du, ?_⟩
  by_cases g : σ₂.Generic
  swap
  · exact ⟨1, one_pos, fun _ _ _ h _ e => (g (generic_of (ψ := Q.D.ψ⁻¹) (LocalHarmonicAnalysis.MirabolicRankinSelberg.cont_inv Q.D.cont) (inv_ne_one.2 Q.D.ne) h e)).elim⟩
  obtain ⟨V₁, v1, V₂, v2, e1, e2, -, -, b, pos, hb⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.main supercuspidalWhittakerMirabolicSupport_holds (splitWhittakerProductOfUnique_holds whittakerFunctionalUnique_holds supercuspidalWhittakerMirabolicSupport_holds) G Q m N Ny σ₁ σ₂ _ sc
    (ArtinGaloisProofs.SupercuspidalGeneric.gen σ₁ m.succ_pos sc) g (cc_dual du cc) (dist Q sc du)
  obtain ⟨c, hc⟩ := orth sc du N Ny cc un v1 e1
  obtain rfl : (b : ℂ) = c := by simpa [e1, e2] using localFactor_unique sc g hb (hc _ v1 _ v2)
  refine ⟨b, pos, fun W₁ h1 W₂ h2 e1 e2 => ?_⟩
  have := hc _ h1 _ h2
  rw [e1, e2, one_mul, mul_one] at this
  exact ⟨this, fun _ h => localFactor_unique sc g h this⟩
end ArtinSoluble.X.Schur
