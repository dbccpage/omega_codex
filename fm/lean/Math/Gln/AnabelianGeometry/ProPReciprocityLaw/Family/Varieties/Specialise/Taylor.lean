import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise.Formulas
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Taylor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
open Matrix MumfordTateTateForms MumfordTateTateForms.LG Comparison Comparison.Endomorphisms

variable {g : ℕ} {R : Subring ℂ} {ψ : R →+* ℂ} {f f' h h' : Fn g}

variable (ψ f f') in
def Specialises : Prop := (∀ v, AnalyticAt ℂ f' v) ∧ ∃ P : MvPowerSeries (Fin g) R,
  HasTaylor f (MvPowerSeries.map R.subtype P) ∧ HasTaylor f' (MvPowerSeries.map ψ P)

namespace Specialises

theorem const (r : R) : Specialises (g := g) ψ (fun _ => r) fun _ => ψ r :=
  ⟨fun _ => analyticAt_const, MvPowerSeries.C r, by simpa using hasTaylor_const _,
    by simpa using hasTaylor_const _⟩

theorem apply (i : Fin g) : Specialises ψ (· i) (· i) :=
  ⟨analyticEverywhere_coordinate i, MvPowerSeries.X i, by simpa using hasTaylor_apply i, by simpa using hasTaylor_apply i⟩

theorem add : Specialises ψ f f' → Specialises ψ h h' →
    Specialises ψ (fun v => f v + h v) fun v => f' v + h' v
  | ⟨a, P, p, p'⟩, ⟨b, Q, q, q'⟩ =>
    ⟨fun v => (a v).add (b v), P + Q, by simpa using p.add q, by simpa using p'.add q'⟩

theorem sub : Specialises ψ f f' → Specialises ψ h h' →
    Specialises ψ (fun v => f v - h v) fun v => f' v - h' v
  | ⟨a, P, p, p'⟩, ⟨b, Q, q, q'⟩ =>
    ⟨fun v => (a v).sub (b v), P - Q, by simpa using p.sub q, by simpa using p'.sub q'⟩

theorem mul : Specialises ψ f f' → Specialises ψ h h' →
    Specialises ψ (fun v => f v * h v) fun v => f' v * h' v
  | ⟨a, P, p, p'⟩, ⟨b, Q, q, q'⟩ =>
    ⟨fun v => (a v).mul (b v), P * Q, by simpa using p.mul q, by simpa using p'.mul q'⟩

theorem pd (s : Specialises ψ f f') (k : Fin g) : Specialises ψ (MumfordTateTateForms.pd k f) (MumfordTateTateForms.pd k f') := by
  obtain ⟨a, P, p, p'⟩ := s
  have e : ∀ χ : R →+* ℂ, MvPowerSeries.map χ (MvPowerSeries.pderiv (R := R) k P) =
      MvPowerSeries.pderiv (R := ℂ) k (MvPowerSeries.map χ P) := fun χ => by
    ext d
    simp [MvPowerSeries.coeff_pderiv]
  exact ⟨AnalyticEverywhere.pd a k, _, (e _).symm ▸ p.pd k, (e _).symm ▸ p'.pd k⟩

theorem eval {J : Type} {f f' : J → Fn g} (s : ∀ j, Specialises ψ (f j) (f' j)) (Q : MvPolynomial J R) :
    Specialises ψ (fun v => MvPolynomial.eval (f · v) (Q.map R.subtype))
      fun v => MvPolynomial.eval (f' · v) (Q.map ψ) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simpa using const r
  | add _ _ p q => simpa using p.add q
  | mul_X _ j p => simpa using p.mul (s j)

theorem mulVec {k : ℕ} {f f' : (Fin g → ℂ) → Fin k → ℂ} (s : ∀ j, Specialises ψ (f · j) (f' · j))
    (a : Mat R k) (i) :
    Specialises ψ (fun v => (a.map R.subtype *ᵥ f v) i) fun v => (a.map ψ *ᵥ f' v) i := by
  have := eval s (∑ j : Fin k, MvPolynomial.monomial (Finsupp.single j 1) (a i j))
  simpa [Matrix.mulVec, dotProduct, MvPolynomial.eval_monomial] using this

theorem comp (s : Specialises ψ f f') (a : Mat R g) :
    Specialises ψ (fun v => f (a.map R.subtype *ᵥ v)) fun v => f' (a.map ψ *ᵥ v) := by
  obtain ⟨an, P, p, p'⟩ := s
  choose an' Q q q' using mulVec (ψ := ψ) (f := fun v => v) (f' := fun v => v) apply a
  have hQ : MvPowerSeries.HasSubst Q := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    simpa using (q i).constantCoeff_eq
  refine ⟨fun v => (an _).comp (analyticAt_pi_iff.2 fun i => an' i v), MvPowerSeries.subst Q P, ?_, ?_⟩ <;>
    rw [MvPowerSeries.map_subst hQ]
  exacts [p.comp q (mulVec_zero _), p'.comp q' (mulVec_zero _)]

theorem integrals (s : Specialises ψ f f') (i) : Specialises ψ (integrals f · i) (integrals f' · i) := by
  induction i using Fin.addCases with
  | left i => simpa [Endomorphisms.integrals] using s.mul (apply i)
  | right i => simpa only [Endomorphisms.integrals, Fin.append_right] using s.pd i

theorem defect (s : Specialises ψ f f') (a : Mat R g) (D : Mx g R) (i) :
    Specialises ψ (defect f (a.map R.subtype) (D.map R.subtype) i) (defect f' (a.map ψ) (D.map ψ) i) :=
  (s.mul ((s.integrals i).comp a)).sub ((s.comp a).mul (mulVec s.integrals D i))

theorem eq (s : Specialises ψ f f') (t : Specialises ψ h h') (e : ∀ v, f v = h v) (v) : f' v = h' v := by
  obtain ⟨a, P, p, p'⟩ := s
  obtain ⟨b, Q, q, q'⟩ := t
  obtain rfl : P = Q := by
    ext d
    simpa using congrArg (MvPowerSeries.coeff d) (p.unique q (.of_forall e))
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun v _ => a v) (fun v _ => b v)
    (p'.eventuallyEq q')) v

theorem ne_zero (s : Specialises ψ f f') (h₀ : f 0 ≠ 0) (hR : (f 0)⁻¹ ∈ R) : f' 0 ≠ 0 := by
  obtain ⟨-, P, p, p'⟩ := s
  have e : (MvPowerSeries.constantCoeff P).1 = f 0 := p.constantCoeff_eq
  have : MvPowerSeries.constantCoeff P * ⟨_, hR⟩ = 1 := Subtype.ext (by simp [e, h₀])
  rw [← p'.constantCoeff_eq]
  exact ((IsUnit.of_mul_eq_one _ this).map ψ).ne_zero

end Specialises

variable {K₀ : IntermediateField ℚ ℂ} {n l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g}
  {c : Fin g → ℕ} {w s : Fin n → ℂ}

theorem exists_regular_jet (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (i) (α : Fin g →₀ ℕ) : ∃ G ∈ Φ.Reg,
    ∀ z ∈ Φ.T, MvPowerSeries.coeff α (tc (Φ.θ i z)) = ((∏ k, (α k).factorial : ℕ) : ℂ)⁻¹ * G z := by
  obtain ⟨X, hX⟩ := tow_gen (⟨hF, le_rfl, hS.fin⟩ : LG.Std Φ K₀ l) 0
  have le : LG.LevelRing Φ K₀ (l ^ 0) ≤ RegK Φ K₀ := Subring.closure_le.2 (by
    rintro _ (h | rfl | ⟨m, i, rfl⟩)
    · exact h
    · rw [show ze Φ (l ^ 0) = 1 from funext fun t => by simpa [ze] using expTwoPiI_intCast₂ 1]
      exact one_mem (RegK Φ K₀)
    · have := thetaJet_level_smul hF (pow_ne_zero 0 (Fact.out : l.Prime).ne_zero) m
      rw [show ((l ^ 0 : ℕ) : ℤ) • m = m by simp] at this
      rw [this, thetaJet_zero]
      simp only [torsionThetaValue_zero]
      exact (LevelRing.P.jets_reg hS hF i).1)
  obtain ⟨G, hG, e⟩ := (LevelRing.brgRow K₀ n g Φ hF.b_dvd.2.1 _).1 (le (hX ▸ X.fibreDerivative_mem 0 i α))
  refine ⟨G, hG, fun z hz => ?_⟩
  rw [← e ⟨z, hz⟩, dz, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by positivity)),
    show rq (l ^ 0) (8 • (0 : Fin (g + g) → ℤ)) = 0 from funext fun s => by simp [rq]]
  congr 2
  funext v
  simp [Raw.Ψ]

theorem specialises_theta (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T) (hs : s ∈ Φ.T)
    (hQ : ∀ q : ℚ, (q : ℂ) ∈ R) (hψ : ∀ G ∈ Φ.Reg, ∃ h : G w ∈ R, ψ ⟨_, h⟩ = G s) (i) :
    Specialises ψ (Φ.θ i w) (Φ.θ i s) := by
  have : ∀ α, ∃ r : R, MvPowerSeries.coeff α (tc (Φ.θ i w)) = r ∧
      MvPowerSeries.coeff α (tc (Φ.θ i s)) = ψ r := fun α => by
    obtain ⟨G, hG, e⟩ := exists_regular_jet hS hF i α
    obtain ⟨h, e'⟩ := hψ G hG
    let j : ℚ →+* R := (Rat.castHom ℂ).codRestrict R hQ
    have hj : ∀ q, (j q : ℂ) = q := fun _ => rfl
    have hj' : ∀ q, ψ (j q) = q := eq_ratCast (ψ.comp j)
    exact ⟨j ((∏ k, (α k).factorial : ℕ) : ℚ)⁻¹ * ⟨_, h⟩, by simp [e w hw, hj], by simp [e s hs, hj', e']⟩
  choose P p p' using this
  exact ⟨analyticAt_theta hF hs i, P, ⟨analyticAt_theta hF hw i 0, MvPowerSeries.ext p⟩,
    analyticAt_theta hF hs i 0, MvPowerSeries.ext p'⟩

theorem AreFormulas.map {o e} {a : Mat R g} {D : Mx g R} {H : Φ.ι → MvPolynomial Φ.ι R}
    {N : Fin (g + g) → MvPolynomial Φ.ι R}
    (h : AreFormulas Φ w o e (a.map R.subtype) (D.map R.subtype) (fun j => (H j).map R.subtype)
      fun i => (N i).map R.subtype) (hθ : ∀ i, Specialises ψ (Φ.θ i w) (Φ.θ i s))
    (h₁ : (Φ.θ o w 0)⁻¹ ∈ R) (h₂ : (LevelRing.frm Φ w ((H o).map R.subtype) 0)⁻¹ ∈ R) :
    AreFormulas Φ s o e (a.map ψ) (D.map ψ) (fun j => (H j).map ψ) fun i => (N i).map ψ :=
  have form (Q : MvPolynomial Φ.ι R) :
    Specialises ψ (LevelRing.frm Φ w (Q.map R.subtype)) (LevelRing.frm Φ s (Q.map ψ)) := .eval hθ Q
  { theta_ne := (hθ o).ne_zero h.theta_ne h₁
    form_ne := (form _).ne_zero h.form_ne h₂
    homogeneous := fun j => (MvPolynomial.IsHomogeneous.of_map R.subtype_injective (h.homogeneous j)).map ψ
    homogeneous' := fun i =>
      (MvPolynomial.IsHomogeneous.of_map R.subtype_injective (h.homogeneous' i)).map ψ
    point := fun j => ((form (H o)).mul ((hθ j).comp a)).eq ((form (H j)).mul ((hθ o).comp a)) (h.point j)
    integral := fun i => ((form (H o)).mul ((hθ o).defect a D i)).eq
      ((form (N i)).mul ((hθ o).mul ((hθ o).comp a))) (h.integral i) }

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties.Specialise
