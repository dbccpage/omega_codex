import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.Injectivity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
open Complex (I)
def PerelomovPopovGeneratingIdentity (γ : ℕ → ℂ) (L : Multiset ℂ) : Prop := (1 - X * PowerSeries.mk γ) * ppP L 0 = ppP L 1
theorem ppP_ne_zero (L : Multiset ℂ) (s : ℂ) : ppP L s ≠ 0 := by
  intro h
  have := congrArg (constantCoeff) h
  simp only [ppP, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one, map_mul,
    constantCoeff_X, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow, map_zero] at this
  exact one_ne_zero this
theorem generatingIdentity_unique {γ γ' : ℕ → ℂ} {L : Multiset ℂ} (h : PerelomovPopovGeneratingIdentity γ L) (h' : PerelomovPopovGeneratingIdentity γ' L) : γ = γ' := by
  have e : (PowerSeries.mk γ - PowerSeries.mk γ') * (X * ppP L 0) = 0 := by
    unfold PerelomovPopovGeneratingIdentity at h h'; linear_combination h' - h
  rcases mul_eq_zero.1 e with e | e
  · funext m; have := congrArg (coeff m) e; simpa [sub_eq_zero] using this
  · rcases mul_eq_zero.1 e with e | e
    · exact absurd e X_ne_zero
    · exact absurd e (ppP_ne_zero L 0)
theorem smoothG_mul_left_right {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) (a x : GL (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.SmoothG fun g => f (a * g * x) :=
  AutomorphicRepresentationsGL.Loc.smoothG_comp hf (θ := fun g => a * g * x) fun i j =>
    ⟨fun M => ∑ c, ∑ d, a.val i c * M c d * x.val d j, by fun_prop, fun g => by
      simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]; rfl⟩
theorem smJ_id_mul_right {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) (x : GL (Fin n) 𝕜) :
    SmJ (MonoidHom.id _) fun g => f (g * x) := fun a => smoothG_mul_left_right hf a x
theorem pEq_mul_right {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (hf : PEq χ f)
    (x : GL (Fin n) 𝕜) : PEq χ fun g => f (g * x) := fun b g hb => by simp only [mul_assoc]; exact hf b (g * x) hb
theorem generalLinearLieAction_and_pEq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} {Op : Fin n → Fin n → (GL (Fin n) 𝕜 → ℂ) → (GL (Fin n) 𝕜 → ℂ)}
    {S : (GL (Fin n) 𝕜 → ℂ) → Prop} (G : IsGeneralLinearLieAction Op S) (pcl : ∀ a b f, S f → PEq χ f → PEq χ (Op a b f)) :
    IsGeneralLinearLieAction Op (fun f => S f ∧ PEq χ f) :=
  G.and (fun b g _ => by simp) (fun f g hf hg b x hb => by simp only [Pi.add_apply, hf b x hb, hg b x hb]; ring)
    (fun c f hf b x hb => by simp only [Pi.smul_apply, smul_eq_mul, hf b x hb]; ring) pcl
theorem smJ_id_of_smoothG {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : AutomorphicRepresentationsGL.SmoothG f) :
    SmJ (MonoidHom.id _) f := fun a => by simpa using smoothG_mul_left_right hf a 1
theorem gelfandTrace_eigenvalue_eq_real (ho : RealComplexGeneralLinearLieAction) {n : ℕ} (e : Fin n → ℕ) (u : Fin n → ℂ) (f : GL (Fin n) ℝ → ℂ) (m : ℕ) (c : ℂ)
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) (hne : f ≠ 0) (hc : gelfandInvariantTrace (eR (MonoidHom.id _)) m f = c • f)
    (γ : ℕ → ℂ) (hγ : PerelomovPopovGeneratingIdentity γ (univ.val.map fun a => u a + ((n : ℂ) - 1) / 2)) : c = γ m := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hP : PEq (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) f := hf.2.2
  have G := generalLinearLieAction_and_pEq ((ho n _).1 (MonoidHom.id _)) (χ := fun i => AutomorphicRepresentationsGL.chR (e i) (u i))
    (fun a b f hS hP' => (principalSeriesRealAction_holds n e u f a b hS hP').1)
  obtain ⟨γ', hγ', hm⟩ := borel G 1 (fun a => u a + AutomorphicRepresentationsGL.rhoB n a)
    (fun f hf a b hab => (principalSeriesRealAction_holds n e u f a b hf.1 hf.2).2.1 hab) (fun f hf a => (principalSeriesRealAction_holds n e u f a a hf.1 hf.2).2.2)
    (fun g => f (g * x)) ⟨smJ_id_mul_right hf.1 x, pEq_mul_right hP x⟩
  have eL : (univ.val.map fun a : Fin n => u a + AutomorphicRepresentationsGL.rhoB n a + ((a : ℕ) : ℂ)) =
      univ.val.map fun a => u a + ((n : ℂ) - 1) / 2 := by
    congr 1; funext a; simp only [AutomorphicRepresentationsGL.rhoB]; ring
  rw [eL] at hγ'
  have := generatingIdentity_unique hγ' hγ; subst this
  have h1 := hm m
  have h2 := congrFun ((gtrRt n _ m f).1 (MonoidHom.id _) x (smJ_id_of_smoothG hf.1)) 1
  simp only [MonoidHom.id_apply] at h2
  rw [h2, hc] at h1
  simp only [one_mul, Pi.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ hx h1
theorem gelfandTrace_eigenvalue_eq_complex (ho : RealComplexGeneralLinearLieAction) {n : ℕ} (p : Fin n → ℤ × ℂ) (s : ℂ) (hs : s = I ∨ s = -I) (f : GL (Fin n) ℂ → ℂ)
    (m : ℕ) (c : ℂ) (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) (hne : f ≠ 0)
    (hc : gelfandInvariantTrace (eH s (MonoidHom.id _)) m f = c • f) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (univ.val.map fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + ((n : ℂ) - 1) / 2)) :
    c = γ m := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hP : PEq (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) f := hf.2.2
  have G := generalLinearLieAction_and_pEq ((ho n _).2 s (MonoidHom.id _) hs) (χ := fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2)
    (fun a b f hS hP' => (principalSeriesComplexAction_holds n p s f a b hs hS hP').1)
  obtain ⟨γ', hγ', hm⟩ := borel G 1
    (fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + AutomorphicRepresentationsGL.rhoB n a)
    (fun f hf a b hab => (principalSeriesComplexAction_holds n p s f a b hs hf.1 hf.2).2.1 hab)
    (fun f hf a => (principalSeriesComplexAction_holds n p s f a a hs hf.1 hf.2).2.2)
    (fun g => f (g * x)) ⟨smJ_id_mul_right hf.1 x, pEq_mul_right hP x⟩
  have eL : (univ.val.map fun a : Fin n => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + AutomorphicRepresentationsGL.rhoB n a +
      ((a : ℕ) : ℂ)) = univ.val.map fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 +
      ((n : ℂ) - 1) / 2 := by
    congr 1; funext a; simp only [AutomorphicRepresentationsGL.rhoB]; ring
  rw [eL] at hγ'
  have := generatingIdentity_unique hγ' hγ; subst this
  have h1 := hm m
  have h2 := congrFun ((gtrRt n _ m f).2 s (MonoidHom.id _) x hs (smJ_id_of_smoothG hf.1)) 1
  simp only [MonoidHom.id_apply] at h2
  rw [h2, hc] at h1
  simp only [one_mul, Pi.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ hx h1
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
open Complex (I)
def ParabolicEigenvalueBlockStatement : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (β : SymplecticTransfer.Blocks n),
  (∀ (w : AutomorphicRepresentationsGL.RP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)), x ∈ BlockDiagonalCommutingPoints β (AutomorphicRepresentationsGL.jR w) → x.1.1 w ∈ BlockDiagonalMatrices₃ β) ∧
  ∀ (w : AutomorphicRepresentationsGL.CP K) (x : AutomorphicRepresentationsGL.GA K (Fin n)), x ∈ BlockDiagonalCommutingPoints β (AutomorphicRepresentationsGL.jC w) → x.1.2 w ∈ BlockDiagonalMatrices₃ β
def shO {m : ℕ} {H : Type} (Op : Fin m → Fin m → (H → ℂ) → (H → ℂ)) (N : ℂ) (a b : Fin m) (f : H → ℂ) : H → ℂ :=
  Op a b f + (if a = b then N • f else 0)
def BlockMatrixPowerRestriction : Prop := ∀ (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) (H : Type) [Group H] (N : ℂ) (t : ℕ),
  (∀ (j : GL (Fin n) ℝ →* H) (F : H → ℂ) (x : H) (g : GL (Fin (l.m i)) ℝ),
    ∑ a ∈ univ.filter (fun a => l.β.blk a = i), pw (EbO (eR j) l.β.blk i N) t a a F (x * j (blockGLEmbedding l i g)) =
      ∑ a, pw (shO (eR (MonoidHom.id _)) N) t a a (fun g' => F (x * j (blockGLEmbedding l i g'))) g) ∧
  ∀ (s : ℂ) (j : GL (Fin n) ℂ →* H) (F : H → ℂ) (x : H) (g : GL (Fin (l.m i)) ℂ),
    ∑ a ∈ univ.filter (fun a => l.β.blk a = i), pw (EbO (eH s j) l.β.blk i N) t a a F (x * j (blockGLEmbedding l i g)) =
      ∑ a, pw (shO (eH s (MonoidHom.id _)) N) t a a (fun g' => F (x * j (blockGLEmbedding l i g'))) g
def TwistedGelfandTraceShift : Prop := ∀ (m : ℕ) (N σ : ℂ) (t : ℕ),
  (∀ ψ : GL (Fin m) ℝ → ℂ, SmJ (MonoidHom.id _) ψ →
    (∑ a, pw (shO (eR (MonoidHom.id _)) N) t a a (fun g => ((|g.val.det| : ℝ) : ℂ) ^ σ * ψ g)) =
      fun g => ((|g.val.det| : ℝ) : ℂ) ^ σ *
        ∑ k ∈ range (t + 1), (t.choose k : ℂ) * (N + σ) ^ (t - k) * gelfandInvariantTrace (eR (MonoidHom.id _)) k ψ g) ∧
  ∀ (s : ℂ) (ψ : GL (Fin m) ℂ → ℂ), (s = I ∨ s = -I) → SmJ (MonoidHom.id _) ψ →
    (∑ a, pw (shO (eH s (MonoidHom.id _)) N) t a a (fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ) * ψ g)) =
      fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ) *
        ∑ k ∈ range (t + 1), (t.choose k : ℂ) * (N + σ) ^ (t - k) * gelfandInvariantTrace (eH s (MonoidHom.id _)) k ψ g
def GenShift : Prop := ∀ (γ : ℕ → ℂ) (L : Multiset ℂ) (σ : ℂ), PerelomovPopovGeneratingIdentity γ L →
  PerelomovPopovGeneratingIdentity (fun t => ∑ k ∈ range (t + 1), (t.choose k : ℂ) * σ ^ (t - k) * γ k) (L.map (· + σ))
end TwistedTraceFormula.S
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
def IndLevV : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), IsInducedRepresentationElement l z R Φ →
  (∀ (w : AutomorphicRepresentationsGL.RP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), x.1.1 w ∈ BlockDiagonalMatrices₃ l.β →
    ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (y : AutomorphicRepresentationsGL.GA K (Fin n)), ∀ g, ℓ (Φ (x * AutomorphicRepresentationsGL.jR w (blockGLEmbedding l i g))) =
      ((|g.val.det| : ℝ) : ℂ) ^ (z i + halfModulusExponent₃ l i) * ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w g)) (Φ y))) ∧
  ∀ (w : AutomorphicRepresentationsGL.CP K) (i : Fin l.β.r) (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), x.1.2 w ∈ BlockDiagonalMatrices₃ l.β →
    ∃ (ℓ' : R.B.E →L[ℂ] ℂ) (y : AutomorphicRepresentationsGL.GA K (Fin n)), ∀ g, ℓ (Φ (x * AutomorphicRepresentationsGL.jC w (blockGLEmbedding l i g))) =
      ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * (z i + halfModulusExponent₃ l i)) * ℓ' (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w g)) (Φ y))
def InducedSmooth : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), IsInducedRepresentationElement l z R Φ →
  (∀ (w : AutomorphicRepresentationsGL.RP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g))) →
  (∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin n)) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g))) →
  ∀ (i : Fin l.β.r) (y : AutomorphicRepresentationsGL.GA K (Fin n)),
    (∀ (w : AutomorphicRepresentationsGL.RP K) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℝ =>
      ℓ (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jR w g)) (Φ y))) ∧
    ∀ (w : AutomorphicRepresentationsGL.CP K) (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (l.m i)) ℂ =>
      ℓ (R.B.ρ (bI l i (AutomorphicRepresentationsGL.jC w g)) (Φ y))
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
open Complex (I)
theorem constantCoeff_ppP (L : Multiset ℂ) (s : ℂ) : constantCoeff (ppP L s) = 1 := by
  simp only [ppP, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one, map_mul,
    constantCoeff_X, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
theorem exists_generatingIdentity (L : Multiset ℂ) : ∃ γ, PerelomovPopovGeneratingIdentity γ L := by
  have c0 := constantCoeff_ppP L 0
  have c1 := constantCoeff_ppP L 1
  have hQ : X ∣ (1 - ppP L 1 * (ppP L 0)⁻¹) := by
    rw [X_dvd_iff, map_sub, map_mul, c1, constantCoeff_inv, c0]; simp
  obtain ⟨R, hR⟩ := hQ
  refine ⟨fun m => coeff m R, ?_⟩
  have e : PowerSeries.mk (fun m => coeff m R) = R := by ext m; simp
  unfold PerelomovPopovGeneratingIdentity
  rw [e, ← hR, sub_sub_cancel, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [c0]; exact one_ne_zero), mul_one]
theorem gelfandTrace_principalSeries_real (ho : RealComplexGeneralLinearLieAction) {n : ℕ} (e : Fin n → ℕ) (u : Fin n → ℂ) (f : GL (Fin n) ℝ → ℂ)
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (univ.val.map fun a => u a + ((n : ℂ) - 1) / 2)) (m : ℕ) :
    gelfandInvariantTrace (eR (MonoidHom.id _)) m f = γ m • f := by
  funext x
  have hP : PEq (fun i => AutomorphicRepresentationsGL.chR (e i) (u i)) f := hf.2.2
  have G := generalLinearLieAction_and_pEq ((ho n _).1 (MonoidHom.id _)) (χ := fun i => AutomorphicRepresentationsGL.chR (e i) (u i))
    (fun a b f hS hP' => (principalSeriesRealAction_holds n e u f a b hS hP').1)
  obtain ⟨γ', hγ', hm⟩ := borel G 1 (fun a => u a + AutomorphicRepresentationsGL.rhoB n a)
    (fun f hf a b hab => (principalSeriesRealAction_holds n e u f a b hf.1 hf.2).2.1 hab) (fun f hf a => (principalSeriesRealAction_holds n e u f a a hf.1 hf.2).2.2)
    (fun g => f (g * x)) ⟨smJ_id_mul_right hf.1 x, pEq_mul_right hP x⟩
  have eL : (univ.val.map fun a : Fin n => u a + AutomorphicRepresentationsGL.rhoB n a + ((a : ℕ) : ℂ)) =
      univ.val.map fun a => u a + ((n : ℂ) - 1) / 2 := by
    congr 1; funext a; simp only [AutomorphicRepresentationsGL.rhoB]; ring
  rw [eL] at hγ'
  have := generatingIdentity_unique hγ' hγ; subst this
  have h1 := hm m
  have h2 := congrFun ((gtrRt n _ m f).1 (MonoidHom.id _) x (smJ_id_of_smoothG hf.1)) 1
  simp only [MonoidHom.id_apply] at h2
  rw [h2] at h1
  simpa using h1
theorem gelfandTrace_principalSeries_complex (ho : RealComplexGeneralLinearLieAction) {n : ℕ} (p : Fin n → ℤ × ℂ) (s : ℂ) (hs : s = I ∨ s = -I) (f : GL (Fin n) ℂ → ℂ)
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (univ.val.map fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + ((n : ℂ) - 1) / 2))
    (m : ℕ) : gelfandInvariantTrace (eH s (MonoidHom.id _)) m f = γ m • f := by
  funext x
  have hP : PEq (fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2) f := hf.2.2
  have G := generalLinearLieAction_and_pEq ((ho n _).2 s (MonoidHom.id _) hs) (χ := fun i => AutomorphicRepresentationsGL.chC (p i).1 (p i).2)
    (fun a b f hS hP' => (principalSeriesComplexAction_holds n p s f a b hs hS hP').1)
  obtain ⟨γ', hγ', hm⟩ := borel G 1
    (fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + AutomorphicRepresentationsGL.rhoB n a)
    (fun f hf a b hab => (principalSeriesComplexAction_holds n p s f a b hs hf.1 hf.2).2.1 hab)
    (fun f hf a => (principalSeriesComplexAction_holds n p s f a a hs hf.1 hf.2).2.2)
    (fun g => f (g * x)) ⟨smJ_id_mul_right hf.1 x, pEq_mul_right hP x⟩
  have eL : (univ.val.map fun a : Fin n => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 + AutomorphicRepresentationsGL.rhoB n a +
      ((a : ℕ) : ℂ)) = univ.val.map fun a => (p a).2 + (if s = -I then 1 else -1) * ((p a).1 : ℂ) / 2 +
      ((n : ℂ) - 1) / 2 := by
    congr 1; funext a; simp only [AutomorphicRepresentationsGL.rhoB]; ring
  rw [eL] at hγ'
  have := generatingIdentity_unique hγ' hγ; subst this
  have h1 := hm m
  have h2 := congrFun ((gtrRt n _ m f).2 s (MonoidHom.id _) x hs (smJ_id_of_smoothG hf.1)) 1
  simp only [MonoidHom.id_apply] at h2
  rw [h2] at h1
  simpa using h1
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem gelfandTrace_of_archEigen_real (ho : RealComplexGeneralLinearLieAction) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (τ : K →+* ℂ) (lam : Multiset ℂ)
    (h : (NumberField.InfinitePlace.mk τ).IsReal) (hA : HasGelfandEigenvalues F τ lam) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (lam.map (· + ((n : ℂ) - 1) / 2))) (m : ℕ) :
    gelfandInvariantTrace (eR (AutomorphicRepresentationsGL.jR ⟨_, h⟩)) m F = γ m • F := by
  unfold HasGelfandEigenvalues at hA; rw [dif_pos h] at hA
  obtain ⟨e, u, hu, f, hf, hne, c, hc1, hc2⟩ := hA m
  have : c = γ m := gelfandTrace_eigenvalue_eq_real ho e u f m c hf hne hc1 γ (by rw [← hu, Multiset.map_map] at hγ; exact hγ)
  rw [hc2, this]
theorem card_eq_of_hasGelfandEigenvalues (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (τ : K →+* ℂ) (lam : Multiset ℂ) (hA : HasGelfandEigenvalues F τ lam) :
    Multiset.card lam = n := by
  unfold HasGelfandEigenvalues at hA
  split_ifs at hA with h h'
  · obtain ⟨e, u, hu, -⟩ := hA 0
    rw [← hu]; simp
  · obtain ⟨a, ha, -⟩ := hA 0
    rw [← ha]; simp [AutomorphicRepresentationsGL.pz]
  · obtain ⟨a, ha, -⟩ := hA 0
    rw [← ha]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]
open Classical in
theorem gelfandTrace_of_archEigen_complex (ho : RealComplexGeneralLinearLieAction) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (τ : K →+* ℂ) (lam : Multiset ℂ)
    (h : ¬ (NumberField.InfinitePlace.mk τ).IsReal) (hA : HasGelfandEigenvalues F τ lam) (γ : ℕ → ℂ)
    (hγ : PerelomovPopovGeneratingIdentity γ (lam.map (· + ((n : ℂ) - 1) / 2))) (m : ℕ) :
    gelfandInvariantTrace (eH (if τ = (NumberField.InfinitePlace.mk τ).embedding then -I else I)
      (AutomorphicRepresentationsGL.jC ⟨_, NumberField.InfinitePlace.not_isReal_iff_isComplex.1 h⟩)) m F = γ m • F := by
  unfold HasGelfandEigenvalues at hA; rw [dif_neg h] at hA
  obtain ⟨a, ha, f, hf, hne, c, hc1, hc2⟩ := hA m
  have hs : (if τ = (NumberField.InfinitePlace.mk τ).embedding then -I else I) = I ∨
      (if τ = (NumberField.InfinitePlace.mk τ).embedding then -I else I) = -I := by
    split_ifs <;> simp
  have : c = γ m := by
    refine gelfandTrace_eigenvalue_eq_complex ho a _ hs f m c hf hne hc1 γ ?_
    rw [← ha] at hγ
    convert hγ using 2
    split_ifs with h1 h2 h2
    · simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map]; congr 1; funext i; first | (simp; done) | (simp; ring)
    · exact absurd rfl h2
    · exact absurd h2 (by simp [Complex.ext_iff]; norm_num)
    · simp only [AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map]; congr 1; funext i; first | (simp; done) | (simp; ring)
  rw [hc2, this]
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
def PerelomovPopovSequence₂ (L : Multiset ℂ) : ℕ → ℂ := Classical.choose (exists_generatingIdentity L)
theorem generatingIdentity_generatingSeries (L : Multiset ℂ) : PerelomovPopovGeneratingIdentity (PerelomovPopovSequence₂ L) L := Classical.choose_spec (exists_generatingIdentity L)
def β (N j k : ℕ) : ℂ := coeff (k + 1) (X ^ j * (1 - (1 - X : PowerSeries ℂ) ^ (N - j)))
def u1 : PowerSeries ℂ := (1 - X)⁻¹
theorem u1_mul : (1 - X : PowerSeries ℂ) * u1 = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)
theorem ppP_one_eq_pow_mul_aeval (L : Multiset ℂ) :
    ppP L 1 = (1 - X) ^ Multiset.card L * Polynomial.aeval (X * u1) (PP.q L) := by
  induction L using Multiset.induction_on with
  | empty => simp [ppP, PP.q_zero]
  | cons a L ih =>
    have e : ppP (a ::ₘ L) 1 = (1 - C (a + 1) * X) * ppP L 1 := by simp [ppP]
    rw [e, ih, PP.q_cons, Multiset.card_cons, map_mul]
    simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have h := u1_mul
    have hA : algebraMap ℂ (PowerSeries ℂ) a = C a := rfl
    simp only [hA, map_add, map_one, pow_succ]
    linear_combination (C a * X * (1 - X) ^ Multiset.card L * (Polynomial.aeval (X * u1)) (PP.q L)) * h
def cc (L : Multiset ℂ) (j : ℕ) : ℂ := coeff j (ppP L 0)
theorem cc_eq (L : Multiset ℂ) (j : ℕ) : cc L j = (PP.q L).coeff j := by
  rw [cc, ← PP.coe_q, Polynomial.coeff_coe]
theorem q_sum (L : Multiset ℂ) : PP.q L = ∑ j ∈ range (Multiset.card L + 1), Polynomial.monomial j (cc L j) := by
  rw [Polynomial.as_sum_range' (PP.q L) (Multiset.card L + 1) (Nat.lt_succ_of_le (PP.natDegree_q L))]
  simp only [cc_eq]
theorem P0_sum (L : Multiset ℂ) : ppP L 0 = ∑ j ∈ range (Multiset.card L + 1), C (cc L j) * X ^ j := by
  rw [← PP.coe_q]; conv_lhs => rw [q_sum]
  have hs := map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (fun j => Polynomial.monomial j (cc L j))
    (range (Multiset.card L + 1))
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hs
  rw [hs]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_mk]
  ext i; simp [coeff_C_mul, coeff_X_pow, eq_comm]
theorem P1_sum (L : Multiset ℂ) : ppP L 1 =
    ∑ j ∈ range (Multiset.card L + 1), C (cc L j) * (X ^ j * (1 - X) ^ (Multiset.card L - j)) := by
  rw [ppP_one_eq_pow_mul_aeval, q_sum, map_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ Multiset.card L := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Polynomial.aeval_monomial]
  have hA : algebraMap ℂ (PowerSeries ℂ) (cc L j) = C (cc L j) := rfl
  rw [hA]
  have e : (1 - X : PowerSeries ℂ) ^ Multiset.card L = (1 - X) ^ (Multiset.card L - j) * (1 - X) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [e, mul_pow]
  have h := u1_mul
  calc (1 - X) ^ (Multiset.card L - j) * (1 - X) ^ j * (C (cc L j) * (X ^ j * u1 ^ j))
      = C (cc L j) * (X ^ j * (1 - X) ^ (Multiset.card L - j)) * ((1 - X) * u1) ^ j := by rw [mul_pow]; ring
    _ = _ := by rw [h, one_pow, mul_one]
theorem recEq (L : Multiset ℂ) (k : ℕ) : ∑ p ∈ antidiagonal k, PerelomovPopovSequence₂ L p.1 * cc L p.2 =
    ∑ j ∈ range (Multiset.card L + 1), cc L j * β (Multiset.card L) j k := by
  have h := generatingIdentity_generatingSeries L
  unfold PerelomovPopovGeneratingIdentity at h
  have h2 : X * (PowerSeries.mk (PerelomovPopovSequence₂ L) * ppP L 0) = ppP L 0 - ppP L 1 := by rw [← h]; ring
  have h3 := congrArg (coeff (k + 1)) h2
  rw [coeff_succ_X_mul, coeff_mul] at h3
  simp only [coeff_mk] at h3
  change ∑ p ∈ antidiagonal k, PerelomovPopovSequence₂ L p.1 * coeff p.2 (ppP L 0) = _
  rw [h3, P0_sum L, P1_sum L, ← sum_sub_distrib, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : C (cc L j) * X ^ j - C (cc L j) * (X ^ j * (1 - X) ^ (Multiset.card L - j)) =
      C (cc L j) * (X ^ j * (1 - (1 - X : PowerSeries ℂ) ^ (Multiset.card L - j))) := by ring
  rw [e, coeff_C_mul, β]
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
theorem β_gt {N j k : ℕ} (h : k < j) : β N j k = 0 := by
  rw [β, coeff_X_pow_mul']
  split_ifs with h1
  · have : k + 1 - j = 0 := by omega
    rw [this]; simp
  · rfl
theorem coeff_one_pow (m : ℕ) : coeff 1 ((1 - X : PowerSeries ℂ) ^ m) = -(m : ℂ) := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih, coeff_succ_mul_X]
    simp; ring
theorem β_self {N k : ℕ} (h : k ≤ N) : β N k k = (N : ℂ) - k := by
  rw [β, coeff_X_pow_mul', if_pos (by omega)]
  have : k + 1 - k = 1 := by omega
  rw [this, map_sub, coeff_one_pow, Nat.cast_sub h]
  simp [coeff_one]
theorem sum_iso (c : ℕ → ℂ) {N k : ℕ} (h : k ≤ N) : ∑ j ∈ range (N + 1), c j * β N j k =
    ∑ j ∈ range k, c j * β N j k + c k * ((N : ℂ) - k) := by
  rw [← β_self h, ← sum_range_succ (fun j => c j * β N j k) k]
  symm
  refine sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [mem_range] at hj ⊢; omega
  · rw [β_gt (by simpa using hj), mul_zero]
theorem anti (g c : ℕ → ℂ) (k : ℕ) : ∑ p ∈ antidiagonal k, g p.1 * c p.2 =
    ∑ j ∈ range (k + 1), g (k - j) * c j := by
  rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp
def EqA (N : ℕ) (g c : ℕ → ℂ) (k : ℕ) : Prop :=
  ∑ j ∈ range (k + 1), g (k - j) * c j = ∑ j ∈ range k, c j * β N j k + c k * ((N : ℂ) - k)
theorem eqA_generatingSeries (L : Multiset ℂ) {k : ℕ} (h : k ≤ Multiset.card L) :
    EqA (Multiset.card L) (PerelomovPopovSequence₂ L) (cc L) k := by
  rw [EqA, ← anti, recEq, sum_iso _ h]
theorem cc_zero (L : Multiset ℂ) : cc L 0 = 1 := by rw [cc]; simpa using constantCoeff_ppP L 0
theorem cc_gt (L : Multiset ℂ) {j : ℕ} (h : Multiset.card L < j) : cc L j = 0 := by
  rw [cc_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt ((PP.natDegree_q L).trans_lt h)
theorem generatingSeries_zero (L : Multiset ℂ) : PerelomovPopovSequence₂ L 0 = Multiset.card L := by
  have := eqA_generatingSeries L (Nat.zero_le _)
  simpa [EqA, cc_zero] using this
theorem step {N : ℕ} {g c : ℕ → ℂ} (hg : g 0 = N) (k : ℕ) : EqA N g c (k + 1) ↔
    ((k : ℂ) + 1) * c (k + 1) = ∑ j ∈ range (k + 1), c j * (β N j (k + 1) - g (k + 1 - j)) := by
  rw [EqA, sum_range_succ]
  simp only [Nat.sub_self, hg, mul_sub, sum_sub_distrib, Nat.cast_add, Nat.cast_one]
  have e : ∑ x ∈ range (k + 1), c x * g (k + 1 - x) = ∑ x ∈ range (k + 1), g (k + 1 - x) * c x :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h
def cS (N : ℕ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => ((k : ℂ) + 1)⁻¹ * ∑ j : Fin (k + 1), cS N g j * (β N j (k + 1) - g (k + 1 - j))
decreasing_by exact j.isLt
theorem cS_zero (N : ℕ) (g : ℕ → ℂ) : cS N g 0 = 1 := by rw [cS]
theorem cS_succ (N : ℕ) (g : ℕ → ℂ) (k : ℕ) : ((k : ℂ) + 1) * cS N g (k + 1) =
    ∑ j ∈ range (k + 1), cS N g j * (β N j (k + 1) - g (k + 1 - j)) := by
  have h : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [cS, mul_inv_cancel_left₀ h,
    Fin.sum_univ_eq_sum_range (fun j => cS N g j * (β N j (k + 1) - g (k + 1 - j)))]
theorem eqA_cS_of_zero_eq {N : ℕ} {g : ℕ → ℂ} (hg : g 0 = N) (k : ℕ) : EqA N g (cS N g) k := by
  cases k with
  | zero => simp [EqA, cS_zero, hg]
  | succ k => exact (step hg k).2 (cS_succ N g k)
theorem eq_cS {N : ℕ} {g c : ℕ → ℂ} (hg : g 0 = N) (h0 : c 0 = 1) {K : ℕ} (h : ∀ k ≤ K, EqA N g c k) :
    ∀ k ≤ K, c k = cS N g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => rw [h0, cS_zero]
    | succ k =>
      have h1 := (step hg k).1 (h _ hk)
      have h2 := cS_succ N g k
      have h3 : ∑ j ∈ range (k + 1), c j * (β N j (k + 1) - g (k + 1 - j)) =
          ∑ j ∈ range (k + 1), cS N g j * (β N j (k + 1) - g (k + 1 - j)) :=
        sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj) (by have := mem_range.1 hj; omega)]
      rw [h3, ← h2] at h1
      exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k) h1
theorem cS_congr {N : ℕ} {g g' : ℕ → ℂ} {K : ℕ} (h : ∀ k ≤ K, g k = g' k) :
    ∀ k ≤ K, cS N g k = cS N g' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp [cS_zero]
    | succ k =>
      have h2 := cS_succ N g k
      have h3 := cS_succ N g' k
      have h4 : ∑ j ∈ range (k + 1), cS N g j * (β N j (k + 1) - g (k + 1 - j)) =
          ∑ j ∈ range (k + 1), cS N g' j * (β N j (k + 1) - g' (k + 1 - j)) :=
        sum_congr rfl fun j hj => by
          have := mem_range.1 hj
          rw [ih j this (by omega), h (k + 1 - j) (by omega)]
      rw [h4, ← h3] at h2
      exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k) h2
theorem cc_eq_cS (L : Multiset ℂ) {k : ℕ} (h : k ≤ Multiset.card L) :
    cc L k = cS (Multiset.card L) (PerelomovPopovSequence₂ L) k :=
  eq_cS (K := Multiset.card L) (generatingSeries_zero L) (cc_zero L) (fun _ hj => eqA_generatingSeries L hj) k h
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
theorem perm_of {N : ℕ} {x y : Fin N → ℂ} (h : univ.val.map x = univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin N), ∀ j, x (σ j) = y j := by
  classical
  have hc : ∀ c, Fintype.card {a // y a = c} = Fintype.card {b // x b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val, eq_comm (a := c)] at this ⊢
    exact this.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun j => Equiv.ofFiberEquiv_map _ j⟩
theorem enum_of (A : Multiset ℂ) {N : ℕ} (h : Multiset.card A = N) : ∃ x : Fin N → ℂ, univ.val.map x = A := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep A
  have hl : l.length = N := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl
theorem q_of (Q : Polynomial ℂ) {N : ℕ} (hd : Q.natDegree ≤ N) (h0 : Q.coeff 0 = 1) :
    ∃ A : Multiset ℂ, Multiset.card A = N ∧ PP.q A = Q := by
  set R := Polynomial.reflect N Q with hR
  have hRd : R.natDegree ≤ N := Polynomial.natDegree_reflect_le.trans (by simp [hd])
  have hRc : R.coeff N = 1 := by
    rw [hR, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, h0]
  have hdeg : R.natDegree = N := by
    refine le_antisymm hRd (Polynomial.le_natDegree_of_ne_zero (by rw [hRc]; exact one_ne_zero))
  have hm : R.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hRc]
  have hcard : Multiset.card R.roots = N := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  refine ⟨R.roots, hcard, ?_⟩
  have h1 := PP.reflect_q R.roots
  rw [hcard, ← (IsAlgClosed.splits R).eq_prod_roots_of_monic hm] at h1
  have h2 := congrArg (Polynomial.reflect N) h1
  rwa [Polynomial.reflect_reflect, hR, Polynomial.reflect_reflect] at h2
theorem surj {N : ℕ} {g : ℕ → ℂ} (hg : g 0 = N) : ∃ x : Fin N → ℂ, ∀ k ≤ N, PerelomovPopovSequence₂ (univ.val.map x) k = g k := by
  set Q : Polynomial ℂ := ∑ j ∈ range (N + 1), Polynomial.monomial j (cS N g j) with hQ
  have hco : ∀ k, Q.coeff k = if k < N + 1 then cS N g k else 0 := fun k => by
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range]
  have hd : Q.natDegree ≤ N := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [hco, if_neg (by omega)]
  obtain ⟨A, hA, hq⟩ := q_of Q hd (by rw [hco, if_pos (by omega), cS_zero])
  obtain ⟨x, rfl⟩ := enum_of A hA
  refine ⟨x, ?_⟩
  set A := univ.val.map x with hAdef
  have hcc : ∀ k ≤ N, cc A k = cS N g k := fun k hk => by
    rw [cc_eq, hq, hco, if_pos (by omega)]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have e1 := eqA_generatingSeries A (k := k) (by omega)
    have e2 := eqA_cS_of_zero_eq hg k
    rw [hA] at e1
    unfold EqA at e1 e2
    rw [sum_range_succ'] at e1 e2
    have r : ∑ j ∈ range k, cc A j * β N j k + cc A k * ((N : ℂ) - k) =
        ∑ j ∈ range k, cS N g j * β N j k + cS N g k * ((N : ℂ) - k) := by
      rw [hcc k hk]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hcc j (by have := mem_range.1 hj; omega)]
    have l : ∑ j ∈ range k, PerelomovPopovSequence₂ A (k - (j + 1)) * cc A (j + 1) =
        ∑ j ∈ range k, g (k - (j + 1)) * cS N g (j + 1) :=
      sum_congr rfl fun j hj => by
        have := mem_range.1 hj
        rw [ih (k - (j + 1)) (by omega) (by omega), hcc (j + 1) (by omega)]
    rw [r, l, ← e2, cc_zero, cS_zero] at e1
    simpa using e1
theorem inj {N : ℕ} {L M : Multiset ℂ} (hL : Multiset.card L = N) (hM : Multiset.card M = N)
    (h : ∀ k ≤ N, PerelomovPopovSequence₂ L k = PerelomovPopovSequence₂ M k) : L = M := by
  refine PP.q_inj (hL.trans hM.symm) (Polynomial.ext fun k => ?_)
  rw [← cc_eq, ← cc_eq]
  by_cases hk : k ≤ N
  · rw [cc_eq_cS L (hL ▸ hk), cc_eq_cS M (hM ▸ hk), hL, hM]
    exact cS_congr h k hk
  · rw [cc_gt L (by omega), cc_gt M (by omega)]
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
variable {N : ℕ}
theorem cont_prod (s : Finset (Fin N)) (j : ℕ) :
    Continuous fun x : Fin N → ℂ => coeff j (∏ a ∈ s, (1 - C (x a + 0) * X : PowerSeries ℂ)) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [prod_insert ha, coeff_mul]
    refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih p.2)
    simp only [map_sub, coeff_C_mul, coeff_X, add_zero]
    fun_prop
theorem cont_cc (j : ℕ) : Continuous fun x : Fin N → ℂ => cc (univ.val.map x) j := by
  simp only [cc, ppP_univ_map]
  exact cont_prod univ j
theorem continuous_generatingSeries (k : ℕ) : Continuous fun x : Fin N → ℂ => PerelomovPopovSequence₂ (univ.val.map x) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have e : (fun x : Fin N → ℂ => PerelomovPopovSequence₂ (univ.val.map x) k) = fun x =>
        ∑ j ∈ range (N + 1), cc (univ.val.map x) j * β N j k -
          ∑ j ∈ range k, PerelomovPopovSequence₂ (univ.val.map x) (k - (j + 1)) * cc (univ.val.map x) (j + 1) := by
      funext x
      have h := recEq (univ.val.map x) k
      rw [anti, sum_range_succ', cc_zero] at h
      have hc : Multiset.card (univ.val.map x) = N := by simp
      rw [hc] at h
      rw [← h]; simp
    rw [e]
    refine (continuous_finsetSum _ fun j _ => (cont_cc j).mul continuous_const).sub
      (continuous_finsetSum _ fun j hj => (ih _ ?_).mul (cont_cc _))
    have := mem_range.1 hj; omega
theorem cont_cS (k : ℕ) : Continuous fun g : ℕ → ℂ => cS N g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa [cS_zero] using continuous_const
    | succ k =>
      have e : (fun g : ℕ → ℂ => cS N g (k + 1)) = fun g =>
          ((k : ℂ) + 1)⁻¹ * ∑ j ∈ range (k + 1), cS N g j * (β N j (k + 1) - g (k + 1 - j)) := by
        funext g
        rw [← cS_succ, inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero k)]
      rw [e]
      refine continuous_const.mul (continuous_finsetSum _ fun j hj => (ih j (mem_range.1 hj)).mul
        (continuous_const.sub (continuous_apply _)))
theorem root_le (L : Multiset ℂ) {y : ℂ} (hy : y ∈ L) :
    ‖y‖ ≤ 1 + ∑ j ∈ range (Multiset.card L + 1), ‖cc L j‖ := by
  have hS : 0 ≤ ∑ j ∈ range (Multiset.card L + 1), ‖cc L j‖ := sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : ‖y‖ ≤ 1
  · linarith
  rw [not_le] at h
  have hy0 : y ≠ 0 := by rintro rfl; simp at h; linarith
  set w := y⁻¹ with hw
  have hwn : ‖w‖ ≤ 1 := by rw [hw, norm_inv]; exact inv_le_one_of_one_le₀ h.le
  have hq : (PP.q L).eval w = 0 := by
    rw [PP.q, Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨y, hy, rfl⟩, ?_⟩)
    simp [hw, hy0]
  rw [q_sum, Polynomial.eval_finsetSum, sum_range_succ'] at hq
  simp only [Polynomial.eval_monomial, cc_zero, pow_zero, mul_one] at hq
  have h1 : (1 : ℂ) = -∑ j ∈ range (Multiset.card L), cc L (j + 1) * w ^ (j + 1) := by
    linear_combination hq
  have h2 : (1 : ℝ) ≤ (∑ j ∈ range (Multiset.card L + 1), ‖cc L j‖) * ‖w‖ := by
    calc (1 : ℝ) = ‖∑ j ∈ range (Multiset.card L), cc L (j + 1) * w ^ (j + 1)‖ := by
          rw [← norm_neg, ← h1]; simp
      _ ≤ ∑ j ∈ range (Multiset.card L), ‖cc L (j + 1)‖ * ‖w‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_pow, pow_succ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hwn)) (norm_nonneg _)
      _ = (∑ j ∈ range (Multiset.card L), ‖cc L (j + 1)‖) * ‖w‖ := by rw [sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [sum_range_succ' (fun j => ‖cc L j‖)]
          have := norm_nonneg (cc L 0); linarith
  have h3 : ‖y‖ * ‖w‖ = 1 := by rw [← norm_mul, hw, mul_inv_cancel₀ hy0]; simp
  have h4 : 0 < ‖w‖ := by
    rcases (norm_nonneg w).lt_or_eq with h5 | h5
    · exact h5
    · rw [← h5] at h3; simp at h3
  have h5 : ‖y‖ ≤ ∑ j ∈ range (Multiset.card L + 1), ‖cc L j‖ := by
    refine le_of_mul_le_mul_right ?_ h4
    rw [h3]; exact h2
  linarith
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSeries
variable {N : ℕ}
def finExtendByZero (v : Fin (N + 1) → ℂ) (k : ℕ) : ℂ := if h : k < N + 1 then v ⟨k, h⟩ else 0
theorem continuous_finExtendByZero : Continuous (finExtendByZero (N := N)) := by
  refine continuous_pi fun k => ?_
  unfold finExtendByZero
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
def GeneratingSeriesValues (x : Fin N → ℂ) : Fin (N + 1) → ℂ := fun k => PerelomovPopovSequence₂ (univ.val.map x) k
theorem continuous_generatingSeriesValues : Continuous (GeneratingSeriesValues (N := N)) := continuous_pi fun _ => continuous_generatingSeries _
theorem bound (x0 : Fin N → ℂ) : ∃ R : ℝ, ∀ x : Fin N → ℂ, ‖GeneratingSeriesValues x - GeneratingSeriesValues x0‖ ≤ 1 → ‖x‖ ≤ R := by
  have hc : Continuous fun v : Fin (N + 1) → ℂ => ∑ j ∈ range (N + 1), ‖cS N (finExtendByZero v) j‖ :=
    continuous_finsetSum _ fun j _ => ((cont_cS j).comp continuous_finExtendByZero).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (GeneratingSeriesValues x0) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨1 + C, fun x hx => ?_⟩
  have hm : GeneratingSeriesValues x ∈ Metric.closedBall (GeneratingSeriesValues x0) 1 := by rwa [mem_closedBall_iff_norm]
  have h1 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC _ hm)
  have hcard : Multiset.card (univ.val.map x) = N := by simp
  have h2 : ∑ j ∈ range (N + 1), ‖cc (univ.val.map x) j‖ = ∑ j ∈ range (N + 1), ‖cS N (finExtendByZero (GeneratingSeriesValues x)) j‖ :=
    sum_congr rfl fun j hj => by
      have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [cc_eq_cS _ (by rw [hcard]; exact hj'), hcard]
      congr 1
      refine cS_congr (K := N) (fun k hk => ?_) j hj'
      simp [finExtendByZero, GeneratingSeriesValues, Nat.lt_succ_of_le hk]
  have hC0 : 0 ≤ 1 + C := by
    have := (norm_nonneg _).trans (hC _ (Metric.mem_closedBall_self zero_le_one)); linarith
  refine (pi_norm_le_iff_of_nonneg hC0).2 fun a => ?_
  have h3 := root_le (univ.val.map x) (y := x a) (Multiset.mem_map.2 ⟨a, by simp, rfl⟩)
  rw [hcard, h2] at h3
  linarith
theorem near (x0 : Fin N → ℂ) {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Fin N → ℂ,
    (∀ k ≤ N, ‖PerelomovPopovSequence₂ (univ.val.map x) k - PerelomovPopovSequence₂ (univ.val.map x0) k‖ ≤ ρ) →
    ∃ σ : Equiv.Perm (Fin N), ∀ j, ‖x (σ j) - x0 j‖ ≤ η := by
  obtain ⟨R, hR⟩ := bound x0
  set B : Set (Fin N → ℂ) := Metric.closedBall 0 R ∩ {x | ∀ σ : Equiv.Perm (Fin N), ∃ j, η ≤ ‖x (σ j) - x0 j‖} with hB
  have hcl : IsClosed {x : Fin N → ℂ | ∀ σ : Equiv.Perm (Fin N), ∃ j, η ≤ ‖x (σ j) - x0 j‖} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine isClosed_iInter fun σ => isClosed_iUnion_of_finite fun j => ?_
    exact isClosed_le continuous_const (((continuous_apply _).sub continuous_const).norm)
  have hK : IsCompact B := (isCompact_closedBall _ _).inter_right hcl
  have hf : Continuous fun x : Fin N → ℂ => ‖GeneratingSeriesValues x - GeneratingSeriesValues x0‖ := (continuous_generatingSeriesValues.sub continuous_const).norm
  have key : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x ∈ B, ρ < ‖GeneratingSeriesValues x - GeneratingSeriesValues x0‖ := by
    rcases B.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, le_rfl, by simp [h0]⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn h0 hf.continuousOn
    have hpos : 0 < ‖GeneratingSeriesValues m - GeneratingSeriesValues x0‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have h1 : univ.val.map m = univ.val.map x0 := inj (N := N) (by simp) (by simp) fun k hk => by
        have := congrFun (sub_eq_zero.1 h) ⟨k, Nat.lt_succ_of_le hk⟩
        simpa [GeneratingSeriesValues] using this
      obtain ⟨σ, hσ⟩ := perm_of h1
      obtain ⟨j, hj⟩ := hm.2 σ
      rw [hσ, sub_self, norm_zero] at hj
      exact absurd hj (not_le.2 hη)
    refine ⟨min 1 (‖GeneratingSeriesValues m - GeneratingSeriesValues x0‖ / 2), lt_min one_pos (by positivity), min_le_left _ _, fun x hx => ?_⟩
    have h2 : ‖GeneratingSeriesValues m - GeneratingSeriesValues x0‖ ≤ ‖GeneratingSeriesValues x - GeneratingSeriesValues x0‖ := hmin hx
    have h3 := min_le_right (1 : ℝ) (‖GeneratingSeriesValues m - GeneratingSeriesValues x0‖ / 2)
    linarith
  obtain ⟨ρ, hρ, hρ1, hρB⟩ := key
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have hn : ‖GeneratingSeriesValues x - GeneratingSeriesValues x0‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).2 fun k => hx k (Nat.lt_succ_iff.1 k.2)
  by_contra hcon
  have hbad : x ∈ B := by
    refine ⟨by simpa using hR x (hn.trans hρ1), fun σ => ?_⟩
    by_contra h
    simp only [not_exists, not_le] at h
    exact hcon ⟨σ, fun j => (h j).le⟩
  exact absurd (hρB x hbad) (not_lt.2 hn)
end TwistedTraceFormula.S.PerelomovPopovSeries
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
open Complex (I)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
theorem lieD_mul_map (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (f : H → ℂ) (x : H) (g : GL (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X f (x * j g) = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun g' => f (x * j g')) g := by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, MonoidHom.id_apply, map_mul, mul_assoc]
theorem pw_eR_mul_map (j : GL (Fin n) ℝ →* H) (f : H → ℂ) (x : H) (t : ℕ) : ∀ a b,
    (fun g => pw (eR j) t a b f (x * j g)) = pw (eR (MonoidHom.id _)) t a b (fun g' => f (x * j g')) := by
  induction t with
  | zero => intro a b; funext g; simp only [pw]; split_ifs <;> rfl
  | succ t ih =>
    intro a b; funext g
    simp only [pw, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eR, lieD_mul_map, ← ih c b]; rfl
theorem pw_eH_mul_map (s : ℂ) (j : GL (Fin n) ℂ →* H) (f : H → ℂ) (x : H) (t : ℕ) : ∀ a b,
    (fun g => pw (eH s j) t a b f (x * j g)) = pw (eH s (MonoidHom.id _)) t a b (fun g' => f (x * j g')) := by
  induction t with
  | zero => intro a b; funext g; simp only [pw]; split_ifs <;> rfl
  | succ t ih =>
    intro a b; funext g
    simp only [pw, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [eH, Pi.smul_apply, Pi.add_apply, lieD_mul_map]
    rw [← ih c b]
theorem gelfandTrace_real_comp_hom (j : GL (Fin n) ℝ →* H) (f : H → ℂ) (x : H) (t : ℕ) (g : GL (Fin n) ℝ) :
    gelfandInvariantTrace (eR j) t f (x * j g) = gelfandInvariantTrace (eR (MonoidHom.id _)) t (fun g' => f (x * j g')) g := by
  simp only [gelfandInvariantTrace, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => congrFun (pw_eR_mul_map j f x t a a) g
theorem gelfandTrace_complex_comp_hom (s : ℂ) (j : GL (Fin n) ℂ →* H) (f : H → ℂ) (x : H) (t : ℕ) (g : GL (Fin n) ℂ) :
    gelfandInvariantTrace (eH s j) t f (x * j g) = gelfandInvariantTrace (eH s (MonoidHom.id _)) t (fun g' => f (x * j g')) g := by
  simp only [gelfandInvariantTrace, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => congrFun (pw_eH_mul_map s j f x t a a) g
end TwistedTraceFormula.S
end
end
section
open Finset PowerSeries
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.TwistedGelfandTrace
def GeometricPowerSeries₂ (σ : ℂ) : PowerSeries ℂ := rescale σ (mk 1)
def Y (σ : ℂ) : PowerSeries ℂ := X * GeometricPowerSeries₂ σ
theorem geometricPowerSeries_mul_one_sub (σ : ℂ) : GeometricPowerSeries₂ σ * (1 - C σ * X) = 1 := by
  have h := congrArg (rescale σ) (mk_one_mul_one_sub_eq_one ℂ)
  simpa [GeometricPowerSeries₂, map_mul, map_sub, rescale_X] using h
theorem hasSubst_geometric_shift (σ : ℂ) : HasSubst (Y σ) :=
  HasSubst.of_constantCoeff_zero' (by simp [Y])
theorem coeff_geometricPowerSeries_pow (σ : ℂ) (k m : ℕ) : coeff m (GeometricPowerSeries₂ σ ^ (k + 1)) = (m + k).choose k * σ ^ m := by
  have h : GeometricPowerSeries₂ σ ^ (k + 1) = rescale σ (mk fun n => ((k + n).choose k : ℂ)) := by
    rw [GeometricPowerSeries₂, ← map_pow, mk_one_pow_eq_mk_choose_add]
  rw [h, coeff_rescale, coeff_mk, add_comm m k]; ring
theorem y_pow_lt (σ : ℂ) {t d : ℕ} (h : t < d) : coeff t (Y σ ^ d) = 0 := by
  rw [Y, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
theorem y_pow (σ : ℂ) {s k : ℕ} (h : k ≤ s) :
    coeff (s + 1) (Y σ ^ (k + 1)) = (s.choose k : ℂ) * σ ^ (s - k) := by
  rw [Y, mul_pow, coeff_X_pow_mul', if_pos (by omega), show s + 1 - (k + 1) = s - k by omega, coeff_geometricPowerSeries_pow,
    show s - k + k = s by omega]
theorem subst_Xmk (γ : ℕ → ℂ) (σ : ℂ) :
    subst (Y σ) (X * PowerSeries.mk γ) = X * PowerSeries.mk fun t => ∑ k ∈ range (t + 1), (t.choose k : ℂ) * σ ^ (t - k) * γ k := by
  ext t
  rw [coeff_subst' (hasSubst_geometric_shift σ), finsum_eq_sum_of_support_subset (s := range (t + 1))]
  · cases t with
    | zero => simp
    | succ s =>
      rw [sum_range_succ', coeff_succ_X_mul, coeff_mk]
      simp only [coeff_zero_X_mul, zero_mul, add_zero, coeff_succ_X_mul, coeff_mk, smul_eq_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [y_pow σ (by simpa [Nat.lt_succ_iff] using hk)]; ring
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    exact hd (by rw [y_pow_lt σ (by omega)]; simp)
theorem subst_lin (σ c : ℂ) : subst (Y σ) (1 - C c * X) * (1 - C σ * X) = 1 - C (c + σ) * X := by
  have h := geometricPowerSeries_mul_one_sub σ
  have e : subst (Y σ) (1 - C c * X) = 1 - C c * Y σ := by
    rw [← coe_substAlgHom (hasSubst_geometric_shift σ)]
    simp only [map_sub, map_one, map_mul]
    rw [coe_substAlgHom (hasSubst_geometric_shift σ), subst_X (hasSubst_geometric_shift σ), subst_C]
    rfl
  rw [e, Y, map_add]
  linear_combination (-C c * X) * h
theorem subst_ppP_mul_pow (L : Multiset ℂ) (σ s : ℂ) :
    subst (Y σ) (ppP L s) * (1 - C σ * X) ^ (Multiset.card L) = ppP (L.map (· + σ)) s := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [ppP, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, mul_one]
    rw [← coe_substAlgHom (hasSubst_geometric_shift σ), map_one]
  | cons l L ih =>
    have e1 : ppP (l ::ₘ L) s = (1 - C (l + s) * X) * ppP L s := by simp [ppP]
    have e2 : ppP ((l ::ₘ L).map (· + σ)) s = (1 - C (l + σ + s) * X) * ppP (L.map (· + σ)) s := by simp [ppP]
    rw [e1, e2, ← ih, subst_mul (hasSubst_geometric_shift σ), Multiset.card_cons, pow_succ,
      show l + σ + s = l + s + σ by ring]
    linear_combination (subst (Y σ) (ppP L s) * (1 - C σ * X) ^ (Multiset.card L)) * subst_lin σ (l + s)
section tw
variable {n : ℕ} {H : Type} {Op : Fin n → Fin n → (H → ℂ) → (H → ℂ)} {S : (H → ℂ) → Prop}
theorem coe_pwL_shift_eq_pw (G : IsGeneralLinearLieAction Op S) (M : ℂ) (m : ℕ) : ∀ (a b : Fin n) (v : G.V),
    ((MatrixPowerCommutators.pwL (fun a c => G.E a c + if a = c then M • (1 : Module.End ℂ G.V) else 0) m a b v : G.V) : H → ℂ) =
      pw (shO Op M) m a b v := by
  induction m with
  | zero => intro a b v; simp only [MatrixPowerCommutators.pwL, pw]; split_ifs <;> rfl
  | succ m ih =>
    intro a b v
    simp only [MatrixPowerCommutators.pwL, pw, LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ih c b v, LinearMap.add_apply, Submodule.coe_add]
    simp only [shO]
    split_ifs <;> rfl
theorem pw_shO_eq_binomial_sum (G : IsGeneralLinearLieAction Op S) (M : ℂ) (t : ℕ) (a b : Fin n) (f : H → ℂ) (hf : S f) :
    pw (shO Op M) t a b f = ∑ k ∈ range (t + 1), ((t.choose k : ℂ) * M ^ (t - k)) • pw Op k a b f := by
  have h := congrArg (fun e : Module.End ℂ G.V => ((e ⟨f, hf⟩ : G.V) : H → ℂ)) (binPw G.E M t a b)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, coe_pwL_shift_eq_pw,
    G.coe_pwL_eq_pw] at h
  exact h
theorem pw_shift_mem (G : IsGeneralLinearLieAction Op S) (M : ℂ) (t : ℕ) (a b : Fin n) (f : H → ℂ) (hf : S f) :
    S (pw (shO Op M) t a b f) := by
  have h := coe_pwL_shift_eq_pw G M t a b ⟨f, hf⟩
  have h2 := (MatrixPowerCommutators.pwL (fun a c => G.E a c + if a = c then M • (1 : Module.End ℂ G.V) else 0) t a b ⟨f, hf⟩).2
  rw [h] at h2
  exact h2
theorem pw_shift_mul (G : IsGeneralLinearLieAction Op S) (φ : H → ℂ) (σ N : ℂ)
    (hT : ∀ a b f, S f → Op a b (fun x => φ x * f x) =
      fun x => φ x * (Op a b f x + (if a = b then σ else 0) * f x)) (f : H → ℂ) (hf : S f) (t : ℕ) :
    ∀ a b, pw (shO Op N) t a b (fun x => φ x * f x) = fun x => φ x * pw (shO Op (N + σ)) t a b f x := by
  induction t with
  | zero =>
    intro a b
    funext x
    simp only [pw]
    split_ifs <;> simp
  | succ t ih =>
    intro a b
    funext x
    simp only [pw, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih c b]
    simp only [shO, Pi.add_apply]
    rw [hT a c _ (pw_shift_mem G _ t c b f hf)]
    by_cases h : a = c
    · simp only [h, if_true, Pi.smul_apply, smul_eq_mul, add_mul]; ring
    · simp only [h, if_false, Pi.zero_apply]; ring
theorem tw_tr (G : IsGeneralLinearLieAction Op S) (φ : H → ℂ) (σ N : ℂ) (t : ℕ)
    (hT : ∀ a b f, S f → Op a b (fun x => φ x * f x) =
      fun x => φ x * (Op a b f x + (if a = b then σ else 0) * f x)) (ψ : H → ℂ) (hψ : S ψ) :
    (∑ a, pw (shO Op N) t a a (fun g => φ g * ψ g)) =
      fun g => φ g * ∑ k ∈ range (t + 1), (t.choose k : ℂ) * (N + σ) ^ (t - k) * gelfandInvariantTrace Op k ψ g := by
  funext g
  simp only [Finset.sum_apply, pw_shift_mul G φ σ N hT ψ hψ t, pw_shO_eq_binomial_sum G (N + σ) t _ _ ψ hψ, gelfandInvariantTrace]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
end tw
end TwistedTraceFormula.S.TwistedGelfandTrace
namespace TwistedTraceFormula.S
open TwistedGelfandTrace
theorem twGtr : TwistedGelfandTraceShift := fun m N σ t => by
  refine ⟨fun ψ hψ => ?_, fun s ψ hs hψ => ?_⟩
  · refine tw_tr ((opsRC m _).1 (MonoidHom.id _)) (fun g => ((|g.val.det| : ℝ) : ℂ) ^ σ) σ N t (fun a b f hf => ?_) ψ hψ
    refine (twR m _ (MonoidHom.id _) _ f σ a b (fun x g => ?_) hf).2
    simp only [MonoidHom.id_apply, Units.val_mul, Matrix.det_mul, abs_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _) σ
  · refine tw_tr ((opsRC m _).2 s (MonoidHom.id _) hs) (fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ)) σ N t
      (fun a b f hf => ?_) ψ hψ
    refine (twC m _ (MonoidHom.id _) _ f σ s a b hs (fun x g => ?_) hf).2
    simp only [MonoidHom.id_apply, Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) (2 * σ)
theorem genShift : GenShift := fun γ L σ h => by
  have h' := congrArg (subst (Y σ)) h
  unfold PerelomovPopovGeneratingIdentity at h ⊢
  rw [subst_mul (hasSubst_geometric_shift σ), subst_sub (hasSubst_geometric_shift σ), subst_Xmk] at h'
  have h1 : subst (Y σ) (1 : PowerSeries ℂ) = 1 := by
    rw [← coe_substAlgHom (hasSubst_geometric_shift σ), map_one]
  rw [h1] at h'
  rw [← subst_ppP_mul_pow, ← subst_ppP_mul_pow, ← h']
  ring
end TwistedTraceFormula.S
end
end
