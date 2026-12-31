import Gln.Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.HilbertSpace
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace KFiniteVectors
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
variable {K : TotallyRealSubfield} {N : ℕ}
abbrev Fn (K : TotallyRealSubfield) (N : ℕ) := AutomorphicRepresentationsGL.GA K.K (Fin N) → ℂ
def ConstantTermsVanish (f : Fn K N) : Prop := ∀ g, SymplecticTransfer.Cuspidal (Γ1 K.K (Fin N)) (𝒩 K.K (Fin N)) (res1 (rt g f))
def Sim (Pi Pi' : Aut K N) : Prop :=
  (∀ v ρ, Pi.Loc v ρ → Pi'.Loc v ρ) ∧ ∀ w φ, Pi.Par w φ → Pi'.Par w φ
def Eqv (U : Submodule ℂ (Fn K N)) (T : Fn K N →ₗ[ℂ] Fn K N) : Prop := ∀ f ∈ U,
  (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, T (rt k f) = rt k (T f)) ∧ (∀ h, T (rt (1, h) f) = rt (1, h) (T f)) ∧
  ∀ w X, T (lieDerivativeAlong (jR w) X f) = lieDerivativeAlong (jR w) X (T f)
def cas (w : RP K.K) (f : Fn K N) : Fn K N :=
  ∑ i, ∑ j, lieDerivativeAlong (jR w) (single i j 1) (lieDerivativeAlong (jR w) (single j i 1) f)
structure Gd (V : Submodule ℂ (Fn K N)) : Prop where
  stab : Stab V
  af : ∀ f ∈ V, (∀ γ g, f (rationalToAdelicGL₄ K.K _ γ * g) = f g) ∧ Continuous f ∧ (∀ w g, SmoothG fun x => f (g * jR w x)) ∧
    IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N) f ∧ ∃ C r : ℝ, ∀ g, ‖f g‖ ≤ C * htA g ^ r
  cusp : ∀ f ∈ V, ConstantTermsVanish f
  cen : Cen V 0
  fin : ∀ f ∈ V, ∀ w, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : ℕ => (cas w)^[k] f))
def fs (π : Cusp K.K (Fin N)) : Submodule ℂ (Fn K N) := Submodule.span ℂ π.fin
def dz (z : ℂ) : Fn K N →ₗ[ℂ] Fn K N := mulFn fun g => (abI (adelicDet g) : ℂ) ^ z
def StSub : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (U V : Submodule ℂ (Fn K N)), AFs V → Stab U → U ≤ V → AFs U
def StMap : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (Pi : Aut K N) (U : Submodule ℂ (Fn K N)) (T : Fn K N →ₗ[ℂ] Fn K N),
  Stab U → U ≤ Pi.V → ¬ U ≤ Pi.W → Eqv U T → (∀ f ∈ U, T f = 0 → f ∈ Pi.W) → AFs (U.map T) →
  ∃ Pi' : Aut K N, Pi'.V = U.map T ∧ Pi'.W = (U ⊓ Pi.W).map T ∧ Sim Pi Pi'
def StSc : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (Pi : Aut K N) v ρ, Pi.Loc v ρ → SC ρ →
  ∃ U, Stab U ∧ U ≤ Pi.V ∧ ¬ U ≤ Pi.W ∧ ∀ f ∈ U, ConstantTermsVanish f
def StCen : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (Pi : Aut K N), 0 < N → (∀ f ∈ Pi.V, ConstantTermsVanish f) →
  ∃ (Pi' : Aut K N) (s : ℂ), Sim Pi Pi' ∧ (∀ f ∈ Pi'.V, ConstantTermsVanish f) ∧ Cen Pi'.V s
def StTw : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (V : Submodule ℂ (Fn K N)) (s : ℂ), 0 < N → AFs V → Stab V →
  (∀ f ∈ V, ConstantTermsVanish f) → Cen V s → ∃ z, Gd (V.map (dz z))
def DifferentiableVectorFiniteness : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AutomorphicRepresentationsGL.GA K.K (Fin N))) (μ : Measure (AutomorphicRepresentationsGL.GA K.K (Fin N))),
  IsFiniteMeasureOnCompacts μ → LocalHarmonicAnalysis.CompactApproximateIdentity π μ → ∀ (Y : Submodule ℂ π.E)
  (L : RP K.K → Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Module.End ℂ Y), (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, ∀ u ∈ Y, π.ρ k u ∈ Y) →
  (∀ w X (u : Y), HasDerivAt (fun t : ℝ => π.ρ (jR w (matrixExpGL X t)) u.1) (L w X u).1 0) →
  ∀ (M : Submodule ℂ (Fn K N)) (p : RP K.K → Polynomial ℂ), FiniteDimensional ℂ M → (∀ f ∈ M, Continuous f) →
  (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, ∀ f ∈ M, rt k f ∈ M) → (∀ w, p w ≠ 0) →
  FiniteDimensional ℂ (Submodule.span ℂ {u : π.E | ∃ T : Fn K N →ₗ[ℂ] Y, (∃ f ∈ M, u = T f) ∧ ∀ f ∈ M,
    (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K.K N, (T (rt k f)).1 = π.ρ k (T f)) ∧
    ∀ w, Polynomial.aeval (∑ i, ∑ j, L w (single i j 1) * L w (single j i 1)) (p w) (T f) = 0})
instance (priority := high) giMeas : MeasurableSpace (RP K.K → GL (Fin N) ℝ) := borel _
def sm (ν : Measure (RP K.K → GL (Fin N) ℝ)) (α : RP K.K → GL (Fin N) ℝ → ℂ) (f : Fn K N) : Fn K N :=
  fun g => ∫ x, (∏ w, α w (x w)) * f (g * ((x, 1), 1)) ∂ν
def SmoothedCuspFormsBounded : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (ν : Measure (RP K.K → GL (Fin N) ℝ)) (α : RP K.K → GL (Fin N) ℝ → ℂ)
  (f : Fn K N), 0 < N → ν.IsHaarMeasure → (∀ w, SmoothG (α w) ∧ HasCompactSupport (α w)) →
  (∀ γ g, f (rationalToAdelicGL₄ K.K _ γ * g) = f g) → Continuous f → (∀ᶠ h in nhds 1, rt (1, h) f = f) →
  (∃ C r : ℝ, ∀ g, ‖f g‖ ≤ C * htA g ^ r) → ConstantTermsVanish f → (∀ t g, f (scA (aI t) * g) = f g) →
  ∃ C, ∀ g, ‖sm ν α f g‖ ≤ C
def StBdd : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (V : Submodule ℂ (Fn K N)), 0 < N → Gd V → ∀ f ∈ V, ∃ C, ∀ g, ‖f g‖ ≤ C
def StProj : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (V : Submodule ℂ (Fn K N)), 0 < N → Gd V →
  (∀ f ∈ V, ∃ C, ∀ g, ‖f g‖ ≤ C) → ∀ f ∈ V, ∃ (r : ℕ) (π : Fin r → Cusp K.K (Fin N))
  (P : Fin r → Fn K N →ₗ[ℂ] Fn K N), (∀ i, Eqv V (P i) ∧ ∀ g ∈ V, P i g ∈ fs (π i)) ∧ f = ∑ i, P i f
def StIrr : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (π : Cusp K.K (Fin N)), 0 < N → Stab (fs π) ∧ fs π ≠ ⊥ ∧
  (∀ f ∈ fs π, ∀ (w : RP K.K) g, SmoothG fun x : GL (Fin N) ℝ => f (g * jR w x)) ∧ ∀ U ≤ fs π, Stab U → U = ⊥ ∨ U = fs π
def CuspIsAutomorphicFormSpace : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (π : Cusp K.K (Fin N)), 0 < N → AFs (fs π)
def StLoc : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (π : Cusp K.K (Fin N)) (Pi : Aut K N), Pi.V = fs π → Pi.W = ⊥ →
  (∀ v ρ, Pi.Loc v ρ ↔ π.IsLoc v ρ) ∧ ∀ w φ, Pi.Par w φ ↔ HasRealParameter (jR ⟨w, K.tr.isReal w⟩) π.1 φ
def StCusp : Prop := ∀ (K : TotallyRealSubfield) (N : ℕ) (Pi : Aut K N) v ρ, Pi.Loc v ρ → SC ρ → ∃ π : Cusp K.K (Fin N),
  (∀ v ρ, Pi.Loc v ρ → π.IsLoc v ρ) ∧ ∀ w φ, Pi.Par w φ → HasRealParameter (jR ⟨w, K.tr.isReal w⟩) π.1 φ
def StAsm : Prop := StSub → StMap → StSc → StCen → StTw → StBdd → StProj → StIrr → CuspIsAutomorphicFormSpace → StLoc → StCusp
end KFiniteVectors
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.SmoothedCuspBound
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K WhittakerFunctionals
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU)
open LocalHarmonicAnalysis.CuspFormDecay (comb conj_unif' wc wc_lt_wc_iff)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem core2 {φ : H → ℂ} (hc : Continuous φ) {Q : H → ℝ → Prop} {g : H} {A b b' ε0 ε : ℝ} {J : ℕ} (A0 : 0 ≤ A)
    (b0 : 0 ≤ b) (b0' : 0 ≤ b') (e0 : 0 < ε0) (e1 : 0 ≤ ε) (h0 : ‖φ g‖ ≤ b' * A)
    (h1 : ε ≤ ε0 → ∀ l : List H, l.length = J + 1 → (∀ y ∈ l, Q y ε) →
      ‖EisensteinContinuation.K.IteratedDifference₅ (l.map fun y u => u * y) (fun y => φ (g * y)) 1‖ ≤ b * ε ^ (J + 1) * A)
    {N : Subgroup H} [Countable Γ] [LocallyCompactSpace N] {ν : Measure N} {E S : Set N} (q : IsQ Γ N ν E)
    (hΓ : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) (hz : ∫ u in E, φ (u.1 * g) ∂ν = 0) (hS : ∀ Y ∈ S, Q (g⁻¹ * Y.1 * g) ε)
    (hE : ∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w : N, (∀ Y ∈ S, w * Y = Y * w) ∧
      (∀ z, φ (z * (g⁻¹ * w.1 * g)) = φ z) ∧ u = γ * Y * w) :
    ‖φ g‖ ≤ (b + b' / ε0 ^ (J + 1)) * ε ^ (J + 1) * A := by
  have p0 : 0 ≤ b' / ε0 ^ (J + 1) := by positivity
  by_cases hε : ε ≤ ε0
  swap
  · refine h0.trans (mul_le_mul_of_nonneg_right ?_ A0)
    have : ε0 ^ (J + 1) ≤ ε ^ (J + 1) := pow_le_pow_left₀ e0.le (not_le.1 hε).le _
    calc b' = b' / ε0 ^ (J + 1) * ε0 ^ (J + 1) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) this (by positivity) (by positivity)
  have := mz q (S := S) (W := {w | (∀ Y ∈ S, w * Y = Y * w) ∧ ∀ z, φ (z * (g⁻¹ * w.1 * g)) = φ z})
    (f := fun u => φ (u.1 * g)) (j := J) (B := b * ε ^ (J + 1) * A)
    (fun u hu => let ⟨γ, a, Y, b, w, c1, c2, c3⟩ := hE u hu; ⟨γ, a, Y, b, w, ⟨c1, c2⟩, c3⟩)
    (fun Y hY w hw => by rwa [mul_assoc, hw.1 Y hY, inv_mul_cancel_left]) (by fun_prop)
    (fun γ hγ u => by simp only [Subgroup.coe_mul, mul_assoc, hΓ _ hγ])
    (fun w hw u => by
      have : (u * w).1 * g = u.1 * g * (g⁻¹ * w.1 * g) := by simp [mul_assoc]
      rw [this, hw.2])
    fun L k1 k2 => by
      rw [iteratedDifference_eq_of_forall2 (g := fun y => φ (g * y)) (fun _ u x => x = g⁻¹ * u.1 * g) L.length
        (fun _ _ _ h => h) (fun _ u x _ h => by rw [h]; congr 1; simp [mul_assoc])
        (l' := (L.map fun Y => g⁻¹ * Y.1 * g).map fun y u => u * y) ?_ 0 1 1 (by simp) (by simp)]
      · refine h1 hε _ (by simp [k1]) fun y hy => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
        exact hS Y (k2 Y hY)
      · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        rintro Y hY k u x rfl
        simp [mul_assoc]
  rw [hz, sub_zero] at this
  simp only [OneMemClass.coe_one, one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) A0)
theorem bdd [Nonempty ι] (X : IsNormOneEmbedding D j Γ) (P : KD D ι) [Countable Γ] {𝒩 : Set (Subgroup H)}
    (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩) {φ : H → ℂ} (hc : Continuous φ) (hΓ : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x)
    (hz : Cuspidal Γ 𝒩 φ) (aw : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → φ (z * y) = φ z)
    (hd : ∀ ω Y : Set (GL ι (R × B)), IsCompact ω → IsCompact Y → ∃ p : ℕ, ∀ J : ℕ, ∃ b ε0 : ℝ, 0 ≤ b ∧ 0 < ε0 ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → ∀ (ε : ℝ) (l : List H), 0 ≤ ε →
      ε ≤ ε0 → l.length = J → (∀ y ∈ l, pF (j y) = 1 ∧ d1 (j y)⁻¹ ≤ ε) →
      ‖EisensteinContinuation.K.IteratedDifference₅ (l.map fun y u => u * y) (fun y => φ (g * y)) 1‖ ≤ b * ε ^ J * Real.exp h ^ p) :
    ∃ C, ∀ g, ‖φ g‖ ≤ C := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := X.sieg P
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨p, Hd⟩ := hd ω Ω hω hΩ
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  obtain ⟨b', ε', b0', e0', H0⟩ := Hd 0
  obtain ⟨b, ε0, b0, e0, H1⟩ := Hd (n * p + 1)
  have H0' := fun g υ hυ k hk τ h h0 h1 h2 => H0 g υ hυ k hk τ h h0 h1 h2 0 [] le_rfl e0'.le rfl (by simp)
  simp only [List.map_nil, EisensteinContinuation.K.IteratedDifference₅, mul_one, pow_zero] at H0'
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) → ‖φ g‖ ≤ B' := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup X.isClosed_comap_radical
    obtain ⟨ν, E', q⟩ := X.isQ (c := c0)
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (X.emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨(b + b' / ε0 ^ (n * p + 1)) * c3 ^ (n * p + 1) * Real.exp D' ^ p, fun g υ hυ k hk τ s eg s0 hH hs => ?_⟩
    have hh : 0 ≤ D' + n * s := by positivity
    refine (core2 hc (Q := fun y ε => pF (j y) = 1 ∧ d1 (j y)⁻¹ ≤ ε) (ε := c3 / Real.exp s) (by positivity) b0 b0' e0
      (by positivity) (H0' g υ hυ k hk τ _ hh hH eg) (fun e l => H1 g υ hυ k hk τ _ hh hH eg _ l (by positivity) e)
      (S := {Y | j Y.1 ∈ T}) q hΓ (hz _ (h𝒩 c0 hc0) ν E' q g) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_).trans ?_
    · simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      refine ⟨X.mkN _ h1, (X.gam _).2 ⟨η, (X.embedding_mk_radical _ _).symm⟩, X.mkN Y (hTN Y h2).1, by
        rwa [mem_setOf_eq, X.embedding_mk_radical], X.mkN w h4, fun Y' hY' => Subtype.ext (X.emb.injective ?_), fun z => ?_,
        Subtype.ext (X.emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [map_inv, map_mul, X.embedding_mk_radical]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact h6
    · have a1 := Real.one_le_exp s0
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, div_pow]
      calc _ = (b + b' / ε0 ^ (n * p + 1)) * c3 ^ (n * p + 1) * Real.exp D' ^ p / Real.exp s := by
            rw [pow_succ (Real.exp s)]; field_simp
        _ ≤ _ := div_le_self (by positivity) a1
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (b' * Real.exp D' ^ p), fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [← hΓ γ hγ]
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (H0' _ υ hυ _ kΩ τ _ (by positivity) h e1)
  · exact le_max_of_le_left ((hB' c0 hc0 _ υ hυ _ kΩ τ s e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end KFiniteVectors.SmoothedCuspBound
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.SmoothedCuspBound
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField
open LocalHarmonicAnalysis.CuspFormDecay (Ker)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem ent_le {A : Type} [NormedRing A] (x : ι → ι → A) (a b) : ‖x a b‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)
theorem inv_card_le_max_norm_of_mul_eq_one (x y : Matrix ι ι ℝ) (h : x * y = 1) :
    1 / (Fintype.card ι : ℝ) ≤ max ‖fun a b => x a b‖ ‖fun a b => y a b‖ := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  set m := max ‖fun a b => x a b‖ ‖fun a b => y a b‖
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have m0 : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have e : (1 : ℝ) ≤ Fintype.card ι * (m * m) := by
    have := congrFun (congrFun h a) a
    rw [mul_apply, one_apply_eq] at this
    rw [← this, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun c _ => (le_abs_self _).trans ((norm_mul_le (x a c) (y c a)).trans
      (mul_le_mul (le_max_of_le_left (ent_le (fun a b => x a b) a c)) (le_max_of_le_right (ent_le (fun a b => y a b) c a))
        (norm_nonneg _) m0))
  rw [div_le_iff₀ (by linarith)]
  by_contra hc
  have : m ≤ 1 := by nlinarith
  nlinarith
theorem one_le_max_norm_of_mul_eq_one {L : Type} [Field L] [NumberField L] (x y : Matrix ι ι (FiniteAdeles₄ L)) (h : x * y = 1) (v) :
    1 ≤ max ‖fun a b => ev v (x a b)‖ ‖fun a b => ev v (y a b)‖ := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  set m := max ‖fun a b => ev v (x a b)‖ ‖fun a b => ev v (y a b)‖
  have m0 : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have e : ‖ev v ((x * y) a a)‖ ≤ m * m := by
    rw [mul_apply, map_sum]
    refine Finset.sum_induction _ (‖·‖ ≤ m * m) (fun _ _ => SymplecticTransfer.norm_add_le_of_le_local) (by simpa using mul_nonneg m0 m0) fun c _ => ?_
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (le_max_of_le_left (ent_le (fun a b => ev v (x a b)) a c))
      (le_max_of_le_right (ent_le (fun a b => ev v (y a b)) c a)) (norm_nonneg _) m0)
  rw [h, one_apply_eq, map_one, norm_one] at e
  nlinarith
def hF {L : Type} [Field L] [NumberField L] (g : GL ι (FiniteAdeles₄ L)) : ℝ :=
  ∏ᶠ v, max ‖fun a b => ev v (g.val a b)‖ ‖fun a b => ev v (g⁻¹.val a b)‖
theorem hF_ge {L : Type} [Field L] [NumberField L] (g : GL ι (FiniteAdeles₄ L)) : 1 ≤ hF g :=
  finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun v => one_le_max_norm_of_mul_eq_one _ _ g.mul_inv v
def hv {L : Type} [Field L] [NumberField L] (v : AdelicSymplecticBasics.Pl L) (g : GL ι (FiniteAdeles₄ L)) : ℝ := ‖fun a b => ev v (g.val a b)‖
theorem continuous_local_height {L : Type} [Field L] [NumberField L] (v : AdelicSymplecticBasics.Pl L) : Continuous (hv (ι := ι) v) :=
  (continuous_pi fun a => continuous_pi fun b => (ev_cont v).comp (SymplecticTransfer.gl_entry_cont a b)).norm
theorem hF_le {L : Type} [Field L] [NumberField L] {S : Set (GL ι (FiniteAdeles₄ L))} (hS : IsCompact S) :
    ∃ b, ∀ g ∈ S, hF g ≤ b := by
  have h1 : IsCompact (⋃ a, ⋃ b, (fun g : GL ι (FiniteAdeles₄ L) => g.val a b) '' (S ∪ S⁻¹)) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => (hS.union hS.inv).image (SymplecticTransfer.gl_entry_cont a b)
  obtain ⟨T, hT⟩ := exists_subset_integralOutside_of_isCompact h1
  have c : Continuous fun g : GL ι (FiniteAdeles₄ L) => ∏ v ∈ T, max (hv v g) (hv v g⁻¹) :=
    continuous_finsetProd _ fun v _ => (continuous_local_height v).max ((continuous_local_height v).comp continuous_inv)
  obtain ⟨b, hb⟩ := hS.bddAbove_image c.continuousOn
  have k (v) (h : v ∉ T) : ∀ x ∈ S ∪ S⁻¹, hv v x ≤ 1 := fun x hx =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => by
      have : x.val a b ∈ AfT T := hT (mem_iUnion₂.2 ⟨a, b, x, hx, rfl⟩)
      exact this v h
  refine ⟨b, fun g hg => le_trans (le_of_eq ?_) (hb ⟨g, hg, rfl⟩)⟩
  show ∏ᶠ v, max (hv v g) (hv v g⁻¹) = _
  refine finprod_eq_prod_of_mulSupport_subset _ fun v h0 => by_contra fun h => h0 (le_antisymm ?_ (one_le_max_norm_of_mul_eq_one _ _ g.mul_inv v))
  exact max_le (k v h _ (.inl hg)) (k v h _ (.inr (inv_mem_inv.2 hg)))
variable {K : TotallyRealSubfield} {N : ℕ}
theorem re_le (g : AutomorphicRepresentationsGL.GA K.K (Fin N)) (w) : ‖fun a b => (g.1.1 w).val a b‖ ≤ ‖matL (jG (K := K.K) g)‖ :=
  have k (m : Fin N → Fin N → ArchimedeanCompletionProduct K.K) : ‖fun a b => (m a b).1 w‖ ≤ ‖m‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b =>
      ((norm_le_pi_norm (m a b).1 w).trans (norm_fst_le _)).trans
        ((norm_le_pi_norm (m a) b).trans (norm_le_pi_norm _ a))
  k (matL (jG (K := K.K) g))
theorem growth [NeZero N] {f : Fn K N} {C r : ℝ} (hf : ∀ g, ‖f g‖ ≤ C * htA g ^ r) : ∃ p : ℕ,
    ∀ ω Y : Set (GL (Fin N) (AdeleRingProduct K.K)), IsCompact ω → IsCompact Y → ∃ b, 0 ≤ b ∧ ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h →
    (∀ i, |τ i| ≤ h) → jG (K := K.K) g = υ * aT τ * k → ‖f g‖ ≤ b * Real.exp h ^ p := by
  set m := Fintype.card (RP K.K)
  set n : ℝ := (Fintype.card (Fin N) : ℝ)
  have n0 : 0 < n := by simp [n, NeZero.pos N]
  refine ⟨m * ⌈|r|⌉₊, fun ω Y hω hY => ?_⟩
  have pc : Continuous (pF : GL (Fin N) (AdeleRingProduct K.K) → _) := SymplecticTransfer.glMap_cont continuous_snd
  obtain ⟨b, hb⟩ := hF_le ((hω.mul hY).image pc)
  obtain ⟨M, hm⟩ := ((hω.union hω.inv).union (hY.union hY.inv)).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  set A := n * (n * (|M| * 1) * |M|)
  set c := (1 / n) ^ m
  have c0 : 0 < c := by positivity
  refine ⟨|C| * (c ^ r * (A ^ m * |b| / c) ^ ⌈|r|⌉₊), by positivity, fun g υ hυ k hk τ h h0 hτ e => ?_⟩
  have am := fun x hx => (hm x hx).trans (le_abs_self M)
  have b1 : ‖matL (jG (K := K.K) g)‖ ≤ A * Real.exp h := by
    rw [e]
    exact (mat3 _ _ _ (am _ (.inl (.inl hυ))) (aT_norm hτ) (am _ (.inr (.inl hk)))).trans_eq (by ring)
  have b2 : ‖matL (jG (K := K.K) g⁻¹)‖ ≤ A * Real.exp h := by
    rw [map_inv, e, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, aT_inv]
    exact (mat3 _ _ _ (am _ (.inr (.inr (inv_mem_inv.2 hk)))) (aT_norm (h := h) fun i => by simpa using hτ i)
      (am _ (.inl (.inr (inv_mem_inv.2 hυ))))).trans_eq (by ring)
  have pg : pF (jG (K := K.K) g) ∈ pF '' (ω * Y) := ⟨_, ⟨υ, hυ, k, hk, rfl⟩, by rw [e]; simp [aT_F]⟩
  have f1 : hF g.2 ≤ |b| := (hb _ pg).trans (le_abs_self _)
  have f0 := hF_ge g.2
  have l : c ≤ htA g := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) f0)
    rw [show c = ∏ _w : RP K.K, 1 / n by simp [c, m]]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => inv_card_le_max_norm_of_mul_eq_one _ _ (g.1.1 w).mul_inv
  have u : htA g ≤ (A * Real.exp h) ^ m * |b| := by
    refine mul_le_mul ?_ f1 (zero_le_one.trans f0) (by positivity)
    rw [show (A * Real.exp h) ^ m = ∏ _w : RP K.K, A * Real.exp h by simp [m]]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => max_le ((re_le g w).trans b1)
      ((re_le g⁻¹ w).trans b2)
  have o : 1 ≤ htA g / c := (one_le_div c0).2 l
  have : htA g ^ r ≤ c ^ r * (htA g / c) ^ ⌈|r|⌉₊ := by
    rw [← mul_div_cancel₀ (htA g) c0.ne', Real.mul_rpow c0.le (by linarith), mul_div_cancel₀ (htA g) c0.ne',
      ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le o ((le_abs_self r).trans (Nat.le_ceil _)))
      (by positivity)
  have p0 : 0 < htA g := c0.trans_le l
  calc _ ≤ _ := hf g
    _ ≤ |C| * (c ^ r * ((A * Real.exp h) ^ m * |b| / c) ^ ⌈|r|⌉₊) :=
      mul_le_mul (le_abs_self C) (this.trans (by gcongr)) (by positivity) (abs_nonneg _)
    _ = _ := by
      rw [pow_mul, mul_assoc |C|, mul_assoc (c ^ r), ← mul_pow (A ^ m * |b| / c), mul_pow A]; congr 3; ring
theorem exists_contDiff_extension {α : GL (Fin N) ℝ → ℂ} (h : SmoothG α) (hs : HasCompactSupport α) :
    ∃ a : (Fin N → Fin N → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ∀ g, α g = a fun i j => g.val i j := by
  obtain ⟨F, h1, h2⟩ := h
  have ho : IsOpen {x : Fin N → Fin N → ℝ | (Matrix.of x).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det (A := fun x : Fin N → Fin N → ℝ => Matrix.of x) continuous_id) continuous_const
  refine ⟨{x : Fin N → Fin N → ℝ | (Matrix.of x).det ≠ 0}.indicator F, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun g => by rw [indicator_of_mem (by exact g.det_ne_zero), h2]⟩
  by_cases hx : (Matrix.of x).det = 0
  · have hc := (hs.isCompact.image (f := fun g : GL (Fin N) ℝ => fun i j => g.val i j)
      (continuous_pi fun i => continuous_pi fun j => SymplecticTransfer.gl_entry_cont i j)).isClosed
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds (x := x) (by rintro ⟨g, -, rfl⟩; exact g.det_ne_zero hx)] with y hy
    refine indicator_apply_eq_zero.2 fun h0 => ?_
    exact (h2 (GeneralLinearGroup.mkOfDetNeZero (of y) h0)).symm.trans
      (image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩)
  · refine (h1.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hx] with y hy using indicator_of_mem hy _
abbrev RealPlacesGL (K : TotallyRealSubfield) (N : ℕ) := RP K.K → GL (Fin N) ℝ
instance : BorelSpace (RealPlacesGL K N) := ⟨rfl⟩
def iH : RealPlacesGL K N →* AutomorphicRepresentationsGL.GA K.K (Fin N) := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
theorem iH_cont : Continuous (iH : RealPlacesGL K N → _) := by
  show Continuous fun x : RealPlacesGL K N => (((x, 1), 1) : AutomorphicRepresentationsGL.GA K.K (Fin N))
  fun_prop
theorem near (V : Set (RealPlacesGL K N)) (hV : V ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ y : RealPlacesGL K N, d1 (jG (K := K.K) (iH y⁻¹)) ≤ δ → y ∈ V := by
  have c : Continuous fun g : GL (Fin N) (AdeleRingProduct K.K) => (fun w => (GeneralLinearGroup.map (eR w) g)⁻¹ : RealPlacesGL K N) :=
    continuous_pi fun w => (SymplecticTransfer.glMap_cont (continuous_realComponent w)).inv
  obtain ⟨δ, d0, hδ⟩ := near_L (c.continuousAt.preimage_mem_nhds (x := 1) (t := V) (by
    simp only [map_one, inv_one]; exact hV))
  refine ⟨δ, d0, fun y hy => ?_⟩
  have e : (FlathNumberField.tG (jG (K := K.K) (iH y⁻¹))).1.1 = y⁻¹ := by rw [tG_jG_eq_self]; rfl
  have : ((FlathNumberField.tG (jG (K := K.K) (iH y⁻¹))).1.1)⁻¹ ∈ V := hδ _ (congrArg Prod.snd (tG_jG_eq_self (iH y⁻¹))) hy
  rwa [e, inv_inv] at this
theorem ker {α : RP K.K → GL (Fin N) ℝ → ℂ} (h : ∀ w, SmoothG (α w) ∧ HasCompactSupport (α w)) :
    Ker (Fin N → Fin N → ArchimedeanCompletionProduct K.K) (⊤ : Subgroup (RealPlacesGL K N)) (fun x => d1 (jG (K := K.K) (iH x))) (fun x => ∏ w, α w (x w)) := by
  choose a a1 a2 using fun w => exists_contDiff_extension (h w).1 (h w).2
  have mc : Continuous fun x : RealPlacesGL K N => matL (jG (K := K.K) (iH x)) := continuous_archimedeanMatrix₂.comp (isClosedEmbedding_jG.continuous.comp iH_cont)
  have cd : ContDiff ℝ (⊤ : ℕ∞) fun m : Fin N → Fin N → ArchimedeanCompletionProduct K.K => ∏ w, a w fun i j => (m i j).1 w :=
    contDiff_prod fun w _ => (a1 w).comp (by fun_prop)
  have e : ∀ x : RealPlacesGL K N, ∏ w, α w (x w) = ∏ w, a w fun i j => (matL (jG (K := K.K) (iH x)) i j).1 w := fun x =>
    Finset.prod_congr rfl fun w _ => a2 w _
  refine ⟨(cd.continuous.comp mc).congr fun x => (e x).symm,
    HasCompactSupport.intro (isCompact_univ_pi fun w => (h w).2.isCompact) fun x hx => ?_, fun V hV => ?_,
    fun x => matL (jG (K := K.K) (iH x)), fun x => lL (matL (jG (K := K.K) (iH x)) - matL (1 : GL (Fin N) (AdeleRingProduct K.K))), Fintype.card (Fin N), 1,
    _, fun _ => 1, mc, by positivity, fun g x => by simp only [step_leftMul_archimedeanMatrix, map_mul], fun g => norm_leftMul_le _, cd,
    by simp, fun y _ g => by rw [mul_one]; exact e _⟩
  · obtain ⟨w, hw⟩ := not_forall.1 fun h => hx fun w _ => h w
    exact Finset.prod_eq_zero (Finset.mem_univ w) (image_eq_zero_of_notMem_tsupport hw)
  · exact (near V hV).imp fun δ h => ⟨h.1, fun y _ => h.2 y⟩
end KFiniteVectors.SmoothedCuspBound
end
end
