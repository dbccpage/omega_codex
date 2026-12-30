import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.ArchimedeanChains
open NumberField MeasureTheory Matrix Filter Topology
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ConstantTermDecay
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG)
open UnitaryConverseTheorem.A (jH lA)
open TwistedTraceFormula.S (UB cT constantTermOnLevi pw gelfandInvariantTrace eR eH)
open TwistedTraceFormula.S.BlockUnipotentRadical TwistedTraceFormula.S.ArchimedeanLocalInduction TwistedTraceFormula.S.LeviLieAction
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)} {l : UnitaryConverseTheorem.Lev n} {ν : Measure (UB K l.β)} {E : Set (UB K l.β)}
  {F F1 F2 F3 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
theorem c_cont (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) : Continuous (cT ν E F) := by
  have e : cT ν E F = fun a => cG ν E (fG F) (jG a) := funext fun a => cT_eq_cG ν E F a
  rw [e]
  exact (smooth_constantTerm (f := fG F) H.hum q).cont.comp isClosedEmbedding_jG.continuous
theorem c_der (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X a) :
    HasDerivAt (fun t => cT ν E F (a * j (AutomorphicRepresentationsGL.matrixExpGL X t))) (cT ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) a) 0 := by
  simp only [cT_eq_cG, map_mul]
  exact H.cG_has D q X (jG a)
theorem c_lie (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (X) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (cT ν E F) = cT ν E (AutomorphicRepresentationsGL.lieDerivativeAlong j X F) := funext fun a => (c_der D H q X a).deriv
theorem c_comb (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (H1 : G0 j l ν E F1) (H2 : G0 j l ν E F2) {c1 c2 : ℂ}
    (h : ∀ a, F3 a = c1 * F1 a + c2 * F2 a) : cT ν E F3 = c1 • cT ν E F1 + c2 • cT ν E F2 := by
  have i : ∀ {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}, Continuous F → ∀ x, Integrable (fun u : UB K l.β => F (u.1.1 * x)) (ν.restrict E) :=
    fun hF x => ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q (hF.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
  funext a
  simp only [cT, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((i H1.fc _).const_mul _) ((i H2.fc _).const_mul _), integral_const_mul, integral_const_mul]
theorem smooth_constantTerm₃ (hn : 1 ≤ n) (D : Dir j) (H : G0 j l ν E F) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (a) :
    AutomorphicRepresentationsGL.SmoothG fun g => cT ν E F (a * j g) := by
  let u : {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} → GL (Fin n) 𝕜 → ℂ := fun α g => cT ν E α.1 (a * j g)
  let d : {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} → (Fin n → Fin n → 𝕜) → {F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // G0 j l ν E F} :=
    fun α Y => ⟨AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of Y) α.1, α.2.lie hn D q _⟩
  have L : LF u d := by
    refine ⟨fun α => (c_cont α.2 q).comp (continuous_const.mul D.cont), ?_, ?_, ?_⟩
    · intro α Y g
      have := c_der D α.2 q (Matrix.of Y) (a * j g)
      simpa only [u, d, map_mul, mul_assoc] using this
    · intro α Y Y' g
      have e := c_comb (F3 := AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of (Y + Y')) α.1) q (α.2.lie hn D q (Matrix.of Y))
        (α.2.lie hn D q (Matrix.of Y')) (c1 := 1) (c2 := 1) (fun x => by
          rw [one_mul, one_mul]
          exact α.2.lieD_add _ _ x)
      simp only [u, d, e, one_smul, Pi.add_apply]
    · intro α c Y g
      have e := c_comb (F3 := AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.of (c • Y)) α.1) q (α.2.lie hn D q (Matrix.of Y))
        (α.2.lie hn D q (Matrix.of Y)) (c1 := (c : ℂ)) (c2 := 0) (fun x => by
          rw [zero_mul, add_zero]
          exact α.2.lieD_smul _ _ x)
      simp only [u, d, e, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul]
  exact L.smooth ⟨F, H⟩
variable {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
include R in
theorem c_sum (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {ι : Type} (s : Finset ι)
    (Fc : ι → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (H0 : G0 j l ν E F) (h : ∀ c ∈ s, G0 j l ν E (Fc c)) :
    G0 j l ν E (∑ c ∈ s, Fc c) ∧ cT ν E (∑ c ∈ s, Fc c) = ∑ c ∈ s, cT ν E (Fc c) := by
  refine ⟨(G0.sum (R := R) (ℓ := 0) q s Fc H0 h).1, ?_⟩
  funext a
  simp only [cT, Finset.sum_apply]
  exact integral_finsetSum _ fun c hc => ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q
    ((h c hc).fc.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
def Good (j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n)) (ν : Measure (UB K l.β)) (E : Set (UB K l.β))
    (Eo : Fin n → Fin n → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) → (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)) : Prop :=
  ∀ a b F', G0 j l ν E F' → G0 j l ν E (Eo a b F') ∧ cT ν E (Eo a b F') = Eo a b (cT ν E F')
include R in
theorem constantTerm_operatorPow (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {Eo} (hE : Good j ν E Eo) (H : G0 j l ν E F) (m : ℕ) :
    ∀ a b, G0 j l ν E (pw Eo m a b F) ∧ cT ν E (pw Eo m a b F) = pw Eo m a b (cT ν E F) := by
  induction m with
  | zero =>
    intro a b
    simp only [pw]
    by_cases h : a = b
    · rw [if_pos h, if_pos h]; exact ⟨H, rfl⟩
    · simp only [if_neg h]
      have S := c_sum R q (∅ : Finset (Fin n)) (fun _ => F) H (by simp)
      simpa using S
  | succ m ih =>
    intro a b
    simp only [pw]
    have S := c_sum R q Finset.univ (fun c => Eo a c (pw Eo m c b F)) H fun c _ => (hE a c _ (ih c b).1).1
    exact ⟨S.1, S.2.trans (Finset.sum_congr rfl fun c _ => by rw [(hE a c _ (ih c b).1).2, (ih c b).2])⟩
include R in
theorem gelfand_eigenvalue_constantTerm (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) {Eo} (hE : Good j ν E Eo) (H : G0 j l ν E F) (m : ℕ) {c : ℂ}
    (h : gelfandInvariantTrace Eo m F = c • F) : gelfandInvariantTrace Eo m (cT ν E F) = c • cT ν E F := by
  have S := c_sum R q Finset.univ (fun a => pw Eo m a a F) H fun a _ => (constantTerm_operatorPow R q hE H m a a).1
  have z : ∀ a, (c • F) a = c * F a + 0 * F a := fun a => by simp
  calc gelfandInvariantTrace Eo m (cT ν E F) = ∑ a, pw Eo m a a (cT ν E F) := rfl
    _ = ∑ a, cT ν E (pw Eo m a a F) := Finset.sum_congr rfl fun a _ => (constantTerm_operatorPow R q hE H m a a).2.symm
    _ = cT ν E (gelfandInvariantTrace Eo m F) := S.2.symm
    _ = cT ν E (c • F) := by rw [h]
    _ = _ := by rw [c_comb q H H z]; simp
theorem good_r (hn : 1 ≤ n) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E) (D : Dir j) : Good j ν E (eR j) :=
  fun a b F' H => ⟨H.lie hn D q _, (c_lie D H q _).symm⟩
theorem good_h {j : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n)} (hn : 1 ≤ n) (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (UB K l.β) ν E)
    (D : Dir j) (s : ℂ) : Good j ν E (eH s j) := fun a b F' H => by
  have HX := H.lie hn D q (Matrix.single a b 1)
  have HY := H.lie hn D q (Complex.I • Matrix.single a b 1)
  have z : ∀ x, eH s j a b F' x = (1 / 2 : ℂ) * AutomorphicRepresentationsGL.lieDerivativeAlong j (Matrix.single a b 1) F' x +
      ((1 / 2 : ℂ) * s) * AutomorphicRepresentationsGL.lieDerivativeAlong j (Complex.I • Matrix.single a b 1) F' x := fun x => by
    simp only [eH, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  refine ⟨HX.comb q HY z, ?_⟩
  rw [c_comb q HX HY z]
  funext x
  simp only [eH, c_lie D H q, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
end ArtinAllFieldsLemmas.ConstantTermDecay
