import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.EpsilonExponentArtinConductor₂
variable {x : LF} {n : ℕ}
theorem q_two (x : LF) : 2 ≤ x.q := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact M.q ▸ (WeilDeligneTheory.weil.phi M.pt).2.2.1
theorem residueCard_cast_ne_zero (x : LF) : (x.q : ℂ) ≠ 0 := by
  have := q_two x
  exact_mod_cast (by omega : x.q ≠ 0)
theorem exponent_eq_of_const_mul_cpow_eq {c c' : ℂ} {A B : ℤ} (hc : c ≠ 0)
    (h : ∀ s : ℂ, c * (x.q : ℂ) ^ (-((A : ℂ) * s)) = c' * (x.q : ℂ) ^ (-((B : ℂ) * s))) : A = B := by
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := h 1
  simp only [mul_one] at h1
  rw [← h0] at h1
  have h2 := mul_left_cancel₀ hc h1
  rw [← Int.cast_neg, ← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast] at h2
  have h3 : (x.q : ℝ) ^ (-A) = (x.q : ℝ) ^ (-B) := Complex.ofReal_injective (by push_cast; exact h2)
  have q2 : (2 : ℝ) ≤ x.q := by exact_mod_cast q_two x
  have := zpow_right_injective₀ (a := (x.q : ℝ)) (by linarith) (by linarith) h3
  omega
theorem epsilon_exponent_eq_artinCond (hM : MOD) (hA : EpsilonArtinConductor.EpsilonExponentArtinConductor) (hMod : GaloisExtensionModelsExist) (hS : ArtinConductorSumComparison) (hP : EpsilonAdditiveCharacterChange) (hD : InertiaInvariantsDeterminant) (hL : AdditiveCharacterLevelComparison)
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (h : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) {Φ : x.W} {d : ℤ} (hΦ : deg Φ = -1)
    (hd : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} d)
    {L : IntermediateField x.K x.Kb} (hT : Through V L) : ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧ artinCond V L = m ∧ 0 ≤ m ∧
      ∀ s, V.eps ε Φ D.ψ s = c * (x.q : ℂ) ^ (-(((m + n * d : ℤ) : ℂ) * s)) := by
  obtain ⟨M, N, G⟩ := hMod x L hT.1 hT.2.1
  obtain ⟨hF, hart, h0, -⟩ := hS x M N L n V G hT
  have K := LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic
  obtain ⟨b, hb, hE⟩ := hA M.pt N n (M.ch V.tr) G.lev (K.isCh x M n V) hF
  obtain ⟨c, c0, hc⟩ := hP M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) n (M.ch V.tr) b (K.good x M D.ψ D.cont D.ne) (K.isCh x M n V) hE
  obtain ⟨hle, -, c', c'0, hc'⟩ := hD x n V Φ hΦ
  have hlev := hL x M D.ψ D.cont D.ne
  have hdn : d = WeilDeligneTheory.nPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) := (hd.unique hlev.1).trans hlev.2
  have hε := fun U : WD x n => (hM a ε r h x M).2.1 D n U
  have hb' : ramSum V L = b := by
    have : ((ramSum V L : ℚ) : ℂ) = ((b : ℚ) : ℂ) := by rw [← hart, hb]; simp
    exact_mod_cast this
  have hb0 : 0 ≤ b := by
    rw [hb'] at h0
    exact_mod_cast h0
  refine ⟨b + (Module.finrank ℂ V.inv - Module.finrank ℂ V.inertiaInvariantsKerMonodromy : ℤ), c * c', mul_ne_zero c0 c'0, ?_, by omega, ?_⟩
  · change ramSum V L + _ = _
    rw [hb']
    push_cast
    ring
  · intro s
    obtain ⟨U, hU⟩ := K.tws x n V s
    have e1 : ε x D.ψ (V.tr * nrm s) = c * (x.q : ℂ) ^ (-(((b : ℂ) + n * d) * s)) := by
      rw [← hU, hε U, hU, K.chn x M V.tr s, hc s, M.q, hdn]
    unfold WD.eps
    rw [e1, hc' s, mul_mul_mul_comm, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero x)]
    congr 2
    push_cast
    ring
theorem cond_eq {V : WD x n} {f : ℕ} (h : IsCond V f) : cond V = f := by
  have e : {g | IsCond V g} = {f} := by
    ext g
    constructor
    · intro hg
      obtain ⟨L, hL⟩ := h.1
      have := (hg.2 L hL).symm.trans (h.2 L hL)
      exact_mod_cast this
    · rintro rfl
      exact h
  simp [cond, e]
end WeilDeligneDictionary.EpsilonExponentArtinConductor₂
namespace WeilDeligneDictionary
open EpsilonExponentArtinConductor₂
theorem conductor : LocalCorrespondence.MOD → EpsilonArtinConductor.EpsilonExponentArtinConductor → GaloisExtensionModelsExist → ArtinConductorSumComparison → InertiaThroughFiniteExtension → EpsilonAdditiveCharacterChange → InertiaInvariantsDeterminant → AdditiveCharacterLevelComparison → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Conductor ε := by
  intro hM hA hMod hS hT hP hD hL a ε r h x D n V Φ d hΦ hd
  obtain ⟨L0, h0⟩ := hT x n V
  obtain ⟨m, c, c0, hm, m0, hc⟩ := epsilon_exponent_eq_artinCond hM hA hMod hS hP hD hL h D V hΦ hd h0
  obtain ⟨f, rfl⟩ := Int.eq_ofNat_of_zero_le m0
  refine ⟨f, c, ⟨⟨L0, h0⟩, fun L hL' => ?_⟩, c0, fun s => ?_⟩
  · obtain ⟨m', c', c'0, hm', -, hc'⟩ := epsilon_exponent_eq_artinCond hM hA hMod hS hP hD hL h D V hΦ hd hL'
    have e := exponent_eq_of_const_mul_cpow_eq c'0 (c' := c) (fun s => (hc' s).symm.trans (hc s))
    have e' : m' = f := by omega
    rw [hm', e']
    simp
  · rw [hc s]
    push_cast
    rfl
theorem condZero : GaloisExtensionModelsExist → ArtinConductorSumComparison → InertiaThroughFiniteExtension → InertiaInvariantsDeterminant → CondZero := by
  intro hMod hS hT hD x n V
  obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
  obtain ⟨hle, hN, -⟩ := hD x n V Φ hΦ
  have hq : (Module.finrank ℂ V.inertiaInvariantsKerMonodromy : ℚ) ≤ Module.finrank ℂ V.inv := by exact_mod_cast hle
  constructor
  · rintro ⟨⟨L, hL⟩, h⟩
    have h0 : ramSum V L + ((Module.finrank ℂ V.inv : ℚ) - Module.finrank ℂ V.inertiaInvariantsKerMonodromy) = 0 := by
      have := h L hL
      rw [Nat.cast_zero] at this
      exact this
    obtain ⟨M, N, G⟩ := hMod x L hL.1 hL.2.1
    obtain ⟨-, -, r0, r1⟩ := hS x M N L n V G hL
    have a0 : ramSum V L = 0 := by linarith
    have a1 : (Module.finrank ℂ V.inertiaInvariantsKerMonodromy : ℚ) = Module.finrank ℂ V.inv := by linarith
    have hi := r1.1 a0
    exact ⟨hN hi (by exact_mod_cast a1), hi⟩
  · rintro ⟨hN0, hi⟩
    obtain ⟨L0, h0⟩ := hT x n V
    refine ⟨⟨L0, h0⟩, fun L hL => ?_⟩
    obtain ⟨M, N, G⟩ := hMod x L hL.1 hL.2.1
    obtain ⟨-, -, -, r1⟩ := hS x M N L n V G hL
    have e : V.inertiaInvariantsKerMonodromy = V.inv := by simp [WD.inertiaInvariantsKerMonodromy, hN0]
    change ramSum V L + _ = _
    rw [r1.2 hi, e]
    simp
theorem condFun : (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → AdditiveCharacterLevelComparison → CondZero → (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Conductor ε) → CondFun := by
  rintro ⟨a0, e0, r0, h0⟩ hL hZ hC
  have lev : ∀ (x : LF) (D : Ms x), IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} (level D.ψ) := by
    intro x D
    obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
    exact (hL x M D.ψ D.cont D.ne).1
  have ex : ∀ (x : LF) n (V : WD x n), IsCond V (cond V) := by
    intro x n V
    obtain ⟨ψ, p1, p2⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds x).1
    obtain ⟨D, -⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds x).2 ψ p1 p2
    obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
    obtain ⟨f, c, hf, -, -⟩ := hC a0 e0 r0 h0 x D n V Φ _ hΦ (lev x D)
    rwa [cond_eq hf]
  refine ⟨fun x n V => ⟨fun h => ?_, fun h => cond_eq ((hZ x n V).2 h)⟩, fun a ε r h x D n V Φ hΦ => ?_⟩
  · have := ex x n V
    rw [h] at this
    exact (hZ x n V).1 this
  · obtain ⟨f, c, hf, c0, hc⟩ := hC a ε r h x D n V Φ _ hΦ (lev x D)
    have e := cond_eq hf
    refine ⟨ex x n V, ?_, fun s => ?_⟩
    · rw [hc]
      refine mul_ne_zero c0 ?_
      rw [Complex.cpow_def_of_ne_zero (residueCard_cast_ne_zero x)]
      exact Complex.exp_ne_zero _
    · rw [hc, hc, e, mul_assoc, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero x)]
      congr 2
      ring
end WeilDeligneDictionary
