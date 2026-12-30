import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.UnramifiedCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EntireFunction

open Filter Complex MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory
open Automorphic (IsChar)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
namespace X

theorem loc (B : Base) {d} {φ : B.Z → ℂ} (h : IsChar d φ) (p) : IsChar d (φ ∘ B.j p) := h.comp (B.j p).toMonoidHom (B.j p).continuous

theorem functionalEquation_of_completed_eq {A : GeneralLinearForms.B.LFunctionData} {D} (h : A.Ok D) {η : ℂ} (n : ‖η‖ = 1) (e : ∀ s, A.Ξ s = η * conj (A.Ξ (1 - conj s))) : HasRationalFunctionalEquation A.β A.μ (A.Q ^ 2) η := by
  refine ⟨⟨D, h.roots⟩, h.gamma.2, pow_pos h.QPositive 2, n, A.T, A.Ξ, h.order.1, e, fun s hs => ?_⟩
  have : ((A.Q ^ 2 : ℝ) : ℂ) ^ (s / 2) = (A.Q : ℂ) ^ s := by
    rw [sq, ofReal_mul, mul_cpow_ofReal_nonneg h.QPositive.le h.QPositive.le, ← cpow_add _ _ (ofReal_ne_zero.2 h.QPositive.ne'), add_halves]
  simpa only [this, GeneralLinearForms.B.LFunctionData.L, ofReal_natCast] using h.euler s (by linarith)

theorem exists_lData_of_hasShifts (B : Base) (ρ : URep B.Z) {μ} (hμ : FiniteCoverTheory.HasShifts (ρ.char ∘ B.ι) μ) : ∃ (r : ℕ), ∃ β Q Ξ n, ∫ g : B.Z.ker, ρ.char g ∂Zeros.haar B.Z = r ∧
    GeneralLinearForms.B.LFunctionData.Ok ⟨β, μ, .replicate r 0, Q, Ξ, n⟩ ρ.dim ∧ ∀ p, Means (ρ.char ∘ B.j p) (β p) := by
  obtain ⟨κ, S, W⟩ := B.maps
  choose X XT X1 XF using fun p : Nat.Primes => @GeneralLinearForms.Local.s_one p ⟨p.2⟩
  choose Φ hΦ using fun p : Nat.Primes => @Local.deg_surjective p ⟨p.2⟩ 1
  let := ρ.fintype; let := ρ.dec
  have chr : IsChar ρ.dim ρ.char := Automorphic.isChar_trace ρ.hom ρ.continuous ρ.mem_unitary
  let χ : C(B.Z, ℂ) := ⟨ρ.char, ρ.continuous_char⟩
  obtain ⟨b, r, n, hb, hr, hm, fo, -⟩ := GeneralLinearForms.B.s_obeys B.Z κ S W.crossing ρ
  choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (B.j p) (hΦ p)
  choose β b1 b2 b3 using fun p : Nat.Primes => GeneralLinearForms.B.s_roots p _ _ _ (loc B chr p) (hM p)
  have fa := fun p => (W.terms ρ b hb).2 p _ (hM p)
  obtain ⟨Q, Ξ, ok⟩ := GeneralLinearForms.B.s_xi b ρ.dim r n μ β fo hr ((W.terms ρ b hb).1 _ hμ.factorOf)
    ⟨by have := GeneralLinearForms.B.card_shifts hμ; simp only [Function.comp, map_one, ρ.char_one] at this; exact_mod_cast this.symm, hμ.re_nonneg⟩
    (fun p => ⟨b1 p, b2 p⟩) fun p s hs => (fa p s hs).symm.trans (b3 p s hs)
  refine ⟨r, β, Q, Ξ, n, hm, ok, fun p => GeneralLinearForms.Local.s_mean p _ (XF p) (χ.comp (B.j p)) _ _ (loc B chr p) (fun z => (b2 p 0 z).1 rfl) fun k => ?_⟩
  obtain ⟨A, C, h1, h2, h3⟩ := XF p (χ.comp (B.j p)) (M p) (hM p)
  have t := @OnePrime.terms_eq p p.2 (fun j => b (j * Real.log p)) _ fun _ => hb.2 _
  rw [h3, ← t (fun z hz => (h1 z hz).2) (fun s hs => (fa p s hs).symm.trans (h2 s hs)),
    t (A := β p) (B := 0) (fun z hz => (b2 p z (by simpa using hz)).2) fun s hs => ((fa p s hs).symm.trans (b3 p s hs)).trans (by simp [eulerFactorPolynomial])]
  simp [ps]

def toU {Z : Flow} {d} (ρ : Rep Z d) (h : ∀ t, ρ (Z.real t) = 1) : URep Z where
  ι := Fin d
  hom := (Matrix.unitaryGroup (Fin d) ℂ).subtype.comp ρ.toMonoidHom
  continuous := continuous_subtype_val.comp ρ.continuous
  unitary z := congrArg Subtype.val (map_inv ρ z)
  real t := congrArg Subtype.val (h t)

end X
open X

theorem s_data (B : Base) : B.St_data := fun d φ β μ a ε hφ h => by
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
  refine ⟨?_, fun st => ?_⟩
  · obtain ⟨κ, S, W⟩ := B.maps
    refine (W.large _ ⟨π, cπ⟩ (FiniteCoverTheory.Join.lie_unitary d)).mono fun p l n => ?_
    have t (g : LG p) (e : WeilGroup.deg g.1 = 0) : (φ ∘ B.j p) g = d := by
      rw [← hφ.map_one, Function.comp, ← eπ, ← eπ, map_one]; exact congrArg (fun x => x.val.trace) (l.1 g e)
    have m := (h.2.2.2 p).1
    have s := (s_semi p d _ _ (loc B hφ p)).1.2 ⟨m, by
      rw [← Mass.zero (loc B hφ p) m, integral_congr_ae ((Ram.ae_prob (Local.Fields.isCompact_inertia (p := p))).mono fun τ m => t (τ, 1) (Local.Fields.mem_inertia.1 m))]; simp⟩
    obtain ⟨w, hw⟩ := Local.deg_surjective (p := p) 1
    have e (c) : ((β p).map (sp (p : ℕ) n c)).sum = φ (B.θ p ^ n) := by
      rw [← s.2 (w ^ n, c) n (by simp [Local.Fields.deg_pow, hw]), show ((w ^ n, c) : LG p) = (w, 1) ^ n * (1, c) by simp, mul_triv (loc B hφ p) (t _ rfl),
        Function.comp, map_pow, ← eπ, ← eπ, map_pow, map_pow]
      exact ((Automorphic.isChar_iff.2 ⟨MonoidHom.id _, continuous_id, fun _ => rfl⟩).eq_of_isConj ((l.2 (w, 1) hw).pow n)).symm
    have p1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
    have o := Mass.spin (r := ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2)) (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos p1 (by linarith [n.cast_nonneg (α := ℝ)])) 0
    have := Mass.power m.1 n
    simp only [e, spinChar_zero, integral_const, pow_zero, smul_eq_mul, mul_one] at this o
    rwa [o, one_smul] at this
  obtain ⟨ρ, rfl, dim⟩ : ∃ ρ : URep B.Z, ρ.char = φ ∧ ρ.dim = d :=
    ⟨toU ⟨π, cπ⟩ fun t => GeneralLinearForms.Link.Artin.eq_one_of_trace _ ((eπ _).trans ((st t).trans hφ.map_one)), funext eπ, Fintype.card_fin d⟩
  have k μ' (s : FiniteCoverTheory.HasShifts (ρ.char ∘ B.ι) μ') : μ' = μ ∧ ∃ (r : ℕ), ∃ Λ n, ∫ g : B.Z.ker, ρ.char g ∂GaussianFoundations.Zeros.haar B.Z = r ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
      GeneralLinearForms.B.LFunctionData.Ok ⟨(β ·), μ, .replicate r 0, √(∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p), Λ, n⟩ d := by
    obtain ⟨r, β', Q, Ξ, n, hr, ok, m⟩ := exists_lData_of_hasShifts B ρ s
    obtain ⟨η, n1, e⟩ := ok.eqn
    obtain ⟨(rfl : β' = _), (rfl : μ' = _), (q : Q ^ 2 = _), rfl⟩ := eqnApi.uniq (functionalEquation_of_completed_eq ok n1 e) h.2.1 (.of_forall fun p => means_unique (loc B hφ p) (h.2.2.2 p).1 (m p))
    refine ⟨rfl, r, Ξ, n, hr, e, ?_⟩
    rwa [← q, Real.sqrt_sq ok.QPositive.le, ← dim]
  exact ⟨fun μ' s => (k μ' s).1, (k μ h.2.2.1).2⟩

end GeneralLinearForms.ClassicalNewforms
