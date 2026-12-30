import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Subcover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmZeros
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LubinTatePeriod
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]

open P.Phase (frobeniusZPow frobenius_pow_prime_pow) in open P.LubinTateResidues (Lo) in
theorem exists_bridge (U : Unr p f K₀) {C : Rec.Cover p K₀ Unit} (h : C.IsInd f U.r fun _ => 1) (L : P.Cover B f κ) (n : ℕ)
    (c : ℂ_[p] →+* Ω) (hc : ∀ a, ‖c a‖ = ‖a‖) (o : WittVector p κ →+* K₀) (e_o : ∀ r a, c (U.e r (o a)) = B.type L.τ₀ r a)
    (onto : ∀ c, ‖c‖ ≤ 1 → ∃ a, o a = c) : ∃ D : Bridge U C L n, D.c = c ∧ D.o = o := by
  have := B.ultraC; have := B.complete
  have : ∀ y : C.X, ∃ x : L.X, ∀ l, c (C.D.T y () (Rec.ppow p l)) = B.tm n (frobeniusZPow p l (L.c x)) := fun y => by
    obtain ⟨t, ht⟩ := B.sharp_surj (fun k => c (C.D.T y () (Rec.ppow p (-k)))) fun k => by
      simpa using congrArg c (Leg.CoverConjugation.addChar_ppow (C.D.T y ()) (-(k + 1 : ℕ)) 1)
    obtain ⟨t, rfl⟩ := (B.fr⁻¹ ^ n : B.T ≃+* B.T).surjective t
    have e : ∀ l, c (C.D.T y () (Rec.ppow p l)) = B.tm n (frobeniusZPow p l t) := fun l => by
      obtain ⟨k, j, rfl⟩ : ∃ k j : ℕ, l = -k + j := ⟨(-l).toNat, l.toNat, by omega⟩
      rw [← Leg.CoverConjugation.addChar_ppow, add_comm, ← frobenius_pow_prime_pow, map_pow, map_pow, ← ht, B.teichmuller_apply]
      refine congrArg (fun u => B.sharp u ^ p ^ j) ?_
      rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, ← map_pow, frobenius_pow_prime_pow, add_neg_cancel, P.Phase.frobeniusIterate_zero]
    refine ⟨L.pt t, ?_⟩
    rwa [L.c_pt]
    rw [← B.norm_teichmuller_pow n, ← P.Phase.frobeniusIterate_zero (p := p) t, ← e, hc, Tower₄.T_eq]
    exact pow_lt_one₀ (norm_nonneg _) (Tower₄.sharp_lt (Tower₄.co_lt _ _ _) _) (NeZero.ne _)
  choose x hx using this
  have q : ∀ j y, Lo L n j (x y) = p ^ (j / f) * c (C.q (U.e j) y) := fun j y => by
    have := ((LubinTatePeriod.hasSum_shift h (U.r_e j) y).map c (AddMonoidHomClass.isometry_of_norm c hc).continuous).tsum_eq
    simp only [comp_def, map_mul, map_pow, map_zpow₀, map_natCast, hx] at this
    exact this
  obtain ⟨x, rfl⟩ : ∃ x' : C.X →+ L.X, ⇑x' = x :=
    ⟨.mk' x fun a b => P.LubinTateResidues.Line.ext n fun j => by simp only [map_add, q, C.q_add, mul_add], rfl⟩
  have inj : Injective x := fun a b e => Tower₄.co_inj (D := C.D) (funext fun _ => Tower₄.sharp_ext fun k => c.injective (by
    rw [← Tower₄.T_eq, ← Tower₄.T_eq, hx, hx, e]))
  have qs : ∀ j (a : K₀) y, Lo L n j (x (a • y)) = c (U.e j a) * Lo L n j (x y) := fun j a y => by
    rw [q, q, C.q_smul, map_mul, mul_left_comm]
  obtain ⟨ξ, base, eξ⟩ : ∃ ξ, C.IsBase (fun _ => U.e n) ξ ∧ x ξ = L.ξ := by
    obtain ⟨v, hv⟩ := UnramifiedCover.exists_base U h (U.e n)
    obtain ⟨k, a, a0, e⟩ := P.LubinTateResidues.Line.line (n := n) (y := x v) (by rw [q, ← one_smul K₀ v, hv.zeros.zero () 1]; simp)
      ((map_ne_zero_iff x inj).2 (by simpa using hv.zeros.inj.ne (one_ne_zero (α := K₀))))
    have : x ((o (p ^ k) / o a) • v) = L.ξ := P.LubinTateResidues.Line.ext n fun j => by
      rw [qs, map_div₀, map_div₀, e_o, e_o, div_mul_eq_mul_div, ← P.LubinTateResidues.Lo_smul, e, P.LubinTateResidues.Lo_smul,
        mul_div_cancel_left₀ _ (P.LubinTateResidues.Line.type_ne j a0)]
    exact ⟨_, hv.smul fun z => L.ξ_ne (by rw [← this, z]; simp), this⟩
  refine ⟨{ c, o, e_o, onto, x, inj, ξ, base, norm_c := hc, x_ξ := eξ, T_eq := hx, q_eq := q, smul := ?_, pts := ?_ }, rfl, rfl⟩
  · exact fun a y => P.LubinTateResidues.Line.ext n fun j => by rw [qs, e_o, P.LubinTateResidues.Lo_smul]
  intro l ω hω
  generalize ht : frobeniusZPow p l (L.c L.ξ) * ω = t
  have lt : ‖t‖ < 1 := by
    rw [← ht, norm_mul, hω.norm_eq_one, mul_one, P.Phase.norm_frobeniusIterate, L.norm_c]
    exact Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (zpow_pos P.Phase.pR0 _)
  have : ∀ k, ∃ u, c u = B.tm n (frobeniusZPow p k t) := fun k => by
    obtain ⟨m, m0, e⟩ := hω.exists_pow_eq_one
    obtain ⟨u, hu⟩ := (IsAlgClosed.splits (Polynomial.X ^ m - Polynomial.C 1 : Polynomial ℂ_[p])).mem_range_of_isRoot
      (Polynomial.X_pow_sub_C_ne_zero m0 1) (i := c) (x := B.tm n (frobeniusZPow p k ω)) (by
        simpa [sub_eq_zero] using congrArg (fun t => B.tm n (frobeniusZPow p k t)) e)
    exact ⟨C.D.T ξ () (Rec.ppow p (k + l)) * u, by simp [← ht, hx, hu, eξ]⟩
  choose u hu using this
  obtain ⟨s, hs⟩ := Tower₄.exists_roots (u := fun k => u (-k)) fun k => c.injective (by
    simpa [hu] using congrArg (B.tm n) (frobenius_pow_prime_pow (p := p) (-(k + 1 : ℕ)) 1 t))
  have e : ∀ l, c (Tower₄.sharp (frobeniusZPow p l s)) = B.tm n (frobeniusZPow p l t) := fun l => by
    obtain ⟨k, j, rfl⟩ : ∃ k j : ℕ, l = j + -k := ⟨(-l).toNat, l.toNat, by omega⟩
    simp only [← frobenius_pow_prime_pow, map_pow, hs, hu]
  obtain ⟨y, hy⟩ := Tower₄.co_surj C.D (u := fun _ => s) fun _ => by
    rwa [← B.norm_teichmuller_pow n, ← P.Phase.frobeniusIterate_zero (p := p) t, ← e, hc, Tower₄.norm_sharp,
      pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _), P.Phase.frobeniusIterate_zero] at lt
  exact ⟨y, P.LubinTateResidues.Line.teichmuller_frobenius_ext (n := n) (by simpa using (L.norm_lt _).le) lt.le fun l => by rw [← hx, Tower₄.T_eq, hy, e]⟩

theorem Unr.exists_cover (U : Unr p f K₀) (hf : 2 ≤ f) : ∃ C : Rec.Cover p K₀ Unit, C.IsInd f U.r fun _ => 1 := UnramifiedCover.exists_cover U hf

theorem Unr.exists_witt (U : Unr p f K₀) {B : P.Boundary p ℂ_[p]} (L : P.Cover B f κ) :
    ∃ o : WittVector p κ →+* K₀, (∀ r a, U.e r (o a) = B.type L.τ₀ r a) ∧ ∀ c, ‖c‖ ≤ 1 → ∃ a, o a = c := UnramifiedCover.exists_witt U L

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
