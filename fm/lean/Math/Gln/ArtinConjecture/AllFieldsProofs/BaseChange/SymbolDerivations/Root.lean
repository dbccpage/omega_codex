import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
import Gln.ArtinConjecture.AllFields.GaloisPoints.SystemOfParameters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinLadder

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {b : Frame F} {S : F.Lev}

theorem mem_root_of_p_mul {𝒜 : Base O (n + 1) b S} (h : Clean (n + 1) b S) (α : Root F (n + 1)) {x : 𝒜.A}
    (hx : (p : 𝒜.A) * x ∈ 𝒜.root α) : x ∈ 𝒜.root α := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  let c : Finset (Option (Fin (n + 1))) := {some (Fin.last n)}
  have e : 𝒜.root α = ((upt (n + 1) b S).rootIdeal α ⊔ face p (upt (n + 1) b S).t c).map (algebraMap _ 𝒜.A) := by
    rw [Ideal.map_sup, Base.root]
    congr 1
    · rw [GPt.rootIdeal, GPt.rootIdeal, Ideal.map_span]
      refine congrArg Ideal.span ?_
      simp [Set.image_union, Set.image_image, Base.P, RingHom.algebraMap_toAlgebra]
    · simp [c, face, Ideal.map_span, Base.P, RingHom.algebraMap_toAlgebra, GPt.map]
  rw [e] at hx ⊢
  refine FlatColon.prime ((h.nice_root α).isPrime c) ((h.nice_root α).notMem c (a := none) (by simp [c])) ?_
  simpa using hx

theorem mem_root_of_pow_mul {𝒜 : Base O (n + 1) b S} (h : Clean (n + 1) b S) (α : Root F (n + 1)) (e : ℕ) {x : 𝒜.A}
    (hx : (p : 𝒜.A) ^ e * x ∈ 𝒜.root α) : x ∈ 𝒜.root α := by
  induction e with
  | zero => simpa using hx
  | succ e ih => exact ih (mem_root_of_p_mul h α (by rwa [pow_succ', mul_assoc] at hx))

theorem flag_t {𝒜 : Base O (n + 1) b S} {α : Root F (n + 1)} {d} (hd : 𝒜.IsFlagDer α d) (j) : d (𝒜.P.t j) = 0 :=
  congrFun (congrArg GPt.t hd.flag) j

theorem flag_ev {𝒜 : Base O (n + 1) b S} {α : Root F (n + 1)} {d} (hd : 𝒜.IsFlagDer α d) (G : Coef p n) :
    d (Coef.ev 𝒜.P G) = 0 := by
  obtain ⟨ha, hm, -⟩ := hd.der
  have h1 : d 1 = 0 := by simpa using hm 1 1
  have h0 : d 0 = 0 := by simpa using ha 0 0
  have hN (k : ℕ) : d k = 0 := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.cast_succ, ha, ih, h1, add_zero]
  have hy (g) (i l) : d ((𝒜.P.x g).y i l) = 0 := by
    have := congrFun (congrFun (congrArg El.y (congrFun (congrArg GPt.x hd.flag) g)) i) l
    simpa [GPt.map, GPt.flagVec] using this
  induction G using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨k, rfl | rfl⟩ := a.eq_nat_or_neg
    · simpa [Coef.ev] using hN k
    · have := ha (k : 𝒜.A) (-(k : 𝒜.A))
      rw [add_neg_cancel, h0, hN, zero_add] at this
      simpa [Coef.ev] using this.symm
  | add a b iha ihb => rw [map_add, ha, iha, ihb, add_zero]
  | mul_X a i iha =>
    have hX : d (Coef.ev 𝒜.P (MvPolynomial.X i)) = 0 := by
      cases i with
      | inl j => simpa [Coef.ev] using flag_t hd j
      | inr a =>
        simp only [Coef.ev, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        split
        · exact hy _ _ _
        · exact h0
    rw [map_mul, hm, iha, hX, mul_zero, mul_zero, add_zero]

theorem exists_lev (S : F.Lev) (Q : Finset F.Prime) : ∃ T : F.Lev, S ≤ T ∧ T.primes = S.primes ∪ Q := by
  induction Q using Finset.induction with
  | empty => exact ⟨S, le_rfl, by simp⟩
  | insert w Q _ ih =>
    obtain ⟨T, h, e⟩ := ih
    refine ⟨T.add w.place, h.trans fun v hv => ?_, by simp [Fld.Lev.primes_add, e]⟩
    rw [← Fld.Lev.prime_mem_primes] at hv ⊢
    simp [Fld.Lev.primes_add, hv]

end ArtinAllFieldsProofs.DerivationDualNumbers
