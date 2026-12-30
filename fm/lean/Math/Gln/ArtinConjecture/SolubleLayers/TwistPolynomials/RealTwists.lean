import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.SuitableCharacters
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Passes.of_suitable (h : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w id) [Nonempty ι] (s : C.SeesAll L Z w) (u : ∀ z ∈ Z, C.Unr L χ z)
    (f : MvPolynomial (Bool × Finset ι) ℤ) (hf : ∀ χ' ψ k, C.Passes L χ' w → C.Anti L χ' → C.Suitable L Z w k ψ →
      (∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ' v) → MvPolynomial.aeval (C.P L C.inc (χ' * ψ) w).uncurry f = 0) :
    MvPolynomial.aeval (C.P L C.inc χ w).uncurry f = 0 := by
  have e : ∀ χ, MvPolynomial.aeval (C.P L C.inc χ w).uncurry f = 0 ↔ MvPolynomial.aeval (C.A L χ w).uncurry f = 0 := fun χ => by
    rw [← map_eq_zero_iff C.inc C.inc_injective, map_aeval_int₂]; rfl
  simp only [e] at hf ⊢
  exact Real.of_suitable hL hw s hf h u
theorem Passes.blocks (h : C.Passes L χ w) (ha : C.Anti L χ) (hL : IsFld D L) (hw : Lines D L w id) (s : C.SeesAll L Z w) {k ψ} (hψ : C.Suitable L Z w k ψ)
    (m : ∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ v) : ∃ M : Fin (p ^ k) → Pair ι C.Ω,
    (∀ e t, ∏ j : Fin (p ^ k), ev (C.P L C.inc (χ * ψ ^ (j : ℕ)) w e) t = ∏ j, ev (pminor (M j e)) t) ∧
    (enough (rk D L) ≤ Fintype.card ι → Full id (rk D L) (C.P L C.red χ w).uncurry → ∀ j, (diff (M j)).rank ≤ rk D L) :=
  Real.exists_blocks h ha hL hw s hψ m
theorem _root_.ArtinSoluble.G.Real.isMat (h : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w id) (s : C.SeesAll L Z w) (u : ∀ z ∈ Z, C.Unr L χ z) (e)
    (lk : ∀ i j, i ≠ j → br (C.P L C.inc χ w e) i j ≠ 0) : Real.IsMat (C.P L C.inc χ w e) := by
  have one : ∀ {χ}, C.Passes L χ w → C.P L C.inc χ w e ∅ = 1 := fun h => by simp [P, h.reg.A_empty]
  rcases subsingleton_or_nontrivial ι with _ | _
  · exact .of_subsingleton (one h)
  obtain ⟨b, hb⟩ : ∃ b : MvPolynomial (Finset ι) ℤ, ∀ a : Finset ι → C.Ω, MvPolynomial.aeval a b ≠ 0 ↔ ∀ i j, i ≠ j → br a i j ≠ 0 :=
    ⟨∏ x ∈ Finset.univ.offDiag, br MvPolynomial.X x.1 x.2, fun a => by simp [br, Finset.prod_eq_zero_iff]⟩
  refine exists_matrix_of_closure fun f hf => ?_
  have := h.of_suitable hL hw s u (MvPolynomial.rename (Prod.mk e) (f * b))
  simp only [MvPolynomial.aeval_rename, map_mul, mul_eq_zero] at this
  refine (this fun χ' ψ k h' ha su m => or_iff_not_imp_right.2 fun n => ?_).resolve_right ((hb _).2 lk)
  obtain ⟨M, hM, -⟩ := h'.blocks ha hL hw s su m
  have ones := fun n => one (Real.mul_suitable h' su m n).1
  rw [← pow_one ψ] at n ⊢
  obtain ⟨j, hj⟩ := Connected.factor (fun j : Fin (p ^ k) => ones j) (fun j => Real.pminor_empty (M j e)) (hM e)
    (s := ⟨1, Nat.one_lt_pow su.pos.ne' (Fact.out : p.Prime).one_lt⟩) (connected_of_bracket_ne_zero (ones 1) fun X ⟨i, hi⟩ ⟨j, hj⟩ =>
      ⟨i, hi, j, Finset.mem_compl.1 hj, (hb _).1 n i j (ne_of_mem_of_not_mem hi (Finset.mem_compl.1 hj))⟩)
  have := hf _ (M j e)
  rwa [hj] at this
theorem Passes.inert_matrix (h : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w c) (s : C.SeesAll L Z w) (u : ∀ z ∈ Z, C.Unr L χ z) (dj : ∀ i, w i ∉ Z) (e)
    (lk : ∀ i j, c i = i → c j = j → i ≠ j → br (C.A L χ w e) i j ≠ 0) {f : ι' → ι} (hf : Function.Injective f) (hi : ∀ i, c (f i) = f i)
    (t : ι → C.Ω) (ht : ev (C.P L C.inc χ w e) t ≠ 0) : ∃ G : Matrix ι' ι' C.Ω, pminor G = part f (slope (C.P L C.inc χ w e) t) := by
  have inv := hw.invol hL
  obtain ⟨ψ, ps, -, -, sl, -, unr⟩ := h.unfold False hL hw (f := (Subtype.val : {i // c i = i} → ι))
    (fun i n => by simpa [inv i, eq_comm (a := i)] using n) nofun s.cSet.finite
  have one : C.P L C.inc χ w e ∅ = 1 := by simp [P, h.reg.A_empty]
  have sp := fun t z (n : ev (C.P L C.inc χ w e) t ≠ 0) => (sl t z nofun).comp (Prod.mk ⟨e, n⟩)
  refine Real.IsMat.all_slopes (fun i => c i = i) one (fun t z n => .spec ?_ (sp t z n)) hf hi ht
  refine Real.isMat ps hL (hw.comp Subtype.val_injective fun i => i.2.symm) ⟨s.1, s.2, s.3, fun i => s.4 i⟩
    (fun z hz => unr z hz (CharacterDominance.line_notMem (s.line z hz).1) (fun i m => (PlaceDescent.mem_prime_symm m).elim fun g e => dj i (e.2 ▸ s.1.stable g e.1 z hz))
      (u z hz) (u _ (s.1.cStable z hz))) e fun i j n z => lk i j i.2 j.2 (Subtype.val_injective.ne n) (C.inc_injective ?_)
  have := sp 0 (fun _ => rfl) (by simp [ev_at_zero, one]) (br MvPolynomial.X i j) (by simpa [br] using z)
  simpa [br, slope_zero one, part, P] using this
end Ctx
end ArtinSoluble.G
