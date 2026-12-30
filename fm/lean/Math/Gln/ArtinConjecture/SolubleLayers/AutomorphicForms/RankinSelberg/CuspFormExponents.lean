import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexSymmetry
open NumberField
namespace ArtinSoluble.X.A12
namespace CuspFormExponents
open LocalCorrespondence

theorem pairs {L M : Multiset (ℂ × ℂ)} (e₁ : M.map Prod.fst = L.map Prod.fst) (e₂ : M.map Prod.snd = L.map Prod.snd) {δ : ℝ}
    (hL : ∀ p ∈ L, (∃ m : ℤ, p.1 - p.2 = m) ∧ |(p.1 + p.2).re| < 1) (hM : ∀ p ∈ M, (∃ m : ℤ, p.1 - p.2 = m) ∧ |(p.1 + p.2).re| / 2 ≤ δ)
    {x} (hx : x ∈ L) : |(x.1 + x.2).re| / 2 ≤ δ := by
  classical
  by_contra! lt
  obtain ⟨⟨m, hm⟩, small⟩ := hL x hx
  obtain ⟨ε, eq, le⟩ : ∃ ε : ℤ, |(x.1 + x.2).re| = ε * (x.1 + x.2).re ∧ ∀ s : ℝ, ε * s ≤ |s| := by
    obtain h | h := abs_choice (x.1 + x.2).re
    exacts [⟨1, by rw [h]; simp, by simp [le_abs_self]⟩, ⟨-1, by rw [h]; simp, by simp [neg_le_abs]⟩]
  let F (z : ℂ) : ℝ := if ∃ k : ℤ, z = x.2 + k then ε * (z.re - (x.1 + x.2).re / 2) + 1 / 2 else 0
  have key (p : ℂ × ℂ) (h : ∃ m : ℤ, p.1 - p.2 = m) : p ≠ x ∧ F p.1 + F p.2 = 0 ∨
      ∃ k : ℤ, F p.1 + F p.2 = k ∧ ε * (p.1 + p.2).re - |(x.1 + x.2).re| + 1 = k := by
    obtain ⟨l, h⟩ := h
    rw [sub_eq_iff_eq_add'] at h hm
    by_cases c : ∃ k : ℤ, p.2 = x.2 + k
    · obtain ⟨k, e⟩ := id c
      refine .inr ⟨ε * (2 * k + l - m) + 1, ?_⟩
      simp only [F, if_pos c, if_pos (show ∃ k : ℤ, p.1 = x.2 + k from ⟨k + l, by simp [h, e, add_assoc]⟩), eq]
      constructor <;> simp [h, e, hm] <;> ring
    refine .inl ⟨fun e => c ⟨0, by simp [e]⟩, ?_⟩
    simp only [F, if_neg c, add_zero]
    exact if_neg fun ⟨k, e⟩ => c ⟨k - l, by push_cast; linear_combination e - h⟩
  have sum : (L.map fun p => F p.1 + F p.2).sum = (M.map fun p => F p.1 + F p.2).sum := by
    simpa using (congrArg₂ (fun a b : Multiset ℂ => (a.map F).sum + (b.map F).sum) e₁ e₂).symm
  have pos := Multiset.sum_lt_sum (s := L) (f := fun _ => 0) (g := fun p => F p.1 + F p.2) (fun p h => by
    obtain ⟨-, e⟩ | ⟨k, e, q⟩ := key p (hL p h).1
    · exact e.ge
    have : (-1 : ℤ) < k := by rify; linarith [(le (-(p.1 + p.2).re)).trans_eq (abs_neg _), (hL p h).2]
    rw [e]; norm_cast) ⟨x, hx, by obtain ⟨k, e, q⟩ := (key x ⟨m, hm⟩).resolve_left (·.1 rfl); linarith⟩
  have neg := Multiset.sum_map_le_sum_map (s := M) (fun p => F p.1 + F p.2) (fun _ => 0) fun p h => by
    obtain ⟨-, e⟩ | ⟨k, e, q⟩ := key p (hM p h).1
    · exact e.le
    have : k < 1 := by rify; linarith [le (p.1 + p.2).re, (hM p h).2]
    rw [e]; norm_cast; omega
  simpa using (pos.trans_eq sum).trans_le neg

theorem fixed {α : Type} {s : Multiset α} {f : α → α} (e : s.map f = s) (c : s.card ≤ 1) {a} (m : a ∈ s) : f a = a := by
  obtain rfl := Multiset.eq_of_le_of_card_le (Multiset.singleton_le.2 m) (by simpa using c)
  simpa using e

theorem decompose {x : LF} (M : LocalFieldModel x) {n} (U : WD x n) {y} (e : M.pt = y) {P : WeilDeligneTheory.Par y} (h : e ▸ M.par U = P) : P.card ≤ n ∧
    ∀ θ : ℝ, (∀ a ∈ P, |a.2| ≤ θ) → ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)) (t : Fin k → ℝ), (∀ i, (V i).IsEssentiallyDiscreteParameter 0 ∧ |t i| ≤ θ) ∧
      WD.IsSum V (fun i => (t i : ℂ)) U := by
  subst e
  obtain ⟨k, f, rfl⟩ : ∃ (k : ℕ) (f : Fin k → _), Finset.univ.val.map f = P := by obtain ⟨l⟩ := P; exact ⟨_, l.get, by simp⟩
  choose V hV using fun i => (WeilDeligneDictionary.pIso x M _).2 {((f i).1, 0)} rfl
  have ess (i) : (V i).IsEssentiallyDiscreteParameter 0 := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 _ _ _).2 ⟨_, hV i⟩
  have sum := (WeilDeligneDictionary.Fin1.pSum x M _ _ V (fun i => (f i).2) n U).2 (Eq.trans h (by
    simp only [hV, SymmetricPowerDeduction.Loc.shift, Multiset.map_singleton, zero_add, add_zero]; exact (Multiset.bind_singleton _ f).symm))
  refine ⟨?_, fun θ b => ⟨_, _, V, _, fun i => ⟨ess i, b _ (by simp)⟩, sum⟩⟩
  have := Finset.sum_le_sum (s := .univ) fun i _ => Nat.succ_le_of_lt (EssSquareIntegrableRec.ess_pos (ess i))
  have := sum.1
  simp only [Multiset.card_map, Finset.card_val, Finset.sum_const, smul_eq_mul] at *; omega

theorem bound_le {n : ℕ} (h : 2 ≤ n) : (1 / 2 - 1 / (2 * (n / 2 : ℕ)) : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1) :=
  sub_le_sub_left (one_div_le_one_div_of_le (by norm_cast; omega) (by norm_cast; nlinarith [Nat.mul_div_le n 2])) _

end CuspFormExponents

open CuspFormExponents in
theorem cuspFormExponentsCM_holds : ArtinGalois.BaseChangeLemmaOfInputs.ComparisonToLocalLanglandsReduction := by
  rintro - - I - - - - a ε r hL F _ _ _ ⟨n, pos, φ, cu⟩ ⟨n', fin, re, co, _, _, _⟩ - ⟨rfl : n = n', π : AutomorphicRepresentation.Rep F n, ψ : AutomorphicRepresentation.Fam F n, ⟨hC, hU, -⟩, hR, hX⟩
  obtain ⟨k, ⟨σ⟩⟩ : ∃ k : CharactersWithLocalConditions.Fld, Nonempty (k ≃+* F) :=
    let ι : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift; ⟨ι.fieldRange, ⟨(AlgEquiv.ofInjectiveField ι).toRingEquiv.symm⟩⟩
  have := NumberField.of_ringEquiv F _ σ.symm
  have cm : IsCMField k := GT.Tr.cm_of σ
  have kit := AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1
  obtain ⟨ρ, lk⟩ := (AutomorphicRepComparison.tLc kit a ε r hL k F σ n).1 π hC
  have par := (lk.rc ψ).1 hR
  have un := lk.uni.1 hU
  have rk : n = 1 ∨ 2 ≤ n := by omega
  refine ⟨fun v => ?_, fun w hw => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) hw).elim, fun w hw c m => ?_⟩
  · obtain ⟨M, e, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
    have h := par.1 v M e E
    rw [← ((WeilDeligneDictionary.pIso _ M n).1 (fin v) (ψ.fin v)).1 (hX.1 v)] at h
    obtain ⟨card, dec⟩ := decompose M (fin v) e h
    have sym := (ArtinGaloisProofs.e_small.unitary_exponents_small_finite CyclicBaseChange.Top.inn kit.sch ρ pos un (AutomorphicRepresentationsGL.plE σ v)).2
    refine dec _ fun x m => ?_
    obtain rfl | two := rk
    · rw [neg_eq_self.1 (show -x.2 = x.2 from congrArg Prod.snd (fixed sym card m))]; norm_num
    obtain ⟨c, tg, -⟩ := CyclicBaseChange.Top.tGx k (.inr cm)
    have top := I.rs.topC k (.inr cm) ⟨⟨n, ρ⟩, pos⟩ (AutomorphicRepresentationsGL.plE σ v) _ un (I.rs.boundTowardsRamanujan k c tg _ un two)
    exact (abs_le'.2 ⟨top _ (Multiset.mem_map_of_mem _ m),
      top _ (Multiset.mem_map_of_mem Prod.snd (Multiset.mem_of_le sym.le (Multiset.mem_map_of_mem _ m)))⟩).trans (bound_le two)
  have h := hX.2.2 w.embedding (by rwa [InfinitePlace.mk_embedding])
  simp only [InfinitePlace.mk_embedding, if_true] at h
  obtain ⟨b, l, u, W, e⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, c = (l i, u i) := by simpa [e, Multiset.mem_sum] using m
  generalize w.embedding = τ at W
  change |(u i).re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
  obtain rfl | two := rk
  · have nr (K) [Field K] [IsTotallyComplex K] (w : InfinitePlace K) := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)
    have sym (t) : (AdmissibleField.In.atEm (AutomorphicRepComparison.famC ρ) t).map (fun a => (a.1, -starRingEnd ℂ a.2)) = AdmissibleField.In.atEm (AutomorphicRepComparison.famC ρ) t := by
      have herm := ArtinGaloisProofs.e_small.complexExponentSymmetry_of_correspondence I.tr.pq kit.sch k 1 ρ pos un
      rw [AdmissibleField.In.atEm, dif_neg (nr k _)]
      split_ifs
      · exact herm _
      exact .trans (by simp [AdmissibleField.In.cjC, AutomorphicRepComparison.famC]) (congrArg AdmissibleField.In.cjC (herm _))
    replace sym := sym (τ.comp σ.toRingHom)
    rw [((kit.di.ex k F τ _ 1 _ (iff_of_false (mt InfinitePlace.isReal_mk_iff.2 (nr F _)) (nr k _))).2 _ (par.2 τ)).2.2 b l u W] at sym
    have := congrArg (·.2.re) (fixed sym (by simp) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)))
    rw [neg_eq_self.1 (show -(u i).re = (u i).re by simpa using this)]; norm_num
  obtain ⟨cusp, -, g, hg, g0, -⟩ := (AutomorphicRepMainTheorems.checks.1.2.1 F).1 n π hC hU
  obtain ⟨-, -, -, A, B, -⟩ := AutomorphicRepMainTheorems.checks.2.2.2.2.2.2.1
  obtain ⟨small, inf⟩ := (A F n π τ _ hC (hR.2 τ)).1 b l u W
  replace small := small 0 ((lk.expo 0).2 (by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using un))
  obtain ⟨M, e₁, e₂, hM⟩ := I.rs.boundInf F (.inr ‹_›) ⟨n, pos, g, cusp g hg g0⟩ two τ _ _ (inf g hg) (B F n π τ _ hC (hR.2 τ) b l u W g hg)
  have eq (i) : |(u i + l i / 2 + (u i - l i / 2)).re| = 2 * |(u i).re| := by rw [add_add_sub_cancel, Complex.add_re, ← two_mul, abs_mul, abs_two]
  have := pairs (L := Finset.univ.val.map fun i => (u i + l i / 2, u i - l i / 2)) (by rw [e₁, Multiset.map_map]; rfl) (by rw [e₂, Multiset.map_map]; rfl)
    (Multiset.forall_mem_map_iff.2 fun i _ => ⟨⟨l i, by ring⟩, by have := small i; rw [sub_zero] at this; rw [eq]; linarith⟩) hM
    (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  rw [eq] at this; linarith [bound_le two]

end ArtinSoluble.X.A12
