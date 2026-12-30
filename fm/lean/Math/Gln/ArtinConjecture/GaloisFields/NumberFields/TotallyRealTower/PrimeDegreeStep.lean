import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.ComplexConjugation

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma exists_max_over (q : ℕ) (hq : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero) |>.2
      (Nat.prime_iff_prime_int.1 hq)) (by simp [hq.ne_zero])
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.under ℤ := by rw [← h.over]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

lemma samePl_nat {F0 : Fld} {P P' : Ideal Zb} (h : LieOverSamePlace F0 P P') {n : ℕ} (hn : (n : Zb) ∈ P') :
    (n : Zb) ∈ P := by
  rw [← CharactersWithLocalConditions.nat_mem_under F0] at hn ⊢
  unfold LieOverSamePlace at h
  rw [h]; exact hn

theorem exists_additive_character_ker_eq_gal_local (hB : LemmaB1_1) (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld) (hT : ∀ l ∈ T, l.Prime)
    (hFs : FiniteDimensional ℚ Fs) (F0 : Fld) (hF0 : FiniteDimensional ℚ F0) (hTR : TotReal F0)
    (Z : Finset (Ideal Zb)) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ T, (l : Zb) ∉ P)
    (hZd : ∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F0 P P' → P = P') (l : ℕ) (hl : l.Prime)
    (χ : Ideal Zb → AbsGaloisRat → ZMod l) (hχ : ∀ P ∈ Z, LocChar l F0 P (χ P)) :
    ∃ (F' : Fld) (ψ : AbsGaloisRat → ZMod l), Step p T T' (Fs ⊔ F0) F0 F' ∧ Module.finrank ℚ F' = l * Module.finrank ℚ F0 ∧
      (∀ a ∈ Gal F0, ∀ b ∈ Gal F0, ψ (a * b) = ψ a + ψ b) ∧ (∀ g ∈ Gal F0, ψ g = 0 ↔ g ∈ Gal F') ∧
      ∀ P ∈ Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ψ g = χ P g := by
  have : Fact l.Prime := ⟨hl⟩
  have hcyc : FiniteDimensional ℚ (cyc p) := fd_cyc p (Fact.out : p.Prime).pos
  set N : Fld := (Fs ⊔ F0) ⊔ cyc p
  have hN : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup _ _
  have hF0N : F0 ≤ N := le_sup_right.trans le_sup_left
  obtain ⟨R, hR, hRd, hRall⟩ := exists_reps F0 T hT
  obtain ⟨q, hq, hqB, hlq, hqZ, hunr⟩ := exists_new l hl N (T ∪ T') (Z ∪ R) (fun P hP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact (hZ P h).1
    · exact (hR P h).1)
  obtain ⟨Pq, hPq, hqPq⟩ := exists_max_over q hq
  obtain ⟨χq, hχqadd, ⟨F1q, hF1q, hχqc⟩, gq, hgqI, hgq⟩ := ram_char l q hl hq hlq Pq hqPq
  have hgqF : gq ∈ Gal F0 := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    have := hunr Pq hPq hqPq gq hgqI 1 x (hF0N hx)
    simpa using this
  obtain ⟨I, hId, hIall⟩ := exists_inf F0
  let Zp : Finset PlaceOfAlgebraicClosure := Z.image Sum.inl ∪ R.image Sum.inl ∪ {Sum.inl Pq} ∪ I.image Sum.inr
  let χ' : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l :=
    Sum.elim (fun P => if P ∈ Z then χ P else if P = Pq then χq else 0) (fun _ => 0)
  have memZp : ∀ v ∈ Zp, (∃ P ∈ Z, v = .inl P) ∨ (∃ P ∈ R, v = .inl P) ∨ v = .inl Pq ∨
      ∃ φ ∈ I, v = .inr φ := fun v hv => by
    simp only [Zp, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
    rcases hv with ((⟨P, h, rfl⟩ | ⟨P, h, rfl⟩) | rfl) | ⟨φ, h, rfl⟩
    · exact Or.inl ⟨P, h, rfl⟩
    · exact Or.inr (Or.inl ⟨P, h, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, h, rfl⟩))
  have hZR : ∀ P ∈ Z, ∀ P' ∈ R, ¬ LieOverSamePlace F0 P P' := fun P hP P' hP' hs => by
    obtain ⟨l', hl'T, hl'P⟩ := (hR P' hP').2
    exact (hZ P hP).2 l' hl'T (samePl_nat hs hl'P)
  have hZq : ∀ P ∈ Z ∪ R, ¬ LieOverSamePlace F0 P Pq := fun P hP hs => hqZ P hP (samePl_nat hs hqPq)
  have hmaxZp : ∀ v ∈ Zp, ∀ P, v = .inl P → P.IsMaximal := fun v hv P hvP => by
    rcases memZp v hv with ⟨P', h, rfl⟩ | ⟨P', h, rfl⟩ | rfl | ⟨φ, h, rfl⟩
    · cases hvP; exact (hZ _ h).1
    · cases hvP; exact (hR _ h).1
    · cases hvP; exact hPq
    · cases hvP
  have hreal : ∀ (φ : Qb →+* ℂ) (x : Qb), x ∈ F0 → star (φ x) = φ x := fun φ x hx => by
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
    have hcc : RegularReciprocity.St.IsComplexConjugationElement c := ⟨φ, fun z => by rw [hc]; rfl⟩
    have h1 := hc x
    rw [hTR c hcc x hx, starRingEnd_apply] at h1
    exact h1.symm
  have hsym : ∀ {P P' : Ideal Zb}, LieOverSamePlace F0 P P' → LieOverSamePlace F0 P' P := fun h => h.symm
  have hdZp : ∀ v ∈ Zp, ∀ v' ∈ Zp, IsSamePlace F0 v v' → v = v' := by
    intro v hv v' hv' hs
    rcases memZp v hv with ⟨P, h, rfl⟩ | ⟨P, h, rfl⟩ | rfl | ⟨φ, h, rfl⟩ <;>
    rcases memZp v' hv' with ⟨P', h', rfl⟩ | ⟨P', h', rfl⟩ | rfl | ⟨φ', h', rfl⟩ <;>
    simp only [IsSamePlace] at hs
    · rw [hZd P h P' h' hs]
    · exact (hZR P h P' h' hs).elim
    · exact (hZq P (Finset.mem_union_left _ h) hs).elim
    · exact (hZR P' h' P h (hsym hs)).elim
    · rw [hRd P h P' h' hs]
    · exact (hZq P (Finset.mem_union_right _ h) hs).elim
    · exact (hZq P' (Finset.mem_union_left _ h') (hsym hs)).elim
    · exact (hZq P' (Finset.mem_union_right _ h') (hsym hs)).elim
    · rfl
    · rcases hs with hs | hs
      · rw [hId φ h φ' h' hs]
      · rw [hId φ h φ' h' fun x hx => by rw [hs x hx, hreal φ' x hx]]
  have haddZp : ∀ v ∈ Zp, ∀ a ∈ DecompositionGroupAt₂ F0 v, ∀ b ∈ DecompositionGroupAt₂ F0 v, χ' v (a * b) = χ' v a + χ' v b := by
    intro v hv a ha b hb
    rcases v with P | φ
    · simp only [χ', Sum.elim_inl]
      split_ifs with h1 h2
      · exact (hχ P h1).1 a ha b hb
      · exact hχqadd a b
      · simp
    · simp [χ']
  have hcontZp : ∀ v ∈ Zp, ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt₂ F0 v, ∀ h ∈ DecompositionGroupAt₂ F0 v ⊓ Gal F1,
      χ' v (a * h) = χ' v a := by
    intro v hv
    rcases v with P | φ
    · simp only [χ', Sum.elim_inl]
      split_ifs with h1 h2
      · exact (hχ P h1).2
      · exact ⟨F1q, hF1q, fun a _ h hh => hχqc a h hh.2⟩
      · exact ⟨F0, hF0, fun _ _ _ _ => by simp⟩
    · exact ⟨F0, hF0, fun _ _ _ _ => by simp [χ']⟩
  obtain ⟨ψ, hψadd, ⟨F1, hF1, hψc⟩, hψloc⟩ :=
    global_char hB F0 hF0 l hl Zp χ' hmaxZp hdZp haddZp hcontZp
  have inZ : ∀ P ∈ Z, Sum.inl P ∈ Zp := fun P h => by simp [Zp, h]
  have inR : ∀ P ∈ R, Sum.inl P ∈ Zp := fun P h => by simp [Zp, h]
  have inq : Sum.inl Pq ∈ Zp := by simp [Zp]
  have inI : ∀ φ ∈ I, Sum.inr φ ∈ Zp := fun φ h => by simp [Zp, h]
  have hψZ : ∀ P ∈ Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ψ g = χ P g := fun P h g hg => by
    rw [hψloc _ (inZ P h) g hg]; simp [χ', h]
  have hRZ : ∀ P ∈ R, P ∉ Z := fun P h hZ' => hZR P hZ' P h rfl
  have hRq : ∀ P ∈ R, P ≠ Pq := fun P h e => hZq P (Finset.mem_union_right _ h) (by rw [e]; rfl)
  have hqZ' : Pq ∉ Z := fun h => hZq Pq (Finset.mem_union_left _ h) rfl
  have hψR : ∀ P ∈ R, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ψ g = 0 := fun P h g hg => by
    rw [hψloc _ (inR P h) g hg]; simp [χ', hRZ P h, hRq P h]
  have hψq : ψ gq ≠ 0 := by
    rw [hψloc _ inq gq ⟨CharactersWithLocalConditions.Ine_le_Dec Pq hgqI, hgqF⟩]; simpa [χ', hqZ'] using hgq
  have hψI : ∀ φ0 ∈ I, ∀ g ∈ DecompositionGroupAt₂ F0 (.inr φ0), ψ g = 0 := fun φ0 h g hg => by
    rw [hψloc _ (inI φ0 h) g hg]; simp [χ']
  have hcc := cc_zero F0 hTR ψ hψadd I hIall hψI
  obtain ⟨F', h0, hfd, hfr, hker, hnorm, σ, hσ, hcycl⟩ :=
    cut F0 l hl ψ hψadd F1 hψc ⟨gq, hgqF, hψq⟩
  refine ⟨F', ψ, ⟨⟨h0, hfd, hTR, ?_, ⟨l, hl, hfr⟩, hnorm, σ, hσ, hcycl⟩, ?_, q, ?_, Pq, ⟨hPq, hqPq⟩, gq,
    ⟨hgqI, hgqF⟩, ?_⟩, hfr, hψadd, hker, hψZ⟩
  · intro c hc x hx
    have hcF : c ∈ Gal F0 := CharactersWithLocalConditions.mem_Gal.2 fun y hy => hTR c hc y hy
    exact CharactersWithLocalConditions.mem_Gal.1 ((hker c hcF).1 (hcc c hc)) x hx
  · intro l' hl' P hP g hg x hx
    obtain ⟨P', hP', hs⟩ := hRall P hP.1 ⟨l', hl', hP.2⟩
    have := (hR P' hP').1
    have := hP.1
    obtain ⟨τ, hτ, e⟩ := CharactersWithLocalConditions.trans_primes F0 P' P hs.symm
    have hg' : τ⁻¹ * g * τ ∈ DecompositionGroupAt P' ⊓ Gal F0 := by
      refine ⟨?_, (Gal F0).mul_mem ((Gal F0).mul_mem ((Gal F0).inv_mem hτ) hg.2) hτ⟩
      show (τ⁻¹ * g * τ) • P' = P'
      rw [mul_smul, mul_smul, ← e, MulAction.mem_stabilizer_iff.1 hg.1, e, ← mul_smul, inv_mul_cancel, one_smul]
    have h1 := hψR P' hP' _ hg'
    rw [psi_conj hψadd hτ hg.2] at h1
    exact CharactersWithLocalConditions.mem_Gal.1 ((hker g hg.2).1 h1) x hx
  · exact ⟨hq, fun h => hqB (Finset.mem_union_left _ h), fun h => hqB (Finset.mem_union_right _ h), hunr⟩
  · by_contra hne
    push Not at hne
    exact hψq ((hker gq hgqF).2 (CharactersWithLocalConditions.mem_Gal.2 hne))

end ArtinGaloisProofs.b1_b21
