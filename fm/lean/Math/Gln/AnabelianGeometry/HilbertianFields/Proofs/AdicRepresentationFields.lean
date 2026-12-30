import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.hilbertianAdicRepresentationFields_of_torsionFields (hT : HilbertianFields.Torsion) (hL : HilbertianFields.StableLatticeTorsionModule) (hG : HilbertianFields.GaloisGroupCompactOpenStabilizers) : HilbertianFields.HilbertianAdicRepresentationFields := by
  classical
  intro K E _ _ _ _ n ρ M hK hρ hM
  have key := fun p : Nat.Primes =>
    @hL Gal(E/K) _ _ _ (hG K E).1 n (p : ℕ) ⟨p.2⟩ (@ρ (p : ℕ) ⟨p.2⟩) (@hρ (p : ℕ) ⟨p.2⟩)
  choose A i1 i2 h1 h2 h3 h4 using key
  refine hT K E (Π₀ p : Nat.Primes, A p) n M hK (fun ℓ hℓ => ?_) (fun P => ?_) fun a ha => hM a fun ℓ hℓ => ?_
  · refine le_trans (Set.encard_le_encard_of_injOn (f := fun P : Π₀ p : Nat.Primes, A p => P ⟨ℓ, hℓ⟩) ?_ ?_) (h2 ⟨ℓ, hℓ⟩)
    · intro P hP
      have hP' : ℓ • P = 0 := hP
      have := congrArg (fun P : Π₀ p : Nat.Primes, A p => P ⟨ℓ, hℓ⟩) hP'
      exact this
    · have z : ∀ P : Π₀ p : Nat.Primes, A p, ℓ • P = 0 → ∀ q : Nat.Primes, q ≠ ⟨ℓ, hℓ⟩ → P q = 0 := by
        intro P hP q hq
        obtain ⟨e, he⟩ := h1 q (P q)
        have h0 : ℓ • P q = 0 := congrArg (fun P : Π₀ p : Nat.Primes, A p => P q) hP
        have hc : Nat.Coprime ℓ ((q : ℕ) ^ e) :=
          Nat.Coprime.pow_right e ((Nat.coprime_primes hℓ q.2).2 fun h => hq (Subtype.ext h.symm))
        exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc
          (addOrderOf_dvd_iff_nsmul_eq_zero.2 h0) (addOrderOf_dvd_iff_nsmul_eq_zero.2 he))
      intro P hP Q hQ h
      ext q
      by_cases hq : q = ⟨ℓ, hℓ⟩
      · subst hq
        exact h
      · rw [z P hP q hq, z Q hQ q hq]
  · have e : (MulAction.stabilizer Gal(E/K) P : Set Gal(E/K)) =
        ⋂ q ∈ P.support, (MulAction.stabilizer Gal(E/K) (P q) : Set Gal(E/K)) := by
      ext a
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter]
      constructor
      · intro h q _
        exact congrArg (fun P : Π₀ p : Nat.Primes, A p => P q) h
      · intro h
        ext q
        rw [DFinsupp.smul_apply]
        by_cases hq : P q = 0
        · rw [hq, smul_zero]
        · exact h q (DFinsupp.mem_support_iff.2 hq)
    rw [e]
    exact isOpen_biInter_finset fun q _ => h3 q (P q)
  · have w : ∀ (p : Nat.Primes) (Q : A p), a • Q = Q := by
      intro p Q
      obtain ⟨e, he⟩ := h1 p Q
      have hQ : IsOfFinAddOrder Q := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos p.2.pos e, he⟩
      have h5 := ha _ ((DFinsupp.singleAddHom A p).isOfFinAddOrder hQ)
      have h6 := congrArg (fun P : Π₀ p : Nat.Primes, A p => P p) h5
      simpa [DFinsupp.smul_apply] using h6
    exact h4 ⟨ℓ, hℓ.out⟩ a (w ⟨ℓ, hℓ.out⟩)
