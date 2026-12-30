import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.CoheightDimension

variable {R : Type} [CommRing R]

theorem coheight_eq (P : Ideal R) [hP : P.IsPrime] :
    ((Order.coheight (⟨P, hP⟩ : PrimeSpectrum R) : ℕ∞) : WithBot ℕ∞) = ringKrullDim (R ⧸ P) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  have h : Set.Ici (⟨P, hP⟩ : PrimeSpectrum R) = PrimeSpectrum.zeroLocus (P : Set R) := by
    ext Q
    simp only [Set.mem_Ici, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    rfl
  rw [h]

theorem dim_ne_bot {I 𝔭 : Ideal R} [𝔭.IsPrime] (h : I ≤ 𝔭) : ringKrullDim (R ⧸ I) ≠ ⊥ := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' h)
  intro hb
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I)
  rw [hb] at h0
  simp at h0

theorem nat_of_le {d : WithBot ℕ∞} {k : ℕ} (h0 : d ≠ ⊥) (h : d ≤ k) : ∃ k' : ℕ, d = k' ∧ k' ≤ k := by
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.1 h0
  have he : e ≤ k := by exact_mod_cast h
  obtain ⟨k', rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top k) he)
  exact ⟨k', rfl, by exact_mod_cast he⟩

theorem drop [IsNoetherianRing R] (I 𝔭 : Ideal R) [𝔭.IsPrime] (hI : I ≤ 𝔭) (n : ℕ)
    (hn : ringKrullDim (R ⧸ I) = (n + 1 : ℕ)) (h𝔭 : ringKrullDim (R ⧸ 𝔭) < ringKrullDim (R ⧸ I)) :
    ∃ x ∈ 𝔭, ringKrullDim (R ⧸ (I ⊔ Ideal.span {x})) ≤ n := by
  classical
  have hfin : (I.minimalPrimes).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let T : Finset (Ideal R) :=
    (hfin.subset (Set.sep_subset I.minimalPrimes fun P => ringKrullDim (R ⧸ P) = ringKrullDim (R ⧸ I))).toFinset
  have hT : ∀ P ∈ T, P ∈ I.minimalPrimes ∧ ringKrullDim (R ⧸ P) = ringKrullDim (R ⧸ I) := by
    intro P hP
    simpa [T] using hP
  have hsub : ¬ ((𝔭 : Set R) ⊆ ⋃ P ∈ (T : Set (Ideal R)), ((id P : Ideal R) : Set R)) := by
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥ (fun P hP _ _ => (hT P hP).1.1.1)]
    rintro ⟨P, hP, hle⟩
    have := ArtinSoluble.CA.dim_quot_anti (R := R) (I := 𝔭) (J := P) (hle.trans Ideal.le_radical)
    rw [(hT P hP).2] at this
    exact absurd h𝔭 (not_lt.2 this)
  obtain ⟨x, hx𝔭, hxT⟩ := Set.not_subset.1 hsub
  simp only [Set.mem_iUnion, not_exists, Finset.mem_coe, id] at hxT
  refine ⟨x, hx𝔭, ?_⟩
  rw [ringKrullDim_quotient]
  unfold Order.krullDim
  refine iSup_le fun l => ?_
  let Q0 := l.head.1
  have hQ0 : ((I ⊔ Ideal.span {x} : Ideal R) : Set R) ⊆ Q0.asIdeal :=
    (PrimeSpectrum.mem_zeroLocus _ _).1 l.head.2
  have hIQ : I ≤ Q0.asIdeal := fun z hz => hQ0 (Ideal.mem_sup_left hz)
  have hxQ : x ∈ Q0.asIdeal := hQ0 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  obtain ⟨P, hPm, hPQ⟩ := Ideal.exists_minimalPrimes_le hIQ
  have hPp : P.IsPrime := hPm.1.1
  let P' : PrimeSpectrum R := ⟨P, hPp⟩
  let l' := l.map Subtype.val (fun _ _ h => h)
  have hl : (l.length : ℕ∞) ≤ Order.coheight Q0 := Order.length_le_coheight (p := l') (le_refl _)
  have hc := coheight_eq (R := R) P
  have hDP : ringKrullDim (R ⧸ P) ≤ ringKrullDim (R ⧸ I) :=
    ArtinSoluble.CA.dim_quot_anti (hPm.1.2.trans Ideal.le_radical)
  by_cases hxP : x ∈ P
  · have hPT : ringKrullDim (R ⧸ P) ≠ ringKrullDim (R ⧸ I) := fun h => by
      have hmem : P ∈ T := by
        simp only [T, Set.Finite.mem_toFinset, Set.mem_sep_iff]; exact ⟨hPm, h⟩
      exact hxT P hmem hxP
    have h1 : (Order.coheight Q0 : ℕ∞) ≤ Order.coheight P' := Order.coheight_anti hPQ
    have h2 : ((Order.coheight P' : ℕ∞) : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hc, ← hn]; exact lt_of_le_of_ne hDP hPT
    have h3 : ((l.length : ℕ∞) : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) :=
      lt_of_le_of_lt (WithBot.coe_le_coe.2 (hl.trans h1)) h2
    have h4 : l.length < n + 1 := by exact_mod_cast h3
    have h5 : l.length ≤ n := by omega
    exact_mod_cast h5
  · have hlt : P' < Q0 := lt_of_le_of_ne (show P' ≤ Q0 from hPQ)
      (fun h => hxP (by rw [← h] at hxQ; exact hxQ))
    have h1 : Order.coheight Q0 + 1 ≤ Order.coheight P' := Order.coheight_add_one_le hlt
    have h2 : ((Order.coheight P' : ℕ∞) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hc, ← hn]; exact hDP
    have h2' : Order.coheight P' ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h2
    have h3 : (l.length : ℕ∞) + 1 ≤ ((n + 1 : ℕ) : ℕ∞) := (add_le_add hl (le_refl 1)).trans (h1.trans h2')
    have h4 : l.length + 1 ≤ n + 1 := by exact_mod_cast h3
    have h5 : l.length ≤ n := by omega
    exact_mod_cast h5

theorem iter [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime] : ∀ (n : ℕ) (I : Ideal R), I ≤ 𝔭 →
    ringKrullDim (R ⧸ I) = n → ∃ (a : ℕ) (x : Fin a → R), (∀ i, x i ∈ 𝔭) ∧
      ringKrullDim (R ⧸ (I ⊔ Ideal.span (Set.range x))) ≤ ringKrullDim (R ⧸ 𝔭) ∧
      ringKrullDim (R ⧸ (I ⊔ Ideal.span (Set.range x))) + a ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I hI hn
  by_cases h : ringKrullDim (R ⧸ 𝔭) < ringKrullDim (R ⧸ I)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
      cases n with
      | zero =>
        exfalso
        have : Nontrivial (R ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 Ideal.IsPrime.ne_top'
        have h0 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ 𝔭)
        rw [hn] at h
        exact absurd (h0.trans_lt h) (by simp)
      | succ k => exact ⟨k, rfl⟩
    obtain ⟨x0, hx0, hd⟩ := drop I 𝔭 hI k hn h
    have hI' : I ⊔ Ideal.span {x0} ≤ 𝔭 := sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 hx0)
    obtain ⟨k', hk', hkk⟩ := nat_of_le (dim_ne_bot hI') hd
    obtain ⟨a, x, hx, h1, h2⟩ := ih k' (by omega) _ hI' hk'
    have he : I ⊔ Ideal.span (Set.range (Fin.cons x0 x : Fin (a + 1) → R)) =
        I ⊔ Ideal.span {x0} ⊔ Ideal.span (Set.range x) := by
      rw [Fin.range_cons, Ideal.span_insert, sup_assoc]
    refine ⟨a + 1, Fin.cons x0 x, Fin.cases hx0 hx, by rw [he]; exact h1, ?_⟩
    rw [he]
    calc ringKrullDim (R ⧸ (I ⊔ Ideal.span {x0} ⊔ Ideal.span (Set.range x))) + ((a + 1 : ℕ) : WithBot ℕ∞)
        = (ringKrullDim (R ⧸ (I ⊔ Ideal.span {x0} ⊔ Ideal.span (Set.range x))) + (a : WithBot ℕ∞)) + 1 := by
          push_cast; rw [add_assoc]
      _ ≤ (k' : WithBot ℕ∞) + 1 := add_le_add h2 (le_refl 1)
      _ ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.succ_le_succ hkk
  · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
    · have : Ideal.span (Set.range (Fin.elim0 : Fin 0 → R)) = ⊥ := by simp
      rw [this, sup_bot_eq]; exact not_lt.1 h
    · have : Ideal.span (Set.range (Fin.elim0 : Fin 0 → R)) = ⊥ := by simp
      rw [this, sup_bot_eq, hn]; simp

end ArtinGaloisProofs.CoheightDimension
