import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.PolydiscDimensions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {n e : ℕ} {t : Fin n → R}

abbrev fc (p : ℕ) (t : Fin n → R) (c : Finset (Option (Fin n))) : Ideal R :=
  Ideal.span ((·.elim (p : R) t) '' (c : Set (Option (Fin n))))

omit [Fact p.Prime] in
theorem faceIdeal_univ : fc p t Finset.univ = fibre p t := by
  rw [fc, fibre, Finset.coe_univ, Set.image_univ]
  congr 1
  ext x
  simp [Option.exists, eq_comm]

omit [Fact p.Prime] in
theorem faceIdeal_mono {c c' : Finset (Option (Fin n))} (h : c ⊆ c') : fc p t c ≤ fc p t c' :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.2 h))

omit [Fact p.Prime] in
theorem faceIdeal_insert (a : Option (Fin n)) (c : Finset (Option (Fin n))) :
    fc p t (insert a c) = fc p t c ⊔ Ideal.span {a.elim (p : R) t} := by
  rw [fc, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]

theorem isCut_mono {d d' : ℕ} (h : IsCut p I d) (hd : d' ≤ d) : IsCut p I d' := by
  obtain ⟨a, π, s, hπ, hI, hc⟩ := h
  exact ⟨a, π, s, hπ, hI, by omega⟩

theorem ne_top (h : IsNice p I t e) (c : Finset (Option (Fin n))) : I ⊔ fc p t c ≠ ⊤ := fun hc =>
  h.ne_top (top_le_iff.1 (hc ▸ sup_le_sup_left ((faceIdeal_mono c.subset_univ).trans_eq faceIdeal_univ) I))

theorem nontrivial (h : IsNice p I t e) : Nontrivial R := by
  by_contra hR
  rw [not_nontrivial_iff_subsingleton] at hR
  exact h.ne_top (Subsingleton.elim _ _)

theorem isCompleteNoetherianLocal₄ (h : IsNice p I t e) : IsCNL R :=
  have := nontrivial h
  isCNL_of_isCut h.cut

theorem dim_le_fibre (h : IsNice p I t e) {z : Point R} (hz : I ⊔ fibre p t ≤ z.ker) : z.dim ≤ e := by
  have := nontrivial h
  have := isCompleteNoetherianLocal₄ h
  have hp : (p : R) ∈ z.ker := hz (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
  have := resFin_of_cut h.cut
  rcases h.smooth z hz with h1 | h1
  · refine le_trans (le_of_eq (Point.tangentDim_ker hp).symm) (le_trans ?_ h1)
    refine Point.tangentDim_anti hp ?_
    rintro x (hx | hx)
    · exact hz (Ideal.mem_sup_left hx)
    · exact hz (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ hx)))
  · omega

theorem up (h : IsNice p I t e) {c : Finset (Option (Fin n))} {z : Point R} (hz : I ⊔ fc p t c ≤ z.ker) :
    z.dim + c.card ≤ e + n + 1 := by
  classical
  have := isCompleteNoetherianLocal₄ h
  obtain ⟨y, h1, h2, h3⟩ := Point.exists_cut z ((Finset.univ \ c).image fun o : Option (Fin n) => o.elim (p : R) t)
    (fun x hx => IsLocalRing.le_maximalIdeal (ne_top h Finset.univ) (by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hx
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨o, by simp, rfl⟩)))
  have hy : I ⊔ fibre p t ≤ y.ker := by
    rw [← faceIdeal_univ]
    refine sup_le ((le_sup_left.trans hz).trans h1) (Ideal.span_le.2 ?_)
    rintro _ ⟨o, -, rfl⟩
    by_cases ho : o ∈ c
    · exact h1 (hz (Ideal.mem_sup_right (Ideal.subset_span ⟨o, ho, rfl⟩)))
    · exact h2 _ (Finset.mem_image.2 ⟨o, by simp [ho], rfl⟩)
  have h4 := dim_le_fibre h hy
  have h5 : ((Finset.univ \ c).image fun o : Option (Fin n) => o.elim (p : R) t).card ≤ (Finset.univ \ c).card := Finset.card_image_le
  have h6 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ c)
  simp at h6
  omega

theorem low (h : IsNice p I t e) {c : Finset (Option (Fin n))} {z : Point R}
    (hz : z.ker ∈ (I ⊔ fc p t c).minimalPrimes) : e + n + 1 ≤ z.dim + c.card := by
  classical
  have := le_dim h.cut (c.image fun o : Option (Fin n) => o.elim (p : R) t) (z := z) (by rwa [Finset.coe_image])
  have : (c.image fun o : Option (Fin n) => o.elim (p : R) t).card ≤ c.card := Finset.card_image_le
  omega

theorem dim_eq (h : IsNice p I t e) {c : Finset (Option (Fin n))} {z : Point R}
    (hz : z.ker ∈ (I ⊔ fc p t c).minimalPrimes) : z.dim + c.card = e + n + 1 :=
  (up h hz.1.2).antisymm (low h hz)

theorem notMem_minimal (h : IsNice p I t e) {c : Finset (Option (Fin n))} {a : Option (Fin n)} (ha : a ∉ c)
    {z : Point R} (hz : z.ker ∈ (I ⊔ fc p t c).minimalPrimes) : a.elim (p : R) t ∉ z.ker := fun hm => by
  classical
  have h1 := up h (c := insert a c) (z := z) (by
    rw [faceIdeal_insert, ← sup_assoc, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    exact ⟨hz.1.2, hm⟩)
  have h2 := low h hz
  rw [Finset.card_insert_of_notMem ha] at h1
  omega

theorem isCM_quotient_face (h : IsNice p I t e) (c : Finset (Option (Fin n))) :
    Nontrivial (R ⧸ I ⊔ fc p t c) ∧ ∃ _ : IsLocalRing (R ⧸ I ⊔ fc p t c), IsCM (R ⧸ I ⊔ fc p t c) := by
  classical
  have := isCompleteNoetherianLocal₄ h
  have hn : Nontrivial (R ⧸ I ⊔ fc p t c) := Ideal.Quotient.nontrivial_iff.2 (ne_top h c)
  have hl : IsLocalRing (R ⧸ I ⊔ fc p t c) := .of_surjective' _ Ideal.Quotient.mk_surjective
  refine ⟨hn, hl, ?_⟩
  obtain ⟨a, π, s, hπ, hI, hc⟩ := h.cut
  have := isCNL_mvPowerSeries₃ (p := p) a
  have := isCM_mvPowerSeries_padicInt (p := p) a
  choose σ hσ using hπ
  have hπ : Function.Surjective π := fun r => ⟨σ r, hσ r⟩
  let x : (s : Type) ⊕ (c : Type) → MvPowerSeries (Fin a) ℤ_[p] := Sum.elim (fun i => i.1) fun i => σ ((i.1 : Option (Fin n)).elim (p : R) t)
  let K := I ⊔ fc p t c
  have hK : Ideal.span (Set.range x) = K.comap π := by
    have h1 : K = (I.comap π ⊔ Ideal.span (σ '' ((fun o : Option (Fin n) => o.elim (p : R) t) '' c))).map π := by
      rw [Ideal.map_sup, Ideal.map_comap_of_surjective π hπ, Ideal.map_span, Set.image_image]
      simp [K, fc, hσ]
    rw [h1, Ideal.comap_map_of_surjective π hπ, sup_eq_left.2 (le_sup_of_le_left (Ideal.comap_mono bot_le)), hI,
      ← Ideal.span_union]
    congr 1
    ext y
    simp [x, Set.mem_range]
  have hcard : (Nat.card ((s : Type) ⊕ (c : Type)) : ℕ∞) ≤ (Ideal.span (Set.range x)).height := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hK,
      Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    rw [Ideal.comap_minimalPrimes_eq_of_surjective hπ] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    have := hQ.1.1
    have h1 := up h (c := c) (z := Point.ofPrime Q) (by simpa [K] using hQ.1.2)
    have h2 := height_comap π hπ (Point.ofPrime Q)
    simp only [Point.ker_ofPrime] at h2
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := Q.comap π))
    rw [← hk] at h2 ⊢
    norm_cast at h2 ⊢
    omega
  rw [Nat.card_eq_fintype_card] at hcard
  have := IsCM.quotient x hcard
  let f := (Ideal.Quotient.mk K).comp π
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp hπ
  let E : MvPowerSeries (Fin a) ℤ_[p] ⧸ Ideal.span (Set.range x) ≃+* R ⧸ K :=
    (Ideal.quotEquivOfEq (by rw [hK, ← RingHom.comap_ker, Ideal.mk_ker])).trans
      (RingHom.quotientKerEquivOfSurjective hf)
  exact IsCM.of_equiv E

theorem height (h : IsNice p I t e) (c : Finset (Option (Fin n))) (hP : (I ⊔ fc p t c).IsPrime) {z : Point R}
    (hz : I ⊔ fc p t c ≤ z.ker) :
    (z.ker.map (Ideal.Quotient.mk (I ⊔ fc p t c))).height + (z.dim + c.card : ℕ) = (e + n + 1 : ℕ) := by
  have := isCompleteNoetherianLocal₄ h
  obtain ⟨-, hl, hCM⟩ := isCM_quotient_face h c
  let f := Ideal.Quotient.mk (I ⊔ fc p t c)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : (z.ker.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (by simpa [f] using hz)
  have hd := IsCM.height_add_dim (I := z.ker.map f) (Ideal.IsPrime.ne_top')
  have e1 : ringKrullDim ((R ⧸ I ⊔ fc p t c) ⧸ z.ker.map f) = z.dim := by
    rw [← Point.coe_dim z]
    exact ((DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq (sup_eq_right.2 hz))).ringKrullDim
  have e2 : ringKrullDim (R ⧸ I ⊔ fc p t c) = ((Point.ofPrime (I ⊔ fc p t c)).dim : ℕ) := by
    rw [← Point.coe_dim, Point.ker_ofPrime]
  rw [e1, e2] at hd
  have h3 := dim_eq h (c := c) (z := Point.ofPrime (I ⊔ fc p t c))
    (by rw [Point.ker_ofPrime]; exact ⟨⟨hP, le_rfl⟩, fun Q hQ _ => hQ.2⟩)
  have hd := WithBot.coe_injective (a₁ := (z.ker.map f).height + (z.dim : ℕ)) hd
  rw [Nat.cast_add, ← add_assoc, hd, ← h3, Nat.cast_add]

end ArtinAllFieldsProofs.YNice
