import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Krull
namespace ArtinSoluble.R.Divides
open IsLocalRing
variable {R S : Type} [CommRing R] [CommRing S]

theorem exists_height_le_one [IsNoetherianRing S] [IsLocalRing S] {I : Ideal S} (hI : I ≠ ⊤)
    (h : ringKrullDim S ≤ ringKrullDim (S ⧸ I) + 1) : ∃ y : Ideal S, y.IsPrime ∧ I ≤ y ∧ y.height ≤ 1 := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (S ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let l := LTSeries.longestOf (PrimeSpectrum (S ⧸ I))
  have hl : ringKrullDim (S ⧸ I) = l.length := Order.krullDim_eq_length_of_finiteDimensionalOrder
  let l' := l.map _ (RingHom.strictMono_comap_of_surjective (Ideal.Quotient.mk_surjective (I := I)))
  refine ⟨l'.head.1, l'.head.2, fun a ha => ?_, ?_⟩
  · show Ideal.Quotient.mk I a ∈ l.head.1
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact zero_mem _
  · have h1 : (l.length : ℕ∞) ≤ Order.coheight l'.head := Order.length_le_coheight_head (p := l')
    rw [hl, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at h
    have h2 : ⨆ a : PrimeSpectrum S, Order.height a + Order.coheight a ≤ (l.length : ℕ∞) + 1 :=
      WithBot.coe_le_coe.1 h
    have h3 := (add_le_add le_rfl h1).trans (iSup_le_iff.1 h2 l'.head)
    rw [PrimeSpectrum.height_eq_orderHeight]
    rw [add_comm] at h3
    exact (ENat.add_le_add_iff_left (by simp)).1 h3

theorem exists_specialises [IsNoetherianRing R] [IsLocalRing R] [Nontrivial S]
    (π : R →+* S) (hπ : Function.Surjective π) (s : Finset R) (hs : ∀ a ∈ s, π a = 0)
    (hker : ∀ P : Ideal R, P.IsPrime → (∀ a ∈ s, a ∈ P) → RingHom.ker π ≤ P) {q : Ideal R} (hq : q ≠ ⊤)
    (h : ringKrullDim S + s.card ≤ ringKrullDim (R ⧸ q) + 1) :
    ∃ y : Ideal S, y.IsPrime ∧ q ≤ y.comap π ∧ y.height ≤ 1 := by
  classical
  have : IsLocalRing S := .of_surjective' π hπ
  have : IsNoetherianRing S := isNoetherianRing_of_surjective _ _ π hπ
  have : IsLocalHom π := .of_surjective π hπ
  have : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.2 hq
  have : IsLocalRing (R ⧸ q) := .of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk q) := .of_surjective _ Ideal.Quotient.mk_surjective
  simp_rw [← Ideal.map_le_iff_le_comap]
  refine exists_height_le_one
    (ne_top_of_le_ne_top (map_maximalIdeal_lt_top π).ne (Ideal.map_mono (le_maximalIdeal hq))) ?_
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (s.image (Ideal.Quotient.mk q)) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [ringJacobson_eq_maximalIdeal]
    exact map_nonunit _ a fun hu => by simpa [hs a ha] using hu.map π)
  rw [Finset.coe_image, ← Ideal.map_span,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)] at h1
  have h2 : ringKrullDim (R ⧸ q ⊔ Ideal.span (s : Set R)) ≤ ringKrullDim (S ⧸ q.map π) := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
      (f := (Ideal.Quotient.mk (q.map π)).comp π) (Ideal.Quotient.mk_surjective.comp hπ)),
      ringKrullDim_quotient, ringKrullDim_quotient, ← RingHom.comap_ker, Ideal.mk_ker,
      Ideal.comap_map_of_surjective' _ hπ]
    refine Order.krullDim_le_of_strictMono (fun P => ⟨P.1, ?_⟩) fun _ _ h => h
    have hP : q ⊔ Ideal.span (s : Set R) ≤ P.1.1 := P.2
    exact sup_le (le_sup_left.trans hP)
      (hker _ P.1.2 fun a ha => hP (Ideal.mem_sup_right (Ideal.subset_span ha)))
  have h3 : ringKrullDim S + s.card ≤ ringKrullDim (S ⧸ q.map π) + 1 + s.card := by
    grw [h, h1, h2, Finset.card_image_le, add_right_comm]
  exact ENat.WithBot.add_le_add_natCast_right_iff.1 h3

end ArtinSoluble.R.Divides
