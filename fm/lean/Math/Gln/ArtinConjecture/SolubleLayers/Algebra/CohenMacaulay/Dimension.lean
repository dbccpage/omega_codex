import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
import Gln.ForMathlib.Compatibility.Lemmas
namespace ArtinSoluble.CA
open IsLocalRing
variable {R S : Type} [CommRing R] [CommRing S]

theorem span_range_le {ι : Type} {x : ι → R} {I : Ideal R} : Ideal.span (Set.range x) ≤ I ↔ ∀ i, x i ∈ I :=
  Ideal.span_le.trans Set.range_subset_iff

theorem map_span_range {ι : Type} (f : R →+* S) (x : ι → R) :
    (Ideal.span (Set.range x)).map f = Ideal.span (Set.range fun i => f (x i)) := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem dim_quot_anti {I J : Ideal R} (h : I ≤ J.radical) : ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono (Set.inclusion ((PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).2 h)) fun _ _ h => h

theorem dim_quot_of_surjective (π : R →+* S) (hπ : Function.Surjective π) {ι : Type} (x : ι → R) :
    ringKrullDim (S ⧸ Ideal.span (Set.range fun i => π (x i))) =
      ringKrullDim (R ⧸ RingHom.ker π ⊔ Ideal.span (Set.range x)) := by
  refine (RingEquiv.ringKrullDim ((Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective
    (f := (Ideal.Quotient.mk _).comp π) (Ideal.Quotient.mk_surjective.comp hπ)))).symm
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← map_span_range, Ideal.comap_map_of_surjective' _ hπ, sup_comm]

theorem dim_quot_X (σ : Type) [Finite σ] :
    ringKrullDim (MvPowerSeries σ R ⧸ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) = ringKrullDim R :=
  ((Ideal.quotEquivOfEq ker_constantCoeff.symm).trans (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)).ringKrullDim

theorem strictMono_comap (f : R →+* S) (hf : f.IsIntegral) : StrictMono (PrimeSpectrum.comap f) := fun P Q h => by
  algebraize [f]
  exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := P.asIdeal) (J := Q.asIdeal) h

theorem ringKrullDim_le_of_isIntegral (f : R →+* S) (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ (strictMono_comap f hf)

theorem ringKrullDim_eq_of_isIntegral (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) :
    ringKrullDim S = ringKrullDim R := by
  refine (ringKrullDim_le_of_isIntegral f hf).antisymm (iSup_le fun l => ?_)
  obtain ⟨P, hP⟩ := hf.comap_surjective hi l.head
  algebraize [f]
  obtain ⟨L, h, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal (lo := ⟨by rw [← hP]; rfl⟩)
  exact h ▸ Order.LTSeries.length_le_krullDim L

theorem height_comap_of_isIntegral [IsDomain S] [IsIntegrallyClosed R] (f : R →+* S) (hf : f.IsIntegral)
    (hi : Function.Injective f) (P : Ideal S) [P.IsPrime] : (P.comap f).height = P.height := by
  refine (PrimeSpectrum.height_eq_orderHeight (PrimeSpectrum.comap f ⟨P, ‹_›⟩)).trans
    (.trans ?_ (PrimeSpectrum.height_eq_orderHeight ⟨P, ‹_›⟩).symm)
  refine le_antisymm (Order.height_le fun l hl => ?_) (Order.height_le_height_apply_of_strictMono _ (strictMono_comap f hf) _)
  algebraize [f]
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hi
  obtain ⟨L, h, h', -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P (lo := ⟨by rw [hl]; rfl⟩)
  exact h ▸ Order.length_le_height h'.le

variable [IsNoetherianRing R] [IsLocalRing R]

theorem ringKrullDim_mvPowerSeries (σ : Type) [Fintype σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Fintype.card σ := by
  classical
  refine le_antisymm ?_ ?_
  · refine (ringKrullDim_le_ringKrullDim_add_card (S := Finset.univ.image (MvPowerSeries.X : σ → MvPowerSeries σ R))
      (by simp [Set.range_subset_iff, MvPowerSeries.isUnit_iff_constantCoeff])).trans
      (add_le_add ?_ (by exact_mod_cast Finset.card_image_le))
    exact (dim_quot_anti (by simpa using Ideal.le_radical)).trans (dim_quot_X σ).le
  · rw [← Nat.card_eq_fintype_card]
    refine Finite.induction_empty_option (P := fun σ => ringKrullDim R + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ R)) ?_ ?_ ?_ σ
    · intro α β e h
      rwa [← Nat.card_congr e, ← (MvPowerSeries.renameEquiv R e).toRingEquiv.ringKrullDim]
    · simp [(MvPowerSeries.isEmptyEquiv PEmpty R).toRingEquiv.ringKrullDim]
    · intro σ _ h
      rw [(MvPowerSeries.optionEquivLeft σ R).toRingEquiv.ringKrullDim, Finite.card_option, Nat.cast_succ, ← add_assoc]
      exact (add_le_add h le_rfl).trans ringKrullDim_succ_le_ringKrullDim_powerseries

theorem exists_system_of_parameters {I : Ideal R} (hI : I ≤ maximalIdeal R) : ∃ (n : ℕ) (y : Fin n → R), ringKrullDim (R ⧸ I) = n ∧
    (∀ i, y i ∈ maximalIdeal R) ∧ maximalIdeal R ≤ (I ⊔ Ideal.span (Set.range y)).radical := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI)
  have hs := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalRing.of_surjective' _ hs
  have hc := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs (K := maximalIdeal (R ⧸ I)))
  obtain ⟨s, h1, h2⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (R ⧸ I))
  choose y hy using fun i => hs (s.equivFin.symm i)
  refine ⟨s.card, y, by rw [← maximalIdeal_height_eq_ringKrullDim, ← h2]; rfl,
    fun i => hc.le (h1.1.2 (Ideal.subset_span (by simp [hy]))), ?_⟩
  rw [← Ideal.comap_map_quotientMk, ← Ideal.comap_radical, ← hc, Ideal.radical_eq_sInf]
  refine Ideal.comap_mono (le_sInf fun P hP => h1.2 ⟨hP.2, Ideal.span_le.2 fun z hz => hP.1 ?_⟩ (le_maximalIdeal hP.2.ne_top))
  simpa [hy] using Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (Ideal.subset_span (Set.mem_range_self (f := y) (s.equivFin ⟨z, hz⟩)))

theorem dim_quot_le_card {ι : Type} [Fintype ι] {I : Ideal R} {y : ι → R} (hy : ∀ i, y i ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ (I ⊔ Ideal.span (Set.range y)).radical) : ringKrullDim (R ⧸ I) ≤ Fintype.card ι := by
  classical
  cases subsingleton_or_nontrivial (R ⧸ I)
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  have hs := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalRing.of_surjective' _ hs
  have hc := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs (K := maximalIdeal (R ⧸ I)))
  rw [← Ideal.comap_map_quotientMk, ← Ideal.comap_radical, ← hc, Ideal.comap_le_comap_iff_of_surjective _ hs,
    Ideal.map_span, ← Set.range_comp] at h
  have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := maximalIdeal (R ⧸ I))
    (s := Finset.univ.image (Ideal.Quotient.mk I ∘ y)) (by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨⟨inferInstance, span_range_le.2 fun i => hc.ge (hy i)⟩, fun P hP _ => h.trans (hP.1.radical_le_iff.2 hP.2)⟩)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.2 (this.trans (Nat.cast_le.2 Finset.card_image_le))

theorem dim_le_card {ι : Type} [Fintype ι] {y : ι → R} (hy : ∀ i, y i ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ (Ideal.span (Set.range y)).radical) : ringKrullDim R ≤ Fintype.card ι :=
  (RingEquiv.quotientBot R).ringKrullDim.ge.trans (dim_quot_le_card hy (by simpa using h))

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → R}

theorem isParam_of_height (hm : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ P : Ideal R, P.IsPrime → (∀ i, x i ∈ P) → Fintype.card ι ≤ P.height) : IsParam x := by
  refine ⟨hm, ?_⟩
  obtain ⟨n, -, hn, -⟩ := exists_system_of_parameters (span_range_le.2 hm)
  rw [hn]
  rw [ringKrullDim_quotient] at hn
  obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.1 hn.ge
  have h1 := h l.head.1.asIdeal inferInstance fun i => l.head.2 (Ideal.subset_span ⟨i, rfl⟩)
  rw [PrimeSpectrum.height_eq_orderHeight] at h1
  have h2 : (l.length : ℕ∞) ≤ Order.coheight l.head.1 :=
    Order.length_le_coheight (p := l.map Subtype.val fun _ _ h => h) le_rfl
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, add_comm]
  exact WithBot.coe_le_coe.2 (le_iSup_of_le l.head.1 (add_le_add h1 h2))

theorem IsParam.comp (h : IsParam x) {e : κ → ι} (he : Function.Injective e) : IsParam (x ∘ e) := by
  classical
  obtain ⟨n, y, hn, hy, hr⟩ := exists_system_of_parameters (span_range_le.2 h.mem)
  refine ⟨fun i => h.mem _, le_trans ?_ h.dim⟩
  refine (add_le_add (dim_quot_le_card (y := Sum.elim y fun i : ↥(Set.range e)ᶜ => x i)
    (Sum.forall.2 ⟨hy, fun i => h.mem _⟩) (hr.trans (Ideal.radical_mono (sup_le (span_range_le.2 fun i => ?_)
      (span_range_le.2 fun i => Ideal.mem_sup_right (Ideal.subset_span ⟨.inl i, rfl⟩)))))) le_rfl).trans ?_
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi; exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨.inr ⟨i, hi⟩, rfl⟩)
  · rw [hn, Fintype.card_sum, Fintype.card_compl_set, Set.card_range_of_injective he, Fintype.card_fin]
    have := Fintype.card_le_of_injective e he
    norm_cast; omega

theorem IsParam.pow (h : IsParam x) {n : ι → ℕ} (hn : ∀ i, n i ≠ 0) : IsParam fun i => x i ^ n i := 
  ⟨fun i => Ideal.pow_mem_of_mem _ (h.mem i) _ (Nat.pos_of_ne_zero (hn i)),
    (add_le_add (dim_quot_anti (span_range_le.2 fun i => ⟨n i, Ideal.subset_span (by exact ⟨i, rfl⟩)⟩)) le_rfl).trans h.dim⟩

theorem isParam_cons [IsLocalRing S] (π : R →+* S) (hπ : Function.Surjective π) {u : R}
    (hu : u ∈ nonZeroDivisors R) (hk : RingHom.ker π = Ideal.span {u}) {n : ℕ} {x : Fin n → R}
    (h : IsParam fun i => π (x i)) : IsParam (Fin.cons u x : Fin (n + 1) → R) := by
  have h0 : π u = 0 := hk.ge (Ideal.mem_span_singleton_self u)
  refine ⟨Fin.cases (fun h => (h.map π).ne_zero h0) fun i hi => h.mem i (hi.map π), ?_⟩
  refine le_trans ?_ ((add_le_add h.dim le_rfl).trans (ringKrullDim_succ_le_of_surjective π hπ hu h0))
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_succ, ← add_assoc, dim_quot_of_surjective π hπ, hk,
    Fin.range_cons, Ideal.span_insert]

theorem IsParam.map [IsLocalRing S] (h : IsParam x) (f : R →+* S) (hf : f.IsIntegral)
    (hi : Function.Injective f) : IsParam fun i => f (x i) := by
  have := hf.isLocalHom hi
  refine ⟨fun i => map_nonunit f _ (h.mem i), ?_⟩
  rw [ringKrullDim_eq_of_isIntegral f hf hi]
  refine (add_le_add ?_ le_rfl).trans h.dim
  exact ringKrullDim_le_of_isIntegral (Ideal.quotientMap _ f (span_range_le.2 fun i => Ideal.subset_span (by exact ⟨i, rfl⟩)))
    (.tower_top (Ideal.Quotient.mk _) _ (hf.trans f (Ideal.Quotient.mk _)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)))

theorem isParam_X (σ : Type) [Fintype σ] : IsParam (MvPowerSeries.X : σ → MvPowerSeries σ R) := 
  ⟨by simp [MvPowerSeries.isUnit_iff_constantCoeff], by rw [dim_quot_X, ringKrullDim_mvPowerSeries]⟩

end ArtinSoluble.CA
