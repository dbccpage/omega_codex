import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.Etale
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n c m : ℕ} {W : Set (WildPrime F)}

theorem unit_mul_rel (h : c + 2 * m + 1 ≤ n) (𝔠 : Cond F) (ζ : O) {r} (hr : r ∈ relSet c m W (algebraMap O _ ζ) (uL O F n)) :
    xUnit O n c m ζ * r ∈ twoFlagLocalIdeal O n 𝔠 c m W ζ := by
  obtain ⟨v, hv, g, i, k, a, a', rfl⟩ := hr
  set I := twoFlagLocalIdeal O n 𝔠 c m W ζ with hI
  let f := Ideal.Quotient.mk I
  have o : Out (up v.1) (exchangeIndexMap c m i) k := by
    have := exchange_val_cases h i
    generalize up v.1 = b at *
    cases b <;> simp only [in_t, in_f, out_t, out_f] at * <;> omega
  have m1 : ((xLoc c m W (algebraMap O _ ζ) (uL O F n)).c v g).y (exchangeIndexMap c m i) k ∈ I := by
    rw [← map_localExchangeSubstitution h]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Cond.Eqn.tri v g _ _ o).mem))
  have m2 := Ideal.Quotient.eq_zero_iff_mem.2 m1
  have e := congrArg (fun P => (P.c v g).y (exchangeIndexMap c m i) k) (map_xLoc (c := c) (m := m) (W := W) f (algebraMap O _ ζ) (uL O F n))
  have m3 : ((xLoc c m W (f (algebraMap O _ ζ)) ((uL O F n).map f)).c v g).y (exchangeIndexMap c m i) k = 0 := e.symm.trans m2
  simp only [xLoc, xMat_mem _ _ hv] at m3
  have := mul_rel h (b := up v.1) (g := ((uL O F n).map f).c v g) (fun i k o => Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_sup_left (Ideal.mem_sup_right (Cond.Eqn.tri v g i k o).mem))) a a' m3
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← this]
  simp [f, xUnit, xU, rel]

theorem smoothX_holds : SmoothXHead (O := O) (F := F) (n := n) := by
  intro 𝔠 V f1 c m h W ht hc ζ 𝔭 q l av hu
  set J := Ideal.span (relSet c m W (algebraMap O _ ζ) (uL O F n)) with hJ
  have lJ : J ≤ sat (twoFlagLocalIdeal O n 𝔠 c m W ζ) 𝔭 := Ideal.span_le.2 fun r hr => Ideal.subset_span ⟨_, hu, unit_mul_rel h 𝔠 ζ hr⟩
  have lJ' : J ≤ 𝔭 := lJ.trans (sat_le q l le_rfl)
  have l0 : 𝔠.loc O n ≤ 𝔭 := le_sup_left.trans l
  let Z : WildPrime F → Set ℕ := fun v => {j | v ∈ W ∧ (j + 1 = c ∨ j = c + 2 * m + 1)}
  have H1 := V.smooth_erase f1 q l0 av Z fun v hv => .inl fun j hj => absurd hv (ht v hj.1)
  have fx : ∀ r ∈ relSet c m W (algebraMap O _ ζ) (uL O F n), erase O n Z r = r := by
    rintro _ ⟨v, hv, g, i, k, a, a', rfl⟩
    have si := exchange_val_cases h i
    have sk := exchange_val_cases h k
    have na (i k : Fin (n + 1)) (hi : c ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1) (hk : c ≤ k.1 ∧ k.1 ≤ c + 2 * m + 1) : ¬ Across (Z v) i k := by
      rintro ⟨j, ⟨-, hj⟩, e⟩; omega
    have hi : c ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1 := by
      generalize up v.1 = b at *
      cases b <;> simp only [in_t, in_f] at * <;> omega
    have hk : c ≤ k.1 ∧ k.1 ≤ c + 2 * m + 1 := by
      generalize up v.1 = b at *
      cases b <;> simp only [in_t, in_f] at * <;> omega
    have u : erase O n Z (xU c m (algebraMap O _ ζ) (uL O F n).t) = xU c m (algebraMap O _ ζ) (uL O F n).t := erase_xUnit Z ζ
    simp only [rel, map_sub, map_mul, u, erase_y]
    rw [if_neg (na _ _ (by omega) (by omega)), if_neg (na _ _ hi hk), if_neg (na _ _ hi (by omega))]
  have eJ : J.map (erase O n Z) = J := by
    rw [hJ, Ideal.map_span, Set.image_congr fx, Set.image_id']
  have H2 := H1.sup (𝔠' := J) (Ideal.map_le_iff_le_comap.1 (eJ.le.trans lJ'))
  rw [eJ] at H2
  have q' := Ideal.IsPrime.comap (erase O n Z) (K := 𝔭) (hK := q)
  have V2 : Cond.Valid { 𝔠 with cut := 𝔠.cut ⊔ Z } n := ⟨V.gap, V.tie⟩
  have H3 := etale (W := W) h V2 f1 ht (by
      rintro v hv j (hj | ⟨-, hj⟩)
      · exact hc v hv j hj
      · omega) (fun v hv j hj => .inr ⟨hv, hj⟩) ζ q' (H2.le.trans (Ideal.comap_mono H2.mem)) (avoids_erase Z av)
    (by rw [Ideal.mem_comap, erase_xUnit]; exact hu)
  have q'' := Ideal.IsPrime.comap (erase O n (intervalBoundary c m W)) (K := 𝔭.comap (erase O n Z)) (hK := q')
  have V3 : Cond.Valid { 𝔠 with cut := (𝔠.cut ⊔ Z) ⊔ intervalBoundary c m W } n := ⟨V.gap, V.tie⟩
  have H4 := V3.smooth f1 q'' (H3.le.trans (Ideal.comap_mono H3.mem)) (avoids_erase _ (avoids_erase Z av))
  have H5 := H2.comp (H3.comp H4)
  rw [Subsingleton.elim ((erase O n Z).comp ((erase O n (intervalBoundary c m W)).comp (Algebra.ofId O _))) (Algebra.ofId O _)] at H5
  have c0 := H1.isCompleteNoetherianLocal_quotient₄
  have : IsNoetherianRing (𝕃 O F n ⧸ twoFlagLocalIdeal O n 𝔠 c m W ζ) := FlaggedLoci.noeth le_sup_left inferInstance
  refine H5.congr (sup_le (le_sup_left.trans (le_sat q)) lJ) (sup_le (le_sup_left.trans (le_sat q)) ?_)
    ((V.smooth f1 q l0 av).le.trans (Ideal.comap_mono le_sup_left))
  set K := sat (𝔠.loc O n ⊔ J) 𝔭 with hK
  have : IsCNL (𝕃 O F n ⧸ K) := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans (le_sat q)) (sat_le q H2.mem le_rfl) q
  let f := Ideal.Quotient.mkₐ O K
  have lf : IsLocalHom f := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective).1⟩
  have kf : RingHom.ker f = K := Ideal.Quotient.mkₐ_ker O K
  obtain ⟨hP, hE⟩ := (loc_le_ker f (𝔠 := 𝔠)).1 (by rw [kf]; exact le_sup_left.trans (le_sat q))
  have hr := (rel_le_ker (c := c) (m := m) (W := W) f ζ).1 (by rw [kf]; exact le_sup_right.trans (le_sat q))
  have nz (x) (e : xU c m (algebraMap O _ ζ) ((uL O F n).map f).t * x = 0) : x = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Smo.sat_cancel hu (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
    rw [← e]; simp [xUnit, xU, f]; rfl
  have : IsLocalHom (f.comp (localExchangeSubstitution O n c m W ζ)) := Rep.local_comp _ _
  have e : (uL O F n).map (f.comp (localExchangeSubstitution O n c m W ζ)) = xLoc c m W (algebraMap O _ ζ) ((uL O F n).map f) := by
    have : (uL O F n).map (f.comp (localExchangeSubstitution O n c m W ζ)) = ((uL O F n).map (localExchangeSubstitution O n c m W ζ)).map f.toRingHom := rfl
    rw [this, map_localExchangeSubstitution h, map_xLoc]; rfl
  have := (loc_le_ker (f.comp (localExchangeSubstitution O n c m W ζ)) (𝔠 := xCond 𝔠 c m W)).2
    (by rw [e]; exact ⟨isLoc_xLoc h _ hP, eqn_xLoc h ht hc hP hE hr nz⟩)
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, ← kf]
  exact this hr

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
