import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.DeformationRingPoints

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation TameTaylorWilesSystems MvPolynomial
open IsDedekindDomain RankTwoModularityLifting.PrimeTypeCoefficientField DerivedPatching.PlaceRepresentatives₂

noncomputable section
namespace DerivedPatching
namespace CoefficientFieldAndPlaceSet
variable {l : ℕ} [Fact l.Prime] {F : Fld}

theorem pt_aeval {E : Cf l} {R₀ : CompleteNoetherianLocalAlgebra E} {W : Type} {t : W → R₀.R} {u : W → Ql l} (z : Pt R₀)
    (hz : ∀ w, z (t w) = u w) (f : MvPolynomial W (OE E)) : z (aeval t f) = aeval u f := by
  have : z.comp (aeval t) = aeval u := MvPolynomial.algHom_ext fun w => by simp [hz]
  exact DFunLike.congr_fun this f

theorem field3 {ρb : Rep 2 (kl l)} (fK : FiniteDimensional ℚ F) (hom : IsHom (Gal F) ρb) (sm : Sm (Gal F) ρb)
    (T : Finset (Ideal Zb)) (E₁ : Cf l) (f₁ : FiniteDimensional ℚ_[l] E₁) : ∃ E : Cf l, E₁ ≤ E ∧
      FiniteDimensional ℚ_[l] E ∧ Over E (Gal F) ρb ∧
      (∀ g ∈ Gal F, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) ∧
      ∀ P ∈ T, (l : Zb) ∈ P → Large E F P := by
  have img := PolarisedDeformation.th2.fin_img fK hom sm
  let s : Set (kl l) := ⋃ M ∈ ρb '' (Gal F : Set G),
    (Set.range (fun p : Fin 2 × Fin 2 => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E, le, fE, lar, sub⟩ := PolarisedDeformation.th2.exE E₁ f₁ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (F, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fK) s hs
  exact ⟨E, le, fE, ⟨hom, sm, fun g hg i j =>
      RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨ρb g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))⟩,
    fun g hg α hα => RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨ρb g, ⟨g, hg, rfl⟩, Or.inr hα⟩)),
    fun P hP hl => lar (F, P) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hl⟩))⟩

theorem large_same {E : Cf l} {P : Ideal Zb} {g : G} (hg : g ∈ Gal F) (h : Large E F P) : Large E F (g • P) := by
  intro j hj a ha
  have e := PolarisedDeformation.th2.induces_smul (j := j) (j' := j.comp (g : Qb →+* Qb)) (g := g) (fun _ => rfl) hj
  rw [inv_smul_smul] at e
  have := h _ e a ha
  rwa [RingHom.comp_apply, show (g : Qb →+* Qb) a = g a from rfl, mem_Gal.1 hg a ha] at this

theorem ex_D [NumberField F] {U : Set (Ideal Zb)} (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) : ∃ D : Finset (TameTaylorWilesSystems.Pl F), IsPlacesUnder U D := by
  obtain ⟨B, hB⟩ := lv.fin
  have hf : {w : TameTaylorWilesSystems.Pl F | ∃ P ∈ U, TameTaylorWilesSystems.Ov w P}.Finite := by
    refine (B.finite_toSet.biUnion (t := fun p => {w : TameTaylorWilesSystems.Pl F | p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal}) fun p _ => ?_).subset ?_
    · by_cases hp : p.Prime
      · refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) ?_).subset fun w hw => ?_
        · simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
        · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw.2)
      · simp [hp]
    · rintro w ⟨P, hU, o⟩
      have h := hB P hU
      simp only [Off, not_forall, not_not] at h
      obtain ⟨p, hp, pp, hm⟩ := h
      exact Set.mem_biUnion hp ⟨pp, (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).1 hm⟩
  exact ⟨hf.toFinset, fun w => by simp⟩
end CoefficientFieldAndPlaceSet

open CoefficientFieldAndPlaceSet

theorem Q.point_kills_intersection : Q.PointKillsIntersection := by
  intro l _ E R₀ W t δ j 𝔞 u 𝔧 fd hD hu h𝔧 hO
  obtain ⟨-, z, hz⟩ := B.point_statement_holds l E R₀ W t δ j 𝔞 u fd hD hu (fun r => ⟨𝔧 r, h𝔧 r⟩) hO
  refine ⟨z, hz, fun x hx => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  obtain ⟨b, hb, hB⟩ := hO
  obtain ⟨c, hc, -, hP⟩ := pt_pow R₀ z
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (pow_pos hε δ) hb
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hc
  have := (h𝔧 r).1
  obtain ⟨f, hf, e⟩ := hD x (M + Nat.card (R₀.R ⧸ 𝔧 r))
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨g, rfl⟩ := hf
  have e1 : x - aeval t g ∈ 𝔧 r := Ideal.Quotient.eq_zero_iff_mem.1
    ((PolarisedDeformation.ca2.pow_ker (Ideal.Quotient.mk (𝔧 r)) (s := 0)
      (by simpa using Ideal.pow_le_pow_right (Nat.le_add_left _ M) e)).trans (map_zero _))
  have e2 : aeval t g ∈ 𝔧 r := by simpa using sub_mem (hx r) e1
  have e3 := hB r _ ((h𝔧 r).2 g e2)
  rw [map_pow, norm_pow] at e3
  have e4 : ‖aeval u g‖ < ε := lt_of_pow_lt_pow_left₀ δ hε.le (e3.trans_lt hr)
  have e5 : ‖z (x - aeval t g)‖ < ε := (hP M _ (Ideal.pow_le_pow_right (Nat.le_add_right _ _) e)).trans_lt hM
  have e6 := IsUltrametricDist.norm_add_le_max (z (x - aeval t g)) (aeval u g)
  rw [← pt_aeval z hz, ← map_add, sub_add_cancel] at e6
  rw [zero_add]
  exact e6.trans (max_le e5.le (by rw [pt_aeval z hz]; exact e4.le))

theorem Q.residual_setup_exists : Q.ResidualSetAndFieldExist := by
  intro l _ F _ U ρb E₁ bs lrg lv rb gen f₁
  have cm : CM (kp F) F := bs.1.1
  have fK : FiniteDimensional ℚ F := inferInstance
  have hF : kp F ≤ F := cm.le
  have big : 11 < l := lrg.1
  obtain ⟨D, und⟩ := ex_D lv
  have sm : Sm (Gal F) ρb := by
    obtain ⟨N, h, e⟩ := rb.fin
    exact ⟨N, h, fun g a b => e g ⟨a, b⟩⟩
  obtain ⟨E, le, fE, ovr, eig, lar⟩ := field3 fK rb.hom sm (PlaceRepresentativeSet l F D) E₁ f₁
  have out : ∀ {P : Ideal Zb}, P.IsMaximal → (GreenbergWilesCohomology.Out F (PlaceRepresentativeSet l F D) P ↔ P ∉ U ∧ (l : Zb) ∉ P) :=
    fun hP => out_iff hF lv und hP
  have hmax : ∀ {P : Ideal Zb} (s : G), P.IsMaximal → (s • P).IsMaximal := fun s h => by
    have := h
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  refine ⟨E, PlaceRepresentativeSet l F D, le, fE, ovr, fun P hP hl => ?_, fun P hP => out hP, fun unr => ?_⟩
  · obtain ⟨w, ov⟩ := exists_place_under₅ (F := F) hP
    have hw : pv w ∈ PlaceRepresentativeSet l F D := Finset.mem_image_of_mem _ (Finset.mem_union_right _ ((mem_places_over_l_iff ov).2 hl))
    obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver (ov_pv_self w) ov
    exact large_same hg (lar _ hw ((mem_places_over_l_iff (ov_pv_self w)).1 ((mem_places_over_l_iff ov).2 hl)))
  · exact
    { cm := cm, fd := fE, big := by omega, reps := reps_T, ne := ne_T,
      ell := fun P hP ho => ((out hP).1 ho).2
      split := fun P hP => (mem_T hF lv und hP).2.elim (lv.spl P)
        fun h => inf_le_left.trans (lrg.2 P (mem_T hF lv und hP).1 h)
      inv := fun P hP s hs ho => by
        obtain ⟨h1, h2⟩ := (out (hmax s (mem_T hF lv und hP).1)).1 ho
        exact (mem_T hF lv und hP).2.elim (fun h => h1 (lv.inv P h s hs))
          fun h => h2 ((UnitaryFormTowers.same_nat ⟨s, hs, rfl⟩ l).1 h)
      ovr := ovr
      det := rb.det
      unr := fun P hP ho => unr P hP ((out hP).1 ho).1 ((out hP).1 ho).2
      irr := ModularityOverCMFields.imIrr l F ρb (by omega) ovr.1 (fun g hg => by
        simpa [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hg.2] using rb.det g hg.1) (Or.inl rb.img)
      zeta := by
        obtain ⟨σ, hσ, he, -⟩ := gen
        exact ⟨σ, by simpa using hσ 1, fun hc => he (by rw [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hc, one_pow])⟩
      eig := eig }
end DerivedPatching
