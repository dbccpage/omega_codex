import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.InnerAutomorphisms

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem sp_of_lc_proSigma {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ι : algebraicClosure K Ω →+* PadicAlgCl p}
    (h : Lc p ι) : IsSubPadic p K := by
  have : FiniteDimensional ℚ_[p] _ := h
  exact ⟨adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)), _, _, intermediateField_fg_of_finiteDimensional ⊤,
    ⟨(ι.comp (algebraMap K _)).codRestrict _ fun c => subset_adjoin _ _ ⟨c, rfl⟩⟩⟩

theorem exists_finset_fixes_imp_fixes_family {F E I : Type} [Field F] [Field E] [Algebra F E] (f : I → E) (h : FiniteDimensional F (adjoin F (Set.range f))) :
    ∃ c : Finset I, ∀ σ : E ≃ₐ[F] E, (∀ i ∈ c, σ (f i) = f i) → ∀ i, σ (f i) = f i := by
  classical
  have h0 : FiniteDimensional F (adjoin F (Set.range f)).toSubalgebra.toSubmodule := h
  have h1 : FiniteDimensional F (Submodule.span F (Set.range f)) :=
    Submodule.finiteDimensional_of_le (S₂ := (adjoin F (Set.range f)).toSubalgebra.toSubmodule)
      (Submodule.span_le.2 (subset_adjoin F _))
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 h1)
  choose j hj using fun x : s => s1 x.2
  refine ⟨Finset.univ.image j, fun σ hσ i => ?_⟩
  have : f i ∈ Submodule.span F (s : Set E) := s2 ▸ Submodule.subset_span ⟨i, rfl⟩
  refine LinearMap.eqOn_span (f := σ.toLinearMap) (g := LinearMap.id) (fun x hx => ?_) this
  have := hσ _ (Finset.mem_image_of_mem j (Finset.mem_univ ⟨x, hx⟩))
  rw [hj] at this
  exact this

section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Group Q]
  [TopologicalSpace Q] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {C : Set (ValuationSubring L)}
  {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e : T.KK →ₐ[algebraicClosure K Ω] Ω} {h : Ge L →* Q} (p : ℕ) [Fact p.Prime] {g : ℕ} (a b : Fin g → Q)

theorem exists_ov_by_iff_actsOnSecondHomology (hc : Cv L C) (h2 : Function.Surjective h) (h4 : (h.ker.map (Ge L).subtype).Normal) (hr : Rep L h T e)
    (s : Ω ≃ₐ[L] Ω) : ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ ∀ u, ActsOnSecondHomologyBy₂ L p a b h s u ↔ ActsOnSecondHomologyBy p (tp a) (tp b) κ u := by
  obtain ⟨σ, τ, κ, o1, o2, -, o4⟩ := galoisActsOnTower_holds K Ω L C hc Q h T e h2 h4 hr s
  exact ⟨σ, τ, κ, o1, o2, actsOnSecondHomologyBy_iff_of_conj_compatible L p a b h h2 (restrictionToConstantsOpenSurjective_holds K Ω L C hc).2.2.1 s κ o4⟩

theorem mvd_iff_hv [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hc : Cv L C)
    (h2 : Function.Surjective h) (h4 : (h.ker.map (Ge L).subtype).Normal) (hr : Rep L h T e)
    {ι : algebraicClosure K Ω →+* PadicAlgCl p} (hι : Lc p ι) : T.Mvd p (tp a) (tp b) ι ↔ InertiaInfiniteOnSecondHomology L p a b h ι := by
  classical
  have hb := exists_ov_by_iff_actsOnSecondHomology p a b hc h2 h4 hr
  refine ⟨fun hm U0 => ?_, fun hv B => ?_⟩
  · obtain ⟨B0, -, hB⟩ := liftsDifferByInner_of_towerGaloisCorrespondence p _ Q (tp a) (tp b) (inF.ga _ Q) T
    obtain ⟨c2, k2⟩ := smallLift_key restrictionToConstantsOpenSurjective_holds hc hb U0 B0
    obtain ⟨c3, k3⟩ := exists_finset_fixes_imp_fixes_family _ hι
    obtain ⟨σ, σ1, τ, κ, hσ, m1, ⟨m2, m3, m4⟩, m5⟩ := hm (B0 ∪ (c2 ∪ c3.image (algebraMap K _)).image (algebraMap _ T.KK))
    have fx1 : ∀ x ∈ c2 ∪ c3.image (algebraMap K _), σ1 x = x := fun x hx => (algebraMap _ T.KK).injective
      ((m2 x).symm.trans (m4 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
    obtain ⟨σ0, h0⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv (k3 σ fun x hx =>
      (m1 _).symm.trans (congrArg ι (fx1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))))
    obtain rfl : σ1 = σ0 := funext fun x => ι.injective ((m1 x).trans (h0 x).symm)
    obtain ⟨s, hsU, k4, τ', κ', ho, k5⟩ := k2 σ0 fun x hx => fx1 x (Finset.mem_union_left _ hx)
    refine ⟨s, hsU, fun k7 => m5 (((hB _ τ τ' κ κ' ⟨m2, m3, fun z hz => m4 z (Finset.mem_union_left _ hz)⟩ ho).2 1).2 ((k5 1).1 k7)),
      σ, ((inQ.ine p).1 σ).1 hσ, fun x y hy => ?_⟩
    obtain rfl : y = σ0 x := Subtype.ext (hy.trans (k4 x))
    exact h0 x
  · obtain ⟨U0, h0⟩ := small_lift_of_small_galois_element hc hb B
    obtain ⟨s, hsU, k1, σ, k2, k3⟩ := hv U0
    obtain ⟨σ0, τ, κ, ho, k4, k5⟩ := h0 s hsU
    exact ⟨σ, σ0, τ, κ, ((inQ.ine p).1 σ).2 k2, fun x => k3 x _ (k4 x).symm, ho, fun k6 => k1 ((k5 1).2 k6)⟩
end

theorem pl_of (b1 : B1) (b3 : B3) (u : allProSigmaSurfaceSolutionUnique) (al : allProSigmaSurfaceProperty) (f : allProSigmaSurfaceFamilyExists) (ga : allGaloisProSigmaSurfaceSolutionOfFamily) : ProSigmaSurfacePadicSubfieldCase := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hP hc hf h1 h2 h3 h4 ι hι
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨i1, i2, hs, hT⟩ := b1 p P K Ω Q L C g a b h hp hP hc hf h1 h2 h3 h4
  obtain ⟨⟨T, e, hr⟩, -⟩ := @hT _ _
  have st : T.SmallAutomorphismsLiftToTowers p T K (Tr p) := tower_stable_of_cyclotomicCharacter_relation p restrictionToConstantsOpenSurjective_holds hc (exists_ov_by_iff_actsOnSecondHomology p a b hc h2 h4 hr) ⊤ fun _ _ _ _ => trivial
  rw [b3 p P K Ω Q L C g a b h hp hP hc hf h1 h2 h3 h4 ⟨ι⟩ T e hr, ← mvd_iff_hv p a b hc h2 h4 hr hι,
    (al p P _ Q a b K hs T).2 ι hι st]
  refine ⟨fun ⟨K1, k1⟩ => (u p P _ Q a b hs ⟨ι⟩ T K1 k1).1, fun k1 => ?_⟩
  obtain ⟨Y, y1, y2⟩ := f p P _ Q a b K hs (sp_of_lc_proSigma hι) T st k1
  exact ga _ Q g hf.1 T Y y1 y2

theorem ps_of (b1 : B1) (b3 : B3) (al : allProSigmaSurfaceProperty) (f : allProSigmaSurfaceFamilyExists) (ga : allGaloisProSigmaSurfaceSolutionOfFamily) : PS := by
  rintro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hP hc hf h1 h2 h3 h4 hK ⟨U0, h0⟩
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨i1, i2, hs, hT⟩ := b1 p P K Ω Q L C g a b h hp hP hc hf h1 h2 h3 h4
  obtain ⟨⟨T, e, hr⟩, -⟩ := @hT _ _
  have st : T.SmallAutomorphismsLiftToTowers p T K fun u κ => ActsOnSecondHomologyBy p (tp a) (tp b) κ u :=
    tower_stable_of_cyclotomicCharacter_relation p restrictionToConstantsOpenSurjective_holds hc (exists_ov_by_iff_actsOnSecondHomology p a b hc h2 h4 hr) U0 fun s hs κ k1 => (k1 _).1 (h0 s hs)
  rw [b3 p P K Ω Q L C g a b h hp hP hc hf h1 h2 h3 h4 (inH.emb p _ K hK).1 T e hr]
  obtain ⟨Y, y1, y2⟩ := f p P _ Q a b K hs hK T (tower_stable_self_of_stable p st) ((al p P _ Q a b K hs T).1 hK st)
  exact ga _ Q g hf.1 T Y y1 y2
end ProPGrothendieck.ProSigmaSurfaceGroups
