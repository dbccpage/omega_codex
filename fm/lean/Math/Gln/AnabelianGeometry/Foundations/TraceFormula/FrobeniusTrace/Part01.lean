import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.FixedPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLattice
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01 CurveOverIntermediateField FixedPlaces₂
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open AffineCurveCorrespondences
theorem frobeniusTrace_core_of_three_places (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) (hR : IsEllAdicRepUnramifiedOff H Z f) (hF : F ∈ H) (hn : 1 ≤ n) (hp : IsFrobeniusPowerOnConstants p F n)
    (h1 : ∀ g ∈ H, ∀ i j, ‖f g i j‖ ≤ 1) (h2 : ∀ g ∈ GeometricGaloisSubgroup₇ p H, ∀ i j, ‖(f g - 1) i j‖ < 1)
    (h3 : 3 ≤ {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) | o.out ≠ ⊤ ∧ below o.out ∈ Z}.ncard) : LefschetzTraceFormula p H Z f F n := by
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have := hB.2.2.1
  have hpl := hB.2.1.symm
  obtain ⟨E, hE, rfl, -⟩ := exists_finite_separable_fixingSubgroup_eq hH
  obtain ⟨L, _, _, _, S, rs, hC, -, hT⟩ := geometricFunctionFieldTowerExists_holds p l hpl ka K hB.2.2.2.2 (cv E Z) hE (cover_excludedPlaces_finite E hZ)
  obtain ⟨b, hb⟩ := exists_place_map_of_cover hC
  obtain ⟨W, w1, hW, e, he⟩ := dic hB hC hR h1 h2
  have hac : IsAlgClosed (kF (K := K) p) := CcHypTwoB.isAlgClosed_closureConstants (K := K) p
  have hci : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField Fact.out inferInstance
  have s3 : 3 ≤ S.ncard := h3.trans ((Set.ncard_le_ncard (fun o ho => by exact ⟨b.symm ⟨o, ho.1⟩, (hb _).2.2 (by rw [b.apply_symm_apply]; exact ho.2),
    by simp⟩) (hC.2.2.2.2.1.image fun x => (b x).1)).trans (Set.ncard_image_le hC.2.2.2.2.1))
  have hy : twHypS S := ⟨hC.2.2.2.2.1, fun g hg => by have := genus_nonneg_of_isFunField hC.2.2.1 hg; omega⟩
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have := frobenius_trace_cover_auxiliary hpl hC hT hy hne W
  have hf := Module.Finite.equiv e.symm
  refine ⟨hf, fun T hT' => ?_⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (cv E Z).G := isCompact_iff_compactSpace.mp E.fixingSubgroup_isClosed.isCompact
  obtain ⟨O, _, _, _, _, _, j, P, hj, hnorm, hint, hc⟩ := existsStableLattice_holds l (cv E Z).G (Fin d) W hW.1 hW.2.1
  let g0 : (cv E Z).G := ⟨F, hF⟩
  obtain ⟨hfin, ⟨hfree, hfinZ⟩, ⟨TR, hTR⟩, -, htr⟩ := CurveTraceFormulaUnconditional.curveTraceFormula_holds (kF (K := K) p) L (HE.Cl K) l S O (Fin d → O)
    (p ^ n) (rs g0) (towerLatticeRep (hint := hint) hC hW hj) (latticeActionEquiv (hint := hint) hj g0) hac hci
    hC.2.2.1 inferInstance hC.2.2.2.1 (natCast_prime_ne_zero_constField hpl) hy hne (hC.2.2.2.2.2.2.2.2.2.1 g0 n hn hp)
    (exists_open_towerSubgroup_congruence hC hT hW hj hH hc) (fun g g' hcj v => towerRepresentation_compat hC hW hj g0 g g' hcj v)
  have ch : ∀ x, ∃ c : (cv E Z).G, c.1 ∈ barPart p (cv E Z).G ∧ ((∃ g, Kf p E.fixingSubgroup F (b x).1.out g) → c.1 = epsilon (Kf p E.fixingSubgroup F (b x).1.out)) := fun x => by
    by_cases h : ∃ g, Kf p E.fixingSubgroup F (b x).1.out g
    exacts [⟨⟨_, (epsilon_spec h).1.1⟩, mem_ge.1 (epsilon_spec h).1, fun _ => rfl⟩, ⟨1, mem_ge.1 (one_mem _), fun k => absurd k h⟩]
  choose c hcb hce using ch
  have li : ∀ x, CurveTraceFormula.lies (towerPlaceUnderClosure hC (b x).1.out (comap_ne_top_of_ne_top (b x).2)) x := fun x =>
    (towerPlaceUnderClosure_lies_placeUnderClosure hC _ (comap_ne_top_of_ne_top (b x).2)).trans (hb x).1
  have kp : ∀ x, (∃ g, Kf p E.fixingSubgroup F (b x).1.out g) → CurveTraceFormula.keeps (rs g0) (towerElementOfGeometric hC (c x) (hcb x))
      (towerPlaceUnderClosure hC (b x).1.out (comap_ne_top_of_ne_top (b x).2)) := fun x h => keeps_towerPlaceUnderClosure hC g0 _ _ _ (by rw [hce x h]; exact (epsilon_spec h).2)
  have key := htr TR hTR _ (fun x => towerElementOfGeometric hC (c x) (hcb x)) fun x _ h => ⟨li x, kp x (place_of_cover_frobenius_power hC g0 hn hp x (hb x).1 h)⟩
  have hcmp := frobeniusTraceComparison_holds p l hpl ka K hB.2.2.2.2 (cv E Z) L inferInstance inferInstance inferInstance S rs hC hT hy hne (Fin d) W hW O j P hj hnorm
    (towerLatticeRep (hint := hint) hC hW hj) (fun g σ _ e f => towerLatticeRep_le hC hW hj g σ e f) g0
    (latticeActionEquiv (hint := hint) hj g0) (latticeActionEquiv_le hj g0) (e.conj T) (fun z h _ => by
      rw [LinearEquiv.conj_apply_apply, he, hT', w1]
      conv_rhs => rw [← e.apply_symm_apply z, he]
      rfl) TR hTR
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at key
  have key' := congrArg j key
  rw [map_sum] at key'
  simp only [fun x => latticeTrace_term (hint := hint) hC hW hj (c x) g0 (towerElementOfGeometric hC (c x) (hcb x)) (fun t => rfl)] at key'
  rw [map_mul, map_sub, trace_latticeActionEquiv hj g0, ← hcmp, map_natCast, LinearMap.trace_conj', w1, Nat.cast_pow, ← finsum_mem_eq_finite_toFinset_sum _ hfin] at key'
  refine Eq.trans (Eq.symm (finsum_mem_eq_of_bijOn (t := {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p E.fixingSubgroup) | IsPlaceOff Z o.out ∧ ∃ g, Kf p E.fixingSubgroup F o.out g}) (fun x => (b x).1)
    ⟨fun x hx => ⟨⟨(b x).2, mt (hb x).2.2 hx.1⟩, place_of_cover_frobenius_power hC g0 hn hp x (hb x).1 hx.2⟩, fun x _ y _ h => b.injective (Subtype.ext h), fun o ho => ?_⟩ fun x hx => ?_)) key'
  · obtain ⟨x, hx⟩ := b.surjective ⟨o, ho.1.1⟩
    obtain rfl : (b x).1 = o := congrArg Subtype.val hx
    exact ⟨x, ⟨mt (hb x).2.1 ho.1.2, towerPlace_phFix _ _ _ x (li x) (kp x ho.2)⟩, rfl⟩
  · rw [w1, ← hce x (place_of_cover_frobenius_power hC g0 hn hp x (hb x).1 hx.2)]
    exact trace_transpose _
theorem frobeniusTrace_one_holds : T1 := by
  intro l p _ ka K _ _ _ hB H H₁ Z d f F n ⟨a1, a2, a3, _, a5, ⟨r1, r2, ⟨E, r3, r3'⟩, r4⟩, a7, a8, a9⟩ hP h3
  obtain ⟨H', b1, b2, b3, b4⟩ := CurveOverIntermediateField.tw hB a1 a8 a9 fun h => ⟨a3 F a7 h, fun k => by simpa [mul_assoc] using a3 _ (inv_mem a7) _ k⟩
  have hl := b4 H a2 a7
  refine lefschetzFormula_of_geometric_eq b3 (frobeniusTrace_core_of_three_places hB b1 a5 ⟨⟨r1.1, fun a ha b hb => r1.2 a (hl ha) b (hl hb)⟩, r2.mono hl, ⟨E, r3, fun g hg => r3' g (hl hg)⟩,
    fun g hg => r4 g (hl hg)⟩ b2 a8 a9 (fun g hg i j => (hP g (hl hg) i j).1) (fun g hg i j => (hP g (hl hg.1) i j).2 (ge_le (b3 ▸ hg))) (b3 ▸ h3))
theorem frobeniusTrace_one_implication_holds : FrobeniusTraceOfCurveTraceFormula := fun _ _ => frobeniusTrace_one_holds
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
