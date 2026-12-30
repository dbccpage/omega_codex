import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem map_sum' {α β ι : Type*} (f : α → β) (s : Finset ι) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := map_sum (Multiset.mapAddMonoidHom f) g s
section
variable {F K : Fld} [NumberField F] [NumberField K]
def SphericalInductionAtSplit (h : F ≤ K) (A : Isob K) (X : Isob F) : Prop :=
  ∀ v, (∀ x ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v x e) → (∀ x ∈ ov h v, SphI A x) → SphI X v
theorem exists_unramified_exponents_lt_half (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.Unit A → SphI A v →
    ∃ Y : Multiset ℂ, (∀ z ∈ Y, |z.re| < 1 / 2) ∧ isobaricSupport A v = Y.map fun z => ch (nu _ z) := by
  induction A using Multiset.induction_on with
  | empty => exact fun _ _ => ⟨0, by simp, rfl⟩
  | cons π A ih =>
    intro uA hs
    obtain ⟨Y, h1, h2⟩ := ih (fun a ha => uA a (Multiset.mem_cons_of_mem ha)) fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨Y', -, g2, g3⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half hG hE π.f π.2 (uA π (Multiset.mem_cons_self _ _)) v (hs π (Multiset.mem_cons_self _ _))
    refine ⟨Y' + Y, fun z m => (Multiset.mem_add.1 m).elim (g3 z) (h1 z), ?_⟩
    rw [Multiset.map_add, ← g2, ← h2]; simp [isobaricSupport, Multiset.cons_bind]
theorem sph_unit (I : In) {h : F ≤ K} {A : Isob K} {X : Isob F} (uA : AutomorphicTensorProduct.Unit A) (ex : ExactInductionAtSplit h A X) : SphericalInductionAtSplit h A X := by
  intro v hx hs
  have e0 := CompositumBaseChange.localSupport_eq_sum_of_exactInductionAtSplit ex v hx
  have c : ∀ x, ∃ Y : Multiset ℂ, x ∈ ov h v → (∀ z ∈ Y, |z.re| < 1 / 2) ∧
      (isobaricSupport A x).map (CompositumBaseChange.pOf h v x) = Y.map fun z => ch (nu (ptV F v) z) := fun x => by
    by_cases m : x ∈ ov h v
    · obtain ⟨Y, y1, y2⟩ := exists_unramified_exponents_lt_half I.glob I.exp A x uA (hs x m)
      obtain ⟨e, he⟩ := hx x m
      refine ⟨Y, fun _ => ⟨y1, ?_⟩⟩
      rw [y2, CompositumBaseChange.pOf_eq he, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => CompositumBaseChange.nu_pull_e he z
    · exact ⟨0, fun a => absurd a m⟩
  choose Y hY using c
  refine SplitPlaceTransport.mem_sph I.glob (Z := ∑ x ∈ ov h v, Y x) (fun z m => ?_) ?_
  · obtain ⟨x, hxm, hz⟩ := Multiset.mem_sum.1 m
    exact (hY x hxm).1 z hz
  · rw [e0, map_sum']
    exact Finset.sum_congr rfl fun x m => (hY x m).2
theorem isWeakInduction_twist (I : In) (h : F ≤ K) {A : Isob K} {X : Isob F} (y : ℝ) (w0 : IsWeakAutomorphicInduction h A X) : IsWeakAutomorphicInduction h (twA y A) (twA y X) := by
  filter_upwards [w0, AutomorphicTensorProduct.sph_ev I X, AutomorphicTensorProduct.sph_ev I (twA y X), (eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I A),
    (eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I (twA y A))] with v a b c d e
  set q : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ)) with hq
  have L : eulerPolynomial₂ (satI (twA y X) v) = (eulerPolynomial₂ (satI X v)).comp (C q * Polynomial.X) := by
    rw [isobaricSatake_absTwist I y b c, ← LocalBaseChange₃.eulerPoly_map_mul₂]
    congr 1
    exact Multiset.map_congr rfl fun _ _ => mul_comm _ _
  refine L.trans ?_
  rw [a]
  have f1 := Ai.finprod_places_over_eq_prod h v (fun w => expand ℂ (fd h w) (eulerPolynomial₂ (satI A w)))
  have f2 := Ai.finprod_places_over_eq_prod h v (fun w => expand ℂ (fd h w) (eulerPolynomial₂ (satI (twA y A) w)))
  change (∏ᶠ w ∈ {w | und h w = v}, expand ℂ (fd h w) (eulerPolynomial₂ (satI A w))).comp _ = ∏ᶠ w ∈ {w | und h w = v}, expand ℂ (fd h w) (eulerPolynomial₂ (satI (twA y A) w))
  rw [f1, f2, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun x m => ?_
  rw [LocalBaseChange₃.expand_comp, ← LocalBaseChange₃.eulerPoly_map_mul₂, isobaricSatake_absTwist I y (d x m) (e x m)]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [mul_comm, qv_eq_qv_placeUnder_pow_residueDegree h x, BaseChangeAndInduction.mem_placesOver₆.1 m]
  congr 1
  rw [hq]; push_cast
  exact_mod_cast (AutomorphicTensorProduct.cpow_pow (SymplecticTransfer.residueCard_pos₃ v) (fd h x) (-(y : ℂ))).symm
theorem ex_tw {h : F ≤ K} {A : Isob K} {X : Isob F} (y : ℝ) (ex : ExactInductionAtSplit h A X) : ExactInductionAtSplit h (twA y A) (twA y X) := by
  intro v p hp
  rw [isobaricSupport_absTwist, ex v p hp, map_sum']
  refine Finset.sum_congr rfl fun w m => ?_
  obtain ⟨e, he, pe⟩ := hp w m
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl he (SplitPlaceTransport.residueDegree_eq_one_of_localIso he)
  rw [isobaricSupport_absTwist, pe]
  simp only [Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun c _ => (pull_twist_nu tp _ c).symm
theorem sph_tw {h : F ≤ K} {A : Isob K} {X : Isob F} (y : ℝ) (H : SphericalInductionAtSplit h A X) : SphericalInductionAtSplit h (twA y A) (twA y X) :=
  fun v hx hs => Pn.spherical_twist_of_spherical y (H v hx fun x m => Pn.spherical_of_spherical_twist y (hs x m))
def HasInductionProperties (h : F ≤ K) (A : Isob K) (X : Isob F) : Prop := IsWeakAutomorphicInduction h A X ∧ ExactInductionAtSplit h A X ∧ SphericalInductionAtSplit h A X
theorem hasInductionProperties_zero (h : F ≤ K) : HasInductionProperties h 0 0 :=
  ⟨isWeakInduction_zero h, exactInductionAtSplit_zero h, fun _ _ _ _ m => absurd m (Multiset.notMem_zero _)⟩
theorem hasInductionProperties_add (I : In) {h : F ≤ K} {A B : Isob K} {X Y : Isob F} (a : HasInductionProperties h A X) (b : HasInductionProperties h B Y) : HasInductionProperties h (A + B) (X + Y) :=
  ⟨((I.wops F K h X Y A B).1 a.1).1 b.1, exactInductionAtSplit_add a.2.1 b.2.1, fun v hx hs => Pn.isobaric_spherical_add_iff₂.2
    ⟨a.2.2 v hx fun x m => (Pn.isobaric_spherical_add_iff₂.1 (hs x m)).1, b.2.2 v hx fun x m => (Pn.isobaric_spherical_add_iff₂.1 (hs x m)).2⟩⟩
theorem piecewiseInduction_sum (I : In) {h : F ≤ K} {ι : Type} (E : Finset ι) (A : ι → Isob K) (X : ι → Isob F) (H : ∀ i ∈ E, HasInductionProperties h (A i) (X i)) :
    HasInductionProperties h (∑ i ∈ E, A i) (∑ i ∈ E, X i) := by
  induction E using Finset.induction_on with
  | empty => simpa using hasInductionProperties_zero h
  | insert a E ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasInductionProperties_add I (H a (Finset.mem_insert_self _ _)) (ih fun i m => H i (Finset.mem_insert_of_mem m))
theorem ain (I : In) (h : F ≤ K) (Hu : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → HasAutomorphicInduction h B) (A : Isob K) :
    ∃ X, HasInductionProperties h A X ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit X) := by
  by_cases uA : AutomorphicTensorProduct.Unit A
  · obtain ⟨X, u, w, e⟩ := Hu A uA
    exact ⟨X, ⟨w, e, sph_unit I uA e⟩, fun _ => u⟩
  · set L := Pn.pr A with hL
    have hc : ∀ y, ∃ X, HasInductionProperties h (Pn.pc L y) X := fun y => by
      have u := Pn.unitary_exponent_piece (Pn.unitary_of_mem_pr A) y
      obtain ⟨X, u', w, e⟩ := Hu _ u
      exact ⟨X, w, e, sph_unit I u e⟩
    choose X hX using hc
    have E := Pn.mk_eq_sum_twist_piece L (L.map Prod.snd).toFinset fun p m => Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ m)
    rw [hL, Pn.mk_pr_eq_self, ← hL] at E
    refine ⟨∑ y ∈ (L.map Prod.snd).toFinset, twA y (X y), ?_, fun u => absurd u uA⟩
    rw [E]
    exact piecewiseInduction_sum I _ _ _ fun y _ => ⟨isWeakInduction_twist I h y (hX y).1, ex_tw y (hX y).2.1, sph_tw y (hX y).2.2⟩
end
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem quartering_with_characters (I : In) {k : Fld} [NumberField k] (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (P : Finset (AutomorphicTensorProduct.Pl k) → Hecke k → Hecke k → Isob k → Prop)
    (anti : ∀ B B' χ₁ χ₂ X, B ⊆ B' → P B' χ₁ χ₂ X → P B χ₁ χ₂ X)
    (H : ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ₁ χ₂ X, Pair B χ₁ χ₂ ∧ P B χ₁ χ₂ X ∧ ∀ᶠ v in cofinite, satI X v = doubleByTwist χ₁ v (doubleByTwist χ₂ v (t v))) :
    ∃ U : Isob k, ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ χ₁ χ₂, Pair B χ₁ χ₂ ∧ P B χ₁ χ₂ (dbl χ₁ (dbl χ₂ U)) := by
  obtain ⟨χ3, χ4, X', -, -, d'⟩ := H ∅
  have ev := AutomorphicTensorProduct.sph_ev I X'
  have fin : {v | ¬ SphI X' v}.Finite := Filter.eventually_cofinite.1 ev
  by_contra hne
  have hno : ∀ U : Isob k, ∃ B : Finset (AutomorphicTensorProduct.Pl k), ¬ ∃ χ₁ χ₂, Pair B χ₁ χ₂ ∧ P B χ₁ χ₂ (dbl χ₁ (dbl χ₂ U)) :=
    fun U => not_forall.1 (not_exists.1 hne U)
  choose f hf using hno
  obtain ⟨χ1, χ2, X, ⟨sq, tr, p₁, m₁, p₂, m₂, r₁, u₁, u₂, r₂⟩, pX, d⟩ := H (fin.toFinset ∪ X'.powerset.toFinset.biUnion f)
  have sph : ∀ p, p ∉ fin.toFinset ∪ X'.powerset.toFinset.biUnion f → SphI X' p := fun p hp => by
    by_contra h
    exact hp (Finset.mem_union_left _ (fin.mem_toFinset.2 h))
  obtain ⟨U, hU, e⟩ := quart_step (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) I.glob (fun a => (sq a).1) (fun a => (sq a).2) d d' (sph _ m₁) (sph _ m₂) r₁ u₁ r₂
  have hm : f U ⊆ fin.toFinset ∪ X'.powerset.toFinset.biUnion f := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨U, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hU), hv⟩)
  rw [e] at pX
  exact hf U ⟨χ1, χ2, ⟨sq, fun v hv => tr v (hm hv), p₁, fun h => m₁ (hm h), p₂, fun h => m₂ (hm h), r₁, u₁, u₂, r₂⟩, anti _ _ _ _ _ hm pX⟩
theorem pair_mono {k : Fld} [NumberField k] {B B' : Finset (AutomorphicTensorProduct.Pl k)} {χ₁ χ₂ : Hecke k} (hs : B ⊆ B') (p : Pair B' χ₁ χ₂) : Pair B χ₁ χ₂ := by
  obtain ⟨sq, tr, p₁, m₁, p₂, m₂, r⟩ := p
  exact ⟨sq, fun v hv => tr v (hs hv), p₁, fun h => m₁ (hs h), p₂, fun h => m₂ (hs h), r⟩
theorem four_inj {α : Type*} {a b : Multiset α} (h : (4 : ℕ) • a = (4 : ℕ) • b) : a = b := Multiset.ext.2 fun x => by
  have := congrArg (Multiset.count x) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  omega
theorem dM_one_dM_one_eq_four_nsmul (S : Multiset ℂ) : doubledMultiset 1 (doubledMultiset 1 S) = (4 : ℕ) • S := by
  simp only [doubledMultiset, one_mul, Multiset.map_id']
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_smul, add_smul, add_smul, one_smul]
  abel
section
variable {F : Fld} [NumberField F]
theorem weak_base_change_square (Q : QuadraticTowerSquare F) (q : ∀ a, Q.χ₂.χ a ^ 2 = 1) {U : Isob F} {A : Isob Q.k} {t : AutomorphicTensorProduct.Pl F → Multiset ℂ}
    (e : ∀ᶠ v in cofinite, doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v (satI U v)) = doubleByTwist Q.χ₁ v (doubleByTwist Q.χ₂ v (t v)))
    (s1 : ∀ᶠ x in cofinite, satI A x = (t (und Q.le x)).map (· ^ fd Q.le x)) : WBC Q.le U A := by
  filter_upwards [s1, BaseChangeAndInduction.eventually_placeUnder (h := Q.le) (e.and ((LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₁).and (LocalCoefficients.BaseChangeRankOne.unr_ae Q.χ₂)))] with x a ⟨b, u1, u2⟩
  obtain ⟨p1, p2⟩ := pow_one_of Q q u1 u2 rfl
  rw [a]
  have c := congrArg (Multiset.map (· ^ fd Q.le x)) b
  simp only [doubleByTwist] at c
  change (doubledMultiset _ (doubledMultiset _ _)).map _ = (doubledMultiset _ (doubledMultiset _ _)).map _ at c
  rw [map_pow_dM, map_pow_dM, map_pow_dM, map_pow_dM, p1, p2, dM_one_dM_one_eq_four_nsmul, dM_one_dM_one_eq_four_nsmul] at c
  exact (four_inj c).symm
theorem sp4 (Q : QuadraticTowerSquare F) {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl Q.k} {e} (he : IsSplitCompletionIso (incl Q.le) v x e) :
    lch Q.χ₁ v = 1 ∧ lch Q.χ₂ v = 1 ∧ (ov Q.le v).card = 4 := by
  have hw : und Q.C₁.le (und Q.C₂.le x) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le Q.C₂.le x]; exact placeUnder_eq_of_splE he
  obtain ⟨f, hf⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.ex (c := incl Q.C₁.le) (v := v) (w := und Q.C₂.le x) (placeUnder_eq_iff_comap₂.1 hw).symm
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.ex (c := incl Q.C₂.le) (v := und Q.C₂.le x) (w := x) (placeUnder_eq_iff_comap₂.1 rfl).symm
  have hc : g.comp f = e.toRingHom := (WeilDeligneTheory.F.Ex.comp hg hf).uniq he
  have gs : Function.Surjective g := fun y => by
    obtain ⟨z, hz⟩ := e.surjective y
    exact ⟨f z, (RingHom.congr_fun hc z).trans hz⟩
  have fs : Function.Surjective f := fun y => by
    obtain ⟨z, hz⟩ := e.surjective (g y)
    exact ⟨z, g.injective ((RingHom.congr_fun hc z).trans hz)⟩
  let ef : (ptV F v).K ≃+* (ptV Q.E (und Q.C₂.le x)).K := RingEquiv.ofBijective f ⟨f.injective, fs⟩
  let eg : (ptV Q.E (und Q.C₂.le x)).K ≃+* (ptV Q.k x).K := RingEquiv.ofBijective g ⟨g.injective, gs⟩
  have h1 : IsSplitCompletionIso (incl Q.C₁.le) v (und Q.C₂.le x) ef := hf
  have h2 : IsSplitCompletionIso (incl Q.C₂.le) (und Q.C₂.le x) x eg := hg
  have l1 := (V4.triv_iff Q.C₁ v).2 (splitIn_of_completionEquiv Q.C₁ Nat.prime_two h1)
  have lw := (V4.triv_iff Q.C₂ _).2 (splitIn_of_completionEquiv Q.C₂ Nat.prime_two h2)
  rw [localCharacter_nmH_eq_characterCompNorm hw] at lw
  have l2 : lch Q.χ₂ v = 1 := by
    by_contra c
    exact CompositumBaseChange.compNorm_ne_one_of_localIso h1 c lw
  refine ⟨l1, l2, ?_⟩
  have s1 := splitIn_of_completionEquiv Q.C₁ Nat.prime_two h1
  have s2 : ∀ w ∈ ov Q.C₁.le v, SplitIn Q.C₂.le w := fun w m => (V4.triv_iff Q.C₂ w).1 (by
    rw [localCharacter_nmH_eq_characterCompNorm (BaseChangeAndInduction.mem_placesOver₆.1 m), l2]; rfl)
  have c := prod_placesOver_trans (M := ℕ) Q.C₁.le Q.C₂.le v fun _ => 2
  simp only [Finset.prod_const] at c
  rw [Finset.prod_congr rfl (g := fun _ => 2 ^ 2) fun w m => by rw [CompositumBaseChange.card_placesOver_of_split AutomorphicTensorProduct.places Q.C₂ Nat.prime_two (s2 w m)],
    Finset.prod_const, CompositumBaseChange.card_placesOver_of_split AutomorphicTensorProduct.places Q.C₁ Nat.prime_two s1] at c
  exact Nat.pow_right_injective (le_refl 2) c
theorem ex4 (I : In) (Q : QuadraticTowerSquare F) (hg : GalOver F Q.k) {U : Isob F} {A : Isob Q.k} (st : ∀ σ, IsAutomorphismOver Q.le σ → cjI σ A = A)
    (ex : ExactInductionAtSplit Q.le A (dbl Q.χ₁ (dbl Q.χ₂ U))) : IsExactAtSplitPlaces Q.le U A := by
  intro v x e he
  obtain ⟨l1, l2, c⟩ := sp4 Q he
  have hx := placeUnder_eq_of_splE he
  have hall : ∀ x' ∈ ov Q.le v, ∃ e', IsSplitCompletionIso (incl Q.le) v x' e' := fun x' m => exists_splitIso_of_same_place_below hg he (BaseChangeAndInduction.mem_placesOver₆.1 m)
  have T := CompositumBaseChange.localSupport_eq_sum_of_exactInductionAtSplit ex v hall
  rw [Finset.sum_congr rfl (g := fun _ => (isobaricSupport A x).map (pull e.toRingHom)) fun x' m => by
    obtain ⟨e', he'⟩ := hall x' m
    rw [CompositumBaseChange.pOf_eq he']
    exact summand I.glob hg st he he', Finset.sum_const, c] at T
  have L : isobaricSupport (dbl Q.χ₁ (dbl Q.χ₂ U)) v = (4 : ℕ) • isobaricSupport U v := by
    show isobaricSupport ((U + twI Q.χ₂ U) + twI Q.χ₁ (U + twI Q.χ₂ U)) v = _
    rw [Pn.isobaric_support_add, QuadraticBaseChangeDatum.isobaricSupport_twist₂ I.glob, Pn.isobaric_support_add, QuadraticBaseChangeDatum.isobaricSupport_twist₂ I.glob, l1, l2]
    simp only [BaseChangeAndInduction.tw_one, Multiset.map_id']
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_smul, add_smul, add_smul, one_smul]
    abel
  have E := four_inj (L.symm.trans T)
  rw [E, Multiset.map_map]
  simp only [Function.comp_def, pull_symm, Multiset.map_id']
end
theorem spl_ex {F : Fld} [NumberField F] (Q : QuadraticTowerSquare F) {B : Finset (AutomorphicTensorProduct.Pl F)} (sp : Q.Spl B) {v : AutomorphicTensorProduct.Pl F} (m : v ∈ B) {x : AutomorphicTensorProduct.Pl Q.k}
    (hx : und Q.le x = v) : ∃ e, IsSplitCompletionIso (incl Q.le) v x e := by
  obtain ⟨s1, s2, -⟩ := sp v m
  have hw : und Q.C₁.le (und Q.C₂.le x) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le Q.C₂.le x]; exact hx
  obtain ⟨e1, h1⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₁ Nat.prime_two hw s1
  obtain ⟨e2, h2⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places Q.C₂ Nat.prime_two rfl (s2 _ hw)
  exact ⟨_, isSplitCompletionIso_comp h1 h2⟩
theorem descent_of_biquadraticInduction (I : In) (ha : BiquadraticInduction) : DescentFromSplitSquares := by
  intro F _ t R tr H
  let P : Finset (AutomorphicTensorProduct.Pl F) → Hecke F → Hecke F → Isob F → Prop := fun B χ₁ χ₂ X => ∃ (Q : QuadraticTowerSquare F) (A : Isob Q.k),
    Q.χ₁ = χ₁ ∧ Q.χ₂ = χ₂ ∧ Q.Spl B ∧ R Q A ∧ (∀ᶠ x in cofinite, satI A x = (t (und Q.le x)).map (· ^ fd Q.le x)) ∧
      HasInductionProperties Q.le A X ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit X)
  obtain ⟨U, hU⟩ := quartering_with_characters I t P
    (fun B B' χ₁ χ₂ X hs ⟨Q, A, a, b, c, d⟩ => ⟨Q, A, a, b, fun v m => c v (hs m), d⟩)
    (fun B => by
      obtain ⟨Q, A, sp, pr, rA, sA⟩ := H B
      obtain ⟨X, pa, uX⟩ := ain I Q.le (fun B u => ha F Q tr B u) A
      exact ⟨Q.χ₁, Q.χ₂, X, pr, ⟨Q, A, rfl, rfl, sp, rA, sA, pa, uX⟩, sat_four I Q sA pa.1⟩)
  refine ⟨U, fun B => ?_⟩
  obtain ⟨χ₁, χ₂, pr, Q, A, rfl, rfl, sp, rA, sA, ⟨wa, ex, sph⟩, uX⟩ := hU B
  have q2 := fun a => (pr.1 a).2
  have hg := sq_gal Q q2
  have st : ∀ σ, IsAutomorphismOver Q.le σ → cjI σ A = A := fun σ hσ => conj_eq_self_of_satake_from_base I (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) hσ t sA
  have wb : WBC Q.le U A := weak_base_change_square Q q2 (t := t) (by
    filter_upwards [sat_four I Q sA wa, sat_dbl I.glob Q.χ₁ (dbl Q.χ₂ U), sat_dbl I.glob Q.χ₂ U] with v a b c
    rw [← a, b, c]; rfl) sA
  have le : U ≤ dbl Q.χ₁ (dbl Q.χ₂ U) := (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
  refine ⟨Q, A, sp, pr, rA, (((I.wops F Q.k Q.le U 0 A 0).2 wb).2.1).symm, wb, ex4 I Q hg st ex,
    fun u π m => uX u π (Multiset.mem_of_le le m), fun v m hs π hπ => ?_⟩
  exact sph v (fun x hx => spl_ex Q sp m (BaseChangeAndInduction.mem_placesOver₆.1 hx)) (fun x hx => hs x (BaseChangeAndInduction.mem_placesOver₆.1 hx)) π (Multiset.mem_of_le le hπ)
theorem down (I : In) (hv : V4) (ha : BiquadraticInduction) : Down := by
  intro F _ t R B₀ tr H
  obtain ⟨U, hU⟩ := descent_of_biquadraticInduction I ha F t (fun Q A => Q.Spl B₀ ∧ R Q A) tr (fun B => by
    obtain ⟨Q, sp, pr⟩ := hv F (B₀ ∪ B) tr
    have s0 : Q.Spl B₀ := fun v m => sp v (Finset.mem_union_left _ m)
    obtain ⟨A, rA, sA⟩ := H Q s0
    exact ⟨Q, A, fun v m => sp v (Finset.mem_union_right _ m), pair_mono Finset.subset_union_right pr, ⟨s0, rA⟩, sA⟩)
  refine ⟨U, fun B => ?_⟩
  obtain ⟨Q, A, sp, -, ⟨-, rA⟩, rk, wb, eb, un, sph⟩ := hU (B₀ ∪ B)
  exact ⟨Q, A, sp, rA, rk, wb, eb, un, fun v m => sph v (Finset.mem_union_right _ m)⟩
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem hasBaseChange_of_forall_mem₂ (I : In) (h : F ≤ K) : ∀ Y : Isob F, (∀ a ∈ Y, HasBaseChange h {a}) → HasBaseChange h Y := by
  intro A
  induction A using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, unit_zero', weakBaseChange_zero₃ h, exactBaseChange_zero h⟩
  | cons a A ih =>
    intro hc
    obtain ⟨B1, u1, w1, e1⟩ := hc a (Multiset.mem_cons_self a A)
    obtain ⟨B2, u2, w2, e2⟩ := ih fun b m => hc b (Multiset.mem_cons_of_mem m)
    refine ⟨B1 + B2, TwistActionPoleCount.unit_add u1 u2, ?_, ?_⟩
    · have := ((I.wops F K h {a} A B1 B2).2 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have := exactBaseChange_add e1 e2
      rwa [Multiset.singleton_add] at this
theorem sph_up (I : In) {h : F ≤ K} {Y : Isob F} {Y' : Isob K} (uY : AutomorphicTensorProduct.Unit Y) (ex : IsExactAtSplitPlaces h Y Y') {v x e}
    (he : IsSplitCompletionIso (incl h) v x e) (s : SphI Y v) : SphI Y' x := by
  obtain ⟨Z, z1, z2⟩ := exists_unramified_exponents_lt_half I.glob I.exp Y v uY s
  refine SplitPlaceTransport.mem_sph I.glob z1 ?_
  rw [ex v x e he, z2, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => SplitPlaceTransport.pull_nu he z
theorem exists_exponents_of_spherical (I : In) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : SphI A v →
    ∃ Y : Multiset ℂ, satI A v = Y.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ isobaricSupport A v = Y.map fun z => ch (nu _ z) := by
  induction A using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, rfl, rfl⟩
  | cons π A ih =>
    intro hs
    obtain ⟨Y, h1, h2⟩ := ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨-, Y', g1, g2⟩ := (I.glob K _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (hs π (Multiset.mem_cons_self _ _))
    refine ⟨Y' + Y, ?_, ?_⟩
    · rw [Multiset.map_add, ← g1, ← h1]; simp [satI, Multiset.cons_bind]
    · rw [Multiset.map_add, ← g2, ← h2]; simp [isobaricSupport, Multiset.cons_bind]
theorem sat_ex (I : In) {h : F ≤ K} {Y : Isob F} {Y' : Isob K} (ex : IsExactAtSplitPlaces h Y Y') {v x e} (he : IsSplitCompletionIso (incl h) v x e)
    (s : SphI Y v) (s' : SphI Y' x) : satI Y' x = satI Y v := by
  obtain ⟨Z, a1, a2⟩ := exists_exponents_of_spherical I Y v s
  obtain ⟨Z', b1, b2⟩ := exists_exponents_of_spherical I Y' x s'
  have q : SymplecticTransfer.qv x = SymplecticTransfer.qv v := by rw [qv_eq_qv_placeUnder_pow_residueDegree h x, SplitPlaceTransport.residueDegree_eq_one_of_localIso he, pow_one, placeUnder_eq_of_splE he]
  have c : Z'.map (fun z => ch (nu (ptV K x) z)) = Z.map fun z => ch (nu (ptV K x) z) := by
    rw [← b2, ex v x e he, a2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => SplitPlaceTransport.pull_nu he z
  have d := CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (x := ptV K x) c
  rw [b1, a1, ← q]; exact d
end
theorem tens_pow (s t : Multiset ℂ) (f : ℕ) : tens (s.map (· ^ f)) (t.map (· ^ f)) = (tens s t).map (· ^ f) := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_pow]
theorem complexConjPlace_injective {K : Fld} [NumberField K] [IsCMField K] : Function.Injective (cv : AutomorphicTensorProduct.Pl K → AutomorphicTensorProduct.Pl K) :=
  Function.LeftInverse.injective (g := cv) fun v => ((AutomorphicTensorProduct.splitF K K K (le_refl K) (le_refl K)).2.2.2.2.1 v).1
theorem exists_isSatakeTensor (I : In) (hd : Down) (hb : BiquadraticBaseChangeExists) (h1 : AutomorphicTensorProduct.T1) {F : Fld} [NumberField F] (tr : IsTotallyRealOrCM₂ F) {X Z : Isob F}
    (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (D : AutomorphicTensorProduct.Pl F → Finset (AutomorphicTensorProduct.Pl F)) (G : AutomorphicTensorProduct.Pl F → Prop)
    (hD : ∀ (Q : QuadraticTowerSquare F) (x : AutomorphicTensorProduct.Pl Q.k), und Q.le (cv x) ∈ D (und Q.le x))
    (hG : ∀ v, G v → SphI X v → SphI Z v → ∀ u ∈ D v, SphI (X + Z) u) : ∃ B, AutomorphicTensorProduct.IsSatakeTensor G X Z B := by
  have fin : {v | ¬ SphI (X + Z) v}.Finite := Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev I (X + Z))
  have s0 : ∀ v ∉ fin.toFinset, SphI (X + Z) v := fun v hv => by
    by_contra h; exact hv (fin.mem_toFinset.2 h)
  let R : ∀ Q : QuadraticTowerSquare F, Isob Q.k → Prop := fun Q A => ∃ X' Z' : Isob Q.k, AutomorphicTensorProduct.Unit X' ∧ AutomorphicTensorProduct.Unit Z' ∧ WBC Q.le X X' ∧ IsExactAtSplitPlaces Q.le X X' ∧
    WBC Q.le Z Z' ∧ IsExactAtSplitPlaces Q.le Z Z' ∧ AutomorphicTensorProduct.IsSatakeTensor (fun x => SphI (X' + Z') (cv x)) X' Z' A
  have bc : ∀ (Q : QuadraticTowerSquare F), Q.Spl fin.toFinset → HasBaseChange Q.le X ∧ HasBaseChange Q.le Z := fun Q sp => ⟨
    hasBaseChange_of_forall_mem₂ I Q.le X fun a m => hb F Q _ a tr sp (uX a m) fun v hv => s0 v hv a (Multiset.mem_add.2 (Or.inl m)),
    hasBaseChange_of_forall_mem₂ I Q.le Z fun a m => hb F Q _ a tr sp (uZ a m) fun v hv => s0 v hv a (Multiset.mem_add.2 (Or.inr m))⟩
  obtain ⟨U, hU⟩ := hd F (fun v => tens (satI X v) (satI Z v)) R fin.toFinset tr (fun Q sp => by
    obtain ⟨⟨X', ux, wx, ex⟩, ⟨Z', uz, wz, ez⟩⟩ := bc Q sp
    obtain ⟨A, sa⟩ := h1 Q.k X' Z' Q.base ux uz
    refine ⟨A, ⟨X', Z', ux, uz, wx, ex, wz, ez, sa⟩, ?_⟩
    filter_upwards [wx, wz, AutomorphicTensorProduct.sph_ev I X', AutomorphicTensorProduct.sph_ev I Z', complexConjPlace_injective.tendsto_cofinite.eventually (AutomorphicTensorProduct.sph_ev I (X' + Z'))] with x a b c d e
    rw [(sa.2.1 x e c d).2, a, b, tens_pow])
  refine ⟨U, ?_, ?_, ?_⟩
  · obtain ⟨Q, A, -, ⟨X', Z', ux, uz, wx, ex, wz, ez, sa⟩, rk, -⟩ := hU ∅
    rw [rk, sa.1, ((I.wops F Q.k Q.le X 0 X' 0).2 wx).2.1, ((I.wops F Q.k Q.le Z 0 Z' 0).2 wz).2.1]
  · intro v gv sx sz
    obtain ⟨Q, A, sp, ⟨X', Z', ux, uz, wx, ex, wz, ez, sa⟩, -, -, eb, -, sph⟩ := hU (insert v (D v))
    have key : ∀ x, und Q.le x = v → SphI X' x ∧ SphI Z' x ∧ SphI A x ∧ satI A x = tens (satI X' x) (satI Z' x) := fun x m => by
      obtain ⟨e, he⟩ := spl_ex Q sp (Finset.mem_union_right _ (Finset.mem_insert_self v (D v))) m
      have a := sph_up I uX ex he sx
      have b := sph_up I uZ ez he sz
      have du := hD Q x
      rw [m] at du
      obtain ⟨e', he'⟩ := spl_ex Q sp (Finset.mem_union_right _ (Finset.mem_insert_of_mem du)) rfl
      have su := hG v gv sx sz _ du
      have c := Pn.isobaric_spherical_add_iff₂.2 ⟨sph_up I uX ex he' (Pn.isobaric_spherical_add_iff₂.1 su).1, sph_up I uZ ez he' (Pn.isobaric_spherical_add_iff₂.1 su).2⟩
      have t := sa.2.1 x c a b
      exact ⟨a, b, t.1, t.2⟩
    have sU := sph v (Finset.mem_insert_self v (D v)) fun x m => (key x m).2.2.1
    refine ⟨sU, ?_⟩
    obtain ⟨x, m⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.le v
    obtain ⟨e, he⟩ := spl_ex Q sp (Finset.mem_union_right _ (Finset.mem_insert_self v (D v))) m
    obtain ⟨a, b, c, d⟩ := key x m
    rw [← sat_ex I eb he sU c, d, sat_ex I ex he sx a, sat_ex I ez he sz b]
  · intro v px pz
    obtain ⟨Q, A, sp, ⟨X', Z', ux, uz, wx, ex, wz, ez, sa⟩, -, -, eb, -, -⟩ := hU {v}
    obtain ⟨x, m⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.le v
    obtain ⟨e, he⟩ := spl_ex Q sp (Finset.mem_union_right _ (Finset.mem_singleton_self v)) m
    have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl he (SplitPlaceTransport.residueDegree_eq_one_of_localIso he)).symm
    have ps : ∀ {S : Multiset (Cl (ptV F v))}, PS S → PS (S.map (pull e.symm.toRingHom)) := fun h a m => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      rw [rank_pull_class tp]; exact h b hb
    have c := sa.2.2 x (by rw [ex v x e he]; exact ps px) (by rw [ez v x e he]; exact ps pz)
    rw [eb v x e he, ex v x e he, ez v x e he] at c
    refine Multiset.map_injective (pull_inj e.symm) (c.trans ?_)
    rw [Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun a ha => ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp]
    rw [tw_pull (c := e.symm), cc_pull tp (by rw [px a ha]; exact one_pos)]
theorem conj_real {F K : Fld} [NumberField F] [NumberField K] [IsCMField K] [IsTotallyReal F] (h : F ≤ K) (a : F) :
    (IsCMField.complexConj K).toRingEquiv.toRingHom (incl h a) = incl h a := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  apply φ.injective
  show φ (IsCMField.complexConj K (incl h a)) = _
  rw [IsCMField.complexEmbedding_complexConj]
  have r : ComplexEmbedding.IsReal (φ.comp (incl h)) :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (φ.comp (incl h))))
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 r) a
theorem und_cv_eq_und_of_isTotallyReal {F K : Fld} [NumberField F] [NumberField K] [IsCMField K] [IsTotallyReal F] (h : F ≤ K) (x : AutomorphicTensorProduct.Pl K) :
    und h (cv x) = und h x := by
  show below (incl h) (below _ x) = _
  rw [← BaseChangeAndInduction.below_comp]
  congr 1
  exact RingHom.ext (conj_real h)
theorem und_cv_eq_cv_und_of_isCMField {F : Fld} [NumberField F] [IsCMField F] (Q : QuadraticTowerSquare F) (x : AutomorphicTensorProduct.Pl Q.k) : und Q.le (cv x) = cv (und Q.le x) := by
  show und (Q.C₁.le.trans Q.C₂.le) _ = cv (und (Q.C₁.le.trans Q.C₂.le) _)
  rw [BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le Q.C₂.le, BaseChangeAndInduction.placeUnder_trans₂ Q.C₁.le Q.C₂.le, (AutomorphicTensorProduct.places Q.E Q.k 2 _ _ _ Q.C₂ Nat.prime_two (und Q.C₂.le x)).2.2.2.2.2.2 x,
    (AutomorphicTensorProduct.places F Q.E 2 _ _ _ Q.C₁ Nat.prime_two (und Q.C₁.le (und Q.C₂.le x))).2.2.2.2.2.2 _]
theorem t2 (I : In) (hd : Down) (hb : BiquadraticBaseChangeExists) (h1 : AutomorphicTensorProduct.T1) : TensorProductLocalParameters.T2 := fun F _ _ X Z uX uZ => by
  obtain ⟨B, h⟩ := exists_isSatakeTensor I hd hb h1 (Or.inl inferInstance) uX uZ (fun v => {v}) (fun _ => True)
    (fun Q x => by rw [und_cv_eq_und_of_isTotallyReal]; exact Finset.mem_singleton_self _)
    (fun v _ a b u m => by rw [Finset.mem_singleton.1 m]; exact Pn.isobaric_spherical_add_iff₂.2 ⟨a, b⟩)
  exact ⟨B, h⟩
theorem satakeTensorOverCMFields_of_baseChange (I : In) (hd : Down) (hb : BiquadraticBaseChangeExists) (h1 : AutomorphicTensorProduct.T1) : SatakeTensorOverCMFields := fun k _ _ X Z uX uZ =>
  exists_isSatakeTensor I hd hb h1 (Or.inr inferInstance) uX uZ (fun v => {cv v}) (fun v => SphI (X + Z) (cv v))
    (fun Q x => by rw [und_cv_eq_cv_und_of_isCMField]; exact Finset.mem_singleton_self _)
    (fun v g _ _ u m => by rw [Finset.mem_singleton.1 m]; exact g)
end TotallyRealFunctoriality
end
end
