import Gln.Functoriality.AdmissibleClasses.TensorProducts.AuxiliarySolubleField
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.T
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers (Gd)
open SolubleTowers.S1
open BaseChangeAndInduction.UnitarityOfLifts (uu yy unitaryNormalisation_unitary)
variable {F k K : Fld} [NumberField F] [NumberField k] [NumberField K] {Γ : Type} [Fintype Γ] {t : Γ → K ≃+* K}
theorem bcN (I : In) {a : k ≤ K} (bc : Q.BCu a) (A : Isob k) : ∃ A' : Isob K, ∀ w, UnrIn a (und a w) → SphI A (und a w) →
    SphI A' w ∧ satI A' w = (satI A (und a w)).map (· ^ fd a w) := by
  choose Bρ uB wB using fun ρ : CF k => bc {BaseChangeAndInduction.UnitarityOfLifts.U ρ} (SolubleTowers.NonUnitaryCyclicLifts.unitary_unitaryNormalization ρ)
  refine ⟨sumTwistedBaseChange Bρ A, fun w hu hw => ?_⟩
  have X := fun ρ (m : ρ ∈ A) => wB ρ w hu (SolubleTowers.NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m))
  refine ⟨fun π m => ?_, ?_⟩
  · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := exists_of_mem_sumTwistedBaseChange m
    exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
  · rw [sumTwistedBaseChange, isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun ρ m => ?_
    have := SolubleTowers.NonUnitaryCyclicLifts.bc1 I a (BaseChangeAndInduction.UnitarityOfLifts.U ρ) (yy ρ) w (X ρ m).1 (SolubleTowers.NonUnitaryCyclicLifts.spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
    rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
theorem exists_induction_satake_at_splitPlaces (I : In) (hg : GalOver k K) (ai : Q.AIw hg.1) (h : F ≤ k)
    (h3 : ∀ v, SplitIn hg.1 (und hg.1 v) → Function.Injective (fun g => pl (t g) v) ∧
      Finset.univ.image (fun g => pl (t g) v) = ov hg.1 (und hg.1 v))
    (X : Isob K) (uX : AutomorphicTensorProduct.Unit X) (ψ : UnitaryHeckeCharacters K) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ (Y : Isob K) w, Gd (h.trans hg.1) Y w →
      (∀ x, und (h.trans hg.1) x = und (h.trans hg.1) w → SphI X x ∧ ψ ∈ UnramifiedUnitaryHeckeCharacters x) →
      (∀ v, und h v = und (h.trans hg.1) w → SphI A v) ∧ (SplitIn hg.1 (und hg.1 w) →
        satI A (und hg.1 w) = ∑ g, (satI X (pl (t g) w)).map (· * (lv _ (SymplecticTransfer.unif (pl (t g) w)) ψ : ℂ))) := by
  have gl := I.glob
  have uT := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (uh ψ) uX
  obtain ⟨A, uA, wA⟩ := ai (twI (toH ψ) X) uT
  have hA := fun v => SolubleTowers.wXa I k K hg.1 _ A v uT uA wA
  refine ⟨A, uA, fun Y w g hx => ?_⟩
  have T : ∀ v, und h v = und (h.trans hg.1) w → ∀ x, und hg.1 x = v → SphI (twI (toH ψ) X) x ∧
      satI (twI (toH ψ) X) x = (satI X x).map (· * (lv x (SymplecticTransfer.unif x) ψ : ℂ)) := fun v e x ex =>
    have a := hx x ((BaseChangeAndInduction.placeUnder_trans₂ h hg.1 x).trans ((congrArg (und h) ex).trans e)); tw_at gl a.1 a.2
  have R := fun v e => hA v (unramifiedIn_of_good_place h hg g e) fun x ex => (T v e x ex).1
  refine ⟨fun v e => (R v e).1, fun sp => ?_⟩
  have e0 := (BaseChangeAndInduction.placeUnder_trans₂ h hg.1 w).symm
  obtain ⟨r1, r2⟩ := R _ e0
  obtain ⟨inj, im⟩ := h3 w sp
  have m : ∀ g, und hg.1 (pl (t g) w) = und hg.1 w := fun g =>
    BaseChangeAndInduction.mem_placesOver₆.1 (im ▸ Finset.mem_image_of_mem _ (Finset.mem_univ g))
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (satake_ne_zero_of_spherical gl r1) (fun a ha => ?_) ?_
  · obtain ⟨g, -, ha⟩ := Multiset.mem_sum.1 ha
    rw [← (T _ e0 _ (m g)).2] at ha
    exact satake_ne_zero_of_spherical gl (T _ e0 _ (m g)).1 a ha
  rw [r2, CMBaseChange.inducedEulerFactor, ← im, Finset.prod_image fun a _ b _ e => inj e, BaseChangeAndInduction.eulerPoly_sum₃]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [fd_split hg (w := pl (t g) w) ((m g).symm ▸ sp), Polynomial.expand_one, (T _ e0 _ (m g)).2]
theorem exS (I : In) (hg : GalOver k K) (ai : Q.AIw hg.1) (bc : Q.BCu hg.1) (h : F ≤ k)
    (tp : HasTensorProducts h) (h2 : ∀ g v, und (h.trans hg.1) (pl (t g) v) = und (h.trans hg.1) v)
    (h3 : ∀ v, SplitIn hg.1 (und hg.1 v) → Function.Injective (fun g => pl (t g) v) ∧
      Finset.univ.image (fun g => pl (t g) v) = ov hg.1 (und hg.1 v))
    (X Z : Isob K) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (p : UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) : ∃ B : Isob K, ∀ w, Gd (h.trans hg.1) (X + Z) w →
      p ∈ U (h.trans hg.1) w → SphI B w ∧ (SplitIn hg.1 (und hg.1 w) → satI B w = ∑ i : Γ × Γ,
        (tens (satI X (pl (t i.1) w)) (satI Z (pl (t i.2) w))).map ((lv w (SymplecticTransfer.unif w) (lam t i p) : ℂ) * ·)) := by
  obtain ⟨A₁, u₁, a₁⟩ := exists_induction_satake_at_splitPlaces I hg ai h h3 X uX p.1
  obtain ⟨A₂, u₂, a₂⟩ := exists_induction_satake_at_splitPlaces I hg ai h h3 Z uZ p.2
  obtain ⟨T, hT⟩ := tp A₁ A₂ u₁ u₂
  obtain ⟨B, hB⟩ := bcN I bc T
  refine ⟨B, fun w g u => ?_⟩
  obtain ⟨b₁, c₁⟩ := a₁ _ w g fun x e => ⟨fun π m => spherical_of_good_place g e π (Multiset.mem_add.2 (.inl m)), (u x e).1⟩
  obtain ⟨b₂, c₂⟩ := a₂ _ w g fun x e => ⟨fun π m => spherical_of_good_place g e π (Multiset.mem_add.2 (.inr m)), (u x e).2⟩
  obtain ⟨t1, t2⟩ := hT (und hg.1 w) trivial fun P hP e => by
    rw [← BaseChangeAndInduction.placeUnder_trans₂ h hg.1] at e
    have e' := (under_place_eq h P hP).trans e
    exact ⟨(g P hP e).1.trans (Gal_anti hg.1), fun π m => (Multiset.mem_add.1 m).elim (b₁ _ e' π) (b₂ _ e' π)⟩
  have hw := hB w (unramifiedIn_of_good_place h hg g (BaseChangeAndInduction.placeUnder_trans₂ h hg.1 w).symm) t1
  refine ⟨hw.1, fun sp => ?_⟩
  rw [hw.2, fd_split hg sp, t2, c₁ sp, c₂ sp, tens_sum]
  simp only [pow_one, Multiset.map_id']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CMBaseChange.tens_map, (conjProd_unramified_and_value h2 u i).2, Units.val_mul]
theorem step1G_of (I : In) (hS : SolubleTowers.AlgebraicTwistSeparation) (hM : SolubleTowers.Mark) : Q.TStep1G := by
  intro SM F k K _ _ _ h a N ⟨pr, ai, bc⟩ tp X Z uX uZ
  have gl := I.glob
  have hg := prim_gal pr
  have hC : ∀ A B : Isob K, (∀ᶠ w in cofinite, SplitIn a (und a w) → satI A w = satI B w) → A = B := fun A B e =>
    SM K N pr.2.1 A B (by filter_upwards [e, split_ae a pr] with w x y c using x (y c))
  obtain ⟨Γ, _, t, g₁, h1, h2', h3⟩ := exG hg
  have h2 : ∀ g v, und (h.trans a) (pl (t g) v) = und (h.trans a) v := fun g v => by
    rw [BaseChangeAndInduction.placeUnder_trans₂ h a, BaseChangeAndInduction.placeUnder_trans₂ h a]; exact congrArg _ (h2' g v)
  choose S hSS using exS I hg ai bc h tp h2 h3 X Z uX uZ
  let W := {w : AutomorphicTensorProduct.Pl K // SplitIn a (und a w) ∧ Gd (h.trans a) (X + Z) w}
  have dn : ∀ {q : AutomorphicTensorProduct.Pl K → Prop}, (∀ᶠ w in cofinite, q w) → ∀ᶠ w : W in cofinite, q w.1 := fun e =>
    Subtype.val_injective.tendsto_cofinite.eventually e
  obtain ⟨B, b1, b2⟩ := hS (UnitaryHeckeCharacters K) (UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) (CF K) W (Γ × Γ) (lam t) (fun w => UnramifiedUnitaryHeckeCharacters w.1) (fun w => U (h.trans a) w.1)
    (fun w => lv w.1 (SymplecticTransfer.unif w.1)) (fun w ρ => (ρ.f.loc w.1).Sph) (fun w ρ => sat (ρ.f.loc w.1))
    (fun i w => tens (satI X (pl (t i.1) w.1)) (satI Z (pl (t i.2) w.1))) S
    (fun w p i u => (conjProd_unramified_and_value h2 u i).1) (fun p => dn (U_ae _ p)) (fun ρ => dn (BaseChangeAndInduction.UnitarityOfLifts.glob_sph gl ρ))
    (fun w ρ χ sp => ⟨⟨sph_unr gl ρ.f ρ.2 _ sp, fun u => sph_tw _ u sp⟩, fun u =>
      (BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl ρ.f ρ.2 _ sp (sph_tw _ u sp)).trans (Multiset.map_congr rfl fun _ _ => mul_comm _ _)⟩)
    (fun w ρ sp m => BaseChangeAndInduction.SupportCharacterSeparation.sat_ne gl ρ.f ρ.2 sp 0 m rfl)
    (fun i w m => by
      obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨b, hb, m⟩ := Multiset.mem_map.1 m
      exact mul_ne_zero (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.1 w.1) π (Multiset.mem_add.2 (.inl m))) a ha)
        (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.2 w.1) π (Multiset.mem_add.2 (.inr m))) b hb) m)
    (fun A B e => hC A B (by
      filter_upwards [((Filter.eventually_cofinite.1 e).image Subtype.val).compl_mem_cofinite,
        eventually_good_place₂ gl (h.trans a) (X + Z)] with w a g sp
      by_contra n
      exact a ⟨⟨w, sp, g⟩, n, rfl⟩))
    (fun p w u => ⟨(hSS p w.1 w.2.2 u).1, (hSS p w.1 w.2.2 u).2 w.2.1⟩)
    (fun i₀ T => by
      have fr : ∃ᶠ w in cofinite, SplitIn a (und a w) := fun e =>
        Multiset.singleton_ne_zero _ (hC (CMBaseChange.heckeCharIsobaric (Hecke.one K)) 0 (e.mono fun w n sp => absurd sp n))
      have ev := BaseChangeAndInduction.eventually_placeUnder (h := h.trans a)
        ((T.image fun x => und (h.trans a) x.1).finite_toSet.eventually_cofinite_notMem)
      obtain ⟨w, sp, g, n⟩ := (fr.and_eventually ((eventually_good_place₂ gl (h.trans a) (X + Z)).and ev)).exists
      obtain ⟨p, a, b⟩ := exists_heckePair_ratio_prod_ramified hM h2 (h3 w sp).1 (T.image Subtype.val) (fun x m e => by
        obtain ⟨y, m', rfl⟩ := Finset.mem_image.1 m
        exact n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, m', e.symm⟩))) i₀
      exact ⟨⟨w, sp, g⟩, fun m => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, m, rfl⟩)), p,
        fun x m => a _ (Finset.mem_image_of_mem _ m), b⟩)
    (fun i₀ w w₀ N => exists_heckePair_ratio_orderOf_gt hM h2 (h3 w.1 w.2.1).1 w₀.1 i₀ N)
  refine ⟨B (g₁, g₁), fun w sp g => ?_, fun w g π m => (hSS 1 w g (one_mem _)).1 π ?_⟩
  · have := b2 (g₁, g₁) ⟨w, sp, g⟩
    simp only [h1] at this
    exact this
  · rw [b1]; exact Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, m⟩
theorem step1G (I : In) : Q.TStep1G := step1G_of I SolubleTowers.algebraicTwistSeparation_holds (SolubleTowers.ImaginaryQuadraticFields.mark SolubleTowers.xH)
end AdmissibleClasses.T
