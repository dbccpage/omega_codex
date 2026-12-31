import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalityAndBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Lemmas
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

theorem nOperatorChainMaps_comp_intertwines {R : Type} [CommRing R] [Algebra c.O R] {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (o : FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε))
    (g : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (eR : Equiv.Perm {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w})
    (hN : ∀ w, Ideal.absNorm (eR w).1.asIdeal = Ideal.absNorm w.1.asIdeal)
    (cP : ∀ w i (hi : i < B.b + 2), g ≫ cochainMapOfHom D (o (Sum.inr (Sum.inr (Sum.inl (eR w, ⟨i, hi⟩))))) =
      cochainMapOfHom D (o (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))) ≫ g)
    (cM : ∀ w i (hi : i < B.b + 1), g ≫ cochainMapOfHom D (o (Sum.inr (Sum.inr (Sum.inr (eR w, ⟨i, hi⟩))))) =
      cochainMapOfHom D (o (Sum.inr (Sum.inr (Sum.inr (w, ⟨i, hi⟩))))) ≫ g) :
    ∀ k, FiniteModelHeckeGalois.nOperatorChainMaps o k ≫ g =
      g ≫ FiniteModelHeckeGalois.nOperatorChainMaps o (Equiv.sumCongr (Equiv.prodCongr eR (Equiv.refl _)) (Equiv.prodCongr eR (Equiv.refl _)) k) := by
  rintro (⟨w, i⟩ | ⟨w, i⟩)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, FiniteModelHeckeGalois.nOperatorChainMaps, NOperatorOverRing,
      dif_pos i.2, hN]
    exact cochain_smul_sub_id_comp_intertwines g _ _ _ _ (cP w i.1 i.2)
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, FiniteModelHeckeGalois.nOperatorChainMaps, NOperatorOverRing,
      dif_pos i.2, dif_pos (Nat.lt_succ_self (B.b + 1)), hN]
    exact cochain_smul_sub_smul_comp_intertwines g _ _ _ _ _ _ (cM w i.1 i.2) (cP w (B.b + 1) (Nat.lt_succ_self _))

theorem gal_perms (L : Lev W0 f cc) {I : ℕ → Ideal (chS f).range}
    (hI : ∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (ho : ∀ m, OpenId (aI f I m)) (hAd : AdUniqEx) (hPerm : PermUniqEx) (hRestrictionMapsStabilizers : GalStabIn)
    (hneb : ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v)
    {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (hπ : ∀ w, IsUnif (D := D) (πU w))
    (ee : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → ℕ)
    (hee : ∀ w π, IsUnif (D := D) π → Valued.v (π ^ ee w / (B.p : w.1.adicCompletion D.K)) = 1)
    {opA : FiniteModelOperatorIndex₂ D n → (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hop : (letI := imageRingAlgebra f; ∀ x, OpPred W0 πU cc (chS f).range (epsA f) (monoidActionOverImage W0 f) (Sum.inr x) (opA (Sum.inr x))))
    {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}
    {φ : (letI := imageRingAlgebra f; Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
        TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (hφ : (letI := imageRingAlgebra f; FiniteModelHeckeGalois.IsGalOpW W0 cc (epsA f) γ hγ hγ' φ)) :
    letI := imageRingAlgebra f
    ∃ (σ : Equiv.Perm (InvertibleOperatorIndex D n)) (τ : Equiv.Perm (NilpotentOperatorIndex D n)),
      let g : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
          LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) :=
        galoisChainMap φ
      let s : InvertibleOperatorIndex D n → (chS f).rangeˣ :=
        Sum.elim (fun w => mu f w (πU w ^ ee w / (B.p : w.1.adicCompletion D.K))) (fun _ => 1)
      let e : InvertibleOperatorIndex D n → ℕ := Sum.elim ee (fun _ => 1)
      (∀ j, ((s j : (chS f).range) • FiniteModelHeckeGalois.pw (FiniteModelHeckeGalois.uOperatorChainMaps opA j) (e j)) ≫ g =
          g ≫ ((s (σ j) : (chS f).range) • FiniteModelHeckeGalois.pw (FiniteModelHeckeGalois.uOperatorChainMaps opA (σ j)) (e (σ j)))) ∧
        ∀ k, FiniteModelHeckeGalois.nOperatorChainMaps opA k ≫ g = g ≫ FiniteModelHeckeGalois.nOperatorChainMaps opA (τ k) := by
  letI := imageRingAlgebra f
  obtain ⟨⟨a, ha⟩, -⟩ := hAd B D γ hγ
  obtain ⟨⟨P, hPm, hPV⟩, -⟩ := hPerm B D c W0 γ hγ
  have hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc := fun u hu => hRestrictionMapsStabilizers B D n cc γ hγ L.hcc u hu a ha.1
  have X : GaloisElementData W0 f cc γ hγ a P := ⟨L, ha, hPm, hPV, hsub, hneb γ hγ a ha hsub⟩
  choose tgt ψw hm using fun w : RamanujanSelberg.Pl D.K => ArtinGaloisProofs.GaloisPOperator.move_ex (hγ := hγ) ha w
  have hbij : ∀ (Z : Set (RamanujanSelberg.Pl D.F)), {w | D.LiesAbovePlaceSet₂ Z w}.Finite →
      ∃ e : Equiv.Perm {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w}, ∀ w, (e w).1 = tgt w.1 := by
    intro Z hZ
    haveI : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} := hZ.to_subtype
    let t : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} → {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ Z w} :=
      fun w => ⟨tgt w.1, (ArtinGaloisProofs.LevelGaloisStability.In_iff (hm w.1).rel Z).2 w.2⟩
    have hinj : Function.Injective t := fun x y hxy => by
      have h0 : tgt x.1 = tgt y.1 := congrArg Subtype.val hxy
      have key : ∀ (v : RamanujanSelberg.Pl D.K) (φy : y.1.adicCompletion D.K ≃+* v.adicCompletion D.K),
          ArtinGaloisProofs.GaloisPOperator.Move a γ hγ y.1 v φy → tgt x.1 = v → x.1 = y.1 := by
        intro v φy hy hv
        subst hv
        exact (hm x.1).src hy
      exact Subtype.ext (key _ _ (hm y.1) h0)
    exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 hinj), fun w => rfl⟩
  obtain ⟨eP, heP⟩ := hbij D.P ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw =>
    ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl (Or.inr hv)) hw)
  obtain ⟨eR, heR⟩ := hbij (D.AuxiliaryPlaceSet₂ n) ((ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset fun w hw =>
    ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inr hv) hw)
  have mv : ∀ (w w' : RamanujanSelberg.Pl D.K), w' = tgt w → ∃ p, ArtinGaloisProofs.GaloisPOperator.Move a γ hγ w w' p := by
    rintro w w' rfl
    exact ⟨_, hm w⟩
  have cP : ∀ w i (hi : i < B.b + 2), galoisChainMap φ ≫
      cochainMapOfHom D (opA (Sum.inr (Sum.inr (Sum.inl (eR w, ⟨i, hi⟩))))) =
      cochainMapOfHom D (opA (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))) ≫ galoisChainMap φ :=
    fun w i hi => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact X.rn_op hI ho hφ hp w.2 i (hop (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))).2 (hop (Sum.inr (Sum.inl (eR w, ⟨i, hi⟩)))).2
  have cM : ∀ w i (hi : i < B.b + 1), galoisChainMap φ ≫
      cochainMapOfHom D (opA (Sum.inr (Sum.inr (Sum.inr (eR w, ⟨i, hi⟩))))) =
      cochainMapOfHom D (opA (Sum.inr (Sum.inr (Sum.inr (w, ⟨i, hi⟩))))) ≫ galoisChainMap φ :=
    fun w i hi => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact X.rn_op hI ho hφ hp w.2 _ (hop (Sum.inr (Sum.inr (w, ⟨i, hi⟩)))).2 (hop (Sum.inr (Sum.inr (eR w, ⟨i, hi⟩)))).2
  have hN : ∀ w, Ideal.absNorm (eR w).1.asIdeal = Ideal.absNorm w.1.asIdeal := fun w => by
    obtain ⟨p, hp⟩ := mv w.1 _ (heR w)
    exact ArtinGaloisProofs.GaloisPOperator.absNorm_rel hp.rel
  refine ⟨Equiv.sumCongr eP eR, Equiv.sumCongr (Equiv.prodCongr eR (Equiv.refl _)) (Equiv.prodCongr eR (Equiv.refl _)), ?_⟩
  refine ⟨fun j => ?_, nOperatorChainMaps_comp_intertwines opA (galoisChainMap φ) eR hN cP cM⟩
  · rcases j with w | w
    · obtain ⟨p, hp⟩ := mv w.1 _ (heP w)
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, FiniteModelHeckeGalois.uOperatorChainMaps, UOperatorOverRing]
      have hπ' := hπ (eP w)
      have hπp := ArtinGaloisProofs.GaloisPOperator.unif_map p (hπ w)
      have h0 := ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπp
      have hx : Valued.v (πU (eP w) / p (πU w)) = 1 := by
        rw [map_div₀, show Valued.v (πU (eP w)) = _ from hπ', show Valued.v (p (πU w)) = _ from hπp,
          div_self WithZero.exp_ne_zero]
      have hz := hee w _ (hπ w)
      have hz' := v_map p hz
      have hz1 : Valued.v (p (πU w) ^ ee w / (B.p : (eP w).1.adicCompletion D.K)) = 1 := by
        rwa [map_div₀, map_pow, map_natCast] at hz'
      have he : ee (eP w) = ee w := by
        have h1 := hee (eP w) _ hπp
        rw [map_div₀, map_pow, show Valued.v (p (πU w)) = _ from hπp] at h1 hz1
        have hp0 : Valued.v (B.p : (eP w).1.adicCompletion D.K) ≠ 0 := fun h => by
          rw [h, div_zero] at h1
          exact zero_ne_one h1
        rw [div_eq_one_iff_eq hp0] at h1 hz1
        have h2 := h1.trans hz1.symm
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at h2
        have h3 := WithZero.exp_injective h2
        rw [nsmul_eq_mul, nsmul_eq_mul] at h3
        omega
      have e1 : mu f (eP w) (πU (eP w) ^ ee w / (B.p : (eP w).1.adicCompletion D.K)) =
          mu f w (πU w ^ ee w / (B.p : w.1.adicCompletion D.K)) * mu f (eP w) (πU (eP w) / p (πU w)) ^ ee w := by
        rw [← mu_gal hneb ha hsub hp hz hz', ← mu_pow L _ hx, ← mu_mul L _ hz' (by rw [map_pow, hx, one_pow])]
        congr 1
        rw [map_div₀ p, map_pow p, map_natCast p, div_pow, div_mul_div_comm, mul_comm (B.p : (eP w).1.adicCompletion D.K),
          mul_div_mul_left _ _ (pow_ne_zero _ h0)]
      rw [he]
      refine u_rel (galoisChainMap φ) _ _ (((mu f (eP w) (πU (eP w) / p (πU w)))⁻¹ : (chS f).rangeˣ) : (chS f).range) _ _ _
        (X.p_op hφ hp (hπ w) hπ' (hop (Sum.inl w)) (hop (Sum.inl (eP w)))) ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, e1, inv_pow, mul_inv_cancel_right]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, FiniteModelHeckeGalois.uOperatorChainMaps, UOperatorOverRing, Units.val_one, one_smul, FiniteModelHeckeGalois.pw,
        Category.id_comp, dif_pos (Nat.lt_succ_self (B.b + 1))]
      exact (cP w _ _).symm

end ArtinGaloisProofs.OperatorsCoefficientChange

open ArtinGalois.Fam ArtinGaloisProofs.OperatorsCoefficientChange in
theorem ArtinGalois.Fam.FiniteModelHeckeGalois.operators_baseChange_holds : ArtinGalois.Fam.FiniteModelHeckeGalois.OperatorsCoefficientChange₂ := by
  unfold ArtinGalois.Fam.FiniteModelHeckeGalois.OperatorsCoefficientChange₂
  intro hIn hRestrictionMapsStabilizers _ hOF hAd hPerm B D c W0 _ _ n χ f hfin _ _ hE _ hun I hI _ _ hO πU hπ
  obtain ⟨-, -, -, hT, hU, hH, hR, -, h9, h10, h11, h12, -⟩ := hIn
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_hom hfin hE
  obtain ⟨c1, hc1⟩ := invNebentypusAtPoint_gal (c := c) hfin hE
  refine ⟨max c0 c1, fun cc hcc => ?_⟩
  have L : Lev W0 f cc := ⟨(hc0 cc (le_of_max_le_left hcc)).1, (hc0 cc (le_of_max_le_left hcc)).2⟩
  have hneb := hc1 cc (le_of_max_le_right hcc)
  have ho : ∀ m, OpenId (aI f I m) := fun m => (hOF B D c n _ (hO m)).1
  letI := imageRingAlgebra f
  refine ⟨fun w => absNorm_isUnit hun w.2, ?_⟩
  choose opA hlift ψm hred hat using fun x => L.op_ex hI ho hT hU hR πU hπ x
  choose hopA hhop hm hhred hhm using fun hh => L.exists_heckeAlgebra_operator_over_point hI ho hH hh
  choose galA hgal hgalR using fun γ : FieldPreservingGaloisElement D => L.gal_ex hAd hPerm hRestrictionMapsStabilizers hneb γ.1 γ.2.1 γ.2.2
  choose ee hee1 hee using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => ord_p (ArtinGaloisProofs.LevelGaloisStability.p_mem w.2)
  refine ⟨opA, hopA, galA, fun x y => ?_, fun x hh => ?_, ?_, fun R _ _ φR hφ ε hε mact hmact => ⟨?_, ?_, ?_⟩⟩
  · refine L.comm hI (hred _) (hred y) fun m => ?_
    have hop := L.opHyp (I := I) (ho m)
    by_cases hpl : placeOfIndex y = placeOfIndex (D := D) (Sum.inr x)
    · have hx2 := hat (Sum.inr x) m
      have hy2 := hat y m
      rw [hpl] at hy2
      rcases hx2 with ⟨hno, -⟩ | ⟨hp, π, hu⟩ | ⟨hr, hb⟩
      · exfalso
        rcases x with w | ⟨w, i⟩ | ⟨w, i⟩
        · exact hno (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl hv) (mem_ramified_set_of_mem_places_above_p w.2))
        · exact hno (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inr hv) w.2)
        · exact hno (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inr hv) w.2)
      · rcases hy2 with ⟨hno, -⟩ | ⟨-, π', hu'⟩ | ⟨hr, -⟩
        · exact absurd (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl hv) (mem_ramified_set_of_mem_places_above_p hp)) hno
        · exact h12 B D c W0 n _ cc _ _ _ π π' hop hp hu hu'
        · exact (rn_not_P hr hp).elim
      · rcases hy2 with ⟨hno, -⟩ | ⟨hp, -⟩ | ⟨-, hb'⟩
        · exact absurd (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inr hv) hr) hno
        · exact (rn_not_P hr hp).elim
        · exact h11 B D c W0 n _ cc _ _ _ hop hr hb hb'
    · exact h9 B D c W0 n _ cc _ _ _ hop (hat _ m) (Or.inl ⟨_, hpl, hat y m⟩)
  · exact L.comm hI (hred _) (hhred hh) fun m =>
      h9 B D c W0 n _ cc _ _ _ (L.opHyp (I := I) (ho m)) (hat _ m) (Or.inr ⟨hh, hhm hh m⟩)
  · refine ⟨Sum.elim (fun w => mu f w (πU w ^ ee w / (B.p : w.1.adicCompletion D.K))) (fun _ => 1),
      Sum.elim ee (fun _ => 1), fun j => ?_, fun γ => ?_⟩
    · rcases j with w | w
      · exact hee1 w
      · exact le_rfl
    · exact gal_perms L hI ho hAd hPerm hRestrictionMapsStabilizers hneb hπ ee hee
        (fun x => L.predA hI ho hU hR πU hπ x (hlift (Sum.inr x))) (hgal γ)
  · intro ψT ψU ψP ψM hψ x y' y hy
    refine hlift x R φR hφ ε hε mact hmact _ ?_ y' y hy
    obtain ⟨h1, h2, h3, h4⟩ := hψ
    rcases x with ⟨w, i⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
    · exact h1 w i
    · exact h2 w
    · exact h3 w i.val (Nat.le_of_lt_succ i.2)
    · exact h4 w i.val (Nat.le_of_lt_succ i.2)
  · exact fun hh ψ hψ y' y hy => hhop hh R φR hφ ε ψ hψ y' y hy
  · exact fun γ hγ hγ' φ hφ' y' y hy => hgalR ⟨γ, hγ, hγ'⟩ R φR hφ ε φ hφ' y' y hy
