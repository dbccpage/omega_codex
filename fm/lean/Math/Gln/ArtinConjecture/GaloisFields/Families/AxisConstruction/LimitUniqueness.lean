import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.UnramifiedOffP
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open scoped Classical

variable {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {j : WeightGroup D →* A.Wax}

theorem under_eq_of_liesOver {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) : w.asIdeal.under (𝓞 D.F) = v.asIdeal := by
  obtain ⟨P, hP, hw, hv⟩ := h
  rw [← hw, ← hv, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
  exact congrArg (fun f => Ideal.comap f P) (RingHom.ext fun x => rfl)

theorem ev_off (hS0 : D.S0p) (w : RamanujanSelberg.Pl D.K) (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) :
    ∀ᶠ n in NatHyperfilter₂, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  have hfin : {n | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}.Subsingleton := by
    rintro n ⟨v, hv, ho⟩ m ⟨v', hv', ho'⟩
    unfold Datum.AuxiliaryPlaceSet₂ at hv hv'
    split_ifs at hv hv' with h1 h2
    · exact hv.elim
    · exact hv.elim
    · exact hv'.elim
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨i', rfl⟩ := hv'
      have h : D.q i n = D.q i' m := by ext1; rw [← under_eq_of_liesOver ho, ← under_eq_of_liesOver ho']
      exact congrArg Prod.snd (D.hq (a₁ := (i, n)) (a₂ := (i', m)) h)
  filter_upwards [compl_mem_hyperfilter_of_finite hfin.finite] with n hn
  rintro ⟨v, hv | hv, ho⟩
  · refine hw ?_
    have h := (hS0 v).1 hv
    rw [← under_eq_of_liesOver ho, Ideal.mem_comap, map_natCast] at h
    exact h
  · exact hn ⟨v, hv, ho⟩

theorem p_cofinite : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, (B.p : 𝓞 D.K) ∉ w.asIdeal := by
  rw [Filter.eventually_cofinite]
  simp only [not_not]
  refine (Ideal.finite_factors (I := Ideal.span {(B.p : 𝓞 D.K)}) (by simp [B.fp.out.ne_zero])).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem sysF [CanP] (hO : CoefficientRingProperties) (hS : WeightRingProperties) (h0 : AxisWeightMapUnique) (h4 : DescentsToralLevelZero) (h101 : TwistedFormsAreAnchors) (hD : D.SatisfiesStandingConditions) (hS0 : D.S0p)
    (hv : A.ValIn c) (hj : Continuous j) {η : A.Wax →* (Ql B.p)ˣ} (hf : IsOfFinOrder η) {e : A.AxisIwasawaAlgebra c →+* Ql B.p}
    (he : A.EvI η e) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : A.IsPi η φ) :
    IsEigensystemOfCuspForm φ (eigensystemAtPoint (e.comp (phi hS hv j hj))) := by
  filter_upwards [p_cofinite] with w hw
  obtain ⟨a, ha⟩ := unr_off h0 h4 h101 hD hS0 hf hφ w hw
  refine ⟨a, ha, fun i h1 hi => ?_⟩
  obtain ⟨P, hP, hF⟩ := frob_spec w
  refine tendsto_nhds_unique (tendsto_evaluation_of_ultralimit hO hf he (phi_lim hS hv hj (heckeOperatorFamily w i))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_off hS0 w hw] with n hn
  show _ = e (tN hv j hj n (dite _ _ _))
  rw [dif_pos hn, tN_hecke_eq_val hv j hj n ⟨w, hn⟩ i h1 hi]
  exact (val_ev hv he w i a ((h101 B D A η φ hD hS0 hf hφ).2.1 w P _ a hw hP hF ha)).symm

theorem heckeEvaluation_unique (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {n : ℕ} (hl : χ.Lev n)
    (hu : ∀ w : PlaceOutsideLevel D n, UnrAt w.1 φ) {f g : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hf : EvF n χ φ f) (hg : EvF n χ φ g) : f = g := by
  have h1 : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) :=
    (((hS B D c).2.2.1 χ).2 n hl).1.unique hf.1 hg.1
  have h2 : ∀ (w : PlaceOutsideLevel D n) (i : Fin D.N), f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i)))) =
      g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i)))) := by
    intro w i
    obtain ⟨a, ha⟩ := hu w
    have e1 := hf.2 w (i.val + 1) a (Nat.succ_pos _) i.isLt ha
    have e2 := hg.2 w (i.val + 1) a (Nat.succ_pos _) i.isLt ha
    rw [T, dif_pos ⟨Nat.succ_pos _, i.isLt⟩] at e1 e2
    exact e1.trans e2.symm
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => RingHom.congr_fun h1 s) fun x => ?_)
  rcases x with x | w
  · exact h2 x.1 x.2
  · have h3 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
      exact ((Ideal.Quotient.mk (heckeRelationIdeal D c n)).map_mul _ _).symm.trans
        ((Ideal.Quotient.eq.2 (Ideal.subset_span (show MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 ∈
          Set.range fun w => (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) from ⟨w, rfl⟩))).trans (map_one _))
    have hf3 := congrArg f h3
    have hg3 := congrArg g h3
    rw [map_mul, map_one, h2] at hf3
    rw [map_mul, map_one] at hg3
    exact (inv_eq_of_mul_eq_one_right hf3).symm.trans (inv_eq_of_mul_eq_one_right hg3)

theorem lim_unique' (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hu : ∀ w, UnrAt w φ)
    {y y' : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ) (h' : LimOf χ y' fun _ => φ) : y = y' := by
  obtain ⟨f, hf, hy⟩ := h
  obtain ⟨g, hg, hy'⟩ := h'
  refine RingHom.ext fun t => tendsto_nhds_unique ((hy t).congr' ?_) (hy' t)
  filter_upwards [hf, hg] with n h1 h2
  rw [heckeEvaluation_unique hS h1.1.2.1 (fun w => hu w.1) h1.2 h2.2]

end ArtinGaloisProofs.F10_one
