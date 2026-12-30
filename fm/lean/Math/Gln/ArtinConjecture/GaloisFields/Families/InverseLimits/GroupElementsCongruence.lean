import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.DiscreteQuotientCharacters
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitCochains

variable {B : Base} (D : Datum B) (c : Coef B) (n j : ℕ)

abbrev AA : Type := LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j

theorem p_nonunit {B : Base} (c : Coef B) : ¬ IsUnit (B.p : c.O) := by
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, -, -, -, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have hl' : IsLocalRing c.O := hl
  exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 ((hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one))

theorem fin_Dn : Finite (DiamondGroupModPow D n) := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  infer_instance

theorem powOpen : IsOpen ((powMonoidHom (B.p ^ j) : WeightGroup D →* WeightGroup D).range : Set (WeightGroup D)) := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree (D := D)
  have : Fact B.p.Prime := inferInstance
  obtain ⟨m, ⟨b⟩⟩ := ArtinSoluble.IsFiniteZpModule.exists_basis (p := B.p) (WeightGroup D)
  exact ArtinGaloisProofs.UnramifiedCoeffCharacters.isOpen_powRange b j

def WeightPowerOpenSubgroup : OpenSubgroup (WeightGroup D) := ⟨(powMonoidHom (B.p ^ j) : WeightGroup D →* WeightGroup D).range, powOpen D j⟩

abbrev PPowerSubgroup : Subgroup (DiamondGroupModPow D n) := (powMonoidHom (B.p ^ j) : DiamondGroupModPow D n →* DiamondGroupModPow D n).range

abbrev PPowerQuotientProduct : Type := (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) × (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j)

theorem finite_pPowerQuotientProduct : Finite (PPowerQuotientProduct D n j) := by
  obtain ⟨h1, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree (D := D)
  have := fin_Dn D n
  have : Finite (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (WeightPowerOpenSubgroup D j).isOpen
  infer_instance

def iwasawaToGroupRing : WeightIwasawaAlgebra D c →+* MonoidAlgebra c.O (PPowerQuotientProduct D n j) :=
  (MonoidAlgebra.mapDomainRingHom c.O (MonoidHom.inl (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j))).comp
    (ArtinSoluble.Iwasawa.proj (A := c.O) (WeightPowerOpenSubgroup D j)).toRingHom

theorem iwasawaToGroupRing_of (g : WeightGroup D) :
    iwasawaToGroupRing D c n j (ArtinSoluble.Iwasawa.of c.O g) = MonoidAlgebra.single ((g : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup), 1) 1 := by
  simp [iwasawaToGroupRing]

theorem iwasawaToGroupRing_algebraMap (a : c.O) : iwasawaToGroupRing D c n j (algebraMap c.O (WeightIwasawaAlgebra D c) a) = MonoidAlgebra.single 1 a := by
  simp [iwasawaToGroupRing]
  rfl

def psi : LevelWeightDiamondAlgebra D c n →+* MonoidAlgebra c.O (PPowerQuotientProduct D n j) :=
  MonoidAlgebra.liftNCRingHom (iwasawaToGroupRing D c n j)
    ((MonoidAlgebra.of c.O (PPowerQuotientProduct D n j)).comp ((MonoidHom.inr _ _).comp (QuotientGroup.mk' (PPowerSubgroup D n j))))
    (fun _ _ => Commute.all _ _)

theorem psi_alg (a : WeightIwasawaAlgebra D c) : psi D c n j (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a) = iwasawaToGroupRing D c n j a := by
  show MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single 1 a) = _
  rw [MonoidAlgebra.liftNC_single]
  show iwasawaToGroupRing D c n j a * _ = _
  rw [map_one, mul_one]

theorem psi_Dn (d : DiamondGroupModPow D n) :
    psi D c n j (LevelWeightDiamondAlgebra.of D c d) = MonoidAlgebra.single (1, (d : DiamondGroupModPow D n ⧸ PPowerSubgroup D n j)) 1 := by
  show MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single d 1) = _
  rw [MonoidAlgebra.liftNC_single]
  show iwasawaToGroupRing D c n j 1 * MonoidAlgebra.single _ _ = _
  rw [map_one, one_mul]
  rfl

def gam : WeightGroup D × DiamondGroupModPow D n →* LevelWeightDiamondAlgebra D c n where
  toFun x := algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O x.1) * LevelWeightDiamondAlgebra.of D c x.2
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, map_one, map_one]
    exact (one_mul _).trans (map_one (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))
  map_mul' x y := by
    have e : LevelWeightDiamondAlgebra.of D c (x.2 * y.2) = LevelWeightDiamondAlgebra.of D c x.2 * LevelWeightDiamondAlgebra.of D c y.2 :=
      map_mul (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) _ _
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, e]
    ring

theorem psi_gam (x : WeightGroup D × DiamondGroupModPow D n) :
    psi D c n j (gam D c n x) =
      MonoidAlgebra.single ((x.1 : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup), (x.2 : DiamondGroupModPow D n ⧸ PPowerSubgroup D n j)) 1 := by
  show psi D c n j (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O x.1) * LevelWeightDiamondAlgebra.of D c x.2) = _
  rw [map_mul, psi_alg, iwasawaToGroupRing_of, psi_Dn]
  simp

theorem psi_aFree {x : LevelWeightDiamondAlgebra D c n} (hx : x ∈ aFree D c n j) : psi D c n j x = 0 := by
  refine (RingHom.mem_ker).1 ((Ideal.span_le (I := RingHom.ker (psi D c n j))).2 ?_ hx)
  rintro y (⟨g, rfl⟩ | ⟨d, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  · rw [psi_alg, iwasawaToGroupRing_of, (QuotientGroup.eq_one_iff _).2 (show g ^ B.p ^ j ∈ (WeightPowerOpenSubgroup D j).toSubgroup from ⟨g, rfl⟩)]
    rfl
  · rw [psi_Dn, (QuotientGroup.eq_one_iff _).2 (show d ^ B.p ^ j ∈ PPowerSubgroup D n j from ⟨d, rfl⟩)]
    rfl

def weightQuotientToQuotientRing : (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) →* AA D c n j :=
  QuotientGroup.lift _ (((Ideal.Quotient.mk (aFree D c n j)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))).toMonoidHom.comp
    (ArtinSoluble.Iwasawa.of c.O)) (by
      rintro g ⟨h, rfl⟩
      rw [MonoidHom.mem_ker]
      show Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (h ^ B.p ^ j))) = _
      rw [← map_one (Ideal.Quotient.mk (aFree D c n j)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.subset_span (Or.inl ⟨h, rfl⟩))

def pPowerQuotientToQuotientRing : (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j) →* AA D c n j :=
  QuotientGroup.lift _ ((Ideal.Quotient.mk (aFree D c n j)).toMonoidHom.comp
    (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) : DiamondGroupModPow D n →* LevelWeightDiamondAlgebra D c n)) (by
      rintro g ⟨h, rfl⟩
      rw [MonoidHom.mem_ker]
      show Ideal.Quotient.mk _ (LevelWeightDiamondAlgebra.of D c (h ^ B.p ^ j)) = _
      rw [← map_one (Ideal.Quotient.mk (aFree D c n j)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.subset_span (Or.inr ⟨h, rfl⟩))

def coefficientsToQuotientRing : c.O →+* AA D c n j := algebraMap c.O (AA D c n j)

def phi : MonoidAlgebra c.O (PPowerQuotientProduct D n j) →+* AA D c n j :=
  MonoidAlgebra.liftNCRingHom (coefficientsToQuotientRing D c n j)
    (((weightQuotientToQuotientRing D c n j).comp (MonoidHom.fst _ _)) * ((pPowerQuotientToQuotientRing D c n j).comp (MonoidHom.snd _ _)))
    (fun _ _ => Commute.all _ _)

theorem phi_single (q : PPowerQuotientProduct D n j) (a : c.O) :
    phi D c n j (MonoidAlgebra.single q a) = coefficientsToQuotientRing D c n j a * (weightQuotientToQuotientRing D c n j q.1 * pPowerQuotientToQuotientRing D c n j q.2) :=
  MonoidAlgebra.liftNC_single _ _ _ _

attribute [local irreducible] phi psi

theorem weightQuotientToQuotientRing_mk (g : WeightGroup D) : weightQuotientToQuotientRing D c n j (g : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) =
    Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O g)) := rfl

theorem pPowerQuotientToQuotientRing_mk (d : DiamondGroupModPow D n) :
    pPowerQuotientToQuotientRing D c n j (d : DiamondGroupModPow D n ⧸ PPowerSubgroup D n j) = Ideal.Quotient.mk _ (LevelWeightDiamondAlgebra.of D c d) := rfl

attribute [local irreducible] weightQuotientToQuotientRing pPowerQuotientToQuotientRing

theorem mk_algebraMap_eq_coefficientsToQuotientRing (a : c.O) :
    ((Ideal.Quotient.mk (aFree D c n j)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))) (algebraMap c.O (WeightIwasawaAlgebra D c) a) =
      coefficientsToQuotientRing D c n j a :=
  Ideal.Quotient.mk_algebraMap _ _ a

theorem phi_inl_single_one_eq_coefficientsToQuotientRing (a : c.O) :
    ((phi D c n j).comp (MonoidAlgebra.mapDomainRingHom c.O
      (MonoidHom.inl (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j)))) (MonoidAlgebra.single 1 a) =
      coefficientsToQuotientRing D c n j a := by
  rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, phi_single]
  simp only [map_one, Prod.fst_one, Prod.snd_one, mul_one]

theorem phi_inl_single_eq_weightQuotientToQuotientRing (q : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) :
    ((phi D c n j).comp (MonoidAlgebra.mapDomainRingHom c.O
      (MonoidHom.inl (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j)))) (MonoidAlgebra.single q 1) =
      weightQuotientToQuotientRing D c n j q := by
  rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, phi_single,
    ]
  simp only [MonoidHom.inl_apply, map_one, one_mul, mul_one]

theorem phi_W (x : WeightIwasawaAlgebra D c) :
    phi D c n j (iwasawaToGroupRing D c n j x) = Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x) := by
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree (D := D)
  obtain ⟨-, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  let h1 : WeightIwasawaAlgebra D c →+* AA D c n j := (Ideal.Quotient.mk _).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))
  let pr : WeightIwasawaAlgebra D c →+* ArtinSoluble.Iwasawa.Level c.O (WeightPowerOpenSubgroup D j) := (ArtinSoluble.Iwasawa.proj (A := c.O) (WeightPowerOpenSubgroup D j)).toRingHom
  have hs : Function.Surjective pr := ArtinSoluble.Iwasawa.proj_surjective _
  have hk : RingHom.ker pr ≤ RingHom.ker h1 := by
    have e : RingHom.ker pr = ArtinSoluble.Iwasawa.augIdeal c.O ((WeightPowerOpenSubgroup D j : OpenSubgroup (WeightGroup D)) : Set (WeightGroup D)) :=
      ArtinSoluble.Iwasawa.ker_proj _
    rw [e, ArtinSoluble.Iwasawa.augIdeal, Ideal.span_le]
    rintro y ⟨g, ⟨h, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    show Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) _) = 0
    rw [map_sub (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)), map_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl ⟨h, rfl⟩)
  let h2 := pr.liftOfSurjective hs ⟨h1, hk⟩
  have h2c : ∀ y, h2 (pr y) = h1 y := fun y => RingHom.liftOfSurjective_comp_apply pr hs ⟨h1, hk⟩ y
  have he : h2 = (phi D c n j).comp (MonoidAlgebra.mapDomainRingHom c.O
      (MonoidHom.inl (WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) (DiamondGroupModPow D n ⧸ PPowerSubgroup D n j))) := by
    refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun q => ?_
    · have e1 : pr (algebraMap c.O (WeightIwasawaAlgebra D c) a) = MonoidAlgebra.single 1 a :=
        (ArtinSoluble.Iwasawa.proj (A := c.O) (WeightPowerOpenSubgroup D j)).commutes a
      calc h2 (MonoidAlgebra.single 1 a) = h2 (pr (algebraMap c.O (WeightIwasawaAlgebra D c) a)) := congrArg h2 e1.symm
        _ = h1 (algebraMap c.O (WeightIwasawaAlgebra D c) a) := h2c _
        _ = coefficientsToQuotientRing D c n j a := mk_algebraMap_eq_coefficientsToQuotientRing D c n j a
        _ = _ := (phi_inl_single_one_eq_coefficientsToQuotientRing D c n j a).symm
    · induction q using QuotientGroup.induction_on with
      | _ g =>
        have e1 : pr (ArtinSoluble.Iwasawa.of c.O g) = MonoidAlgebra.single (g : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) 1 :=
          ArtinSoluble.Iwasawa.proj_of _ _
        calc h2 (MonoidAlgebra.single (g : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) 1)
            = h2 (pr (ArtinSoluble.Iwasawa.of c.O g)) := congrArg h2 e1.symm
          _ = h1 (ArtinSoluble.Iwasawa.of c.O g) := h2c _
          _ = weightQuotientToQuotientRing D c n j (g : WeightGroup D ⧸ (WeightPowerOpenSubgroup D j).toSubgroup) := (weightQuotientToQuotientRing_mk D c n j g).symm
          _ = _ := (phi_inl_single_eq_weightQuotientToQuotientRing D c n j _).symm
  exact (RingHom.congr_fun he (pr x)).symm.trans (h2c x)

theorem phi_psi (x : LevelWeightDiamondAlgebra D c n) : phi D c n j (psi D c n j x) = Ideal.Quotient.mk _ x := by
  have h : ((phi D c n j).comp (psi D c n j) : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* AA D c n j) =
      Ideal.Quotient.mk (aFree D c n j) := by
    refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun d => ?_
    · show phi D c n j (psi D c n j (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a)) =
        Ideal.Quotient.mk _ (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) a)
      rw [psi_alg, phi_W]
    · show phi D c n j (psi D c n j (LevelWeightDiamondAlgebra.of D c d)) = Ideal.Quotient.mk _ (LevelWeightDiamondAlgebra.of D c d)
      rw [psi_Dn, phi_single]
      simp [coefficientsToQuotientRing, pPowerQuotientToQuotientRing_mk]
  exact RingHom.congr_fun h x

theorem mem_aFree {x : LevelWeightDiamondAlgebra D c n} (hx : psi D c n j x = 0) : x ∈ aFree D c n j := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← phi_psi, hx, map_zero]

theorem psi_O (a : c.O) : psi D c n j (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) = MonoidAlgebra.single 1 a := by
  show psi D c n j (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) a)) = _
  rw [psi_alg, iwasawaToGroupRing_algebraMap]

theorem psi_surj : Function.Surjective (psi D c n j) := fun z => by
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u + v, map_add _ _ _⟩
  | single q a =>
    obtain ⟨g, d⟩ := q
    induction g using QuotientGroup.induction_on with
    | _ g =>
      induction d using QuotientGroup.induction_on with
      | _ d =>
        refine ⟨algebraMap c.O (LevelWeightDiamondAlgebra D c n) a * gam D c n (g, d), ?_⟩
        rw [map_mul, psi_O, psi_gam, MonoidAlgebra.single_mul_single, one_mul, mul_one]

theorem gen_free {R S O : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]
    [Module.Free O S] [Module.Finite O S] (I : Ideal R) (f : R →+* S) (hs : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ I) (hf : ∀ a, f (algebraMap O R a) = algebraMap O S a) :
    Module.Free O (R ⧸ I) ∧ Module.Finite O (R ⧸ I) := by
  let g := Ideal.Quotient.lift I f fun x hx => (hker x).2 hx
  let F : (R ⧸ I) →ₗ[O] S :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun a y => by
        rw [Algebra.smul_def, map_mul, ← Ideal.Quotient.mk_algebraMap, RingHom.id_apply, Algebra.smul_def]
        simp only [g, Ideal.Quotient.lift_mk, hf] }
  have hF : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker y).1 hy)
    · obtain ⟨x, rfl⟩ := hs z
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  let e := LinearEquiv.ofBijective F hF
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

theorem gen_cong {R S O : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]
    (I : Ideal R) (f : R →+* S) (hker : ∀ x, f x = 0 ↔ x ∈ I) (hf : ∀ a, f (algebraMap O R a) = algebraMap O S a)
    (p k : ℕ) {x y : R}
    (h : Ideal.Quotient.mk (I ⊔ Ideal.span {(p : R) ^ k}) x = Ideal.Quotient.mk (I ⊔ Ideal.span {(p : R) ^ k}) y) :
    ∃ t : S, f x - f y = (p : O) ^ k • t := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  refine ⟨f t, ?_⟩
  rw [← map_sub, ← e, map_add, (hker u).2 hu, zero_add, map_mul, Algebra.smul_def, ← hf]
  simp only [map_pow, map_natCast]
  exact mul_comm _ _

theorem psi_algebraMap_coefficients (a : c.O) :
    psi D c n j (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) = algebraMap c.O (MonoidAlgebra c.O (PPowerQuotientProduct D n j)) a := by
  rw [psi_O]
  simp

theorem psi_ker (x : LevelWeightDiamondAlgebra D c n) : psi D c n j x = 0 ↔ x ∈ aFree D c n j :=
  ⟨mem_aFree D c n j, psi_aFree D c n j⟩

theorem quotientRing_free_and_finite : Module.Free c.O (AA D c n j) ∧ Module.Finite c.O (AA D c n j) := by
  have := finite_pPowerQuotientProduct D n j
  have h1 : Module.Finite c.O (MonoidAlgebra c.O (PPowerQuotientProduct D n j)) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv c.O).symm
  exact gen_free (aFree D c n j) (psi D c n j) (psi_surj D c n j) (psi_ker D c n j) (psi_algebraMap_coefficients D c n j)

attribute [local irreducible] gam

theorem not_cong {k : ℕ} (hk : k ≠ 0) {q q' : PPowerQuotientProduct D n j} (t : MonoidAlgebra c.O (PPowerQuotientProduct D n j))
    (e : MonoidAlgebra.single q (1 : c.O) - MonoidAlgebra.single q' 1 = (B.p : c.O) ^ k • t) : q = q' := by
  by_contra he
  refine p_nonunit c (isUnit_of_dvd_one ((dvd_pow_self (B.p : c.O) hk).trans ⟨MonoidAlgebra.coeff t q, ?_⟩))
  have e2 := congrArg (fun z => MonoidAlgebra.coeff z q) e
  simpa [Finsupp.single_apply, Ne.symm he] using e2

theorem gam_inj {k : ℕ} (hk : k ≠ 0) (x y : WeightGroup D × DiamondGroupModPow D n)
    (h : Ideal.Quotient.mk (aK D c n j k) (gam D c n x) = Ideal.Quotient.mk (aK D c n j k) (gam D c n y)) :
    Ideal.Quotient.mk (aFree D c n j) (gam D c n x) = Ideal.Quotient.mk (aFree D c n j) (gam D c n y) := by
  obtain ⟨t, e⟩ := gen_cong (O := c.O) (aFree D c n j) (psi D c n j) (psi_ker D c n j) (psi_algebraMap_coefficients D c n j) B.p k
    (x := gam D c n x) (y := gam D c n y) h
  rw [psi_gam, psi_gam] at e
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine mem_aFree D c n j ?_
  rw [map_sub, psi_gam, psi_gam, not_cong D c n j hk t e, sub_self]

end ArtinGaloisProofs.InverseLimitCochains
