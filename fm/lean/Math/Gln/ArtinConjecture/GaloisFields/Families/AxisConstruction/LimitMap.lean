import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.ValueAtPlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open scoped Classical

variable {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p}
  {j : WeightGroup D →* A.Wax}

theorem lim_unique (hS : WeightRingProperties) (A : F0 D) (x : ℕ → A.AxisIwasawaAlgebra c) : ∃! y, IsIwasawaUltralimit B.p x y :=
  (hS B D c).2.2.2.2.2.2 A.Wax x

theorem iwasawaUltralimit_add {x x' : ℕ → A.AxisIwasawaAlgebra c} {y y' : A.AxisIwasawaAlgebra c} (h : IsIwasawaUltralimit B.p x y) (h' : IsIwasawaUltralimit B.p x' y') :
    IsIwasawaUltralimit B.p (fun n => x n + x' n) (y + y') := by
  intro U k
  filter_upwards [h U k, h' U k] with n h1 h2
  rw [add_sub_add_comm, map_add]
  exact add_mem h1 h2

theorem iwasawaUltralimit_mul {x x' : ℕ → A.AxisIwasawaAlgebra c} {y y' : A.AxisIwasawaAlgebra c} (h : IsIwasawaUltralimit B.p x y) (h' : IsIwasawaUltralimit B.p x' y') :
    IsIwasawaUltralimit B.p (fun n => x n * x' n) (y * y') := by
  intro U k
  filter_upwards [h U k, h' U k] with n h1 h2
  rw [show x n * x' n - y * y' = x n * (x' n - y') + (x n - y) * y' by ring, map_add, map_mul, map_mul]
  exact add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_right _ _ h1)

theorem iwasawaUltralimit_const (y : A.AxisIwasawaAlgebra c) : IsIwasawaUltralimit B.p (fun _ => y) y := by
  intro U k
  exact Filter.Eventually.of_forall fun n => by simp

def ultralimitRingHom (hS : WeightRingProperties) (A : F0 D) (c : Coef B) : (ℕ → A.AxisIwasawaAlgebra c) →+* A.AxisIwasawaAlgebra c where
  toFun x := (lim_unique hS A x).exists.choose
  map_one' := (lim_unique hS A _).unique (lim_unique hS A _).exists.choose_spec (iwasawaUltralimit_const 1)
  map_zero' := (lim_unique hS A _).unique (lim_unique hS A _).exists.choose_spec (iwasawaUltralimit_const 0)
  map_add' x y := (lim_unique hS A _).unique (lim_unique hS A _).exists.choose_spec
    (iwasawaUltralimit_add (lim_unique hS A x).exists.choose_spec (lim_unique hS A y).exists.choose_spec)
  map_mul' x y := (lim_unique hS A _).unique (lim_unique hS A _).exists.choose_spec
    (iwasawaUltralimit_mul (lim_unique hS A x).exists.choose_spec (lim_unique hS A y).exists.choose_spec)

theorem ultralimitRingHom_spec (hS : WeightRingProperties) (x : ℕ → A.AxisIwasawaAlgebra c) : IsIwasawaUltralimit B.p x (ultralimitRingHom hS A c x) :=
  (lim_unique hS A x).exists.choose_spec

theorem ultralimitRingHom_eq (hS : WeightRingProperties) {x : ℕ → A.AxisIwasawaAlgebra c} {y : A.AxisIwasawaAlgebra c} (h : IsIwasawaUltralimit B.p x y) : ultralimitRingHom hS A c x = y :=
  (lim_unique hS A x).unique (ultralimitRingHom_spec hS x) h

def phi (hS : WeightRingProperties) (hv : A.ValIn c) (j : WeightGroup D →* A.Wax) (hj : Continuous j) : bT D c →+* A.AxisIwasawaAlgebra c :=
  (ultralimitRingHom hS A c).comp (RingHom.pi fun n => (tN hv j hj n).comp (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n))

theorem phi_lim (hS : WeightRingProperties) (hv : A.ValIn c) (hj : Continuous j) (t : bT D c) :
    IsIwasawaUltralimit B.p (fun n => tN hv j hj n (t.at n)) (phi hS hv j hj t) :=
  ultralimitRingHom_spec hS (fun n => tN hv j hj n (t.at n))

def sR (j : WeightGroup D →* A.Wax) (hj : Continuous j) : WeightDiamondIwasawaAlgebra D c →+* A.AxisIwasawaAlgebra c :=
  iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.comp continuous_fst)

theorem sN_apply_single_axis (hj : Continuous j) {n : ℕ} (d : DiamondGroupModPow D n) (x : WeightIwasawaAlgebra D c) :
    sN (A := A) j hj n (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d x) = iwasawaAlgebraMap (RingHom.id c.O) j hj x :=
  (MonoidAlgebra.liftNCRingHom_single (iwasawaAlgebraMap (RingHom.id c.O) j hj) (1 : DiamondGroupModPow D n →* A.AxisIwasawaAlgebra c) _ d x).trans (mul_one _)

theorem sR_inW_eq_iwasawaAlgebraMap (hj : Continuous j) (x : WeightIwasawaAlgebra D c) :
    (sR j hj (inW D c x) : A.AxisIwasawaAlgebra c) = iwasawaAlgebraMap (RingHom.id c.O) j hj x := by
  refine (iwasawaAlgebraMap_comp_apply (MonoidHom.inl (WeightGroup D) (Dg D)) (Continuous.prodMk_left 1) (j.comp (MonoidHom.fst (WeightGroup D) (Dg D)))
    (hj.comp continuous_fst) x).trans ?_
  rfl

theorem sR_one (hj : Continuous j) (d : Dg D) :
    (sR j hj (ArtinSoluble.Iwasawa.of c.O ((1 : WeightGroup D), d)) : A.AxisIwasawaAlgebra c) = 1 := by
  refine (iwasawaAlgebraMap_of₃ (j.comp (MonoidHom.fst (WeightGroup D) (Dg D))) (hj.comp continuous_fst) ((1 : WeightGroup D), d)).trans ?_
  show ArtinSoluble.Iwasawa.of c.O (j 1) = 1
  rw [map_one, map_one]

theorem sR_lift (hj : Continuous j) {n : ℕ} (s : LevelWeightDiamondAlgebra D c n) : sR j hj (liftLevelToIwasawa D c s) = sN (A := A) j hj n s := by
  rw [liftLevelToIwasawa, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s)]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    ((map_sum (sN (A := A) j hj n) (fun d => (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d
      (MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) d))) Finset.univ).symm.trans
      (congrArg (sN (A := A) j hj n) (Finsupp.sum_fintype _ _ (fun _ => MonoidAlgebra.single_zero _)).symm))
  rw [map_mul, sR_inW_eq_iwasawaAlgebraMap, sR_one, mul_one, sN_apply_single_axis]

theorem phi_S (hS : WeightRingProperties) (hv : A.ValIn c) (hj : Continuous j) (s : bS D c) (x : WeightDiamondIwasawaAlgebra D c) (h : IsLimS D c s x) :
    phi hS hv j hj (levelwiseAlgebraMap D c s) = sR j hj x := by
  refine ultralimitRingHom_eq hS ?_
  have h1 := ultralimit_iwasawaAlgebraMap (j.comp (MonoidHom.fst (WeightGroup D) (Dg D))) (hj.comp continuous_fst) h
  have h2 : (fun n => tN hv j hj n ((levelwiseAlgebraMap D c s).at n)) = fun n => sR (A := A) (c := c) j hj (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) := by
    funext n
    rw [sR_lift]
    exact tN_algebraMap_eq_sN hv j hj n _
  show IsIwasawaUltralimit B.p (fun n => tN hv j hj n ((levelwiseAlgebraMap D c s).at n)) _
  rw [h2]
  exact h1

theorem cont_ev (hO : CoefficientRingProperties) (hf : IsOfFinOrder η) (he : A.EvI η e) {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (φ : G →* A.Wax) (hφ : Continuous φ) (k : ℕ) :
    ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 →
      ‖e (iwasawaAlgebraMap (RingHom.id c.O) φ hφ x)‖ ≤ ((B.p : ℝ)⁻¹) ^ k := by
  obtain ⟨V, hV⟩ := ker_open hf
  refine ⟨V.comap φ hφ, fun x hx => ?_⟩
  rw [evaluation_eq_evalLevel hO he V hV, proj_iwasawaAlgebraMap φ hφ (V.comap φ hφ) V (fun _ h => h), hx, map_zero, map_zero, norm_zero]
  positivity

theorem evSr (hO : CoefficientRingProperties) (hf : IsOfFinOrder η) (he : A.EvI η e) (hj : Continuous j) {χ : Arith D}
    (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) : EvSr χ (e.comp (sR j hj : WeightDiamondIwasawaAlgebra D c →+* A.AxisIwasawaAlgebra c)) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => cont_ev hO hf he _ _ k⟩
  · show e (iwasawaAlgebraMap _ _ _ (algebraMap c.O _ o)) = _
    rw [iwasawaAlgebraMap_algebraMap₂, he.1]
  · show e (iwasawaAlgebraMap _ _ _ (ArtinSoluble.Iwasawa.of c.O g)) = _
    rw [iwasawaAlgebraMap_of₃, he.2, hδ, hμ]
    simp

theorem evS (hO : CoefficientRingProperties) (hf : IsOfFinOrder η) (he : A.EvI η e) (hj : Continuous j) {χ : Arith D}
    (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) (n : ℕ) : EvS χ n (e.comp (sN (c := c) j hj n)) := by
  have h : ∀ x : WeightIwasawaAlgebra D c, sN (A := A) (c := c) j hj n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x) = iwasawaAlgebraMap (RingHom.id _) j hj x :=
    fun x => sN_apply_single_axis hj 1 x
  refine ⟨⟨fun o => ?_, fun g => ?_, fun k => ?_⟩, fun d => ?_⟩
  · show e (sN j hj n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O _ o))) = _
    rw [h, iwasawaAlgebraMap_algebraMap₂, he.1]
  · show e (sN j hj n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O g))) = _
    rw [h, iwasawaAlgebraMap_of₃, he.2, hμ]
    rfl
  · obtain ⟨U, hU⟩ := cont_ev (e := e) hO hf he j hj k
    exact ⟨U, fun x hx => by
      show ‖e (sN j hj n (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x))‖ ≤ _
      rw [h]; exact hU x hx⟩
  · show e (sN j hj n (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d (1 : WeightIwasawaAlgebra D c))) = _
    rw [sN_apply_single_axis, map_one, map_one, hδ]
    rfl

theorem off_p (hS0 : D.S0p) (n : ℕ) (w : PlaceOutsideLevel D n) : (B.p : 𝓞 D.K) ∉ w.1.asIdeal := by
  intro h
  refine w.2 ⟨w.1.under (𝓞 D.F), Or.inl ((hS0 _).2 ?_), ?_⟩
  · show (B.p : 𝓞 D.F) ∈ w.1.asIdeal.under (𝓞 D.F)
    rw [Ideal.mem_comap, map_natCast]; exact h
  · obtain ⟨P, ⟨hP, hw⟩, -⟩ := frob_spec w.1
    refine ⟨P, hP, hw, ?_⟩
    show P.under (𝓞 D.F) = w.1.asIdeal.under (𝓞 D.F)
    rw [← hw, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
    exact congrArg (fun f => Ideal.comap f P) (RingHom.ext fun x => rfl)

theorem evF (hO : CoefficientRingProperties) (hS0 : D.S0p) (hv : A.ValIn c) (hf : IsOfFinOrder η) (he : A.EvI η e) (hj : Continuous j)
    {χ : Arith D} (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (polarization_condition : ∀ w P f a, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹)
    (n : ℕ) : EvF n χ φ (e.comp (tN hv j hj n)) := by
  refine ⟨?_, fun w i a h0 hi ha => ?_⟩
  · convert evS hO hf he hj hμ hδ n using 1
    exact RingHom.ext fun s => congrArg e (tN_algebraMap_eq_sN hv j hj n s)
  · obtain ⟨P, hP, hF⟩ := frob_spec w.1
    show e (tN hv j hj n (T D c n w i)) = _
    rw [tN_hecke_eq_val hv j hj n w i h0 hi]
    exact val_ev hv he w.1 i a (polarization_condition _ P _ a (off_p hS0 n w) hP hF ha)

theorem limOf (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hS0 : D.S0p) (hv : A.ValIn c) (hf : IsOfFinOrder η) (he : A.EvI η e)
    (hj : Continuous j) {χ : Arith D} (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hold : IsOld χ φ)
    (polarization_condition : ∀ w P f a, (B.p : 𝓞 D.K) ∉ w.asIdeal → Lies P w → IsFrob D.K P f → SatAt w φ a → hp B a = A.Pol η f⁻¹) :
    LimOf χ (e.comp (phi hS hv j hj)) (fun _ => φ) :=
  ⟨fun n => e.comp (tN hv j hj n),
    hold.2.mono fun n hn => ⟨hn, evF hO hS0 hv hf he hj hμ hδ polarization_condition n⟩,
    fun t => tendsto_evaluation_of_ultralimit hO hf he (phi_lim hS hv hj t)⟩

end ArtinGaloisProofs.F10_one
