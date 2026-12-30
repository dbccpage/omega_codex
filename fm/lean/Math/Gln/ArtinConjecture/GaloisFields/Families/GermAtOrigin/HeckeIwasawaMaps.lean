import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.ChangeOfData
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa IsDedekindDomain
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} (e : DatumChange D) (c : Coef B)

def iG : (WeightGroup (d2 D e) × Dg (d2 D e)) →ₜ* (WeightGroup D × Dg D) :=
  ⟨MonoidHom.prodMap (1 : WeightGroup (d2 D e) →* WeightGroup D) (MonoidHom.id (Dg D)), continuous_const.prodMk continuous_snd⟩

def iwasawaPushforward : WeightIwasawaAlgebra (d2 D e) c →+* WeightIwasawaAlgebra D c := (push c.O (⟨1, continuous_const⟩ : WeightGroup (d2 D e) →ₜ* WeightGroup D)).toRingHom

def iR : WeightDiamondIwasawaAlgebra (d2 D e) c →+* WeightDiamondIwasawaAlgebra D c := (push c.O (iG e)).toRingHom

theorem iR_of_eq_of_one_snd (g : WeightGroup (d2 D e) × Dg (d2 D e)) : iR e c (of c.O g) = of c.O ((1 : WeightGroup D), g.2) := push_of _ _

theorem iR_algebraMap (o : c.O) : iR e c (algebraMap c.O _ o) = algebraMap c.O _ o := AlgHom.commutes _ _

theorem iR_inW_eq_inW_iW (a : WeightIwasawaAlgebra (d2 D e) c) : iR e c (inW (d2 D e) c a) = inW D c (iwasawaPushforward e c a) := by
  simp only [iR, iwasawaPushforward, inW, iwasawaAlgebraMap, RingHom.comp_apply, mapCoeff_id, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_push]
  congr 1

def iS (n : ℕ) : LevelWeightDiamondAlgebra (d2 D e) c n →+* LevelWeightDiamondAlgebra D c n := MonoidAlgebra.mapRingHom (DiamondGroupModPow D n) (iwasawaPushforward e c)

theorem iS_of (n : ℕ) (d : DiamondGroupModPow D n) : iS e c n (LevelWeightDiamondAlgebra.of (d2 D e) c d) = LevelWeightDiamondAlgebra.of D c d :=
  (MonoidAlgebra.mapRingHom_single _ _ _).trans (congrArg _ (map_one (iwasawaPushforward e c)))

theorem iR_liftS_eq_liftS_iS {n : ℕ} (s : LevelWeightDiamondAlgebra (d2 D e) c n) : iR e c (liftLevelToIwasawa (d2 D e) c s) = liftLevelToIwasawa D c (iS e c n s) := by
  simp only [liftLevelToIwasawa, map_sum, map_mul, iR_inW_eq_inW_iW]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [iR_of_eq_of_one_snd]
  congr 1

def levelRingProductMap : bS (d2 D e) c →+* bS D c := RingHom.pi fun n => (iS e c n).comp (Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra (d2 D e) c n) n)

theorem push_span {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (φ : G →ₜ* H) (p k : ℕ) (U : OpenSubgroup G) (V : OpenSubgroup H) (hle : ∀ g ∈ U, φ g ∈ V) (x : Iwasawa A G)
    (hn : proj U x ∈ Ideal.span {(p : Level A U) ^ k}) :
    proj V (push A φ x) ∈ Ideal.span {(p : Level A V) ^ k} := by
  have hh := Ideal.mem_map_of_mem (levelMap A φ U V hle).toRingHom hn
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at hh
  rw [proj_push φ U V hle]
  exact hh

theorem isLimS_map_iR {s : bS (d2 D e) c} {x : WeightDiamondIwasawaAlgebra (d2 D e) c} (h : IsLimS (d2 D e) c s x) :
    IsLimS D c (levelRingProductMap e c s) (iR e c x) := by
  intro U k
  filter_upwards [h (U.comap (iG e).toMonoidHom (iG e).continuous) k] with n hn
  have h1 := push_span (iG e) _ k _ U (fun g hg => hg) _ hn
  have h2 : iR e c (liftLevelToIwasawa (d2 D e) c ((show ∀ n, LevelWeightDiamondAlgebra (d2 D e) c n from s) n) - x)
      = liftLevelToIwasawa D c (iS e c n ((show ∀ n, LevelWeightDiamondAlgebra (d2 D e) c n from s) n)) - iR e c x := by
    rw [map_sub, iR_liftS_eq_liftS_iS]
  rw [show iR e c (liftLevelToIwasawa (d2 D e) c ((show ∀ n, LevelWeightDiamondAlgebra (d2 D e) c n from s) n) - x)
    = push c.O (iG e) (liftLevelToIwasawa (d2 D e) c ((show ∀ n, LevelWeightDiamondAlgebra (d2 D e) c n from s) n) - x) from rfl] at h2
  rw [h2] at h1
  exact h1

def iGen (n : ℕ) : Gen (d2 D e) n → Gen D n := id

def iT (n : ℕ) : AbstractLevelHeckeAlgebra (d2 D e) c n →+* AbstractLevelHeckeAlgebra D c n :=
  Ideal.Quotient.lift (heckeRelationIdeal (d2 D e) c n)
    (MvPolynomial.eval₂Hom ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (iS e c n))
      fun g => AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (iGen e n g))) (fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
      rintro _ ⟨w, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X', map_one]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, rfl⟩) :
        Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1) = 0))

theorem iT_T_eq_T (n : ℕ) (w : PlaceOutsideLevel (d2 D e) n) (i : ℕ) : iT e c n (T (d2 D e) c n w i) = T D c n w i := by
  unfold T
  split_ifs with h h'
  · exact MvPolynomial.eval₂Hom_X' _ _ _
  · exact map_one _
  · exact map_zero _

theorem iT_algebraMap (n : ℕ) (s : LevelWeightDiamondAlgebra (d2 D e) c n) : iT e c n (algebraMap _ _ s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (iS e c n s) := by
  exact MvPolynomial.eval₂Hom_C _ _ _

def iBT : bT (d2 D e) c →+* bT D c := RingHom.pi fun n => (iT e c n).comp (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra (d2 D e) c n) n)

theorem heckeProductMap_levelwiseAlgebraMap (s : bS (d2 D e) c) : iBT e c (levelwiseAlgebraMap (d2 D e) c s) = levelwiseAlgebraMap D c (levelRingProductMap e c s) :=
  funext fun n => iT_algebraMap e c n _

variable {e c}

theorem q_unit (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel D n) : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) := by
  set q := Ideal.absNorm w.1.asIdeal with hq
  suffices h : IsUnit (q : c.O) by
    have h1 := (h.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))
    simpa using h1.map (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))
  apply isUnit_natCast_coef_of_not_dvd hO c
  intro hdvd
  have hpw : (B.p : 𝓞 D.K) ∈ w.1.asIdeal := by
    by_contra hp
    have hcard : q = Nat.card (𝓞 D.K ⧸ w.1.asIdeal) := rfl
    haveI : Finite (𝓞 D.K ⧸ w.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.1.ne_bot
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 D.K ⧸ w.1.asIdeal) B.p (hcard ▸ hdvd)
    haveI := w.1.isMaximal
    letI := Ideal.Quotient.field w.1.asIdeal
    have h0 : (B.p : 𝓞 D.K ⧸ w.1.asIdeal) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hp (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact h0))
    · subst h0
      rw [addOrderOf_zero] at hx
      exact (Fact.out : B.p.Prime).ne_one hx.symm
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w.1
  have hv : PlaceLiesAbove w.1 (w.1.under (𝓞 D.F)) := ⟨P, hP, hPw, by
    show _ = Ideal.comap (algebraMap (𝓞 D.F) (𝓞 D.K)) w.1.asIdeal
    rw [← hPw]
    rfl⟩
  refine w.2 ⟨_, Or.inl (D.hS0 _ ?_), hv⟩
  show (B.p : 𝓞 D.F) ∈ Ideal.comap (algebraMap (𝓞 D.F) (𝓞 D.K)) w.1.asIdeal
  rw [Ideal.mem_comap, map_natCast]
  exact hpw

theorem map_unit_zpow₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : R} (hx : IsUnit x) (k : ℤ) :
    f (ringZPow x k) = ringZPow (f x) k := by
  obtain ⟨u, rfl⟩ := hx
  unfold ringZPow
  split_ifs
  · exact map_pow _ _ _
  · rw [Ring.inverse_unit, map_pow, show f (u : R) = (Units.map f.toMonoidHom u : Sˣ) from rfl, Ring.inverse_unit]
    rfl

theorem map_iT_Hn (hO : CoefficientRingProperties) {n : ℕ} (w : PlaceOutsideLevel (d2 D e) n) : (LevelHeckePolynomial (d2 D e) c n w).map (iT e c n) = LevelHeckePolynomial D c n w := by
  unfold LevelHeckePolynomial
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial]
  refine congrArg _ ?_
  rw [map_mul (iT e c n), map_mul (iT e c n), map_pow (iT e c n), map_neg (iT e c n), map_one (iT e c n), iT_T_eq_T,
    map_unit_zpow₂ _ (q_unit (D := d2 D e) hO w), map_natCast]

theorem map_heckePolynomial_heckeProductMap (hO : CoefficientRingProperties) (w : ℕ → RamanujanSelberg.Pl D.K) : (LimitHeckePolynomial₂ (d2 D e) c w).map (iBT e c) = LimitHeckePolynomial₂ D c w := by
  unfold LimitHeckePolynomial₂
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial]
  refine congrArg _ (funext fun n => ?_)
  show iT e c n (if h : ¬ (d2 D e).LiesAbovePlaceSet₂ (↑(d2 D e).S0 ∪ (d2 D e).AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial (d2 D e) c n ⟨w n, h⟩).coeff i
      else if i = 0 then 1 else 0) =
    if h : ¬ (d2 D e).LiesAbovePlaceSet₂ (↑(d2 D e).S0 ∪ (d2 D e).AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i
      else if i = 0 then 1 else 0
  by_cases h : ¬ (d2 D e).LiesAbovePlaceSet₂ (↑(d2 D e).S0 ∪ (d2 D e).AuxiliaryPlaceSet₂ n) (w n)
  · rw [dif_pos h, dif_pos h]
    exact (Polynomial.coeff_map _ _).symm.trans (congrArg (fun q => Polynomial.coeff q i) (map_iT_Hn (e := e) hO ⟨w n, h⟩))
  · rw [dif_neg h, dif_neg h]
    by_cases h' : i = 0
    · rw [if_pos h', if_pos h']
      exact map_one (iT e c n)
    · rw [if_neg h', if_neg h']
      exact map_zero (iT e c n)

end ArtinGaloisProofs.F9_germ
